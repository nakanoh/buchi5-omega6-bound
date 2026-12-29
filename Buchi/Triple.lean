module

public import Buchi.Ratios

/-!
# Elimination of the remaining triples

Eliminating the two unknowns gives D W = A and D T = H. When D is nonzero
we can therefore recover W and T by exact division. Each putative triple
must extend to five squares. Quadratic residues modulo 37, 53 and 13
suffice to rule out every extension.
-/

@[expose] public section

namespace B5

-- Bit sets for the three local tests, certified in sq_pass below.
private def sqPossible (n : Int) : Bool :=
  (96068509339 : Nat).testBit ((n % 37).toNat) &&
  (5310023542746835 : Nat).testBit ((n % 53).toNat) &&
  (5659 : Nat).testBit ((n % 13).toNat)

private def fivePossible (x b : Int) : Bool :=
  [0, 1, 2, 3, 4].all (fun i : Nat => sqPossible ((x + i) ^ 2 - b))

-- A zero determinant is rejected only when one numerator is nonzero.
-- For a nonsingular pair, equality after division is checked explicitly.
private def rejected (r s e : Int) : Bool :=
  let D := (r + 1) * (s + e) - r * s
  let A := s * (r + 1) * (s + e - r)
  let H := r * (s + e) * (s - r - 1)
  if D = 0 then !(A == 0 && H == 0)
  else
    let W := A / D
    let T := H / D
    let b := 4 * W * T
    if D * W = A ∧ D * T = H ∧ 0 < W ∧ 0 < T ∧ b % 100800 = 0 then
      [1, 2, 3].all (fun j : Int => !(fivePossible (W + T - j) b))
    else true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem sweep :
    [1, 2].all (fun e : Int => (ratios 1).all (fun r =>
      (ratios e).all (fun s => rejected r s e))) = true := by decide +kernel

private theorem mask_test {m bits : Nat} (hm : 0 < m)
    (h : ∀ i : Fin m, bits.testBit (((i.val : Int) ^ 2 % m).toNat) = true)
    (u : Int) : bits.testBit ((u ^ 2 % m).toNat) = true := by
  have hlt := Int.emod_lt_of_pos u (Int.ofNat_lt.mpr hm)
  let i : Fin m := ⟨(u % m).toNat, by omega⟩
  have he : (i.val : Int) = u % m := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hs := h i
  rw [he, Int.pow_succ (u % m) 1, Int.pow_one, ← Int.mul_emod] at hs
  rw [Int.pow_succ u 1, Int.pow_one]
  exact hs

private theorem sq_pass (u : Int) : sqPossible (u ^ 2) = true := by
  unfold sqPossible
  rw [Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨⟨mask_test (m := 37) (bits := 96068509339) (by decide) (by decide +kernel) u,
          mask_test (m := 53) (bits := 5310023542746835) (by decide) (by decide +kernel) u⟩,
          mask_test (m := 13) (bits := 5659) (by decide) (by decide +kernel) u⟩

private theorem five_pass {x b : Int} (hy : ∀ i : Nat, i ≤ 4 →
    ∃ y : Int, y ^ 2 = (x + i) ^ 2 - b) : fivePossible x b = true := by
  apply List.all_eq_true.mpr
  intro i hi
  simp at hi
  obtain ⟨u, hu⟩ := hy i (by omega)
  rw [← hu]
  exact sq_pass u

/-- Two adjacent ratio equations with spacings one and e cannot both
hold for the indicated positive factor pair at an interior index. -/
theorem noTriple {x b W T r s e : Int}
    (hb : (100800 : Int) ∣ b)
    (hy : ∀ i : Nat, i ≤ 4 → ∃ y : Int, y ^ 2 = (x + i) ^ 2 - b)
    (hw : 0 < W) (ht : 0 < T) (hwt : 4 * W * T = b)
    (hj : ∃ j : Int, 1 ≤ j ∧ j ≤ 3 ∧ W + T = x + j)
    (he : e = 1 ∨ e = 2) (hr : r ∈ ratios 1) (hs : s ∈ ratios e)
    (h1 : r * W - (r + 1) * T = r * (r + 1))
    (h2 : (s + e) * W - s * T = s * (s + e)) : False := by
  have he' : e ∈ [1, 2] := by simp [he]
  have h0 := List.all_eq_true.mp sweep e he'
  have h := List.all_eq_true.mp (List.all_eq_true.mp h0 r hr) s hs
  let D := (r + 1) * (s + e) - r * s
  let A := s * (r + 1) * (s + e - r)
  let H := r * (s + e) * (s - r - 1)
  have hW : D * W = A := by
    have h3 := congrArg (fun t => t * s) h1
    have h4 := congrArg (fun t => t * (r + 1)) h2
    unfold D A
    grind
  have hT : D * T = H := by
    have h3 := congrArg (fun t => t * (s + e)) h1
    have h4 := congrArg (fun t => t * r) h2
    unfold D H
    grind
  unfold rejected at h
  dsimp only at h
  by_cases hd : D = 0
  · have ha : A = 0 := by rw [← hW, hd, Int.zero_mul]
    have hh : H = 0 := by rw [← hT, hd, Int.zero_mul]
    unfold A at ha
    unfold H at hh
    rw [ite_eq_left hd, ha, hh] at h
    contradiction
  have hwa : A / D = W := by rw [← hW, Int.mul_ediv_cancel_left W hd]
  have hth : H / D = T := by rw [← hT, Int.mul_ediv_cancel_left T hd]
  rw [ite_eq_right hd, hwa, hth, hwt, ite_eq_left ⟨hW, hT, hw, ht, Int.emod_eq_zero_of_dvd hb⟩] at h
  obtain ⟨j, hj1, hj2, hj3⟩ := hj
  have hj' : j ∈ [1, 2, 3] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  have bad := List.all_eq_true.mp h j hj'
  have hx : W + T - j = x := by omega
  rw [hx, five_pass hy] at bad
  contradiction

end B5
