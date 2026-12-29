module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Finset.Range

/-!
# Local conditions on a nonzero five-term shift

The four residue tables are checked by reduction. To exclude a positive shift, we
only need the gap between consecutive nonnegative integer squares.
-/

@[expose] public section
namespace B5

-- Bit j of the mask marks j as an allowed residue. The first half of
-- residueTest checks that the mask contains every square. Extra bits would
-- only strengthen the second half of the check.
private def squareAt (m bits x a i : ℕ) : Bool :=
  bits.testBit (((x + i) ^ 2 + a) % m)

private def residueTest (m bits : ℕ) : Prop :=
  (∀ y : Fin m, bits.testBit (y.val ^ 2 % m) = true) ∧
   ∀ x a : Fin m, squareAt m bits x.val a.val 0 = true →
     squareAt m bits x.val a.val 1 = true →
     squareAt m bits x.val a.val 2 = true →
     squareAt m bits x.val a.val 3 = true →
     squareAt m bits x.val a.val 4 = true → a.val = 0

private instance (m bits : ℕ) : Decidable (residueTest m bits) := by
  unfold residueTest
  infer_instance

set_option maxHeartbeats 1000000 in
private theorem res64 : residueTest 64 144680414395695635 := by decide +kernel
private theorem res9 : residueTest 9 147 := by decide +kernel
private theorem res25 : residueTest 25 19483219 := by decide +kernel
private theorem res7 : residueTest 7 23 := by decide +kernel

private def rep (m : ℕ) (hm : 0 < m) (x : ℤ) : Fin m :=
  ⟨(x % m).toNat, by
    have h := Int.emod_lt_of_pos x (Int.ofNat_lt.mpr hm)
    omega⟩

private theorem rep_val {m : ℕ} (hm : 0 < m) (x : ℤ) :
    ((rep m hm x).val : ℤ) = x % m := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

private theorem sq_emod (x m : ℤ) : x ^ 2 % m = (x % m) ^ 2 % m := by
  rw [Int.pow_succ x 1, Int.pow_one, Int.pow_succ (x % m) 1, Int.pow_one, Int.mul_emod x x]

private theorem hit {m bits : ℕ} {x a y : ℤ} {i : ℕ}
    (hm : 0 < m) (htest : residueTest m bits)
    (h : (x + i) ^ 2 + a = y ^ 2) :
    squareAt m bits (rep m hm x).val (rep m hm a).val i = true := by
  have he : (((rep m hm x).val + i) ^ 2 + (rep m hm a).val) % m =
      (rep m hm y).val ^ 2 % m := by
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_emod, Int.natCast_add, Int.natCast_pow, rep_val]
    rw [Int.add_emod_emod, Int.add_emod, sq_emod (x % (m : ℤ) + i), Int.emod_add_emod x m i,
        ← sq_emod, ← Int.add_emod, h, ← sq_emod]
  unfold squareAt
  rw [he]
  exact htest.1 _

private theorem shift_mod {m bits : ℕ} {x a : ℤ}
    (hm : 0 < m) (htest : residueTest m bits)
    (hs : ∀ i : ℕ, i ≤ 4 → ∃ y : ℤ, (x + i) ^ 2 + a = y ^ 2) :
    (m : ℤ) ∣ a := by
  have key (i : ℕ) (hi : i ≤ 4) : squareAt m bits (rep m hm x).val
      (rep m hm a).val i = true := by
    obtain ⟨y, hy⟩ := hs i hi
    exact hit hm htest hy
  have hzero := htest.2 (rep m hm x) (rep m hm a)
    (key 0 (by decide)) (key 1 (by decide)) (key 2 (by decide))
    (key 3 (by decide)) (key 4 (by decide))
  rw [Int.dvd_iff_emod_eq_zero, ← rep_val hm, hzero]
  rfl

private theorem shift_dvd {x a : ℤ}
    (hs : ∀ i : ℕ, i ≤ 4 → ∃ y : ℤ, (x + i) ^ 2 + a = y ^ 2) :
    (100800 : ℤ) ∣ -a := by
  have h64 : (64 : ℤ) ∣ a := shift_mod (by decide) res64 hs
  have h9 : (9 : ℤ) ∣ a := shift_mod (by decide) res9 hs
  have h25 : (25 : ℤ) ∣ a := shift_mod (by decide) res25 hs
  have h7 : (7 : ℤ) ∣ a := shift_mod (by decide) res7 hs
  -- The coefficients below give a Bezout identity for the four quotients
  -- of 100800 by 64, 9, 25 and 7, respectively.
  obtain ⟨r, hr⟩ := h64
  obtain ⟨s, hs'⟩ := h9
  obtain ⟨u, hu⟩ := h25
  obtain ⟨v, hv⟩ := h7
  exact ⟨105 * r - 7 * s - 18 * u - v, by omega⟩

private theorem sq_mod_two (x : ℤ) : x ^ 2 % 2 = x % 2 := by
  rw [sq_emod]
  have : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases this with h | h <;> rw [h] <;> decide

private theorem same_parity {x a y : ℤ} (h : y ^ 2 = x ^ 2 - (-a))
    (ha : (100800 : ℤ) ∣ -a) : 2 ∣ (x + y) := by
  have hc := sq_mod_two x
  have hd := sq_mod_two y
  omega

-- A positive shift would give x < y < z. The gap from y² to (y+1)²
-- then exceeds the prescribed gap from x² to (x+1)².
private theorem shift_nonpos {x a y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h1 : x ^ 2 + a = y ^ 2) (h2 : (x + 1) ^ 2 + a = z ^ 2) : a ≤ 0 := by
  apply Int.le_of_not_gt
  intro hp
  have hxy : x < y := by
    apply Classical.byContradiction
    intro hn
    have := Int.mul_self_le_mul_self hy (Int.le_of_not_gt hn)
    grind
  have hyz : y < z := by
    apply Classical.byContradiction
    intro hn
    have := Int.mul_self_le_mul_self hz (Int.le_of_not_gt hn)
    grind
  have := Int.mul_self_le_mul_self (a := y + 1) (b := z) (by omega) (by omega)
  grind

private theorem nonneg_root {u : ℤ} (h : ∃ y : ℤ, u = y ^ 2) :
    ∃ y : ℤ, 0 ≤ y ∧ u = y ^ 2 := by
  obtain ⟨v, hv⟩ := h
  refine ⟨v.natAbs, by omega, ?_⟩
  rw [hv, Int.pow_succ v 1, Int.pow_one, Int.pow_succ (v.natAbs : ℤ) 1, Int.pow_one,
      ← Int.natCast_mul, Int.natAbs_mul_self]

private theorem normalized_start {x a : ℤ}
    (hs : ∀ i : ℕ, i ≤ 4 → ∃ y : ℤ, (x + i) ^ 2 + a = y ^ 2)
    (ha : a ≠ 0) :
    0 < -a ∧ ∃ t : ℤ, 0 ≤ t ∧
      ∀ i : ℕ, i ≤ 4 → ∃ y : ℤ, (t + i) ^ 2 + a = y ^ 2 := by
  obtain ⟨y, hy, h0⟩ := nonneg_root (hs 0 (by decide))
  obtain ⟨z, hz, h1⟩ := nonneg_root (hs 1 (by decide))
  have hp : a ≤ 0 := by
    by_cases h : 0 ≤ x
    · exact shift_nonpos h hy hz (by simpa using h0) (by simpa using h1)
    · exact shift_nonpos (x := -x - 1) (by omega) hz hy (by grind) (by grind)
  refine ⟨by omega, ?_⟩
  by_cases h : 0 ≤ x
  · exact ⟨x, h, hs⟩
  have hb : x < -4 := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨u, hu⟩ := hs (-x).toNat (by omega)
    have hx : x + ((-x).toNat : ℤ) = 0 := by omega
    rw [hx] at hu
    have := Int.sq_nonneg u
    grind
  refine ⟨-x - 4, by omega, ?_⟩
  intro i hi
  obtain ⟨u, hu⟩ := hs (4 - i) (by omega)
  have he : -x - 4 + i = -(x + ((4 - i : ℕ) : ℤ)) := by omega
  exact ⟨u, by rw [he]; grind⟩

/-- Normalize a five-term nontrivial shift by reversing the interval when
needed. Both signs of each square root have the same parity. -/
theorem normalize {x a : ℤ}
    (hs : ∀ n ∈ Finset.range 5, IsSquare ((x + (n : ℤ)) ^ 2 + a))
    (ha : a ≠ 0) :
    100800 ≤ -a ∧ (100800 : ℤ) ∣ -a ∧ ∃ (t : ℤ) (y : ℕ → ℤ),
      0 ≤ t ∧ (∀ i : ℕ, i ≤ 4 → 0 ≤ y i ∧ (y i) ^ 2 = (t + i) ^ 2 - (-a)) ∧
      (∀ i : ℕ, i ≤ 4 → 2 ∣ (t + i + y i)) := by
  have hs' (i : ℕ) (hi : i ≤ 4) : ∃ y : ℤ, (x + i) ^ 2 + a = y ^ 2 := by
    obtain ⟨y, hy⟩ := hs i (Finset.mem_range.mpr (by omega))
    exact ⟨y, by rw [Int.pow_succ y 1, Int.pow_one, hy]⟩
  obtain ⟨hp, t, ht, h⟩ := normalized_start hs' ha
  have hd := shift_dvd hs'
  have roots (i : ℕ) : ∃ u : ℤ, i ≤ 4 → 0 ≤ u ∧ u ^ 2 = (t + i) ^ 2 - (-a) := by
    by_cases hi : i ≤ 4
    · obtain ⟨u, hu, he⟩ := nonneg_root (h i hi)
      exact ⟨u, fun _ => ⟨hu, by omega⟩⟩
    · exact ⟨0, fun hi' => (hi hi').elim⟩
  refine ⟨Int.le_of_dvd hp hd, hd, t, fun i => Classical.choose (roots i), ht,
    fun i => Classical.choose_spec (roots i), ?_⟩
  intro i hi
  exact same_parity ((Classical.choose_spec (roots i) hi).2) hd

end B5
