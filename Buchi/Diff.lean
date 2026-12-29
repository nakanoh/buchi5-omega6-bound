module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The fourth difference of five integer square roots

We use an algebraic form of the fourth derivative estimate. Taking successive
forward differences of the *squares* gives product identities for the signed
differences of the roots. Bounding these from first to fourth order gives the
same constant as the derivative bound, using only integer arithmetic.
-/

@[expose] public section
namespace B5

private def d₁ (y : ℕ → ℤ) (i : ℕ) := y (i+1) - y i
private def d₂ (y : ℕ → ℤ) (i : ℕ) := d₁ y i - d₁ y (i+1)
private def d₃ (y : ℕ → ℤ) (i : ℕ) := d₂ y i - d₂ y (i+1)
private def d₄ (y : ℕ → ℤ) := d₃ y 0 - d₃ y 1

private theorem first {x b : ℤ} {y : ℕ → ℤ}
    (hx : 0 ≤ x) (hb : 0 < b)
    (hy : ∀ i : ℕ, i ≤ 4 → 0 ≤ y i ∧ (y i)^2 = (x + i)^2 - b)
    (hpos : 0 < y 0) :
    (∀ i : ℕ, i ≤ 4 → y 0 ≤ y i) ∧
    ∀ i : ℕ, i ≤ 3 → 1 < d₁ y i ∧ d₁ y i * y 0 ≤ x := by
  have hlt (i : ℕ) (hi : i ≤ 4) : y i < x + i := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    linarith only [(hy i hi).2, hb]
  have hs (i : ℕ) (hi : i ≤ 3) :
      d₁ y i * (y i + y (i+1)) = (x+i) + (x+(i:ℤ)+1) := by
    have h := (hy (i+1) (by omega)).2
    push_cast at h
    unfold d₁
    linarith only [h, (hy i (by omega)).2]
  have hd (i : ℕ) (hi : i ≤ 3) : 1 < d₁ y i := by
    have h := hlt (i+1) (by omega)
    push_cast at h
    by_contra! hle
    have hmul := mul_le_mul_of_nonneg_right hle
      (add_nonneg (hy i (by omega)).1 (hy (i+1) (by omega)).1)
    linarith only [hs i hi, hlt i (by omega), h, hmul]
  have hg (i : ℕ) (hi : i ≤ 4) : y 0 + (i:ℤ) ≤ y i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := hd i (by omega)
      unfold d₁ at h
      specialize ih (by omega)
      omega
  refine ⟨fun i hi => by have := hg i hi; omega, ?_⟩
  intro i hi
  refine ⟨hd i hi, ?_⟩
  have h := hg (i+1) (by omega)
  push_cast at h
  have hi' := hg i (by omega)
  have h₀ := hlt 0 (by decide)
  norm_num at h₀
  have hs' : 0 < y i + y (i+1) := by omega
  apply le_of_mul_le_mul_right _ hs'
  have hc := mul_le_mul_of_nonneg_right (hs i hi).le hpos.le
  have hl := mul_le_mul_of_nonneg_left (add_le_add hi' h) hx
  have hw := mul_le_mul_of_nonneg_right h₀.le (show 0 ≤ 2*(i:ℤ)+1 by positivity)
  linarith only [hc, hl, hw]

private theorem second {x b : ℤ} {y : ℕ → ℤ}
    (hy : ∀ i : ℕ, i ≤ 4 → 0 ≤ y i ∧ (y i)^2 = (x + i)^2 - b)
    (hpos : 0 < y 0) (hg : ∀ i : ℕ, i ≤ 4 → y 0 ≤ y i)
    (hd : ∀ i : ℕ, i ≤ 3 → 1 < d₁ y i ∧ d₁ y i * y 0 ≤ x)
    (i : ℕ) (hi : i ≤ 2) :
    0 < d₂ y i ∧ d₂ y i * y 0 ^ 3 ≤ b := by
  have he : d₂ y i * (y i + y (i+2)) = 2*(d₁ y i * d₁ y (i+1) - 1) := by
    have h₁ := (hy (i+1) (by omega)).2
    have h₂ := (hy (i+2) (by omega)).2
    push_cast at h₁ h₂
    unfold d₂ d₁
    linarith only [(hy i (by omega)).2, h₁, h₂]
  obtain ⟨ha, ha'⟩ := hd i (by omega)
  obtain ⟨hc, hc'⟩ := hd (i+1) (by omega)
  have hl : 2*y 0 ≤ y i + y (i+2) := by
    linarith only [hg i (by omega), hg (i+2) (by omega)]
  have hp : 0 < d₂ y i := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ y i + y (i+2) by omega)
    rw [zero_mul, he]
    nlinarith only [ha, hc]
  refine ⟨hp, ?_⟩
  have hb := (hy 0 (by decide)).2
  norm_num at hb
  have hm := mul_le_mul ha' hc' (by positivity) (by nlinarith [show 0 < d₁ y i * y 0 by positivity])
  have hm' := mul_le_mul_of_nonneg_left hl hp.le
  rw [he] at hm'
  linarith only [hb, hm, mul_le_mul_of_nonneg_right hm' (sq_nonneg (y 0))]

private theorem third {x b : ℤ} {y : ℕ → ℤ}
    (hx : 0 ≤ x)
    (hy : ∀ i : ℕ, i ≤ 4 → 0 ≤ y i ∧ (y i)^2 = (x + i)^2 - b)
    (hpos : 0 < y 0) (hg : ∀ i : ℕ, i ≤ 4 → y 0 ≤ y i)
    (h₁ : ∀ i : ℕ, i ≤ 3 → 1 < d₁ y i ∧ d₁ y i * y 0 ≤ x)
    (h₂ : ∀ i : ℕ, i ≤ 2 → 0 < d₂ y i ∧ d₂ y i * y 0 ^ 3 ≤ b)
    (i : ℕ) (hi : i ≤ 1) :
    0 < d₃ y i ∧ d₃ y i * y 0 ^ 5 ≤ 3*b*x := by
  have he : d₃ y i * (y i + y (i+3)) =
      3*(d₁ y i * d₂ y (i+1) + d₁ y (i+2) * d₂ y i) := by
    have ha := (hy (i+1) (by omega)).2
    have hb := (hy (i+2) (by omega)).2
    have hc := (hy (i+3) (by omega)).2
    push_cast at ha hb hc
    unfold d₃ d₂ d₁
    linarith only [(hy i (by omega)).2, ha, hb, hc]
  obtain ⟨ha, ha'⟩ := h₁ i (by omega)
  obtain ⟨hc, hc'⟩ := h₁ (i+2) (by omega)
  obtain ⟨hd, hd'⟩ := h₂ (i+1) (by omega)
  obtain ⟨hf, hf'⟩ := h₂ i (by omega)
  have hl : 2*y 0 ≤ y i + y (i+3) := by
    linarith only [hg i (by omega), hg (i+3) (by omega)]
  have hp : 0 < d₃ y i := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ y i + y (i+3) by omega)
    rw [zero_mul, he]
    positivity
  refine ⟨hp, ?_⟩
  have hm := mul_le_mul_of_nonneg_left hl hp.le
  rw [he] at hm
  linarith only [mul_le_mul ha' hd' (by positivity) hx, mul_le_mul hc' hf' (by positivity) hx,
    mul_le_mul_of_nonneg_right hm (show 0 ≤ y 0 ^ 4 by positivity)]

/-- The fourth difference is a strictly negative integer, so its magnitude
is at least one. This removes that magnitude from the final bound. -/
theorem root_witness {x b : ℤ} {y : ℕ → ℤ}
    (hx : 0 ≤ x) (hb : 0 < b)
    (hy : ∀ i : ℕ, i ≤ 4 → 0 ≤ y i ∧ (y i)^2 = (x + i)^2 - b)
    (hpos : 0 < y 0) :
    ∃ v : ℝ, (y 0 : ℝ) ≤ v ∧ v^7 ≤ 15*(b:ℝ)^2 + 12*(b:ℝ)*v^2 := by
  obtain ⟨hg, h₁⟩ := first hx hb hy hpos
  have h₂ := second hy hpos hg h₁
  have h₃ := third hx hy hpos hg h₁ h₂
  have he : d₄ y * (y 0 + y 4) = 4*(d₁ y 0 * d₃ y 1 + d₁ y 3 * d₃ y 0) +
      6*d₂ y 0*d₂ y 2 := by
    have ha := (hy 0 (by decide)).2
    have hb' := (hy 1 (by decide)).2
    have hc := (hy 2 (by decide)).2
    have hd := (hy 3 (by decide)).2
    have hf := (hy 4 (by decide)).2
    norm_num at ha hb' hc hd hf
    unfold d₄ d₃ d₂ d₁
    norm_num
    linarith only [ha, hb', hc, hd, hf]
  obtain ⟨ha, ha'⟩ := h₁ 0 (by decide)
  obtain ⟨hc, hc'⟩ := h₁ 3 (by decide)
  obtain ⟨hd, hd'⟩ := h₃ 1 (by decide)
  obtain ⟨hf, hf'⟩ := h₃ 0 (by decide)
  obtain ⟨hk, hk'⟩ := h₂ 0 (by decide)
  obtain ⟨hm, hm'⟩ := h₂ 2 (by decide)
  have hl := hg 4 (by decide)
  have hp : 0 < d₄ y := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ y 0 + y 4 by omega)
    rw [zero_mul, he]
    positivity
  have hn := mul_le_mul_of_nonneg_right (show 1 ≤ d₄ y by omega)
    (show 0 ≤ y 0 + y 4 by omega)
  rw [he] at hn
  have hle : 2*y 0 ≤ 4*(d₁ y 0 * d₃ y 1 + d₁ y 3 * d₃ y 0) + 6*d₂ y 0*d₂ y 2 := by
    linarith only [hl, hn]
  have hsq := (hy 0 (by decide)).2
  norm_num at hsq
  have hfinal : y 0 ^ 7 ≤ 15 * b^2 + 12*b*y 0^2 := by
    linarith only [mul_le_mul ha' hd' (by positivity) hx, mul_le_mul hc' hf' (by positivity) hx,
      mul_le_mul hk' hm' (by positivity) hb.le,
      mul_le_mul_of_nonneg_right hle (show 0 ≤ y 0 ^ 6 by positivity),
      congrArg (fun z : ℤ => b*z) hsq]
  exact ⟨y 0, le_rfl, by exact_mod_cast hfinal⟩

end B5
