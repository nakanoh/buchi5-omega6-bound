module

public import Buchi.Diff

/-!
# Bounds for the two divisors associated with each index

The relation `R^7 = b^2` expresses the scale without fractional powers.
All comparisons below are polynomial inequalities over the reals.
-/

@[expose] public section
namespace B5

private theorem scale {b R : ℝ} (hb : 100800 ≤ b) (hR0 : 0 < R) (hR : R^7 = b^2) :
    20 ≤ R ∧ 64*R^2 ≤ b ∧ 4*b ≤ R^4 ∧ 64*b ≤ R^5 := by
  have hp : 0 < b := by linarith
  have hm : 16384 ≤ b := by linarith
  have h₂ : 64 * R^2 ≤ b := by
    apply le_of_pow_le_pow_left₀ (by decide : 7 ≠ 0) hp.le
    calc
      (64 * R^2)^7 = 64^7 * (R^7)^2 := by ring
      _ = 16384^3 * b^4 := by rw [hR]; ring
      _ ≤ b^3 * b^4 := by gcongr
      _ = b^7 := by ring
  have h₄ : 4 * b ≤ R^4 := by
    apply le_of_pow_le_pow_left₀ (by decide : 7 ≠ 0) (by positivity)
    calc
      (4 * b)^7 = 16384 * b^7 := by ring
      _ ≤ b * b^7 := by gcongr
      _ = (b^2)^4 := by ring
      _ = (R^4)^7 := by rw [← hR]; ring
  have h₅ : 64*b ≤ R^5 := by
    have h := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ R^5 by positivity)
    apply le_of_mul_le_mul_left _ hp
    linarith only [h, hR]
  refine ⟨?_, h₂, h₄, h₅⟩
  apply le_of_pow_le_pow_left₀ (by decide : 7 ≠ 0) hR0.le
  rw [hR]
  nlinarith

private theorem root_lt {b R v : ℝ} (hb : 0 < b) (hR0 : 0 < R) (hR : R^7 = b^2)
    (h₅ : 64*b ≤ R^5) (hv : v^7 ≤ 15*b^2 + 12*b*v^2) : v < 3/2*R := by
  by_contra! h
  have h7 : (3/2*R)^7 ≤ v^7 := pow_le_pow_left₀ (by positivity) h 7
  rw [mul_pow, hR] at h7
  have h5 : (3/2*R)^5 ≤ v^5 := pow_le_pow_left₀ (by positivity) h 5
  rw [mul_pow] at h5
  have hm := mul_le_mul_of_nonneg_right (show 486*b ≤ v^5 by linarith only [h₅, h5])
    (sq_nonneg v)
  linarith only [h7, hv, hm, show 0 < b^2 by positivity]

private theorem divisor_bounds {b R x i z w : ℝ} (hb : 0 < b) (hR : 20 ≤ R)
    (h₂ : 64*R^2 ≤ b) (h₄ : 4*b ≤ R^4) (hx : 0 ≤ x)
    (hw : 0 ≤ w) (hs : w^2 = x^2 - b) (hl : w < 3/2*R)
    (hi₀ : 0 ≤ i) (hi : i ≤ 4) (hz : z^2 = (x+i)^2-b) :
    |x+i+z - (x+2)| ≤ 53/20 * R ∧ b < 4*(x+i+z)^2 ∧ (x+i+z)^2 < 4*b := by
  have hR0 : 0 < R := by linarith
  have hw₂ := pow_le_pow_left₀ hw hl.le 2
  have hx₂ : x^2 ≤ (21/20)^2 * b := by linarith only [hw₂, hs, h₂, hb]
  have hx₄ : x ≤ 21/40*R^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    linarith only [hx₂, h₄]
  have hx₀ : 8*R ≤ x := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hx
    linarith only [hs, h₂, sq_nonneg w]
  have hz₂ : z^2 ≤ (51/20*R)^2 := by
    have hxi : (x+i)^2 ≤ (x+4)^2 := by gcongr
    linarith only [hz, hxi, hx₄, hs, hw₂, pow_le_pow_left₀ (by norm_num) hR 2]
  have hz₁ := abs_le_of_sq_le_sq' hz₂ (by positivity)
  have hlo : x < 2*(x+i+z) := by linarith only [hz₁.1, hx₀, hi₀, hR0]
  have hhi : 2*(x+i+z) ≤ 3*x := by linarith only [hz₁.2, hx₀, hi, hR]
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · linarith only [hz₁.1, hi₀, hR]
  · linarith only [hz₁.2, hi, hR]
  · have hlt := pow_lt_pow_left₀ hlo hx (by decide : 2 ≠ 0)
    linarith only [hlt, hs, sq_nonneg w]
  · have hle := pow_le_pow_left₀ (hx.trans hlo.le) hhi 2
    linarith only [hle, hx₂, hb]

/-- Both divisors at any index lie in the same short interval, and each
lies strictly between half and twice the square root of the shift. -/
theorem bounds {x b : ℤ} {y : ℕ → ℤ}
    (hx : 0 ≤ x) (hb : 100800 ≤ b)
    (hy : ∀ i : ℕ, i ≤ 4 → 0 ≤ y i ∧ (y i)^2 = (x + i)^2 - b)
    {R : ℝ} (hR0 : 0 < R) (hR : R^7 = (b:ℝ)^2)
    (i : ℕ) (hi : i ≤ 4) (z : ℤ) (hz : z^2 = (x+i)^2-b) :
    |((x+i+z:ℤ):ℝ) - ((x:ℝ)+2)| ≤ 53/20 * R ∧
    (b:ℝ) < 4*((x+i+z:ℤ):ℝ)^2 ∧ ((x+i+z:ℤ):ℝ)^2 < 4*(b:ℝ) := by
  have hb' : 100800 ≤ (b:ℝ) := by exact_mod_cast hb
  have hp : 0 < (b:ℝ) := by linarith
  obtain ⟨h20, h₂, h₄, h₅⟩ := scale hb' hR0 hR
  obtain ⟨hw, hs⟩ := hy 0 (by decide)
  norm_num at hs
  have hl : (y 0:ℝ) < 3/2*R := by
    rcases hw.eq_or_lt with h | h
    · rw [← h, Int.cast_zero]; positivity
    · obtain ⟨v, hv, hv'⟩ := root_witness hx (by omega : 0 < b) hy h
      exact hv.trans_lt (root_lt hp hR0 hR h₅ hv')
  push_cast
  exact divisor_bounds hp h20 h₂ h₄ (by exact_mod_cast hx) (by exact_mod_cast hw)
    (by exact_mod_cast hs) hl (by positivity) (by exact_mod_cast hi) (by exact_mod_cast hz)

end B5
