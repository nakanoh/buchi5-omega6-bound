module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.Factorization.Basic

public section

namespace B5

theorem scale_exists {b : ℤ} (hb : 0 < b) :
    ∃ R : ℝ, 0 < R ∧ R^7 = (b : ℝ)^2 := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  refine ⟨((b : ℝ)^2) ^ ((7 : ℕ) : ℝ)⁻¹, by positivity, ?_⟩
  exact Real.rpow_inv_natCast_pow (sq_nonneg _) (by decide)

theorem real_power {b : ℤ} {p : ℕ} (hb : 0 < b)
    (hp : (p ^ b.toNat.factorization p : ℕ)^21 <
      (8 * (if p = 2 then 8 else if p = 3 then 3 else 1) : ℕ)^21 * b.toNat^4) :
    ((p ^ b.toNat.factorization p : ℕ) : ℝ) <
      (8 * (if p = 2 then 8 else if p = 3 then 3 else 1) : ℝ) *
        (b : ℝ) ^ (4 / 21 : ℝ) := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  let c : ℕ := if p = 2 then 8 else if p = 3 then 3 else 1
  have hc : (c : ℝ) = (if p = 2 then 8 else if p = 3 then 3 else 1 : ℝ) := by
    simp [c, apply_ite (Nat.cast : ℕ → ℝ)]
  rw [← hc]
  apply lt_of_pow_lt_pow_left₀ 21 (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast hb'.le,
    show (4/21 : ℝ) * ((21 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have he : (b.toNat : ℝ) = (b : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hb.le]
  have h : ((p ^ b.toNat.factorization p : ℕ) : ℝ)^21 <
      (8 * (c : ℝ))^21 * (b.toNat : ℝ)^4 := by exact_mod_cast hp
  rwa [he] at h

end B5
