module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public section

-- Comparator's standalone statement. Solution does not import this module.
set_option warn.sorry false in
/-- Necessary conditions for a nonzero shift in five consecutive integer
squares. The exponent at p is the exact multiplicity of p in the shift. -/
theorem Buchi5.omega6_bound (x a : ℤ)
    (hs : ∀ n ∈ Finset.range 5, IsSquare ((x + (n : ℤ)) ^ 2 + a)) (ha : a ≠ 0) :
    0 < -a ∧ (100800 : ℤ) ∣ -a ∧
    6 ≤ (-a).toNat.primeFactors.card ∧
    ∀ p : ℕ, p.Prime → p ∣ (-a).toNat →
      ((p ^ (-a).toNat.factorization p : ℕ) : ℝ) <
        (8 * (if p = 2 then 8 else if p = 3 then 3 else 1) : ℝ) *
          ((-a : ℤ) : ℝ) ^ (4 / 21 : ℝ) := by
  sorry
