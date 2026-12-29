module

public import Buchi.Local
public import Buchi.Exclusion
public import Buchi.Bounds
public import Buchi.Prime
public import Buchi.RealPower

public section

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
  obtain ⟨hb,hd,t,y,ht,hy,heven⟩ := B5.normalize hs ha
  have hpos : 0 < -a := by omega
  obtain ⟨R,hR0,hR⟩ := B5.scale_exists hpos
  have bound := B5.bounds ht hb hy hR0 hR
  have hp (p : ℕ) (h : p.Prime) :=
    B5.prime_bound ht hb hy hR0 hR (fun i hi z hz => (bound i hi z hz).1) h
  exact ⟨hpos, hd, B5.omega_bound ht hb hd hy heven hp,
    fun p h _ => B5.real_power hpos (hp p h)⟩
