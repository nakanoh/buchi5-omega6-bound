module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# A size bound from five prime powers

The factorization is padded by powers of exponent zero when necessary.
Multiplying the five strict inequalities leaves one power of the shift
after cancellation, since `5 * 4 = 20 < 21`.
-/

@[expose] public section
namespace B5

private theorem five_prod {n q : ℕ} (hn : 0 < n) (hq7 : 7 < q)
    (hsub : n.primeFactors ⊆ ({2,3,5,7,q} : Finset ℕ)) :
    n = (2^n.factorization 2 * 3^n.factorization 3 *
      5^n.factorization 5 * 7^n.factorization 7) * q^n.factorization q := by
  have h : n = ∏ p ∈ ({2,3,5,7,q} : Finset ℕ), p ^ n.factorization p := by
    refine (Nat.prod_primeFactors_pow_factorization hn.ne').trans (Finset.prod_subset hsub ?_)
    intro p _ hp
    have he : n.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hp)
    rw [he, pow_zero]
  rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_singleton] at h
  simpa only [mul_assoc] using h

private theorem five_lt {n a b c d e : ℕ}
    (heq : n = a*b*c*d*e) (ha : a^21 < 64^21 * n^4) (hb : b^21 < 24^21 * n^4)
    (hc : c^21 < 8^21 * n^4) (hd : d^21 < 8^21 * n^4)
    (he : e^21 < 8^21 * n^4) : n < 786432^21 := by
  have hall := Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt ha hb) hc) hd) he
  apply Nat.lt_of_mul_lt_mul_right (a := n^20)
  calc
    n * n^20 = n^21 := by ring
    _ = (a*b*c*d*e)^21 := congrArg (· ^ 21) heq
    _ = a^21 * b^21 * c^21 * d^21 * e^21 := by simp only [mul_pow]
    _ < _ := hall
    _ = 786432^21 * n^20 := by ring

private theorem exp_bound {n p k e c : ℕ}
    (hn : n < 786432^21) (hp : 1 < p) (hc : c ≤ 64) (hk : 64 * 786432^4 ≤ p^k)
    (h : (p^e)^21 < c^21 * n^4) : e ≤ k := by
  apply (Nat.pow_le_pow_iff_right hp).mp
  refine le_trans ?_ hk
  apply (Nat.pow_le_pow_iff_left (by decide : 21 ≠ 0)).mp
  calc
    (p^e)^21 ≤ c^21 * n^4 := h.le
    _ ≤ 64^21 * (786432^21)^4 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hc _) (Nat.pow_le_pow_left hn.le _)
    _ = (64 * 786432^4)^21 := by decide

/-- Every divisor supported on the four small primes divides a common
explicit multiple. The fifth prime is retained at its exact exponent. -/
theorem size {n q : ℕ} (hn : 0 < n) (hq : q.Prime) (hq7 : 7 < q)
    (hsub : n.primeFactors ⊆ ({2,3,5,7,q} : Finset ℕ))
    (hp : ∀ p : ℕ, p.Prime → (p ^ n.factorization p : ℕ)^21 <
      (8 * (if p = 2 then 8 else if p = 3 then 3 else 1) : ℕ)^21 * n^4) :
    n ∣ (2^89 * 3^55 * 5^40 * 7^32) * q^n.factorization q := by
  have h := five_prod hn hq7 hsub
  have h₂ : (2 ^ n.factorization 2)^21 < 64^21 * n^4 := hp 2 (by decide)
  have h₃ : (3 ^ n.factorization 3)^21 < 24^21 * n^4 := hp 3 (by decide)
  have h₅ : (5 ^ n.factorization 5)^21 < 8^21 * n^4 := hp 5 (by decide)
  have h₇ : (7 ^ n.factorization 7)^21 < 8^21 * n^4 := hp 7 (by decide)
  have hq' : (q ^ n.factorization q)^21 < 8^21 * n^4 := by
    simpa [show q ≠ 2 by omega, show q ≠ 3 by omega] using hp q hq
  have hs := five_lt h h₂ h₃ h₅ h₇ hq'
  have e₂ : n.factorization 2 ≤ 89 := exp_bound hs (by decide) (by decide) (by decide) h₂
  have e₃ : n.factorization 3 ≤ 55 := exp_bound hs (by decide) (by decide) (by decide) h₃
  have e₅ : n.factorization 5 ≤ 40 := exp_bound hs (by decide) (by decide) (by decide) h₅
  have e₇ : n.factorization 7 ≤ 32 := exp_bound hs (by decide) (by decide) (by decide) h₇
  exact h.dvd.trans (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
    (mul_dvd_mul (pow_dvd_pow _ e₂) (pow_dvd_pow _ e₃))
      (pow_dvd_pow _ e₅)) (pow_dvd_pow _ e₇)) (dvd_refl _))

end B5
