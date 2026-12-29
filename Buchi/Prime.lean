module

public import Buchi.Det
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Algebra.Prime.Lemmas

@[expose] public section

namespace B5

/-- If the first factor has valuation at most k, the other carries all but k
copies of the prime. This form also handles exponents less than k. -/
private theorem transfer_pow {p a b : ℤ} (hp : Prime p) {e k : ℕ}
    (ha : ¬ p ^ (k+1) ∣ a) (hab : p ^ e ∣ a * b) : p ^ e ∣ p ^ k * b := by
  induction e generalizing k a with
  | zero => simp
  | succ e ih =>
    by_cases h : p ∣ a
    · obtain ⟨d, rfl⟩ := h
      cases k with
      | zero => exact (ha (by simp)).elim
      | succ k =>
        rw [pow_succ', mul_assoc, mul_dvd_mul_iff_left hp.ne_zero] at hab
        rw [pow_succ', mul_dvd_mul_iff_left hp.ne_zero] at ha
        rw [pow_succ', pow_succ' p k, mul_assoc, mul_dvd_mul_iff_left hp.ne_zero]
        exact ih ha hab
    · exact dvd_mul_of_dvd_right (hp.pow_dvd_of_dvd_mul_left _ h hab) _

private def loss (p : ℕ) : ℕ := if p = 2 then 3 else if p = 3 then 1 else 0

private theorem loss_value (p : ℕ) :
    p ^ loss p = if p = 2 then 8 else if p = 3 then 3 else 1 := by
  by_cases h : p = 2
  · subst p; decide
  by_cases h' : p = 3
  · subst p; decide
  simp [loss, h, h']

private def regular (x : ℤ) (p i : ℕ) : Prop :=
  ¬ (p:ℤ) ^ (loss p + 1) ∣ 2 * (x + i)

/-- Two exceptional indices would give too small a multiple of the next power. -/
private theorem regular_after {x : ℤ} {p : ℕ} (hp : p.Prime)
    {i j : ℕ} (hij : i < j) (hj : j ≤ 4) (hi : ¬ regular x p i) :
    regular x p j := by
  unfold regular at hi ⊢
  intro hh
  have hd := dvd_sub hh (not_not.mp hi)
  rw [show 2 * (x + j) - 2 * (x + i) = 2 * ((j:ℤ) - i) by ring] at hd
  have hle := Int.le_of_dvd (by omega : 0 < 2 * ((j:ℤ) - i)) hd
  by_cases h₂ : p = 2
  · subst p
    norm_num [loss] at hle
    omega
  by_cases h₃ : p = 3
  · subst p
    norm_num [loss] at hle
    omega
  have h₅ : 5 ≤ p := by
    have h4 : p ≠ 4 := by intro he; subst p; exact (by decide : ¬ Nat.Prime 4) hp
    have := hp.two_le
    omega
  simp only [loss, ite_eq_right h₂, ite_eq_right h₃, Nat.zero_add, pow_one] at hd
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h | h
  · have := Int.le_of_dvd (by decide : (0:ℤ) < 2) h
    omega
  · have := Int.le_of_dvd (by omega : 0 < (j:ℤ) - i) h
    omega

private theorem four_of_five (P : ℕ → Prop)
    (h : ∀ {i j : ℕ}, i < j → j ≤ 4 → ¬ P i → P j) :
    ∃ r s t u : ℕ, r < s ∧ s < t ∧ t < u ∧ u ≤ 4 ∧ P r ∧ P s ∧ P t ∧ P u := by
  by_cases a : P 0
  · by_cases b : P 1
    · by_cases c : P 2
      · by_cases d : P 3
        · exact ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, a, b, c, d⟩
        · exact ⟨0, 1, 2, 4, by decide, by decide, by decide, by decide,
            a, b, c, h (by decide) (by decide) d⟩
      · exact ⟨0, 1, 3, 4, by decide, by decide, by decide, by decide,
          a, b, h (by decide) (by decide) c, h (by decide) (by decide) c⟩
    · exact ⟨0, 2, 3, 4, by decide, by decide, by decide, by decide,
        a, h (by decide) (by decide) b, h (by decide) (by decide) b,
        h (by decide) (by decide) b⟩
  · exact ⟨1, 2, 3, 4, by decide, by decide, by decide, by decide,
      h (by decide) (by decide) a, h (by decide) (by decide) a,
      h (by decide) (by decide) a, h (by decide) (by decide) a⟩

private theorem choose_row {x b : ℤ} {p i e : ℕ} {y : ℤ} {R : ℝ}
    (hp : p.Prime) (he : (p:ℤ)^e ∣ b) (hi : regular x p i)
    (hy : y^2 = (x + i)^2 - b)
    (bound : ∀ z : ℤ, z^2 = (x+i)^2-b → |((x + i + z : ℤ):ℝ) - (x+2)| ≤ 53/20 * R) :
    ∃ A : ℤ, Row x b i A ∧ (p:ℤ)^e ∣ (p:ℤ)^loss p * A ∧
      |(A:ℝ) - (x+2)| ≤ 53/20 * R := by
  have hprod : (x + i + y) * (x + i + -y) = b := by nlinarith
  have hz : ∃ z : ℤ, z^2 = (x+i)^2-b ∧ (p:ℤ)^e ∣ (p:ℤ)^loss p * (x+i+z) := by
    by_cases h : (p:ℤ) ^ (loss p + 1) ∣ x + i + y
    · have h' : ¬ (p:ℤ) ^ (loss p + 1) ∣ x + i + -y := by
        intro hn
        apply hi
        rw [show 2 * (x + i) = (x+i+y) + (x+i+ -y) by ring]
        exact dvd_add h hn
      exact ⟨y, hy, transfer_pow (Nat.prime_iff_prime_int.mp hp) h' (by rw [mul_comm, hprod]; exact he)⟩
    · exact ⟨-y, by rw [neg_sq, hy], transfer_pow (Nat.prime_iff_prime_int.mp hp) h
        (by rw [hprod]; exact he)⟩
  obtain ⟨z, hz, hd⟩ := hz
  refine ⟨x+i+z, ?_, hd, bound z hz⟩
  unfold Row
  nlinarith only [hz]

private theorem cubic_to_power {q c b : ℕ} {R : ℝ} (hR : R^7 = (b:ℝ)^2)
    (h : (q:ℝ)^3 < (8*(c:ℝ))^3 * R^2) : q^21 < (8*c)^21 * b^4 := by
  have h' : (q:ℝ)^21 < (8*(c:ℝ))^21 * (b:ℝ)^4 := by
    calc
      _ = ((q:ℝ)^3)^7 := by rw [← pow_mul]
      _ < ((8*(c:ℝ))^3 * R^2)^7 := pow_lt_pow_left₀ h (by positivity) (by decide)
      _ = _ := by
        rw [mul_pow, ← pow_mul, show (R^2)^7 = (R^7)^2 by ring, hR, ← pow_mul]
  exact_mod_cast h'

/-- Prime power bound with the fractional exponent cleared by taking power 21. -/
theorem prime_bound {x b : ℤ} {y : ℕ → ℤ} (_hx : 0 ≤ x) (hb : 100800 ≤ b)
    (hy : ∀ i : ℕ, i ≤ 4 → 0 ≤ y i ∧ (y i)^2 = (x + i)^2 - b)
    {R : ℝ} (hR0 : 0 < R) (hR : R^7 = (b:ℝ)^2)
    (bound : ∀ (i : ℕ), i ≤ 4 → ∀ z : ℤ, z^2 = (x+i)^2-b →
      |((x + i + z : ℤ):ℝ) - (x+2)| ≤ 53/20 * R)
    {p : ℕ} (hp : p.Prime) :
    (p ^ b.toNat.factorization p : ℕ)^21 <
      (8 * (if p = 2 then 8 else if p = 3 then 3 else 1) : ℕ)^21 * b.toNat^4 := by
  let e := b.toNat.factorization p
  have hbn : (b.toNat : ℤ) = b := Int.toNat_of_nonneg (by omega)
  have hpow : (p:ℤ)^e ∣ b := by
    have hn : p^e ∣ b.toNat := Nat.ordProj_dvd b.toNat p
    have h' : (p:ℤ)^e ∣ (b.toNat : ℤ) := by exact_mod_cast hn
    rwa [hbn] at h'
  obtain ⟨r,s,t,u,hrs,hst,htu,hu,ra,rb,rc,rd⟩ :=
    four_of_five (regular x p) (regular_after hp)
  obtain ⟨A,ha,qa,ba⟩ := choose_row hp hpow ra (hy r (by omega)).2 (bound r (by omega))
  obtain ⟨B,hb',qb,bb⟩ := choose_row hp hpow rb (hy s (by omega)).2 (bound s (by omega))
  obtain ⟨C,hc,qc,bc⟩ := choose_row hp hpow rc (hy t (by omega)).2 (bound t (by omega))
  obtain ⟨D,hd,qd,bd⟩ := choose_row hp hpow rd (hy u hu).2 (bound u hu)
  have hp0 : (0:ℤ) < p := by exact_mod_cast hp.pos
  have h := det_bound (by omega : 0 < b) (pow_pos hp0 (loss p)) hR0
    (by omega : 0 ≤ (r:ℤ)) (by exact_mod_cast hrs : (r:ℤ) < s)
    (by exact_mod_cast hst : (s:ℤ) < t) (by exact_mod_cast htu : (t:ℤ) < u)
    (by exact_mod_cast hu) ha hb' hc hd qa qb qc qd ba bb bc bd
  rw [← loss_value p]
  apply cubic_to_power (R := R)
  · rw [← Int.cast_natCast (R := ℝ), hbn]
    exact hR
  · push_cast at h ⊢
    exact h

end B5
