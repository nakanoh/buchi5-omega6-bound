module

public import Buchi.Sieve
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Completeness of the parameter sieve

Of the two endpoints at distance one or two, choose one not divisible
by four. If it misses an odd prime among 3, 5, 7, it occurs in one of
the two-prime grids with at most one factor of two. Otherwise the opposite
endpoint is a power of two. All signs and both endpoints are tested.
-/

@[expose] public section

namespace B5

private theorem grid_pass {m p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hg : grid p q a b = true)
    (hm : m ∣ 2 ^ 90 * (p ^ a * q ^ b)) (h4 : ¬4 ∣ m) : test m = true := by
  obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp hm
  obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu
  have hk : k = 0 ∨ k = 1 := by
    by_cases he : 2 ≤ k
    · exact (h4 (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 he) v)).elim
    · omega
  obtain ⟨z, w, hz, hw, rfl⟩ := Nat.dvd_mul.mp hv
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hz
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hq).mp hw
  have row := List.all_eq_true.mp hg i (List.mem_range.mpr (by omega))
  have both := List.all_eq_true.mp row j (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true] at both
  rcases hk with rfl | rfl
  · simpa using both.1
  · exact both.2

private theorem endpoint {m n : ℕ} (hm : m ∣ cap) (hn : n ∣ cap)
    (h4 : ¬4 ∣ m) (h3 : 3 ∣ m → ¬3 ∣ n) (h5 : 5 ∣ m → ¬5 ∣ n)
    (h7 : 7 ∣ m → ¬7 ∣ n) : test m = true ∨ test n = true := by
  by_cases ha : 3 ∣ m
  · by_cases hb : 5 ∣ m
    · by_cases hc : 7 ∣ m
      · right
        unfold cap at hn
        have h := (Nat.prime_seven.coprime_pow_of_not_dvd (h7 hc)).dvd_of_dvd_mul_right hn
        have h' := (Nat.prime_five.coprime_pow_of_not_dvd (h5 hb)).dvd_of_dvd_mul_right h
        have h'' := (Nat.prime_three.coprime_pow_of_not_dvd (h3 ha)).dvd_of_dvd_mul_right h'
        obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h''
        exact List.all_eq_true.mp sieve2 k (List.mem_range.mpr (by omega))
      · left
        apply grid_pass Nat.prime_three Nat.prime_five sieve35 _ h4
        rw [show cap = 2 ^ 90 * (3 ^ 55 * 5 ^ 40) * 7 ^ 32 by decide] at hm
        exact (Nat.prime_seven.coprime_pow_of_not_dvd hc).dvd_of_dvd_mul_right hm
    · left
      apply grid_pass Nat.prime_three Nat.prime_seven sieve37 _ h4
      rw [show cap = 2 ^ 90 * (3 ^ 55 * 7 ^ 32) * 5 ^ 40 by decide] at hm
      exact (Nat.prime_five.coprime_pow_of_not_dvd hb).dvd_of_dvd_mul_right hm
  · left
    apply grid_pass Nat.prime_five Nat.prime_seven sieve57 _ h4
    rw [show cap = 2 ^ 90 * (5 ^ 40 * 7 ^ 32) * 3 ^ 55 by decide] at hm
    exact (Nat.prime_three.coprime_pow_of_not_dvd ha).dvd_of_dvd_mul_right hm

private theorem endpoint_test {r d : ℤ} (hd : d = 1 ∨ d = 2)
    (hr : r.natAbs ∣ cap) (hs : (r + d).natAbs ∣ cap) :
    test r.natAbs = true ∨ test (r + d).natAbs = true := by
  have h3 : ¬(3 ∣ r.natAbs ∧ 3 ∣ (r + d).natAbs) := by
    rw [← Int.ofNat_dvd_left, ← Int.ofNat_dvd_left]
    omega
  have h4 : ¬(4 ∣ r.natAbs ∧ 4 ∣ (r + d).natAbs) := by
    rw [← Int.ofNat_dvd_left, ← Int.ofNat_dvd_left]
    omega
  have h5 : ¬(5 ∣ r.natAbs ∧ 5 ∣ (r + d).natAbs) := by
    rw [← Int.ofNat_dvd_left, ← Int.ofNat_dvd_left]
    omega
  have h7 : ¬(7 ∣ r.natAbs ∧ 7 ∣ (r + d).natAbs) := by
    rw [← Int.ofNat_dvd_left, ← Int.ofNat_dvd_left]
    omega
  by_cases h : 4 ∣ r.natAbs
  · exact Or.symm (endpoint hs hr (fun t => h4 ⟨h, t⟩)
      (fun u v => h3 ⟨v, u⟩) (fun u v => h5 ⟨v, u⟩) (fun u v => h7 ⟨v, u⟩))
  · exact endpoint hr hs h
      (fun u v => h3 ⟨u, v⟩) (fun u v => h5 ⟨u, v⟩) (fun u v => h7 ⟨u, v⟩)

private theorem signs_pass {z : ℕ} {d r : ℤ} (hd : d = 1 ∨ d = 2)
    (ht : test z = true) (hz : r.natAbs = z ∨ (r + d).natAbs = z) :
    covered d r = true := by
  have h : signs z d = true := by
    simp only [test, Bool.and_eq_true] at ht
    rcases hd with rfl | rfl
    · exact ht.1
    · exact ht.2
  simp only [signs, Bool.and_eq_true] at h
  rcases hz with hz | hz
  · have hr := Int.natAbs_eq_iff.mp hz
    rcases hr with hr | hr
    · rw [hr]
      exact h.1.1.1
    · rw [hr]
      exact h.1.1.2
  · have hs := Int.natAbs_eq_iff.mp hz
    rcases hs with hs | hs
    · rw [show r = (z : ℤ) - d by omega]
      exact h.1.2
    · rw [show r = -(z : ℤ) - d by omega]
      exact h.2

/-- The sieve lists every signed parameter satisfying the two divisibilities. -/
theorem parameter {r d : ℤ} (hd : d = 1 ∨ d = 2)
    (hr : r ∣ (cap : ℤ)) (hs : r + d ∣ (cap : ℤ)) : r ∈ ratios d := by
  have hm := Int.ofNat_dvd_right.mp hr
  have hn := Int.ofNat_dvd_right.mp hs
  have h : covered d r = true := by
    rcases endpoint_test hd hm hn with ht | ht
    · exact signs_pass hd ht (.inl rfl)
    · exact signs_pass hd ht (.inr rfl)
  simpa [covered, Nat.dvd_iff_mod_eq_zero.mp hm, Nat.dvd_iff_mod_eq_zero.mp hn] using h

end B5
