module

public import Buchi.Sieve
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Algebra.Prime.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B5

def pool : ℕ := 2^89 * 3^55 * 5^40 * 7^32

/-- Half the two factors, with the first supported on four fixed primes. -/
def SmoothRow (b t : ℤ) : Prop :=
  ∃ W T : ℤ, 0 < W ∧ 0 < T ∧ W + T = t ∧ 4 * W * T = b ∧ W ∣ (pool : ℤ)

private theorem remove_extra {q u k : ℤ} {a : ℕ} (hp : Prime q)
    (hu : ¬ q ∣ u) (h : u ∣ k * q^a) : u ∣ k := by
  obtain ⟨v,hv⟩ := h
  have hpow : q^a ∣ u*v := by rw [← hv]; exact dvd_mul_left _ _
  obtain ⟨w,hw⟩ := hp.pow_dvd_of_dvd_mul_left a hu hpow
  refine ⟨w, mul_right_cancel₀ (pow_ne_zero a hp.ne_zero) ?_⟩
  rw [hv, hw]
  ring

theorem row_of_regular {b t y q : ℤ} {a : ℕ} (hp : Prime q)
    (hd : b ∣ (pool : ℤ) * q^a) (hb : 0 < b) (ht : 0 ≤ t)
    (hy : 0 ≤ y ∧ y^2 = t^2 - b) (he : 2 ∣ t+y) (hn : ¬ q ∣ t) :
    SmoothRow b t := by
  obtain ⟨u,hu⟩ := he
  let v := t-u
  have hlt : y < t := by
    by_contra! h
    nlinarith [hy.2, mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ y+t by omega)]
  have hu0 : 0 < u := by omega
  have hv0 : 0 < v := by unfold v; omega
  have hs : u + v = t := by unfold v; omega
  have hb' : 4 * u * v = b := by
    rw [show y = 2*u-t by omega] at hy
    unfold v
    nlinarith [hy.2]
  by_cases h : q ∣ u
  · have hv : ¬ q ∣ v := fun h' => hn (hs ▸ Int.dvd_add h h')
    refine ⟨v,u,hv0,hu0,by omega,by rw [← hb']; ring,remove_extra (a := a) hp hv ?_⟩
    exact dvd_trans (show v ∣ b by rw [← hb']; exact dvd_mul_left _ _) hd
  · exact ⟨u,v,hu0,hv0,hs,hb',remove_extra hp h
      (dvd_trans (show u ∣ b by rw [← hb']; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hd)⟩

/-- The signed parameter u-t is integral. Subtracting the two sums shows
that it and its translate divide the step times the corresponding factors. -/
theorem bridge {u v w t d : ℤ} (hu : u ∣ (pool : ℤ)) (hw : w ∣ (pool : ℤ))
    (hd : d = 1 ∨ d = 2) (hp : 4*u*v = 4*w*t) (hs : w+t = u+v+d) :
    ∃ r : ℤ, r ∣ (cap : ℤ) ∧ r+d ∣ (cap : ℤ) ∧
      r*w - (r+d)*t = r*(r+d) ∧ (r+d)*u - r*v = r*(r+d) := by
  have eqp : u*v = w*t := by linarith
  have eqs : u-t+d = w-v := by omega
  have hm : d * (pool : ℤ) ∣ (cap : ℤ) := by
    rcases hd with rfl | rfl <;> decide +kernel
  refine ⟨u-t, ?_, ?_, ?_, ?_⟩
  · have h : u-t ∣ d*u := ⟨w-u, by rw [show d = w+t-u-v by omega]; nlinarith⟩
    exact h.trans ((mul_dvd_mul_left d hu).trans hm)
  · have h : u-t+d ∣ d*w := ⟨w-u, by rw [eqs, show d = w+t-u-v by omega]; nlinarith⟩
    exact h.trans ((mul_dvd_mul_left d hw).trans hm)
  · rw [eqs]
    nlinarith
  · rw [eqs]
    nlinarith

end B5
