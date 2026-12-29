module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace B5

/-- The quadratic identity satisfied by either factor of the shifted square. -/
def Row (x b i A : ℤ) : Prop := 2 * i * A = A ^ 2 + b - 2 * x * A

/-- The expansion of the determinant with columns 1, i, U and iU. -/
def minor (r s t u A B C D : ℤ) : ℤ :=
  (s-r)*(u-t)*(A-D)*(B-C) + (u-r)*(t-s)*(A-B)*(D-C)

private def plane (r s t A B C : ℤ) : ℤ :=
  (s-r)*(C-A) - (t-r)*(B-A)

private def vand (A B C : ℤ) : ℤ := (B-A)*(C-A)*(C-B)

private def cubic (r s t u A B C D : ℤ) : ℤ :=
  -r * vand B C D + s * vand A C D - t * vand A B D + u * vand A B C

section
variable {x b r s t u A B C D : ℤ}

set_option maxHeartbeats 2000000 in
private theorem minor_eq (ha : Row x b r A) (hb : Row x b s B)
    (hc : Row x b t C) (hd : Row x b u D) :
    2 * minor r s t u A B C D = cubic r s t u A B C D := by
  calc
    _ = -(2*r*A) * plane s t u B C D + (2*s*B) * plane r t u A C D -
        (2*t*C) * plane r s u A B D + (2*u*D) * plane r s t A B C := by
          unfold minor plane
          ring
    _ = _ := by
      unfold Row at ha hb hc hd
      rw [ha, hb, hc, hd]
      unfold plane cubic vand
      ring

set_option maxHeartbeats 2000000 in
private theorem cubic_eq (ha : Row x b r A) (hb : Row x b s B)
    (hc : Row x b t C) (hd : Row x b u D) :
    2 * cubic r s t u A B C D * A * B * C * D =
    -b * vand A B C * (D-A) * (D-B) * (D-C) := by
  calc
    _ = -(2*r*A) * vand B C D * B * C * D + (2*s*B) * vand A C D * A * C * D -
        (2*t*C) * vand A B D * A * B * D + (2*u*D) * vand A B C * A * B * C := by
          unfold cubic
          ring
    _ = _ := by
      unfold Row at ha hb hc hd
      rw [ha, hb, hc, hd]
      unfold vand
      ring

private theorem row_distinct (hb : 0 < b) (hrs : r < s)
    (ha : Row x b r A) (hd : Row x b s B) : B-A ≠ 0 := by
  intro h
  have h' : B = A := sub_eq_zero.mp h
  subst B
  unfold Row at ha hd
  have hA : A ≠ 0 := by
    intro he
    rw [he] at ha
    linarith
  have h₁ := mul_right_cancel₀ hA (ha.trans hd.symm)
  linarith

private theorem cubic_ne (h : 0 < b) (hrs : r < s) (hst : s < t) (htu : t < u)
    (ha : Row x b r A) (hb : Row x b s B) (hc : Row x b t C) (hd : Row x b u D) :
    cubic r s t u A B C D ≠ 0 := by
  have hne : -b * vand A B C * (D-A) * (D-B) * (D-C) ≠ 0 := by
    unfold vand
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h.ne')
      (mul_ne_zero (mul_ne_zero (row_distinct h hrs ha hb)
        (row_distinct h (hrs.trans hst) ha hc)) (row_distinct h hst hb hc)))
      (row_distinct h ((hrs.trans hst).trans htu) ha hd))
      (row_distinct h (hst.trans htu) hb hd)) (row_distinct h htu hc hd)
  intro hz
  rw [← cubic_eq ha hb hc hd, hz] at hne
  simp at hne

private theorem vand_dvd {q c : ℤ} (ha : q ∣ c*A) (hb : q ∣ c*B) (hc : q ∣ c*C) :
    q ^ 3 ∣ c ^ 3 * vand A B C := by
  rw [show c ^ 3 * vand A B C = (c*B-c*A)*(c*C-c*A)*(c*C-c*B) by unfold vand; ring,
    pow_succ, sq]
  exact mul_dvd_mul (mul_dvd_mul (dvd_sub hb ha) (dvd_sub hc ha)) (dvd_sub hc hb)

private theorem cubic_dvd {q c : ℤ} (ha : q ∣ c*A) (hb : q ∣ c*B)
    (hc : q ∣ c*C) (hd : q ∣ c*D) : q ^ 3 ∣ c ^ 3 * cubic r s t u A B C D := by
  unfold cubic
  rw [mul_add, mul_sub, mul_add, mul_left_comm _ (-r), mul_left_comm _ s,
    mul_left_comm _ t, mul_left_comm _ u]
  exact dvd_add (dvd_sub (dvd_add (dvd_mul_of_dvd_right (vand_dvd hb hc hd) _)
    (dvd_mul_of_dvd_right (vand_dvd ha hc hd) _))
    (dvd_mul_of_dvd_right (vand_dvd ha hb hd) _))
    (dvd_mul_of_dvd_right (vand_dvd ha hb hc) _)

end

private theorem bound_pair {A B M Y : ℝ} (ha : |A-M| ≤ Y) (hb : |B-M| ≤ Y) :
    |A-B| ≤ 2 * Y := by
  rw [← sub_sub_sub_cancel_right A B M]
  exact (abs_sub _ _).trans (by linarith)

private theorem bound_det {r s t u A B C D M Y : ℝ}
    (hr : 0 ≤ r) (hrs : r + 1 ≤ s) (hst : s + 1 ≤ t)
    (htu : t + 1 ≤ u) (hu : u ≤ 4)
    (ha : |A-M| ≤ Y) (hb : |B-M| ≤ Y) (hc : |C-M| ≤ Y) (hd : |D-M| ≤ Y) :
    |(s-r)*(u-t)*(A-D)*(B-C) + (u-r)*(t-s)*(A-B)*(D-C)| ≤ 36 * Y ^ 2 := by
  have h₁ : 0 ≤ (s-r)*(u-t) := mul_nonneg (by linarith) (by linarith)
  have h₂ : 0 ≤ (u-r)*(t-s) := mul_nonneg (by linarith) (by linarith)
  have h₃ : (s-r)*(u-t)+(u-r)*(t-s) ≤ 9 := by
    rw [show (s-r)*(u-t)+(u-r)*(t-s) = (t-r)*(u-s) by ring]
    exact (mul_le_mul (show t-r ≤ 3 by linarith) (show u-s ≤ 3 by linarith)
      (by linarith) (by norm_num)).trans (by norm_num)
  have aux {k m n : ℝ} (hk : 0 ≤ k) (hm : |m| ≤ 2 * Y) (hn : |n| ≤ 2 * Y) :
      |k*m*n| ≤ k * (2 * Y) ^ 2 := by
    rw [mul_assoc, abs_mul, abs_mul, abs_of_nonneg hk, sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hm hn (abs_nonneg _) ((abs_nonneg _).trans hm)) hk
  refine (abs_add_le _ _).trans ((add_le_add
    (aux h₁ (bound_pair ha hd) (bound_pair hb hc))
    (aux h₂ (bound_pair ha hb) (bound_pair hd hc))).trans ?_)
  rw [← add_mul]
  exact (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)).trans (by exact le_of_eq (by ring))

/-- The common divisibility of four chosen factors gives a strict cubic bound. -/
theorem det_bound {x b r s t u A B C D q c : ℤ} {M R : ℝ}
    (h : 0 < b) (hK : 0 < c) (hR : 0 < R)
    (hr : 0 ≤ r) (hrs : r < s) (hst : s < t) (htu : t < u) (hu : u ≤ 4)
    (ra : Row x b r A) (rb : Row x b s B) (rc : Row x b t C) (rd : Row x b u D)
    (qa : q ∣ c*A) (qb : q ∣ c*B) (qc : q ∣ c*C) (qd : q ∣ c*D)
    (ha : |(A:ℝ)-M| ≤ 53/20 * R) (hb : |(B:ℝ)-M| ≤ 53/20 * R)
    (hc : |(C:ℝ)-M| ≤ 53/20 * R) (hd : |(D:ℝ)-M| ≤ 53/20 * R) :
    (q:ℝ) ^ 3 < (8 * (c:ℝ)) ^ 3 * R ^ 2 := by
  have hne := cubic_ne h hrs hst htu ra rb rc rd
  have hbound : q ^ 3 ≤ |c ^ 3 * cubic r s t u A B C D| := by
    exact Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (pow_ne_zero _ hK.ne') hne))
      ((dvd_abs _ _).mpr (cubic_dvd qa qb qc qd))
  rw [← minor_eq ra rb rc rd, abs_mul, abs_of_pos (pow_pos hK _), abs_mul,
      abs_of_pos (show (0:ℤ) < 2 by decide)] at hbound
  have hd' : |(minor r s t u A B C D : ℝ)| ≤ 36 * (53/20 * R)^2 := by
    unfold minor
    push_cast
    exact bound_det (by exact_mod_cast hr) (by exact_mod_cast (show r+1 ≤ s by omega))
      (by exact_mod_cast (show s+1 ≤ t by omega)) (by exact_mod_cast (show t+1 ≤ u by omega))
      (by exact_mod_cast hu) ha hb hc hd
  have h0 : (0:ℝ) < c := by exact_mod_cast hK
  have hq : (q:ℝ)^3 ≤ (c:ℝ)^3 * (2 * |(minor r s t u A B C D : ℝ)|) := by
    exact_mod_cast hbound
  refine hq.trans_lt ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hd' (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans_lt ?_)
  nlinarith only [mul_pos (pow_pos h0 3) (pow_pos hR 2)]

end B5
