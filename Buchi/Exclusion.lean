module

public import Buchi.Factors
public import Buchi.Size
public import Buchi.Cover
public import Buchi.Select
public import Buchi.Triple

@[expose] public section

namespace B5

/-- A prime support of size at most five would give three rows whose
two signed parameters pass every test in the finite sweep. -/
theorem omega_bound {x b : ℤ} {y : ℕ → ℤ} (hx : 0 ≤ x) (hb : 100800 ≤ b)
    (hd : 100800 ∣ b)
    (hy : ∀ i : ℕ, i ≤ 4 → 0 ≤ y i ∧ (y i)^2 = (x + i)^2 - b)
    (heven : ∀ i : ℕ, i ≤ 4 → 2 ∣ (x + i + y i))
    (hp : ∀ p : ℕ, p.Prime → (p ^ b.toNat.factorization p : ℕ)^21 <
      (8 * (if p = 2 then 8 else if p = 3 then 3 else 1) : ℕ)^21 * b.toNat^4) :
    6 ≤ b.toNat.primeFactors.card := by
  by_contra hc
  have bn : (b.toNat : ℤ) = b := Int.toNat_of_nonneg (by omega)
  have hn : 0 < b.toNat := by omega
  have hd' : 100800 ∣ b.toNat := by
    have hh : (100800 : ℤ) ∣ (b.toNat : ℤ) := by rwa [bn]
    exact_mod_cast hh
  obtain ⟨q,hq,h7,hsub⟩ := choosePrime hn hd' (by omega)
  have hs : b.toNat ∣ pool * q^b.toNat.factorization q := size hn hq h7 hsub hp
  have hs' : (b.toNat : ℤ) ∣ (pool : ℤ) * (q : ℤ)^b.toNat.factorization q := by
    exact_mod_cast hs
  rw [bn] at hs'
  have regular (i : ℕ) (hi : i ≤ 4) (hr : ¬(q : ℤ) ∣ x+i) : SmoothRow b (x+i) :=
    row_of_regular (Nat.prime_iff_prime_int.mp hq) hs' (by omega) (by omega)
      (hy i hi) (heven i hi) hr
  obtain ⟨j,e,hj,hj',he,hje,ha,hc',hf⟩ :=
    chooseRows (x := x) (show 7 < (q : ℤ) by omega)
  obtain ⟨u,v,_,_,hu,huv,du⟩ := regular (j-1) (by omega) ha
  obtain ⟨w,t,hw,ht,hc0,hwt,dw⟩ := regular j (by omega) hc'
  obtain ⟨m,n,_,_,hm,hmn,dm⟩ := regular (j+e) hje hf
  have hgap : (e : ℤ) = 1 ∨ (e : ℤ) = 2 := by omega
  obtain ⟨r,hr,hr',hrw,_⟩ := bridge du dw (d := 1) (.inl rfl) (huv.trans hwt.symm) (by omega)
  obtain ⟨s,hs0,hs1,_,hst⟩ := bridge dw dm hgap (hwt.trans hmn.symm) (by omega)
  exact noTriple (x := x) hd (fun i hi => ⟨y i, (hy i hi).2⟩) hw ht hwt
    ⟨j, by omega, by omega, hc0⟩ hgap (parameter (.inl rfl) hr hr')
    (parameter hgap hs0 hs1) hrw hst

end B5
