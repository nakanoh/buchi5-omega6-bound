module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace B5

/-- Separate the only possible extra prime. In its absence 11 can be used. -/
theorem choosePrime {n : ℕ} (hn : 0 < n) (hd : 100800 ∣ n)
    (hc : n.primeFactors.card ≤ 5) :
    ∃ q : ℕ, q.Prime ∧ 7 < q ∧ n.primeFactors ⊆ ({2,3,5,7,q} : Finset ℕ) := by
  let P : Finset ℕ := {2,3,5,7}
  have hp : P ⊆ n.primeFactors := by
    intro p h
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      exact Nat.mem_primeFactors.mpr ⟨by decide, dvd_trans (by decide) hd, hn.ne'⟩
  have hle : (n.primeFactors \ P).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset hp, show P.card = 4 by decide]
    omega
  have aux : ∃ q : ℕ, q.Prime ∧ 7 < q ∧ ∀ r ∈ n.primeFactors \ P, r = q := by
    by_cases hex : (n.primeFactors \ P).Nonempty
    · obtain ⟨q, hq⟩ := hex
      have h := Finset.mem_sdiff.mp hq
      have hpr := (Nat.mem_primeFactors.mp h.1).1
      have h7 : 7 < q := by
        by_contra hq7
        have small : ∀ i : Fin 8, Nat.Prime i.val → i.val ∈ P := by decide
        exact h.2 (small ⟨q, by omega⟩ hpr)
      exact ⟨q, hpr, h7, fun r hr => Finset.card_le_one_iff.mp hle hr hq⟩
    · exact ⟨11, by decide, by decide, fun r hr => (hex ⟨r, hr⟩).elim⟩
  obtain ⟨q, hq, h7, hr⟩ := aux
  refine ⟨q, hq, h7, ?_⟩
  intro p h
  have h' : p ∈ P ∨ p = q := or_iff_not_imp_left.mpr fun hnp =>
    hr p (Finset.mem_sdiff.mpr ⟨h, hnp⟩)
  simpa only [P, Finset.mem_insert, Finset.mem_singleton, or_assoc] using h'

/-- Three admissible rows include a consecutive pair followed by a gap of one or two. -/
theorem chooseRows {x q : ℤ} (hq : 7 < q) :
    ∃ j e : ℕ, 1 ≤ j ∧ j ≤ 3 ∧ (e = 1 ∨ e = 2) ∧ j + e ≤ 4 ∧
      ¬q ∣ x + ↑(j-1 : ℕ) ∧ ¬q ∣ x + ↑j ∧ ¬q ∣ x + ↑(j+e : ℕ) := by
  have after : ∀ {i j : ℕ}, i < j → j ≤ 4 → q ∣ x + ↑i → ¬q ∣ x + ↑j := by
    intro i j hij hj hi hh
    have := Int.le_of_dvd (by omega : 0 < (x + ↑j) - (x + ↑i)) (Int.dvd_sub hh hi)
    omega
  by_cases h₀ : q ∣ x + ↑(0:ℕ)
  · exact ⟨2, 1, by decide, by decide, by decide, by decide,
      after (by decide) (by decide) h₀, after (by decide) (by decide) h₀,
      after (by decide) (by decide) h₀⟩
  by_cases h₁ : q ∣ x + ↑(1:ℕ)
  · exact ⟨3, 1, by decide, by decide, by decide, by decide,
      after (by decide) (by decide) h₁, after (by decide) (by decide) h₁,
      after (by decide) (by decide) h₁⟩
  by_cases h₂ : q ∣ x + ↑(2:ℕ)
  · exact ⟨1, 2, by decide, by decide, by decide, by decide,
      h₀, h₁, after (by decide) (by decide) h₂⟩
  exact ⟨1, 1, by decide, by decide, by decide, by decide, h₀, h₁, h₂⟩

end B5
