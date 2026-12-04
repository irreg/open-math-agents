import OMAReductions.R_oeis_a086469_R1_H1_R1
import Mathlib

/-! The smallest prime occurs once, two other primes occur squared: three distinct prime factors. -/

theorem OMA.solution : OMA.R_oeis_a086469_R1_H1_R1.H2 := by
  intro n hn hs h
  classical
  obtain ⟨p, q, hp, hq, hpq, hdp, hdq⟩ := h
  have h0 : n ≠ 0 := by omega
  have pi := (hp.pow_dvd_iff_le_factorization h0).mp (by simpa [pow_two] using hdp : p^2 ∣ n)
  have qi := (hq.pow_dvd_iff_le_factorization h0).mp (by simpa [pow_two] using hdq : q^2 ∣ n)
  have hpmin : n.minFac ≠ p := by rintro eq; rw [← eq] at pi; omega
  have hqmin : n.minFac ≠ q := by rintro eq; rw [← eq] at qi; omega
  have SC : ({n.minFac, p, q} : Finset ℕ).card = 3 := by simp [hpmin, hqmin, hpq]
  have sub : ({n.minFac, p, q} : Finset ℕ) ⊆ n.primeFactors := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, h0⟩
    · exact Nat.mem_primeFactors.mpr ⟨hp, (dvd_mul_right _ _).trans hdp, h0⟩
    · exact Nat.mem_primeFactors.mpr ⟨hq, (dvd_mul_right _ _).trans hdq, h0⟩
  simpa [SC] using Finset.card_le_card sub
