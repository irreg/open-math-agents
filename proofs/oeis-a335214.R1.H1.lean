import OMAReductions.R_oeis_a335214_R1

/-!
A valid sequence: the repunits `11, 111, 1111, ...`. Each pair has remainder `1`, so both
digit strings consist of ones only, and of two lists of ones the shorter is a prefix.
-/

namespace OMA.Q11A335214

open OMA.S_oeis_a335214

/-- The repunit with `i + 2` ones. -/
def rep : ℕ → ℕ
  | 0 => 11
  | i + 1 => 10 * rep i + 1

theorem rep_ge (i : ℕ) : 11 ≤ rep i := by
  induction i with
  | zero => simp [rep]
  | succ i ih => simp only [rep]; omega

theorem rep_lt (i : ℕ) : rep i < rep (i + 1) := by
  simp only [rep]; have := rep_ge i; omega

theorem rep_strictMono : StrictMono rep := strictMono_nat_of_lt_succ rep_lt

theorem digits_rep (i : ℕ) : ∀ d ∈ Nat.digits 10 (rep i), d = 1 := by
  induction i with
  | zero => intro d hd; simp [rep] at hd; omega
  | succ i ih =>
    intro d hd
    have h : rep (i + 1) = 1 + 10 * rep i := by simp only [rep]; omega
    rw [h, Nat.digits_def' (by norm_num) (by omega)] at hd
    have h1 : (1 + 10 * rep i) % 10 = 1 := by omega
    have h2 : (1 + 10 * rep i) / 10 = rep i := by omega
    rw [h1, h2] at hd
    simp only [List.mem_cons] at hd
    rcases hd with hd | hd
    · exact hd
    · exact ih d hd

theorem dig_rep (i : ℕ) : ∀ d ∈ dig (rep i), d = 1 := by
  intro d hd
  have h0 : rep i ≠ 0 := by have := rep_ge i; omega
  simp only [dig, h0, if_false, List.mem_reverse] at hd
  exact digits_rep i d hd

theorem rem_rep (i : ℕ) : rem rep i = 1 := by
  have hlt := rep_lt i
  simp only [rem, max_eq_right hlt.le, min_eq_left hlt.le]
  have h : rep (i + 1) = 1 + rep i * 10 := by simp only [rep]; ring
  rw [h, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by have := rep_ge i; omega)

theorem ones_prefix (l₁ l₂ : List ℕ) (h₁ : ∀ d ∈ l₁, d = 1) (h₂ : ∀ d ∈ l₂, d = 1) :
    l₁ <+: l₂ ∨ l₂ <+: l₁ := by
  have e₁ : l₁ = List.replicate l₁.length 1 := List.eq_replicate_iff.mpr ⟨rfl, h₁⟩
  have e₂ : l₂ = List.replicate l₂.length 1 := List.eq_replicate_iff.mpr ⟨rfl, h₂⟩
  rcases le_total l₁.length l₂.length with h | h
  · left
    rw [e₁, e₂]
    exact ⟨List.replicate (l₂.length - l₁.length) 1, by
      rw [List.replicate_append_replicate]; congr 1; omega⟩
  · right
    rw [e₁, e₂]
    exact ⟨List.replicate (l₁.length - l₂.length) 1, by
      rw [List.replicate_append_replicate]; congr 1; omega⟩

theorem valid_rep : Valid rep := by
  refine ⟨fun i => by have := rep_ge i; omega, rep_strictMono.injective, ?_⟩
  intro N M
  apply ones_prefix
  · intro d hd
    simp only [digitStr, List.mem_flatMap] at hd
    obtain ⟨i, _, hi⟩ := hd
    exact dig_rep i d hi
  · intro d hd
    simp only [digitStr, List.mem_flatMap] at hd
    obtain ⟨i, _, hi⟩ := hd
    rw [rem_rep] at hi
    simpa [dig] using hi

end OMA.Q11A335214

theorem OMA.solution : OMA.R_oeis_a335214_R1.H1 := ⟨OMA.Q11A335214.rep, OMA.Q11A335214.valid_rep⟩
