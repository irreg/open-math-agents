import OMAReductions.R_oeis_a395261_R1
import Mathlib

/-!
Lower bound for solid partitions. For `k` with `4 k^4 ≤ n`, every subset `T` of the
`k^3` points `(a, b, c, 3k - a - b - c)` with `a, b, c < k` (an antichain of the fourth
coordinatewise order) gives its own lower set: the points strictly below the level
`3k`, the chosen points of `T`, and a padding chain along the first axis that makes
the size exactly `n`. Hence `solidPartitions n ≥ 2^(k^3)`, and choosing `k` as the
iterated square root of `n / 4` gives `log (solidPartitions n) ≥ (log 2 / 68) n^(3/4)`.
-/

namespace A7SolidLower

open OMA.S_oeis_a395261 Finset Filter

section Construction

variable (n k : ℕ)

/-- The base region below the antichain level. -/
def inB (v : Fin 4 → ℕ) : Prop :=
  v 0 < k ∧ v 1 < k ∧ v 2 < k ∧ v 3 + v 0 + v 1 + v 2 < 3 * k

/-- A chosen point on the antichain level. -/
def inA (T : Finset (Fin k × Fin k × Fin k)) (v : Fin 4 → ℕ) : Prop :=
  ∃ t ∈ T, v 0 = t.1 ∧ v 1 = t.2.1 ∧ v 2 = t.2.2 ∧ v 3 + v 0 + v 1 + v 2 = 3 * k

/-- The padding chain along the first axis. -/
def inP (m : ℕ) (v : Fin 4 → ℕ) : Prop :=
  v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ k ≤ v 0 ∧ v 0 < k + m

def vals {n : ℕ} (x : Fin 4 → Fin n) : Fin 4 → ℕ := fun i => (x i : ℕ)

open Classical in
noncomputable def core (T : Finset (Fin k × Fin k × Fin k)) : Finset (Fin 4 → Fin n) :=
  univ.filter (fun x => inB k (vals x) ∨ inA k T (vals x))

open Classical in
noncomputable def pad (m : ℕ) : Finset (Fin 4 → Fin n) :=
  univ.filter (fun x => inP k m (vals x))

open Classical in
theorem mem_core {T : Finset (Fin k × Fin k × Fin k)} {x : Fin 4 → Fin n} :
    x ∈ core n k T ↔ inB k (vals x) ∨ inA k T (vals x) := by
  unfold core
  rw [Finset.mem_filter]
  simp

open Classical in
theorem mem_pad {m : ℕ} {x : Fin 4 → Fin n} :
    x ∈ pad n k m ↔ inP k m (vals x) := by
  unfold pad
  rw [Finset.mem_filter]
  simp

noncomputable def sol (T : Finset (Fin k × Fin k × Fin k)) : Finset (Fin 4 → Fin n) :=
  core n k T ∪ pad n k (n - (core n k T).card)

theorem core_card_le (T : Finset (Fin k × Fin k × Fin k)) :
    (core n k T).card ≤ k * k * k * (3 * k + 1) := by
  classical
  let f : (Fin 4 → Fin n) → ℕ × ℕ × ℕ × ℕ := fun x => ((x 0 : ℕ), (x 1 : ℕ), (x 2 : ℕ), (x 3 : ℕ))
  have h := Finset.card_le_card_of_injOn f
    (s := core n k T) (t := range k ×ˢ range k ×ˢ range k ×ˢ range (3 * k + 1)) ?_ ?_
  · simp only [card_product, card_range] at h
    calc _ ≤ _ := h
      _ = _ := by ring
  · intro x hx
    rw [mem_coe, mem_core] at hx
    simp only [vals, inB, inA] at hx
    simp only [f, coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    rcases hx with h | ⟨t, _, h0, h1, h2, h3⟩
    · omega
    · have := t.1.isLt; have := t.2.1.isLt; have := t.2.2.isLt
      omega
  · intro x _ y _ hxy
    simp only [f, Prod.mk.injEq] at hxy
    funext i
    fin_cases i <;> apply Fin.ext <;> simp [hxy]

theorem sol_lower (hk : 1 ≤ k) (T : Finset (Fin k × Fin k × Fin k)) :
    IsLowerSet (sol n k T : Set (Fin 4 → Fin n)) := by
  classical
  intro a b hba ha
  have hle : ∀ i, (b i : ℕ) ≤ (a i : ℕ) := fun i => hba i
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
  rw [mem_coe, sol, mem_union, mem_core, mem_pad] at ha ⊢
  simp only [vals, inB, inA, inP] at ha ⊢
  rcases ha with (hB | ⟨t, ht, e0, e1, e2, e3⟩) | hP
  · left; left; omega
  · by_cases hs : (b 3 : ℕ) + b 0 + b 1 + b 2 < 3 * k
    · left; left
      have := t.1.isLt; have := t.2.1.isLt; have := t.2.2.isLt
      omega
    · left; right
      exact ⟨t, ht, by omega, by omega, by omega, by omega⟩
  · by_cases hs : (b 0 : ℕ) < k
    · left; left; omega
    · right; omega

theorem pad_eq (m : ℕ) (hn : 0 < n) (hm : k + m ≤ n) :
    pad n k m = (range m).image (fun j : ℕ => fun i : Fin 4 =>
      if i = 0 then (⟨(k + j) % n, Nat.mod_lt _ (by omega)⟩ : Fin n)
      else ⟨0 % n, Nat.mod_lt _ (by omega)⟩) := by
  classical
  ext x
  rw [mem_pad]
  simp only [vals, inP, mem_image, mem_range]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨(x 0 : ℕ) - k, by omega, ?_⟩
    funext i
    fin_cases i <;> apply Fin.ext <;> simp <;> (try rw [Nat.mod_eq_of_lt (by omega)]) <;> omega
  · rintro ⟨j, hj, rfl⟩
    simp [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (show k + j < n by omega)]
    all_goals omega

theorem pad_card (m : ℕ) (hn : 0 < n) (hm : k + m ≤ n) : (pad n k m).card = m := by
  classical
  rw [pad_eq n k m hn hm, card_image_of_injOn]
  · simp
  · intro i hi j hj hij
    have := congrArg (fun f : Fin 4 → Fin n => ((f 0 : Fin n) : ℕ)) hij
    simp only [mem_coe, mem_range] at this hi hj
    simp only [↓reduceIte, Fin.val_mk] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega

theorem core_ge (hk : 1 ≤ k) (hkn : k ≤ n) (T : Finset (Fin k × Fin k × Fin k)) :
    k ≤ (core n k T).card := by
  classical
  have hn : 0 < n := by omega
  have hsub : (range k).image (fun j : ℕ => fun i : Fin 4 =>
      if i = 0 then (⟨j % n, Nat.mod_lt _ hn⟩ : Fin n) else ⟨0 % n, Nat.mod_lt _ hn⟩)
      ⊆ core n k T := by
    intro x hx
    simp only [mem_image, mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [mem_core]
    simp only [vals, inB]
    left
    simp [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (show j < n by omega)]
    omega
  have := card_le_card hsub
  rw [card_image_of_injOn] at this
  · simpa using this
  · intro i hi j hj hij
    have := congrArg (fun f : Fin 4 → Fin n => ((f 0 : Fin n) : ℕ)) hij
    simp only [mem_coe, mem_range] at this hi hj
    simp only [↓reduceIte, Fin.val_mk] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega

theorem sol_card (hk : 1 ≤ k) (hkn : 4 * k ^ 4 ≤ n) (T : Finset (Fin k × Fin k × Fin k)) :
    (sol n k T).card = n := by
  classical
  have hc := core_card_le n k T
  have hc2 := core_ge n k hk (by have := Nat.le_self_pow (by norm_num : 4 ≠ 0) k; omega) T
  have hbound : k * k * k * (3 * k + 1) ≤ n := by nlinarith
  have hm : k + (n - (core n k T).card) ≤ n := by omega
  rw [sol, card_union_of_disjoint, pad_card n k _ (by omega) hm]
  · omega
  · rw [disjoint_left]
    intro x hx hx'
    rw [mem_core] at hx
    rw [mem_pad] at hx'
    simp only [vals, inB, inA, inP] at hx hx'
    rcases hx with h | ⟨t, _, h0, _⟩
    · omega
    · have := t.1.isLt; omega

theorem sol_inj (hk : 1 ≤ k) (hkn : 4 * k ^ 4 ≤ n) :
    Function.Injective (sol n k) := by
  classical
  have hn : 3 * k < n := by have := Nat.le_self_pow (by norm_num : 4 ≠ 0) k; omega
  -- The antichain point attached to a triple.
  let pt : Fin k × Fin k × Fin k → (Fin 4 → Fin n) := fun t => fun i =>
    if i = 0 then ⟨(t.1 : ℕ) % n, Nat.mod_lt _ (by omega)⟩
    else if i = 1 then ⟨(t.2.1 : ℕ) % n, Nat.mod_lt _ (by omega)⟩
    else if i = 2 then ⟨(t.2.2 : ℕ) % n, Nat.mod_lt _ (by omega)⟩
    else ⟨(3 * k - t.1 - t.2.1 - t.2.2) % n, Nat.mod_lt _ (by omega)⟩
  have key : ∀ (T : Finset (Fin k × Fin k × Fin k)) t, pt t ∈ sol n k T ↔ t ∈ T := by
    intro T t
    have a0 := t.1.isLt; have a1 := t.2.1.isLt; have a2 := t.2.2.isLt
    have v0 : ((pt t 0 : Fin n) : ℕ) = t.1 := by
      simp [pt, Nat.mod_eq_of_lt (show (t.1 : ℕ) < n by omega)]
    have v1 : ((pt t 1 : Fin n) : ℕ) = t.2.1 := by
      simp [pt, Nat.mod_eq_of_lt (show (t.2.1 : ℕ) < n by omega)]
    have v2 : ((pt t 2 : Fin n) : ℕ) = t.2.2 := by
      simp [pt, Nat.mod_eq_of_lt (show (t.2.2 : ℕ) < n by omega)]
    have v3 : ((pt t 3 : Fin n) : ℕ) = 3 * k - t.1 - t.2.1 - t.2.2 := by
      simp [pt, Nat.mod_eq_of_lt (show 3 * k - t.1 - t.2.1 - t.2.2 < n by omega)]
    rw [sol, mem_union, mem_core, mem_pad]
    simp only [vals, inB, inA, inP, v0, v1, v2, v3]
    constructor
    · rintro ((h | ⟨s, hs, h0, h1, h2, _⟩) | h)
      · omega
      · have hst : s = t := by
          exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
        exact hst ▸ hs
      · omega
    · intro ht
      left; right
      exact ⟨t, ht, rfl, rfl, rfl, by omega⟩
  intro T T' h
  ext t
  rw [← key T t, ← key T' t, h]

theorem solid_ge (hk : 1 ≤ k) (hkn : 4 * k ^ 4 ≤ n) : 2 ^ (k ^ 3) ≤ solidPartitions n := by
  classical
  unfold solidPartitions
  have hsub : ((univ : Finset (Finset (Fin k × Fin k × Fin k))).image (sol n k) :
      Set (Finset (Fin 4 → Fin n))) ⊆
      {s : Finset (Fin 4 → Fin n) | s.card = n ∧ IsLowerSet (s : Set (Fin 4 → Fin n))} := by
    intro s hs
    simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at hs
    obtain ⟨T, rfl⟩ := hs
    exact ⟨sol_card n k hk hkn T, sol_lower n k hk T⟩
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, card_image_of_injective _ (sol_inj n k hk hkn)] at this
  have e : k ^ 3 = k * (k * k) := by ring
  rw [e]
  simpa [Fintype.card_finset, Fintype.card_prod, Fintype.card_fin] using this

end Construction

theorem lowerBound : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop, c ≤ Real.log (solidPartitions n) / (n : ℝ) ^ (3/4 : ℝ) := by
  refine ⟨Real.log 2 / 68, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 4] with n hn
  set k := Nat.sqrt (Nat.sqrt (n / 4)) with hkdef
  have hk1 : 1 ≤ k := by
    rw [hkdef, Nat.le_sqrt, Nat.le_sqrt]; omega
  have hk4 : 4 * k ^ 4 ≤ n := by
    have a := Nat.sqrt_le' (Nat.sqrt (n / 4))
    have b := Nat.sqrt_le' (n / 4)
    have : k ^ 4 ≤ n / 4 := by
      calc k ^ 4 = (k ^ 2) ^ 2 := by ring
        _ ≤ (Nat.sqrt (n / 4)) ^ 2 := Nat.pow_le_pow_left a 2
        _ ≤ n / 4 := b
    omega
  have hup : n ≤ 68 * k ^ 4 := by
    have a := Nat.lt_succ_sqrt' (Nat.sqrt (n / 4))
    have b := Nat.lt_succ_sqrt' (n / 4)
    have c1 : Nat.sqrt (n / 4) + 1 ≤ (k + 1) ^ 2 := a
    have c2 : n / 4 + 1 ≤ (Nat.sqrt (n / 4) + 1) ^ 2 := b
    have c3 : (Nat.sqrt (n / 4) + 1) ^ 2 ≤ ((k + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left c1 2
    have c4 : ((k + 1) ^ 2) ^ 2 ≤ 16 * k ^ 4 := by
      have : k + 1 ≤ 2 * k := by omega
      calc ((k + 1) ^ 2) ^ 2 = (k + 1) ^ 4 := by ring
        _ ≤ (2 * k) ^ 4 := Nat.pow_le_pow_left this 4
        _ = 16 * k ^ 4 := by ring
    have : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ hk1
    omega
  have hsol := solid_ge n k hk1 hk4
  have hpos : (0 : ℝ) < (n : ℝ) ^ (3/4 : ℝ) := by
    apply Real.rpow_pos_of_pos; exact_mod_cast (show 0 < n by omega)
  rw [le_div_iff₀ hpos]
  have hlog : (k : ℝ) ^ 3 * Real.log 2 ≤ Real.log (solidPartitions n) := by
    have h2 : ((2 : ℝ) ^ (k ^ 3)) ≤ (solidPartitions n : ℝ) := by exact_mod_cast hsol
    have := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have hrp : (n : ℝ) ^ (3/4 : ℝ) ≤ 68 * (k : ℝ) ^ 3 := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) ^ (3/4 : ℝ) := hpos.le
    have h4 : ((n : ℝ) ^ (3/4 : ℝ)) ^ 4 = (n : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hnr : (n : ℝ) ≤ 68 * (k : ℝ) ^ 4 := by exact_mod_cast hup
    have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
    rw [h4]
    calc (n : ℝ) ^ 3 ≤ (68 * (k : ℝ) ^ 4) ^ 3 := by
          apply pow_le_pow_left₀ (by positivity) hnr
      _ = 68 ^ 3 * (k : ℝ) ^ 12 := by ring
      _ ≤ 68 ^ 4 * (k : ℝ) ^ 12 := by
          have : (0 : ℝ) ≤ (k : ℝ) ^ 12 := by positivity
          nlinarith
      _ = (68 * (k : ℝ) ^ 3) ^ 4 := by ring
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc Real.log 2 / 68 * (n : ℝ) ^ (3/4 : ℝ) ≤ Real.log 2 / 68 * (68 * (k : ℝ) ^ 3) := by
        apply mul_le_mul_of_nonneg_left hrp (by positivity)
    _ = (k : ℝ) ^ 3 * Real.log 2 := by ring
    _ ≤ _ := hlog

end A7SolidLower

theorem OMA.solution : OMA.R_oeis_a395261_R1.H2 := A7SolidLower.lowerBound

