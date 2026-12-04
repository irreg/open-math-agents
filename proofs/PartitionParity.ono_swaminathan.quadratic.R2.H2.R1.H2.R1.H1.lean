import OMAReductions.R_PartitionParity_ono_swaminathan_quadratic_R2_H2_R1_H2_R1
import Mathlib

namespace OMA.Q20Jacobi

open Finset Filter PowerSeries
open scoped Classical

/- ### Section 1: Finite Jacobi triple product over `ℤ[q][z]` -/

private abbrev QPoly := Polynomial ℤ
private abbrev ZPoly := Polynomial QPoly
private noncomputable abbrev qVar : QPoly := Polynomial.X
private noncomputable abbrev zVar : ZPoly := Polynomial.X

private noncomputable def P (N : ℕ) : ZPoly :=
  ∏ k ∈ Finset.range N,
    ((1 + Polynomial.C (qVar ^ (2 * k + 1)) * zVar) *
      (zVar + Polynomial.C (qVar ^ (2 * k + 1))))

private noncomputable def sigma : ZPoly →+* ZPoly :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (qVar ^ 2) * zVar)

private lemma sigma_C (a : QPoly) : sigma (Polynomial.C a) = Polynomial.C a := by
  simp [sigma]

private lemma sigma_zVar : sigma zVar = Polynomial.C (qVar ^ 2) * zVar := by
  simp [sigma, zVar]

private lemma sigma_coeff (f : ZPoly) (r : ℕ) :
    (sigma f).coeff r = qVar ^ (2 * r) * f.coeff r := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂, mul_add]
  | monomial n a =>
    have hmon : Polynomial.monomial n a = Polynomial.C a * zVar ^ n := by
      simp [zVar, Polynomial.C_mul_X_pow_eq_monomial]
    rw [hmon, map_mul, map_pow, sigma_C, sigma_zVar, mul_pow, ← Polynomial.C_pow,
      ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; rw [← pow_mul]; ring
    · simp

private lemma P_func_eq (N : ℕ) :
    (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))) * sigma (P N) =
      Polynomial.C (qVar ^ (2 * N)) *
        (1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) * P N := by
  induction N with
  | zero =>
    simp [P]
    ring
  | succ N ih =>
    have hP : P (N + 1) = P N * ((1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) *
        (zVar + Polynomial.C (qVar ^ (2 * N + 1)))) := by
      unfold P
      rw [Finset.prod_range_succ]
    rw [hP, map_mul, map_mul, map_add, map_add, map_one, map_mul, sigma_C, sigma_zVar]
    have hq2 : Polynomial.C (qVar ^ 2) * zVar + Polynomial.C (qVar ^ (2 * N + 1)) =
        Polynomial.C qVar * (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))) := by
      have h1 : qVar ^ 2 = qVar * qVar := by ring
      have h2 : qVar ^ (2 * N + 1) = qVar * qVar ^ (2 * N) := by ring
      rw [h1, h2, Polynomial.C_mul, Polynomial.C_mul]
      ring
    have hq1 : 1 + Polynomial.C (qVar ^ (2 * N + 1)) * (Polynomial.C (qVar ^ 2) * zVar) =
        1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar := by
      have h1 : qVar ^ (2 * (N + 1) + 1) = qVar ^ (2 * N + 1) * qVar ^ 2 := by ring
      rw [h1, Polynomial.C_mul]
      ring
    have hq3 : (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * (N + 1)))) * Polynomial.C qVar =
        Polynomial.C (qVar ^ 2) * (zVar + Polynomial.C (qVar ^ (2 * N + 1))) := by
      have h1 : qVar ^ 2 = qVar * qVar := by ring
      have h2 : qVar ^ (2 * (N + 1)) = qVar * qVar ^ (2 * N + 1) := by ring
      rw [h1, h2, Polynomial.C_mul, Polynomial.C_mul]
      ring
    have hq4 : Polynomial.C (qVar ^ (2 * (N + 1))) =
        Polynomial.C (qVar ^ 2) * Polynomial.C (qVar ^ (2 * N)) := by
      have h1 : qVar ^ (2 * (N + 1)) = qVar ^ 2 * qVar ^ (2 * N) := by ring
      rw [h1, Polynomial.C_mul]
    rw [hq1, hq2]
    calc (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * (N + 1)))) *
            (sigma (P N) * ((1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar) *
              (Polynomial.C qVar * (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))))))
        = ((Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * (N + 1)))) * Polynomial.C qVar) *
            (1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar) *
            ((Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))) * sigma (P N)) := by ring
      _ = (Polynomial.C (qVar ^ 2) * (zVar + Polynomial.C (qVar ^ (2 * N + 1)))) *
            (1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar) *
            (Polynomial.C (qVar ^ (2 * N)) * (1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) * P N) := by
          rw [hq3, ih]
      _ = Polynomial.C (qVar ^ (2 * (N + 1))) *
            (1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar) *
            (P N * ((1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) *
              (zVar + Polynomial.C (qVar ^ (2 * N + 1))))) := by
          rw [hq4]; ring

private lemma P_coeff_of_gt (N : ℕ) : ∀ r : ℕ, 2 * N < r → (P N).coeff r = 0 := by
  induction N with
  | zero =>
    intro r hr
    simp [P, Polynomial.coeff_one, Nat.ne_of_gt hr]
  | succ N ih =>
    intro r hr
    have hP : P (N + 1) = P N * (Polynomial.C (qVar ^ (2 * N + 1)) +
        Polynomial.C (1 + qVar ^ (2 * (2 * N + 1))) * zVar +
        Polynomial.C (qVar ^ (2 * N + 1)) * zVar ^ 2) := by
      unfold P
      rw [Finset.prod_range_succ]
      have hsq : qVar ^ (2 * (2 * N + 1)) = qVar ^ (2 * N + 1) * qVar ^ (2 * N + 1) := by ring
      rw [hsq, map_add, map_one, map_mul]
      ring
    rw [hP, mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add]
    have h0 : (P N * Polynomial.C (qVar ^ (2 * N + 1))).coeff r = 0 := by
      rw [Polynomial.coeff_mul_C, ih r (by omega), zero_mul]
    have h1 : (P N * (Polynomial.C (1 + qVar ^ (2 * (2 * N + 1))) * zVar)).coeff r = 0 := by
      rw [mul_left_comm, Polynomial.coeff_C_mul]
      have hr1 : r = (r - 1) + 1 := by omega
      rw [hr1, Polynomial.coeff_mul_X, ih (r - 1) (by omega), mul_zero]
    have h2 : (P N * (Polynomial.C (qVar ^ (2 * N + 1)) * zVar ^ 2)).coeff r = 0 := by
      rw [mul_left_comm, Polynomial.coeff_C_mul]
      have hr2 : r = (r - 2) + 2 := by omega
      rw [hr2, Polynomial.coeff_mul_X_pow, ih (r - 2) (by omega), mul_zero]
    rw [h0, h1, h2, add_zero, add_zero]

private lemma P_coeff_top (N : ℕ) : (P N).coeff (2 * N) = qVar ^ (N ^ 2) := by
  induction N with
  | zero => simp [P]
  | succ N ih =>
    have hP : P (N + 1) = P N * (Polynomial.C (qVar ^ (2 * N + 1)) +
        Polynomial.C (1 + qVar ^ (2 * (2 * N + 1))) * zVar +
        Polynomial.C (qVar ^ (2 * N + 1)) * zVar ^ 2) := by
      unfold P
      rw [Finset.prod_range_succ]
      have hsq : qVar ^ (2 * (2 * N + 1)) = qVar ^ (2 * N + 1) * qVar ^ (2 * N + 1) := by ring
      rw [hsq, map_add, map_one, map_mul]
      ring
    rw [hP, mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add]
    have h0 : (P N * Polynomial.C (qVar ^ (2 * N + 1))).coeff (2 * (N + 1)) = 0 := by
      rw [Polynomial.coeff_mul_C, P_coeff_of_gt N _ (by omega), zero_mul]
    have h1 : (P N * (Polynomial.C (1 + qVar ^ (2 * (2 * N + 1))) * zVar)).coeff (2 * (N + 1)) = 0 := by
      rw [mul_left_comm, Polynomial.coeff_C_mul, show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
        Polynomial.coeff_mul_X, P_coeff_of_gt N _ (by omega), mul_zero]
    have h2 : (P N * (Polynomial.C (qVar ^ (2 * N + 1)) * zVar ^ 2)).coeff (2 * (N + 1)) =
        qVar ^ ((N + 1) ^ 2) := by
      rw [mul_left_comm, Polynomial.coeff_C_mul, show 2 * (N + 1) = 2 * N + 2 by omega,
        Polynomial.coeff_mul_X_pow, ih, ← pow_add]
      congr 1; ring
    rw [h0, h1, h2, zero_add, zero_add]

private lemma P_coeff_symm (N : ℕ) : ∀ r : ℕ, r ≤ 2 * N → (P N).coeff (2 * N - r) = (P N).coeff r := by
  induction N with
  | zero =>
    intro r hr
    have : r = 0 := by omega
    subst this; rfl
  | succ N ih =>
    intro r hr
    set a : QPoly := qVar ^ (2 * N + 1)
    set b : QPoly := 1 + qVar ^ (2 * (2 * N + 1))
    have hP : P (N + 1) = P N * (Polynomial.C a + Polynomial.C b * zVar + Polynomial.C a * zVar ^ 2) := by
      unfold P
      rw [Finset.prod_range_succ]
      have hsq : qVar ^ (2 * (2 * N + 1)) = qVar ^ (2 * N + 1) * qVar ^ (2 * N + 1) := by ring
      dsimp only [a, b]
      rw [hsq, map_add, map_one, map_mul]
      ring
    have hexpand : ∀ m : ℕ, (P (N + 1)).coeff m =
        a * (P N).coeff m + b * (if 1 ≤ m then (P N).coeff (m - 1) else 0) +
          a * (if 2 ≤ m then (P N).coeff (m - 2) else 0) := by
      intro m
      rw [hP, mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add]
      congr 1
      · congr 1
        · rw [Polynomial.coeff_mul_C, mul_comm]
        · rw [mul_left_comm, Polynomial.coeff_C_mul]
          congr 1
          change (P N * Polynomial.X).coeff m = _
          rcases m with _ | m
          · simp
          · simp
      · rw [mul_left_comm, Polynomial.coeff_C_mul]
        congr 1
        change (P N * Polynomial.X ^ 2).coeff m = _
        rw [Polynomial.coeff_mul_X_pow']
    rw [hexpand (2 * (N + 1) - r), hexpand r]
    have hterm1 : (P N).coeff (2 * (N + 1) - r) = if 2 ≤ r then (P N).coeff (r - 2) else 0 := by
      split_ifs with h2
      · have hle : r - 2 ≤ 2 * N := by omega
        have heq : 2 * (N + 1) - r = 2 * N - (r - 2) := by omega
        rw [heq, ih (r - 2) hle]
      · exact P_coeff_of_gt N _ (by omega)
    have hterm2 : (if 1 ≤ 2 * (N + 1) - r then (P N).coeff (2 * (N + 1) - r - 1) else 0) =
        if 1 ≤ r then (P N).coeff (r - 1) else 0 := by
      split_ifs with h1 h2
      · by_cases hle : r - 1 ≤ 2 * N
        · have heq : 2 * (N + 1) - r - 1 = 2 * N - (r - 1) := by omega
          rw [heq, ih (r - 1) hle]
        · rw [P_coeff_of_gt N (r - 1) (by omega), P_coeff_of_gt N _ (by omega)]
      · exact P_coeff_of_gt N _ (by omega)
      · exact (P_coeff_of_gt N _ (by omega)).symm
      · rfl
    have hterm3 : (if 2 ≤ 2 * (N + 1) - r then (P N).coeff (2 * (N + 1) - r - 2) else 0) =
        (P N).coeff r := by
      split_ifs with h2
      · have hle : r ≤ 2 * N := by omega
        have heq : 2 * (N + 1) - r - 2 = 2 * N - r := by omega
        rw [heq, ih r hle]
      · exact (P_coeff_of_gt N _ (by omega)).symm
    rw [hterm1, hterm2, hterm3]
    ring

private lemma P_coeff_recurrence (N m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (P N).coeff (N + m) * (1 - qVar ^ (2 * N + 2 * m)) =
      qVar ^ (2 * m - 1) * (1 - qVar ^ (2 * N - 2 * m + 2)) * (P N).coeff (N + m - 1) := by
  have hfe := congrArg (fun f : ZPoly => f.coeff (N + m)) (P_func_eq N)
  have hsucc : N + m = (N + m - 1) + 1 := by omega
  have hlhs : ((Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))) * sigma (P N)).coeff (N + m) =
      qVar * (qVar ^ (2 * (N + m - 1)) * (P N).coeff (N + m - 1)) +
        qVar ^ (2 * N) * (qVar ^ (2 * (N + m)) * (P N).coeff (N + m)) := by
    rw [add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      sigma_coeff (P N) (N + m),
      show (zVar * sigma (P N)).coeff (N + m) = (sigma (P N)).coeff (N + m - 1) by
        nth_rw 1 [hsucc]; rw [Polynomial.coeff_X_mul],
      sigma_coeff (P N) (N + m - 1)]
  have hrhs : (Polynomial.C (qVar ^ (2 * N)) *
      (1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) * P N).coeff (N + m) =
      qVar ^ (2 * N) * ((P N).coeff (N + m) + qVar ^ (2 * N + 1) * (P N).coeff (N + m - 1)) := by
    rw [mul_assoc, Polynomial.coeff_C_mul, add_mul, one_mul, Polynomial.coeff_add,
      mul_assoc, Polynomial.coeff_C_mul,
      show (zVar * P N).coeff (N + m) = (P N).coeff (N + m - 1) by
        nth_rw 1 [hsucc]; rw [Polynomial.coeff_X_mul]]
  rw [hlhs, hrhs] at hfe
  have hq_ne : qVar ^ (2 * N) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  apply mul_left_cancel₀ hq_ne
  have he1 : qVar * qVar ^ (2 * (N + m - 1)) = qVar ^ (2 * N) * qVar ^ (2 * m - 1) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have he2 : 2 * (N + m) = 2 * N + 2 * m := by omega
  have he3 : qVar ^ (2 * N + 1) = qVar ^ (2 * m - 1) * qVar ^ (2 * N - 2 * m + 2) := by
    rw [← pow_add]; congr 1; omega
  calc qVar ^ (2 * N) * ((P N).coeff (N + m) * (1 - qVar ^ (2 * N + 2 * m)))
      = qVar ^ (2 * N) * (P N).coeff (N + m) -
          qVar ^ (2 * N) * (qVar ^ (2 * (N + m)) * (P N).coeff (N + m)) := by rw [he2]; ring
    _ = qVar * (qVar ^ (2 * (N + m - 1)) * (P N).coeff (N + m - 1)) -
          qVar ^ (2 * N) * (qVar ^ (2 * N + 1) * (P N).coeff (N + m - 1)) := by
        linear_combination -hfe
    _ = (qVar ^ (2 * N) * qVar ^ (2 * m - 1)) * (P N).coeff (N + m - 1) -
          (qVar ^ (2 * N) * (qVar ^ (2 * m - 1) * qVar ^ (2 * N - 2 * m + 2))) *
            (P N).coeff (N + m - 1) := by
        rw [← mul_assoc qVar, he1, he3]; ring
    _ = qVar ^ (2 * N) * (qVar ^ (2 * m - 1) * (1 - qVar ^ (2 * N - 2 * m + 2)) *
          (P N).coeff (N + m - 1)) := by ring

private lemma P_coeff_product (N t : ℕ) (ht : t ≤ N) :
    (P N).coeff (2 * N - t) * (∏ j ∈ Finset.range t, (1 - qVar ^ (2 * (j + 1)))) =
      qVar ^ ((N - t) ^ 2) * (∏ j ∈ Finset.range t, (1 - qVar ^ (4 * N - 2 * j))) := by
  induction t with
  | zero =>
    simpa using P_coeff_top N
  | succ t ih =>
    have ht' : t ≤ N := by omega
    have hrec := P_coeff_recurrence N (N - t) (by omega) (by omega)
    have hidx1 : N + (N - t) = 2 * N - t := by omega
    have hidx2 : 2 * N - t - 1 = 2 * N - (t + 1) := by omega
    have hexp1 : 2 * N + 2 * (N - t) = 4 * N - 2 * t := by omega
    have hexp2 : 2 * N - 2 * (N - t) + 2 = 2 * (t + 1) := by omega
    rw [hidx1, hidx2, hexp1, hexp2] at hrec
    have hsq : (N - t) ^ 2 = (2 * (N - t) - 1) + (N - (t + 1)) ^ 2 := by
      have h1 : N - t = (N - (t + 1)) + 1 := by omega
      have h2 : 2 * (N - t) - 1 = 2 * (N - (t + 1)) + 1 := by omega
      rw [h2, h1]; ring
    have hq_ne : qVar ^ (2 * (N - t) - 1) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    apply mul_left_cancel₀ hq_ne
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    calc qVar ^ (2 * (N - t) - 1) *
            ((P N).coeff (2 * N - (t + 1)) *
              ((∏ j ∈ Finset.range t, (1 - qVar ^ (2 * (j + 1)))) * (1 - qVar ^ (2 * (t + 1)))))
        = (qVar ^ (2 * (N - t) - 1) * (1 - qVar ^ (2 * (t + 1))) * (P N).coeff (2 * N - (t + 1))) *
            (∏ j ∈ Finset.range t, (1 - qVar ^ (2 * (j + 1)))) := by ring
      _ = ((P N).coeff (2 * N - t) * (1 - qVar ^ (4 * N - 2 * t))) *
            (∏ j ∈ Finset.range t, (1 - qVar ^ (2 * (j + 1)))) := by rw [← hrec]
      _ = ((P N).coeff (2 * N - t) * (∏ j ∈ Finset.range t, (1 - qVar ^ (2 * (j + 1))))) *
            (1 - qVar ^ (4 * N - 2 * t)) := by ring
      _ = (qVar ^ ((N - t) ^ 2) * (∏ j ∈ Finset.range t, (1 - qVar ^ (4 * N - 2 * j)))) *
            (1 - qVar ^ (4 * N - 2 * t)) := by rw [ih ht']
      _ = qVar ^ (2 * (N - t) - 1) *
            (qVar ^ ((N - (t + 1)) ^ 2) *
              ((∏ j ∈ Finset.range t, (1 - qVar ^ (4 * N - 2 * j))) *
                (1 - qVar ^ (4 * N - 2 * t)))) := by
          rw [hsq, pow_add]; ring

private lemma coeff_mul_prod_one_sub_q_pow {ι : Type*} (s : Finset ι) (e : ι → ℕ) (n : ℕ)
    (he : ∀ i ∈ s, n < e i) (g : QPoly) :
    (g * ∏ i ∈ s, (1 - qVar ^ (e i))).coeff n = g.coeff n := by
  induction s using Finset.induction_on generalizing g with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, ← mul_assoc]
    have hrest : ∀ j ∈ s, n < e j := fun j hj => he j (Finset.mem_insert_of_mem hj)
    rw [ih hrest (g * (1 - qVar ^ e i)), mul_sub, mul_one, Polynomial.coeff_sub]
    have hgt : (g * qVar ^ e i).coeff n = 0 := by
      change (g * Polynomial.X ^ e i).coeff n = 0
      rw [Polynomial.coeff_mul_X_pow']
      rw [if_neg (not_le.mpr (he i (Finset.mem_insert_self i s)))]
    rw [hgt, sub_zero]

/-- Sharp coefficient matching for `(P N).coeff (N + k) * ∏_{j=1}^N (1 - q^{2j})`:
holds whenever either `m < k^2` or `m < 2 * (N - k + 1)`. -/
private lemma P_coeff_mul_even_prod_coeff (N k m : ℕ) (hk : k ≤ N)
    (hcond : m < k ^ 2 ∨ m < 2 * (N - k + 1)) :
    ((P N).coeff (N + k) * (∏ j ∈ Finset.range N, (1 - qVar ^ (2 * (j + 1))))).coeff m =
      (qVar ^ (k ^ 2)).coeff m := by
  have hsplit : Finset.range N = Finset.range (N - k) ∪ Finset.Ico (N - k) N := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (N - k)) (Finset.Ico (N - k) N) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 => by
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
  rw [hsplit, Finset.prod_union hdisj, ← mul_assoc]
  have hidx : N + k = 2 * N - (N - k) := by omega
  rw [hidx, P_coeff_product N (N - k) (by omega), show N - (N - k) = k by omega]
  rcases hcond with hksq | hsmall
  · have hmul0 : ∀ h : QPoly, (qVar ^ (k ^ 2) * h).coeff m = 0 := by
      intro h
      change (Polynomial.X ^ (k ^ 2) * h).coeff m = 0
      rw [Polynomial.coeff_X_pow_mul']
      rw [if_neg (not_le.mpr hksq)]
    rw [mul_assoc, hmul0]
    change 0 = (Polynomial.X ^ (k ^ 2) : QPoly).coeff m
    rw [Polynomial.coeff_X_pow, if_neg (by omega)]
  · rw [coeff_mul_prod_one_sub_q_pow (Finset.Ico (N - k) N) (fun j => 2 * (j + 1)) m
      (fun j hj => by simp only [Finset.mem_Ico] at hj; omega)]
    rw [coeff_mul_prod_one_sub_q_pow (Finset.range (N - k)) (fun j => 4 * N - 2 * j) m
      (fun j hj => by simp only [Finset.mem_range] at hj; omega)]

private lemma P_coeff_mul_even_prod_coeff_any (N r m : ℕ) (hr : r ≤ 2 * N)
    (hcond : m < ((r : ℤ) - N).natAbs ^ 2 ∨ m < 2 * (N - ((r : ℤ) - N).natAbs + 1)) :
    ((P N).coeff r * (∏ j ∈ Finset.range N, (1 - qVar ^ (2 * (j + 1))))).coeff m =
      (qVar ^ (((r : ℤ) - N).natAbs ^ 2)).coeff m := by
  by_cases hle : N ≤ r
  · set k := r - N
    have hkr : r = N + k := by omega
    have habs : ((r : ℤ) - N).natAbs = k := by omega
    rw [habs] at hcond ⊢
    rw [hkr]
    exact P_coeff_mul_even_prod_coeff N k m (by omega) hcond
  · set k := N - r
    have hkr : r = 2 * N - (N + k) := by omega
    have habs : ((r : ℤ) - N).natAbs = k := by omega
    rw [habs] at hcond ⊢
    rw [hkr, P_coeff_symm N (N + k) (by omega)]
    exact P_coeff_mul_even_prod_coeff N k m (by omega) hcond


private lemma coeff_map_int_zmod2 (f : QPoly) (n : ℕ) :
    ((f.map (Int.castRingHom (ZMod 2)) : Polynomial (ZMod 2)).coeff n) = (f.coeff n : ZMod 2) := by
  simp

private lemma coeff_coe_poly_ps {R : Type*} [Semiring R] (f : Polynomial R) (n : ℕ) :
    (f : PowerSeries R).coeff n = f.coeff n := by
  simp

private lemma P_eq_sum (N : ℕ) :
    P N = ∑ r ∈ Finset.range (2 * N + 1), Polynomial.C ((P N).coeff r) * zVar ^ r := by
  apply Polynomial.ext
  intro r
  rw [Polynomial.finsetSum_coeff]
  by_cases hr : r < 2 * N + 1
  · rw [Finset.sum_eq_single r]
    · simp [zVar]
    · intro b _ hb
      change (Polynomial.C ((P N).coeff b) * Polynomial.X ^ b).coeff r = 0
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hb)]
    · intro h; exact absurd (Finset.mem_range.mpr hr) h
  · rw [P_coeff_of_gt N r (by omega)]
    symm
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbr : r ≠ b := by have := Finset.mem_range.mp hb; omega
    change (Polynomial.C ((P N).coeff b) * Polynomial.X ^ b).coeff r = 0
    rw [Polynomial.coeff_C_mul_X_pow, if_neg hbr]


/-- Finite Jacobi cube identity over `ℤ[q]`: for `d : ℕ` and `N = 6 * d + 5`,
the coefficient of `q^d` in `(∏_{m=1}^N (1 - q^m))^3` mod 2 is the triangular number indicator. -/
private lemma jacobi_cube_fin_int (d : ℕ) :
    let N := 6 * d + 5
    (((∏ m ∈ Finset.range N, (1 - qVar ^ (m + 1))) ^ 3).coeff d : ZMod 2) =
      if ∃ m : ℕ, m * (m + 1) / 2 = d then 1 else 0 := by
  intro N
  set ψ : ZPoly →+* ZPoly :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (-qVar) * zVar)
  have hψ_C (a : QPoly) : ψ (Polynomial.C a) = Polynomial.C a := by simp [ψ]
  have hψ_z : ψ zVar = Polynomial.C (-qVar) * zVar := by simp [ψ, zVar]
  set R : ZPoly :=
    Polynomial.C (qVar ^ N) *
      (∏ k ∈ Finset.range N, (1 - Polynomial.C (qVar ^ (2 * k + 2)) * zVar)) *
      (∏ k ∈ Finset.Ico 1 N, (Polynomial.C (qVar ^ (2 * k)) - zVar))
  have hψ_P : ψ (P N) = (1 - zVar) * R := by
    unfold P
    rw [map_prod]
    have hsplit : Finset.range N = insert 0 (Finset.Ico 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0not : (0 : ℕ) ∉ Finset.Ico 1 N := by simp
    have hfac (k : ℕ) :
        ψ ((1 + Polynomial.C (qVar ^ (2 * k + 1)) * zVar) *
          (zVar + Polynomial.C (qVar ^ (2 * k + 1)))) =
        Polynomial.C qVar * (1 - Polynomial.C (qVar ^ (2 * k + 2)) * zVar) *
          (Polynomial.C (qVar ^ (2 * k)) - zVar) := by
      rw [map_mul, map_add, map_add, map_one, map_mul, hψ_C, hψ_z]
      have h1 : qVar ^ (2 * k + 2) = qVar * qVar * qVar ^ (2 * k) := by
        rw [pow_add, pow_two]; ring
      have h2 : qVar ^ (2 * k + 1) = qVar * qVar ^ (2 * k) := by rw [pow_succ']
      rw [h1, h2]
      simp only [Polynomial.C_mul, Polynomial.C_neg]
      ring
    simp_rw [hfac, Finset.prod_mul_distrib]
    rw [Finset.prod_const, Finset.card_range, ← Polynomial.C_pow]
    conv_lhs =>
      arg 2
      rw [hsplit, Finset.prod_insert h0not]
    simp only [mul_zero, pow_zero, map_one, R]
    ring
  have hderiv_eval1 : (Polynomial.derivative (ψ (P N))).eval 1 = -R.eval 1 := by
    rw [hψ_P, Polynomial.derivative_mul]
    simp [zVar]
  have hR_eval1 : R.eval 1 =
      (-1 : QPoly) ^ (N - 1) * qVar ^ N *
        (∏ j ∈ Finset.range N, (1 - qVar ^ (2 * (j + 1)))) *
        (∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1)))) := by
    dsimp only [R]
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_prod]
    have h1 : (∏ k ∈ Finset.range N,
        Polynomial.eval 1 (1 - Polynomial.C (qVar ^ (2 * k + 2)) * zVar)) =
        ∏ j ∈ Finset.range N, (1 - qVar ^ (2 * (j + 1))) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      simp [zVar, show 2 * (k + 1) = 2 * k + 2 by omega]
    have h2 : (∏ k ∈ Finset.Ico 1 N, Polynomial.eval 1 (Polynomial.C (qVar ^ (2 * k)) - zVar)) =
        (-1 : QPoly) ^ (N - 1) * ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1))) := by
      have hbij : Finset.Ico 1 N = (Finset.range (N - 1)).image (· + 1) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [hbij, Finset.prod_image (fun a _ b _ h => by omega)]
      have hterm : ∀ j ∈ Finset.range (N - 1),
          Polynomial.eval 1 (Polynomial.C (qVar ^ (2 * (j + 1))) - zVar) =
          (-1 : QPoly) * (1 - qVar ^ (2 * (j + 1))) := by
        intro j _; simp [zVar]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range]
    rw [h1, h2]; ring
  set evenProd : QPoly := ∏ j ∈ Finset.range N, (1 - qVar ^ (2 * (j + 1)))
  have hRHS_eval1 : (Polynomial.derivative (ψ (P N))).eval 1 =
      ∑ r ∈ Finset.range (2 * N + 1), (r : QPoly) * (P N).coeff r * (-qVar) ^ r := by
    conv_lhs => rw [P_eq_sum N]
    rw [map_sum, map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_pow, hψ_C, hψ_z, mul_pow, ← Polynomial.C_pow, ← mul_assoc,
      ← Polynomial.C_mul, Polynomial.derivative_C_mul_X_pow]
    simp
    ring
  have hEq : evenProd * (-R.eval 1) =
      ∑ r ∈ Finset.range (2 * N + 1), (r : QPoly) * ((P N).coeff r * evenProd) * (-qVar) ^ r := by
    rw [← hderiv_eval1, hRHS_eval1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hcoeff := congrArg (fun f : QPoly => f.coeff (N + 2 * d)) hEq
  have hLHS_c : (evenProd * (-R.eval 1)).coeff (N + 2 * d) =
      (-1 : ℤ) ^ N * ((∏ m ∈ Finset.range N, (1 - qVar ^ (m + 1))) ^ 3).coeff d := by
    have hN1 : N - 1 + 1 = N := by omega
    have hprod_rel : evenProd * (-R.eval 1) =
        Polynomial.C ((-1 : ℤ) ^ N) * (qVar ^ N *
          (evenProd ^ 2 * ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1))))) := by
      rw [hR_eval1]
      have hneg : -((-1 : QPoly) ^ (N - 1)) = Polynomial.C ((-1 : ℤ) ^ N) := by
        conv_rhs => rw [← hN1]
        rw [map_pow, map_neg, map_one, pow_succ']
        ring
      calc evenProd * -((-1 : QPoly) ^ (N - 1) * qVar ^ N * evenProd *
              ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1))))
          = -((-1 : QPoly) ^ (N - 1)) * (qVar ^ N *
              (evenProd ^ 2 * ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1))))) := by ring
        _ = _ := by rw [hneg]
    rw [hprod_rel, Polynomial.coeff_C_mul]
    congr 1
    change (Polynomial.X ^ N * _).coeff (N + 2 * d) = _
    rw [Polynomial.coeff_X_pow_mul', if_pos (by omega), show N + 2 * d - N = 2 * d by omega]
    have hdrop : (evenProd ^ 2 * ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1)))).coeff (2 * d) =
        (evenProd ^ 3).coeff (2 * d) := by
      have hlast : evenProd =
          (∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1)))) * (1 - qVar ^ (2 * N)) := by
        dsimp only [evenProd]
        conv_lhs => rw [← hN1]
        rw [Finset.prod_range_succ, hN1]
      have he3 : evenProd ^ 3 =
          (evenProd ^ 2 * ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1)))) *
            (1 - qVar ^ (2 * N)) := by
        calc evenProd ^ 3 = evenProd ^ 2 * evenProd := by ring
          _ = evenProd ^ 2 * ((∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1)))) *
                (1 - qVar ^ (2 * N))) := by rw [hlast]
          _ = _ := by ring
      rw [he3, mul_sub, mul_one, Polynomial.coeff_sub]
      have h0 : ((evenProd ^ 2 * ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1)))) *
          qVar ^ (2 * N)).coeff (2 * d) = 0 := by
        change (_ * Polynomial.X ^ (2 * N)).coeff (2 * d) = 0
        rw [Polynomial.coeff_mul_X_pow', if_neg (by omega)]
      rw [h0, sub_zero]
    rw [hdrop]
    have hexp2 : evenProd ^ 3 =
        Polynomial.expand ℤ 2 ((∏ m ∈ Finset.range N, (1 - qVar ^ (m + 1))) ^ 3) := by
      rw [map_pow, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [map_sub, map_one, map_pow, Polynomial.expand_X, ← pow_mul]
    rw [hexp2, Polynomial.coeff_expand_mul' (by omega)]
  have hRHS_c : (∑ r ∈ Finset.range (2 * N + 1),
      (r : QPoly) * ((P N).coeff r * evenProd) * (-qVar) ^ r).coeff (N + 2 * d) =
      ∑ r ∈ Finset.range (2 * N + 1),
        (r : ℤ) * (-1 : ℤ) ^ r * (if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then 1 else 0) := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrle : r ≤ 2 * N := by have := Finset.mem_range.mp hr; omega
    have hpow : (r : QPoly) * ((P N).coeff r * evenProd) * (-qVar) ^ r =
        Polynomial.C ((r : ℤ) * (-1 : ℤ) ^ r) * (((P N).coeff r * evenProd) * qVar ^ r) := by
      have h1 : (-qVar : QPoly) ^ r = Polynomial.C ((-1 : ℤ) ^ r) * qVar ^ r := by
        rw [show (-qVar : QPoly) = Polynomial.C (-1 : ℤ) * qVar by simp, mul_pow, map_pow]
      rw [h1, map_mul, Polynomial.C_eq_natCast]; ring
    rw [hpow, Polynomial.coeff_C_mul]
    congr 1
    change (_ * Polynomial.X ^ r).coeff (N + 2 * d) = _
    rw [Polynomial.coeff_mul_X_pow']
    by_cases hle : r ≤ N + 2 * d
    · rw [if_pos hle]
      set m := N + 2 * d - r
      set k := ((r : ℤ) - N).natAbs
      have hcond : m < k ^ 2 ∨ m < 2 * (N - k + 1) := by
        by_cases hk : k ≤ 2 * d + 1
        · right; omega
        · left
          have hm_le : m ≤ 2 * d + k := by omega
          have hk_ge : 2 * d + 2 ≤ k := by omega
          nlinarith
      have hmatch := P_coeff_mul_even_prod_coeff_any N r m hrle hcond
      change ((P N).coeff r * evenProd).coeff m = (Polynomial.X ^ (k ^ 2) : QPoly).coeff m at hmatch
      rw [hmatch, Polynomial.coeff_X_pow]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; apply h2; omega
      · exfalso; apply h1; omega
      · rfl
    · rw [if_neg hle, if_neg (by omega)]
  rw [hLHS_c, hRHS_c] at hcoeff
  have hzmod := congrArg (Int.cast : ℤ → ZMod 2) hcoeff
  have hneg1 : ∀ a : ℕ, (((-1 : ℤ) ^ a : ℤ) : ZMod 2) = 1 := fun a => by
    rw [Int.cast_pow]
    simp [show ((-1 : ℤ) : ZMod 2) = 1 by decide]
  rw [Int.cast_mul, hneg1 N, one_mul, Int.cast_sum] at hzmod
  rw [hzmod]
  have hsimp : (∑ r ∈ Finset.range (2 * N + 1),
      (((r : ℤ) * (-1 : ℤ) ^ r *
        if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then 1 else 0 : ℤ) : ZMod 2)) =
      ∑ r ∈ Finset.range (2 * N + 1),
        (if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then (r : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Int.cast_mul, Int.cast_mul, hneg1 r, mul_one, Int.cast_natCast]
    split_ifs <;> simp
  rw [hsimp]
  by_cases hex : ∃ m : ℕ, m * (m + 1) / 2 = d
  · rw [if_pos hex]
    obtain ⟨m, hm⟩ := hex
    have hev : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
    have hm2d : m * (m + 1) = 2 * d := by omega
    have hmle : m + 1 ≤ N := by dsimp only [N]; nlinarith only [hm2d]
    set r₁ : ℕ := N + m
    set r₂ : ℕ := N - (m + 1)
    have hr₁_mem : r₁ ∈ Finset.range (2 * N + 1) := by rw [Finset.mem_range]; omega
    have hr₂_mem : r₂ ∈ Finset.range (2 * N + 1) := by rw [Finset.mem_range]; omega
    have hne12 : r₁ ≠ r₂ := by omega
    have hc1 : ((r₁ : ℤ) - N).natAbs ^ 2 + r₁ = N + 2 * d := by
      have ha : ((r₁ : ℤ) - N).natAbs = m := by omega
      rw [ha]; dsimp only [r₁]; nlinarith only [hm2d]
    have hc2 : ((r₂ : ℤ) - N).natAbs ^ 2 + r₂ = N + 2 * d := by
      have ha : ((r₂ : ℤ) - N).natAbs = m + 1 := by omega
      have hr2_add : r₂ + (m + 1) = N := Nat.sub_add_cancel hmle
      rw [ha]; nlinarith only [hm2d, hr2_add]
    have honly : ∀ r ∈ Finset.range (2 * N + 1), r ≠ r₁ → r ≠ r₂ →
        (if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then (r : ZMod 2) else 0) = 0 := by
      intro r _ h1 h2
      rw [if_neg]
      intro hcond
      set k : ℤ := (r : ℤ) - N
      have hkeq : k * (k + 1) = (m : ℤ) * ((m : ℤ) + 1) := by
        have hz : (k.natAbs : ℤ) ^ 2 + (r : ℤ) = (N : ℤ) + 2 * (d : ℤ) := by exact_mod_cast hcond
        have hm' : (m : ℤ) * ((m : ℤ) + 1) = 2 * (d : ℤ) := by exact_mod_cast hm2d
        have hsq : (k.natAbs : ℤ) ^ 2 = k ^ 2 := Int.natAbs_sq k
        have hkdef : k = (r : ℤ) - (N : ℤ) := rfl
        nlinarith only [hz, hm', hsq, hkdef]
      have hfac : (k - m) * (k + m + 1) = 0 := by linarith only [hkeq]
      rcases mul_eq_zero.mp hfac with ha | hb
      · apply h1; omega
      · apply h2; omega
    have hpair : ∑ r ∈ Finset.range (2 * N + 1),
        (if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then (r : ZMod 2) else 0) =
        (r₁ : ZMod 2) + (r₂ : ZMod 2) := by
      have hsub : ({r₁, r₂} : Finset ℕ) ⊆ Finset.range (2 * N + 1) := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl <;> assumption
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hne12, if_pos hc1, if_pos hc2]
      · intro r hr hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact honly r hr hnot.1 hnot.2
    rw [hpair]
    have hodd : r₁ + r₂ = 2 * (N - 1) + 1 := by omega
    rw [← Nat.cast_add, hodd, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  · rw [if_neg hex]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [if_neg]
    intro hcond
    apply hex
    set k : ℤ := (r : ℤ) - N
    have hkeq : k * (k + 1) = 2 * (d : ℤ) := by
      have hz : (k.natAbs ^ 2 + r : ℤ) = (N + 2 * d : ℤ) := by exact_mod_cast hcond
      nlinarith [Int.natAbs_sq k]
    by_cases h0 : 0 ≤ k
    · set m : ℕ := k.toNat
      have hkm : k = (m : ℤ) := by omega
      rw [hkm] at hkeq
      refine ⟨m, ?_⟩
      have hm' : m * (m + 1) = 2 * d := by exact_mod_cast hkeq
      omega
    · set m : ℕ := (-k).toNat - 1
      have hkm : k = -((m + 1 : ℕ) : ℤ) := by omega
      rw [hkm] at hkeq
      refine ⟨m, ?_⟩
      have hm' : (m : ℤ) * ((m : ℤ) + 1) = 2 * (d : ℤ) := by push_cast at hkeq; linarith
      have hm'' : m * (m + 1) = 2 * d := by exact_mod_cast hm'
      omega


/- ### Section 3: connection to Mathlib's `pentagonalSeries` -/

private lemma coeff_mul_eq_of_le {R : Type*} [Semiring R] {f f' g g' : PowerSeries R} {d : ℕ}
    (hf : ∀ m ≤ d, f.coeff m = f'.coeff m) (hg : ∀ m ≤ d, g.coeff m = g'.coeff m) :
    (f * g).coeff d = (f' * g').coeff d := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]



private lemma coeff_mul_prod_one_sub_X_pow_ps {ι : Type*} (s : Finset ι) (e : ι → ℕ) (n : ℕ)
    (he : ∀ i ∈ s, n < e i) (g : PowerSeries (ZMod 2)) :
    (g * ∏ i ∈ s, (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (e i))).coeff n = g.coeff n := by
  induction s using Finset.induction_on generalizing g with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, ← mul_assoc]
    have hrest : ∀ j ∈ s, n < e j := fun j hj => he j (Finset.mem_insert_of_mem hj)
    rw [ih hrest (g * (1 - PowerSeries.X ^ e i)), mul_sub, mul_one, map_sub]
    rw [PowerSeries.coeff_mul_X_pow', if_neg (not_le.mpr (he i (Finset.mem_insert_self i s))),
      sub_zero]

lemma prod_coeff_stable (K₁ K₂ m : ℕ) (hm : m ≤ K₁) (h12 : K₁ ≤ K₂) :
    (∏ i ∈ Finset.range K₂, (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (i + 1))).coeff m =
      (∏ i ∈ Finset.range K₁, (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (i + 1))).coeff m := by
  rw [← Finset.prod_range_mul_prod_Ico _ h12]
  exact coeff_mul_prod_one_sub_X_pow_ps _ (fun i => i + 1) m
    (fun i hi => by simp only [Finset.mem_Ico] at hi; omega) _

lemma pentagonal_coeff_eq_prod (m K : ℕ) (hm : m ≤ K) :
    (PowerSeries.pentagonalSeries (ZMod 2)).coeff m =
      (∏ i ∈ Finset.range K, (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (i + 1))).coeff m := by
  obtain ⟨t, ht⟩ := Filter.eventually_atTop.mp
    (PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq (ZMod 2) m)
  set M := K + t.sup id + 1
  have htM : t ≤ Finset.range M := by
    intro x hx
    have : x ≤ t.sup id := Finset.le_sup (f := id) hx
    simp only [Finset.mem_range]; omega
  rw [← ht _ htM, prod_coeff_stable K M m hm (by omega)]

theorem jacobi_cube_mod_two (d : ℕ) :
    PowerSeries.coeff d (PowerSeries.pentagonalSeries (ZMod 2) ^ 3) =
      if ∃ root : ℕ, 2 * d = root * (root + 1) then 1 else 0 := by
  set N := 6 * d + 5
  set P_N : PowerSeries (ZMod 2) :=
    ∏ m ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (m + 1))
  have hagree : ∀ m ≤ d, (PowerSeries.pentagonalSeries (ZMod 2)).coeff m = P_N.coeff m :=
    fun m hm => pentagonal_coeff_eq_prod m N (by omega)
  have h2 : ∀ m ≤ d, (PowerSeries.pentagonalSeries (ZMod 2) * PowerSeries.pentagonalSeries (ZMod 2)).coeff m
      = (P_N * P_N).coeff m := fun m hm =>
    coeff_mul_eq_of_le (fun j hj => hagree j (by omega)) (fun j hj => hagree j (by omega))
  have h3 : (PowerSeries.pentagonalSeries (ZMod 2) ^ 3).coeff d = (P_N ^ 3).coeff d := by
    rw [pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]
    exact coeff_mul_eq_of_le h2 hagree
  rw [h3]
  have hpoly : P_N ^ 3 =
      (((∏ m ∈ Finset.range N, (1 - qVar ^ (m + 1))) ^ 3).map (Int.castRingHom (ZMod 2)) :
        PowerSeries (ZMod 2)) := by
    have hbase : P_N =
        ((∏ m ∈ Finset.range N, (1 - qVar ^ (m + 1))).map (Int.castRingHom (ZMod 2)) :
          PowerSeries (ZMod 2)) := by
      dsimp only [P_N]
      induction N with
      | zero => simp
      | succ K ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ, Polynomial.map_mul,
          Polynomial.coe_mul, ih]
        simp [qVar]
    rw [hbase, Polynomial.map_pow, Polynomial.coe_pow]
  rw [hpoly, coeff_coe_poly_ps, coeff_map_int_zmod2, jacobi_cube_fin_int d]
  have hiff : (∃ m : ℕ, m * (m + 1) / 2 = d) ↔ ∃ root : ℕ, 2 * d = root * (root + 1) := by
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      obtain ⟨k, hk⟩ := Nat.even_mul_succ_self m
      omega
    · rintro ⟨m, hm⟩
      exact ⟨m, by omega⟩
  simp only [hiff]

end OMA.Q20Jacobi


namespace OMA.Q20M

section Infra
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup EisensteinSeries
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm ArithmeticFunction.sigma

/-- Elementary product bound: $\left|\prod_{i \in s} (1 + a_i) - 1\right| \le \exp(\sum_{i \in s} |a_i|) - 1$. -/
private lemma norm_finset_prod_one_add_sub_one_le {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    ‖(∏ i ∈ s, (1 + a i)) - 1‖ ≤ Real.exp (∑ i ∈ s, ‖a i‖) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, Real.exp_add]
    set P := ∏ i ∈ s, (1 + a i)
    set S := ∑ i ∈ s, ‖a i‖
    have hsplit : (1 + a x) * P - 1 = (P - 1) + a x * (P - 1) + a x := by ring
    have h1 : ‖(1 + a x) * P - 1‖ ≤ ‖P - 1‖ + ‖a x‖ * ‖P - 1‖ + ‖a x‖ := by
      rw [hsplit]
      calc ‖(P - 1) + a x * (P - 1) + a x‖
          ≤ ‖(P - 1) + a x * (P - 1)‖ + ‖a x‖ := norm_add_le _ _
        _ ≤ ‖P - 1‖ + ‖a x * (P - 1)‖ + ‖a x‖ := by gcongr; exact norm_add_le _ _
        _ = ‖P - 1‖ + ‖a x‖ * ‖P - 1‖ + ‖a x‖ := by rw [norm_mul]
    have h2 : ‖P - 1‖ + ‖a x‖ * ‖P - 1‖ + ‖a x‖ = (1 + ‖a x‖) * (‖P - 1‖ + 1) - 1 := by ring
    have hexp : 1 + ‖a x‖ ≤ Real.exp ‖a x‖ := by linarith [Real.add_one_le_exp ‖a x‖]
    have hP : ‖P - 1‖ + 1 ≤ Real.exp S := by linarith
    have hmul : (1 + ‖a x‖) * (‖P - 1‖ + 1) ≤ Real.exp ‖a x‖ * Real.exp S :=
      mul_le_mul hexp hP (by positivity) (Real.exp_pos _).le
    linarith

/-- If $f$ is analytic at $0$ and $f(q) = O(\|q\|^{m+1})$ as $q \to 0$, then `iteratedDeriv j f 0 = 0`
for all $j \le m$. -/
private lemma iteratedDeriv_eq_zero_of_isBigO_pow {f : ℂ → ℂ} {m : ℕ}
    (hf : AnalyticAt ℂ f 0)
    (hO : ∃ C > 0, ∀ᶠ q in 𝓝 (0 : ℂ), ‖f q‖ ≤ C * ‖q‖ ^ (m + 1)) :
    ∀ j ≤ m, iteratedDeriv j f 0 = 0 := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ (fun n ↦ iteratedDeriv n f 0 / n.factorial)
  obtain ⟨r, hball⟩ := hf.hasFPowerSeriesAt
  have hr0 : 0 < r := hball.r_pos
  have hcoeff : ∀ j, (j.factorial : ℂ)⁻¹ * iteratedDeriv j f 0 = p.coeff j := fun j => by
    simp [p, FormalMultilinearSeries.coeff_ofScalars, div_eq_inv_mul]
  obtain ⟨r0, hr0pos, hr0lt⟩ : ∃ r0 : ℝ, 0 < r0 ∧ ENNReal.ofReal r0 < r := by
    rcases eq_or_ne r ⊤ with rfl | hrtop
    · exact ⟨1, one_pos, ENNReal.ofReal_lt_top⟩
    · refine ⟨r.toReal / 2, half_pos (ENNReal.toReal_pos hr0.ne' hrtop), ?_⟩
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_toReal hrtop, ENNReal.ofReal_ofNat]
      exact ENNReal.half_lt_self hr0.ne' hrtop
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hjm
    have hzero_lt : ∀ i < j, p.coeff i = 0 := fun i hi => by
      rw [← hcoeff i, ih i hi (by omega), mul_zero]
    suffices hpj : p.coeff j = 0 by
      have hc := hcoeff j
      rw [hpj] at hc
      exact (mul_eq_zero.mp hc).resolve_left
        (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)))
    obtain ⟨C, hCpos, hOev⟩ := hO
    rw [Metric.eventually_nhds_iff] at hOev
    obtain ⟨δ, hδ0, hOδ⟩ := hOev
    have hsum_eq : ∀ᶠ q : ℂ in 𝓝 (0 : ℂ),
        f q = q ^ j * (p.coeff j + q * ∑' k : ℕ, p.coeff (k + j + 1) * q ^ k) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr0pos] with q hq
      have hqball : q ∈ Metric.eball (0 : ℂ) r := by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
        exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.mp hq).le) hr0lt
      have hhas := hball.hasSum (by simpa using hqball)
      rw [zero_add] at hhas
      have hhas' : HasSum (fun n : ℕ ↦ p.coeff n * q ^ n) (f q) := by
        refine hhas.congr_fun fun n => ?_
        rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]
      rw [← hasSum_nat_add_iff' (j + 1)] at hhas'
      have hfin : ∑ i ∈ Finset.range (j + 1), p.coeff i * q ^ i = p.coeff j * q ^ j := by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi => by
          rw [hzero_lt i (Finset.mem_range.mp hi), zero_mul]), zero_add]
      rw [hfin] at hhas'
      have hts := hhas'.tsum_eq
      have hts2 : ∑' k : ℕ, p.coeff (k + (j + 1)) * q ^ (k + (j + 1)) =
          q ^ (j + 1) * ∑' k : ℕ, p.coeff (k + j + 1) * q ^ k := by
        rw [← tsum_mul_left]
        refine tsum_congr fun k => ?_
        rw [show k + (j + 1) = k + j + 1 by omega, pow_add]; ring
      rw [hts2] at hts
      linear_combination -hts
    have htend0 : Tendsto (fun q : ℂ ↦ f q / q ^ j) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      refine ⟨min δ (min 1 (ε / (2 * C))), lt_min hδ0 (lt_min one_pos (by positivity)), fun q hq hq0 => ?_⟩
      have hqδ : dist q 0 < δ := lt_of_lt_of_le hq (min_le_left _ _)
      have hq1 : ‖q‖ < 1 := by
        rw [← dist_zero_right]; exact lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_left _ _))
      have hqε : ‖q‖ < ε / (2 * C) := by
        rw [← dist_zero_right]; exact lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_right _ _))
      have hbound := hOδ hqδ
      rw [dist_zero_right, norm_div, norm_pow]
      have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
      have hpow_le : ‖q‖ ^ (m + 1) / ‖q‖ ^ j ≤ ‖q‖ := by
        have h1 : ‖q‖ ^ (m + 1) = ‖q‖ ^ j * ‖q‖ ^ (m + 1 - j) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [h1, mul_div_cancel_left₀ _ (pow_ne_zero j hqn.ne')]
        exact pow_le_of_le_one (norm_nonneg _) hq1.le (by omega)
      calc ‖f q‖ / ‖q‖ ^ j
          ≤ C * ‖q‖ ^ (m + 1) / ‖q‖ ^ j := div_le_div_of_nonneg_right hbound (by positivity)
        _ = C * (‖q‖ ^ (m + 1) / ‖q‖ ^ j) := by ring
        _ ≤ C * ‖q‖ := mul_le_mul_of_nonneg_left hpow_le hCpos.le
        _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hqε hCpos
        _ = ε / 2 := by field_simp [hCpos.ne']
        _ < ε := half_lt_self hε
    have htendp : Tendsto (fun q : ℂ ↦ f q / q ^ j) (𝓝[≠] (0 : ℂ)) (𝓝 (p.coeff j)) := by
      have hr2pos : (0 : ℝ) < r0 / 2 := half_pos hr0pos
      have hsumm_all : Summable (fun n : ℕ ↦ ‖p.coeff n‖ * (r0 / 2) ^ n) := by
        let r3 : ℝ := 3 * r0 / 4
        have hr3pos : 0 < r3 := by dsimp [r3]; linarith
        have hr3lt : ENNReal.ofReal r3 < r :=
          lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by dsimp [r3]; linarith)) hr0lt
        have hyball : ((r3 : ℝ) : ℂ) ∈ Metric.eball (0 : ℂ) r := by
          rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_real,
            Real.norm_of_nonneg hr3pos.le]
          exact hr3lt
        have hs3 : Summable (fun n : ℕ ↦ p n (fun _ => ((r3 : ℝ) : ℂ))) :=
          (hball.hasSum (by simpa using hyball)).summable
        have ht0 := Metric.tendsto_atTop.mp hs3.tendsto_atTop_zero 1 one_pos
        obtain ⟨N, hN⟩ := ht0
        have hgeom : Summable (fun k : ℕ ↦ (2 / 3 : ℝ) ^ (k + N)) :=
          (summable_nat_add_iff N).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
        have htail_s : Summable (fun k : ℕ ↦ ‖p.coeff (k + N)‖ * (r0 / 2) ^ (k + N)) :=
          hgeom.of_nonneg_of_le (fun _ => by positivity) (fun k => by
            have hk := hN (k + N) (Nat.le_add_left N k)
            rw [dist_zero_right, FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul,
              norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr3pos.le] at hk
            have hr_eq : r0 / 2 = r3 * (2 / 3) := by dsimp [r3]; ring
            rw [hr_eq, mul_pow]
            calc ‖p.coeff (k + N)‖ * (r3 ^ (k + N) * (2 / 3) ^ (k + N))
                = (r3 ^ (k + N) * ‖p.coeff (k + N)‖) * (2 / 3) ^ (k + N) := by ring
              _ ≤ 1 * (2 / 3) ^ (k + N) := mul_le_mul_of_nonneg_right hk.le (by positivity)
              _ = (2 / 3) ^ (k + N) := one_mul _)
        exact (summable_nat_add_iff N).mp htail_s
      have hsumm : Summable (fun k : ℕ ↦ ‖p.coeff (k + j + 1)‖ * (r0 / 2) ^ k) := by
        have hsh := (summable_nat_add_iff (j + 1)).mpr hsumm_all
        have hmul := hsh.mul_right ((r0 / 2) ^ (j + 1))⁻¹
        refine hmul.congr fun k => ?_
        rw [pow_add (r0 / 2) k (j + 1), mul_assoc, mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _ hr2pos.ne'), mul_one,
          show k + (j + 1) = k + j + 1 by omega]
      let M := ∑' k : ℕ, ‖p.coeff (k + j + 1)‖ * (r0 / 2) ^ k
      have hM0 : 0 ≤ M := tsum_nonneg fun k => by positivity
      have htail : Tendsto (fun q : ℂ ↦ p.coeff j + q * ∑' k : ℕ, p.coeff (k + j + 1) * q ^ k)
          (𝓝[≠] (0 : ℂ)) (𝓝 (p.coeff j)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
        refine ⟨min (r0 / 2) (ε / (M + 1)), lt_min hr2pos (by positivity), fun q hq _ => ?_⟩
        rw [dist_eq_norm, add_sub_cancel_left, norm_mul]
        have hqr : ‖q‖ ≤ r0 / 2 := by
          rw [← dist_zero_right]; exact (lt_of_lt_of_le hq (min_le_left _ _)).le
        have hqε : ‖q‖ < ε / (M + 1) := by
          rw [← dist_zero_right]; exact lt_of_lt_of_le hq (min_le_right _ _)
        have hdom : Summable (fun k : ℕ ↦ ‖p.coeff (k + j + 1) * q ^ k‖) :=
          hsumm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hqr k) (norm_nonneg _))
        have hle : ‖∑' k : ℕ, p.coeff (k + j + 1) * q ^ k‖ ≤ M :=
          (norm_tsum_le_tsum_norm hdom).trans <| Summable.tsum_le_tsum (fun k => by
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hqr k) (norm_nonneg _))
            hdom hsumm
        calc ‖q‖ * ‖∑' k : ℕ, p.coeff (k + j + 1) * q ^ k‖
            ≤ ‖q‖ * M := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
          _ ≤ ‖q‖ * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
          _ < (ε / (M + 1)) * (M + 1) := mul_lt_mul_of_pos_right hqε (by linarith)
          _ = ε := by field_simp [(by linarith : M + 1 ≠ 0)]
      refine htail.congr' ?_
      filter_upwards [nhdsWithin_le_nhds hsum_eq, self_mem_nhdsWithin] with q hq hq0
      rw [hq, mul_div_cancel_left₀ _ (pow_ne_zero j hq0)]
    exact tendsto_nhds_unique htendp htend0

/-- Helper: `‖u ^ k - 1‖ ≤ (1 + ‖u - 1‖) ^ k - 1`. -/
private lemma norm_pow_sub_one_le (u : ℂ) (k : ℕ) :
    ‖u ^ k - 1‖ ≤ (1 + ‖u - 1‖) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    have hsp : u ^ k * u - 1 = (u ^ k - 1) + (u ^ k - 1) * (u - 1) + (u - 1) := by ring
    rw [hsp]
    have htri : ‖(u ^ k - 1) + (u ^ k - 1) * (u - 1) + (u - 1)‖ ≤
        ‖u ^ k - 1‖ + ‖u ^ k - 1‖ * ‖u - 1‖ + ‖u - 1‖ := by
      calc ‖(u ^ k - 1) + (u ^ k - 1) * (u - 1) + (u - 1)‖
          ≤ ‖(u ^ k - 1) + (u ^ k - 1) * (u - 1)‖ + ‖u - 1‖ := norm_add_le _ _
        _ ≤ ‖u ^ k - 1‖ + ‖(u ^ k - 1) * (u - 1)‖ + ‖u - 1‖ := by gcongr; exact norm_add_le _ _
        _ = ‖u ^ k - 1‖ + ‖u ^ k - 1‖ * ‖u - 1‖ + ‖u - 1‖ := by rw [norm_mul]
    have hn := norm_nonneg (u - 1)
    nlinarith

/-- Infinite products $\prod_{n \ge 1} (1 - q^{dn})^k$ have integer Taylor coefficients at $0$. -/
private lemma tprod_one_sub_pow_taylor_int (d k : ℕ) (hd : 0 < d) (m : ℕ) :
    ((m.factorial : ℂ)⁻¹ *
      iteratedDeriv m (fun q : ℂ ↦ ∏' n : ℕ, (1 - (q ^ d) ^ (n + 1)) ^ k) 0) =
      (((∏ n ∈ Finset.range (m + 1), (1 - Polynomial.X ^ (d * (n + 1))) ^ k :
        Polynomial ℤ)).coeff m : ℂ) := by
  let g : ℂ → ℂ := fun q => ∏' n : ℕ, (1 - (q ^ d) ^ (n + 1)) ^ k
  let P : Polynomial ℤ := ∏ n ∈ Finset.range (m + 1), (1 - Polynomial.X ^ (d * (n + 1))) ^ k
  let R : ℂ → ℂ := fun q => ∏' n : ℕ, (1 - (q ^ d) ^ (n + m + 2)) ^ k
  have hmul_split : ∀ q ∈ Metric.ball (0 : ℂ) 1,
      g q = (Polynomial.aeval q P) * R q := by
    intro q hq
    have hqn : ‖q ^ d‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hq) (by omega)
    have htail_mp1 : Multipliable fun n : ℕ ↦ 1 - (q ^ d) ^ ((n + (m + 1)) + 1) := by
      simp_rw [sub_eq_add_neg]
      apply multipliable_one_add_of_summable
      have hgeom := (summable_nat_add_iff (m + 2)).mpr
        (summable_geometric_of_lt_one (norm_nonneg (q ^ d)) hqn)
      exact hgeom.congr fun n => by
        rw [norm_neg, norm_pow (q ^ d), show n + (m + 2) = n + (m + 1) + 1 by omega]
    have htail_mp : Multipliable fun n : ℕ ↦ (1 - (q ^ d) ^ ((n + (m + 1)) + 1)) ^ k :=
      htail_mp1.pow k
    have hsplit : HasProd (fun n : ℕ ↦ (1 - (q ^ d) ^ (n + 1)) ^ k)
        ((∏ n ∈ Finset.range (m + 1), (1 - (q ^ d) ^ (n + 1)) ^ k) *
          ∏' n : ℕ, (1 - (q ^ d) ^ ((n + (m + 1)) + 1)) ^ k) :=
      HasProd.prod_range_mul (f := fun n : ℕ ↦ (1 - (q ^ d) ^ (n + 1)) ^ k) (k := m + 1)
        htail_mp.hasProd
    have ht := hsplit.tprod_eq
    dsimp [g, R]
    rw [ht]
    congr 1
    simp only [P, map_prod, map_pow, map_sub, map_one, Polynomial.aeval_X]
    apply Finset.prod_congr rfl
    intro n _
    rw [pow_mul]
  have hP_ne : ∀ q ∈ Metric.ball (0 : ℂ) (1 / 2), (Polynomial.aeval q P : ℂ) ≠ 0 := by
    intro q hq
    simp only [P, map_prod, map_pow, map_sub, map_one, Polynomial.aeval_X]
    rw [Finset.prod_ne_zero_iff]
    intro n _
    apply pow_ne_zero
    rw [sub_ne_zero]
    intro heq
    have h1 : ‖q ^ (d * (n + 1))‖ = 1 := by rw [← heq, norm_one]
    have h2 : ‖q ^ (d * (n + 1))‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (lt_trans (mem_ball_zero_iff.mp hq) (by norm_num))
        (Nat.mul_pos hd (Nat.succ_pos n)).ne'
    linarith
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    refine (ModularForm.differentiableOn_tprod_one_sub_pow_pow k).comp
      (differentiable_pow d).differentiableOn ?_
    intro q hq
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hq) (by omega)
  have hP_diff : DifferentiableOn ℂ (fun q : ℂ ↦ (Polynomial.aeval q P : ℂ)) (Metric.ball 0 1) := by
    have : (fun q : ℂ ↦ (Polynomial.aeval q P : ℂ)) = fun q => (P.map (Int.castRingHom ℂ)).eval q := by
      ext q; simp [Polynomial.aeval_def, Polynomial.eval_map]
    rw [this]
    exact (P.map (Int.castRingHom ℂ)).differentiable.differentiableOn
  have hR_diff : DifferentiableOn ℂ R (Metric.ball 0 (1 / 2)) := by
    have hdiv : DifferentiableOn ℂ (fun q => g q / (Polynomial.aeval q P : ℂ)) (Metric.ball 0 (1 / 2)) :=
      (hg_diff.mono (Metric.ball_subset_ball (by norm_num))).div
        (hP_diff.mono (Metric.ball_subset_ball (by norm_num))) hP_ne
    refine hdiv.congr fun q hq => ?_
    have hq1 : q ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball (by norm_num) hq
    rw [hmul_split q hq1, mul_div_cancel_left₀ _ (hP_ne q hq)]
  have hR_ana : AnalyticAt ℂ R 0 :=
    hR_diff.analyticAt (Metric.ball_mem_nhds (0 : ℂ) (by norm_num))
  have hR_O : ∃ C > 0, ∀ᶠ q in 𝓝 (0 : ℂ), ‖R q - 1‖ ≤ C * ‖q‖ ^ (m + 1) := by
    let C : ℝ := (2 * (k : ℝ) + 1) * Real.exp (2 * (k : ℝ) + 1)
    refine ⟨C, by positivity, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with q hq
    have hq12 : ‖q‖ < 1 / 2 := mem_ball_zero_iff.mp hq
    have hwn : ‖q ^ d‖ ≤ ‖q‖ := by
      rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg _) (by linarith) (by omega)
    have hwl1 : ‖q ^ d‖ < 1 / 2 := lt_of_le_of_lt hwn hq12
    have hmp1 : Multipliable fun n : ℕ ↦ 1 - (q ^ d) ^ (n + m + 2) := by
      simp_rw [sub_eq_add_neg]
      apply multipliable_one_add_of_summable
      have hgeom := (summable_nat_add_iff (m + 2)).mpr
        (summable_geometric_of_lt_one (norm_nonneg (q ^ d)) (lt_trans hwl1 (by norm_num)))
      exact hgeom.congr fun n => by
        rw [norm_neg, norm_pow (q ^ d), show n + (m + 2) = n + m + 2 by omega]
    have hR_pow : R q = (∏' n : ℕ, (1 - (q ^ d) ^ (n + m + 2))) ^ k :=
      hmp1.tprod_pow k
    let S0 : ℝ := ‖q ^ d‖ ^ (m + 2) / (1 - ‖q ^ d‖)
    have hS0_le : S0 ≤ 2 * ‖q‖ ^ (m + 1) := by
      have h1m : 1 / 2 ≤ 1 - ‖q ^ d‖ := by linarith
      have hpow : ‖q ^ d‖ ^ (m + 2) ≤ ‖q‖ ^ (m + 1) := calc
        ‖q ^ d‖ ^ (m + 2) ≤ ‖q‖ ^ (m + 2) := pow_le_pow_left₀ (norm_nonneg _) hwn _
        _ = ‖q‖ ^ (m + 1) * ‖q‖ := pow_succ _ _
        _ ≤ ‖q‖ ^ (m + 1) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ‖q‖ ^ (m + 1) := mul_one _
      calc S0 = ‖q ^ d‖ ^ (m + 2) / (1 - ‖q ^ d‖) := rfl
        _ ≤ ‖q ^ d‖ ^ (m + 2) / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) h1m
        _ = 2 * ‖q ^ d‖ ^ (m + 2) := by ring
        _ ≤ 2 * ‖q‖ ^ (m + 1) := by linarith
    have hS0_nonneg : 0 ≤ S0 := div_nonneg (by positivity) (by linarith)
    have hprod_le : ‖(∏' n : ℕ, (1 - (q ^ d) ^ (n + m + 2))) - 1‖ ≤ Real.exp S0 - 1 := by
      have htend : Tendsto (fun N : ℕ ↦ ‖(∏ n ∈ Finset.range N, (1 - (q ^ d) ^ (n + m + 2))) - 1‖)
          atTop (𝓝 ‖(∏' n : ℕ, (1 - (q ^ d) ^ (n + m + 2))) - 1‖) :=
        ((hmp1.hasProd.tendsto_prod_nat).sub tendsto_const_nhds).norm
      refine le_of_tendsto htend (Eventually.of_forall fun N => ?_)
      have hb := norm_finset_prod_one_add_sub_one_le (Finset.range N) (fun n => -(q ^ d) ^ (n + m + 2))
      have heq : (∏ n ∈ Finset.range N, (1 + -(q ^ d) ^ (n + m + 2))) =
          ∏ n ∈ Finset.range N, (1 - (q ^ d) ^ (n + m + 2)) :=
        Finset.prod_congr rfl fun _ _ => by ring
      rw [heq] at hb
      refine hb.trans ?_
      have hsum_le : (∑ n ∈ Finset.range N, ‖-(q ^ d) ^ (n + m + 2)‖) ≤ S0 := by
        have hgs : Summable (fun n : ℕ ↦ ‖q ^ d‖ ^ (m + 2) * ‖q ^ d‖ ^ n) :=
          (summable_geometric_of_lt_one (norm_nonneg _) (lt_trans hwl1 (by norm_num))).mul_left _
        have hts : ∑' n : ℕ, ‖q ^ d‖ ^ (m + 2) * ‖q ^ d‖ ^ n = S0 := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) (lt_trans hwl1 (by norm_num))]
          ring
        rw [← hts]
        calc ∑ n ∈ Finset.range N, ‖-(q ^ d) ^ (n + m + 2)‖
            = ∑ n ∈ Finset.range N, ‖q ^ d‖ ^ (m + 2) * ‖q ^ d‖ ^ n :=
              Finset.sum_congr rfl fun n _ => by
                rw [norm_neg, norm_pow, show n + m + 2 = (m + 2) + n by omega, pow_add]
          _ ≤ ∑' n : ℕ, ‖q ^ d‖ ^ (m + 2) * ‖q ^ d‖ ^ n :=
              hgs.sum_le_tsum (Finset.range N) (fun _ _ => by positivity)
      exact sub_le_sub_right (Real.exp_le_exp.mpr hsum_le) 1
    have hpow_bound : ‖R q - 1‖ ≤ Real.exp ((k : ℝ) * S0) - 1 := by
      rw [hR_pow]
      have h1 := norm_pow_sub_one_le (∏' n : ℕ, (1 - (q ^ d) ^ (n + m + 2))) k
      have h2 : (1 + ‖(∏' n : ℕ, (1 - (q ^ d) ^ (n + m + 2))) - 1‖) ^ k ≤ Real.exp ((k : ℝ) * S0) := by
        calc (1 + ‖(∏' n : ℕ, (1 - (q ^ d) ^ (n + m + 2))) - 1‖) ^ k
            ≤ (Real.exp S0) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
          _ = Real.exp ((k : ℝ) * S0) := by rw [← Real.exp_nat_mul]
      linarith
    have hexp_le : ∀ x : ℝ, Real.exp x - 1 ≤ x * Real.exp x := fun x => by
      have h := Real.add_one_le_exp (-x)
      have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos x).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      linarith
    have hkS0_le : (k : ℝ) * S0 ≤ 2 * (k : ℝ) + 1 := by
      have hqpow1 : ‖q‖ ^ (m + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
      nlinarith
    calc ‖R q - 1‖
        ≤ Real.exp ((k : ℝ) * S0) - 1 := hpow_bound
      _ ≤ ((k : ℝ) * S0) * Real.exp ((k : ℝ) * S0) := hexp_le _
      _ ≤ ((k : ℝ) * (2 * ‖q‖ ^ (m + 1))) * Real.exp (2 * (k : ℝ) + 1) := by gcongr
      _ ≤ C * ‖q‖ ^ (m + 1) := by
          dsimp [C]
          have : 0 ≤ ‖q‖ ^ (m + 1) * Real.exp (2 * (k : ℝ) + 1) := by positivity
          nlinarith
  have hR_deriv_zero : ∀ j ≤ m, iteratedDeriv j (fun q => R q - 1) 0 = 0 :=
    iteratedDeriv_eq_zero_of_isBigO_pow (hR_ana.sub analyticAt_const) hR_O
  have hR0 : R 0 = 1 := by
    have h0 := hR_deriv_zero 0 (Nat.zero_le m)
    rw [iteratedDeriv_zero] at h0
    exact sub_eq_zero.mp h0
  have hRj : ∀ j, 1 ≤ j → j ≤ m → iteratedDeriv j R 0 = 0 := by
    intro j hj1 hjm
    have h0 := hR_deriv_zero j hjm
    have hsub : iteratedDeriv j (fun q => R q - 1) 0 =
        iteratedDeriv j R 0 - iteratedDeriv j (fun _ : ℂ => (1 : ℂ)) 0 :=
      iteratedDeriv_sub (hR_ana.contDiffAt.of_le le_top) contDiffAt_const
    rw [hsub, iteratedDeriv_const, if_neg (by omega), sub_zero] at h0
    exact h0
  have hEq : g =ᶠ[𝓝 (0 : ℂ)] ((fun q => (Polynomial.aeval q P : ℂ)) * R) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq
    exact hmul_split q hq
  have hP_cd : ContDiffAt ℂ m (fun q : ℂ ↦ (Polynomial.aeval q P : ℂ)) 0 :=
    (hP_diff.analyticAt (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)).contDiffAt.of_le le_top
  have hR_cd : ContDiffAt ℂ m R 0 := hR_ana.contDiffAt.of_le le_top
  have hleib : iteratedDeriv m g 0 = iteratedDeriv m (fun q : ℂ ↦ (Polynomial.aeval q P : ℂ)) 0 := by
    rw [hEq.iteratedDeriv_eq, iteratedDeriv_mul hP_cd hR_cd]
    rw [Finset.sum_eq_single m]
    · simp [hR0]
    · intro i hi hne
      have him : i < m := by have := Finset.mem_range.mp hi; omega
      rw [hRj (m - i) (by omega) (by omega), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hnot
  change (m.factorial : ℂ)⁻¹ * iteratedDeriv m g 0 = (P.coeff m : ℂ)
  rw [hleib]
  have hpoly : ∀ Q : Polynomial ℤ, ∀ n : ℕ,
      (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun q : ℂ ↦ (Polynomial.aeval q Q : ℂ)) 0 = (Q.coeff n : ℂ) := by
    intro Q n
    have hmap : (fun q : ℂ ↦ (Polynomial.aeval q Q : ℂ)) = fun q => (Q.map (Int.castRingHom ℂ)).eval q := by
      ext q; simp [Polynomial.aeval_def, Polynomial.eval_map]
    rw [hmap]
    have hiter : ∀ k : ℕ, ∀ R0 : Polynomial ℂ,
        iteratedDeriv k (fun q : ℂ ↦ R0.eval q) 0 = (Polynomial.derivative^[k] R0).eval 0 := by
      intro k
      induction k with
      | zero => intro R0; simp
      | succ k ih =>
        intro R0
        rw [iteratedDeriv_succ', Function.iterate_succ_apply]
        have hd : deriv (fun q : ℂ ↦ R0.eval q) = fun q => (Polynomial.derivative R0).eval q := by
          ext q; exact Polynomial.deriv R0
        rw [hd, ih]
    rw [hiter n (Q.map (Int.castRingHom ℂ)), ← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
      Polynomial.coeff_map, Int.coe_castRingHom, nsmul_eq_mul]
    field_simp [Nat.factorial_ne_zero]
  exact hpoly P m

private lemma qParam_one_eq_cexp (z : ℂ) : Periodic.qParam 1 z = cexp (2 * π * I * z) := by
  simp [Periodic.qParam]

private lemma qExpansion_coeff_unique_fun {f : ℍ → ℂ} {c : ℕ → ℂ}
    (hfanalytic : AnalyticAt ℂ (cuspFunction 1 f) 0)
    (hf : ∀ τ : ℍ, HasSum (fun m ↦ c m • Periodic.qParam 1 τ ^ m) (f τ)) (m : ℕ) :
    c m = (qExpansion 1 f).coeff m := by
  have h1 := (hasFPowerSeriesOnBall_cuspFunction one_pos hfanalytic hf).hasFPowerSeriesAt
  have h2 := hfanalytic.hasFPowerSeriesAt
  have := congr_arg (FormalMultilinearSeries.coeff · m) (h1.eq_formalMultilinearSeries h2)
  simp only [FormalMultilinearSeries.coeff_ofScalars] at this
  rw [this, qExpansion_coeff, div_eq_inv_mul]


private def e4Coeff (m : ℕ) : ℤ :=
  if m = 0 then 1 else 240 * (σ 3 m : ℤ)

private lemma E4_qExpansion_coeff (m : ℕ) :
    (qExpansion 1 (E₄ : ℍ → ℂ)).coeff m = (e4Coeff m : ℂ) := by
  have h := EisensteinSeries.E_qExpansion_coeff (k := 4) (by norm_num) ⟨2, rfl⟩ m
  rw [show bernoulli 4 = -1 / 30 by decide +kernel] at h
  change (qExpansion 1 (E₄ : ℍ → ℂ)).coeff m = _
  rw [h]
  unfold e4Coeff
  split_ifs <;> push_cast <;> ring

private lemma E4_hasSum_qExpansion (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (e4Coeff m : ℂ) • Periodic.qParam 1 τ ^ m) (E₄ τ) := by
  have h := ModularForm.hasSum_qExpansion (f := E₄) one_pos one_mem_strictPeriods_SL τ
  refine h.congr_fun fun m => ?_
  rw [E4_qExpansion_coeff m, smul_eq_mul]

private lemma isUnit_of_coeff_zero_one {R : Type*} [CommRing R] {f : PowerSeries R}
    (hf : f.coeff 0 = 1) : IsUnit f := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff, hf]
  exact isUnit_one


private lemma int_map_inj {f g : PowerSeries ℤ}
    (h : f.map (Int.castRingHom ℂ) = g.map (Int.castRingHom ℂ)) : f = g := by
  ext m
  apply Int.cast_injective (α := ℂ)
  have := congrArg (PowerSeries.coeff m) h
  simpa using this


/-- Functions on `ℍ` with a holomorphic `q`-expansion at `i∞` (period `1`). -/
structure NiceQ (f : ℍ → ℂ) : Prop where
  per : Periodic (f ∘ ofComplex) 1
  mdiff : MDiff f
  bdd : IsBoundedAtImInfty f

private lemma qParam_add_one (z : ℂ) : Periodic.qParam 1 (z + 1) = Periodic.qParam 1 z := by
  rw [qParam_one_eq_cexp, qParam_one_eq_cexp, mul_add, mul_one, Complex.exp_add,
    Complex.exp_two_pi_mul_I, mul_one]

namespace NiceQ

variable {f g : ℍ → ℂ}

private lemma analytic (hf : NiceQ f) : AnalyticAt ℂ (cuspFunction 1 f) 0 :=
  analyticAt_cuspFunction_zero one_pos hf.per hf.mdiff hf.bdd

private lemma mul (hf : NiceQ f) (hg : NiceQ g) : NiceQ (f * g) :=
  ⟨fun z => by
    show (f ∘ ofComplex) (z + 1) * (g ∘ ofComplex) (z + 1) = (f ∘ ofComplex) z * (g ∘ ofComplex) z
    rw [hf.per z, hg.per z], hf.mdiff.mul hg.mdiff, hf.bdd.mul hg.bdd⟩

private lemma add (hf : NiceQ f) (hg : NiceQ g) : NiceQ (f + g) :=
  ⟨fun z => by
    show (f ∘ ofComplex) (z + 1) + (g ∘ ofComplex) (z + 1) = (f ∘ ofComplex) z + (g ∘ ofComplex) z
    rw [hf.per z, hg.per z], hf.mdiff.add hg.mdiff, hf.bdd.add hg.bdd⟩

private lemma const (c : ℂ) : NiceQ (fun _ => c) :=
  ⟨fun _ => rfl, mdifferentiable_const, Filter.const_boundedAtFilter _ c⟩

private lemma one : NiceQ (1 : ℍ → ℂ) := const 1

private lemma zero : NiceQ (0 : ℍ → ℂ) := const 0

private lemma smul (c : ℂ) (hf : NiceQ f) : NiceQ (c • f) := by
  have h : c • f = (fun _ => c) * f := by ext τ; simp
  rw [h]; exact (const c).mul hf

private lemma neg (hf : NiceQ f) : NiceQ (-f) := by
  have h : -f = (-1 : ℂ) • f := by ext τ; simp
  rw [h]; exact hf.smul _

private lemma sub (hf : NiceQ f) (hg : NiceQ g) : NiceQ (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

private lemma pow (hf : NiceQ f) (n : ℕ) : NiceQ (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

private lemma sum {ι : Type*} (s : Finset ι) {F : ι → ℍ → ℂ} (hF : ∀ i ∈ s, NiceQ (F i)) :
    NiceQ (∑ i ∈ s, F i) :=
  Finset.sum_induction _ NiceQ (fun _ _ h1 h2 => h1.add h2) zero hF

private lemma prod {ι : Type*} (s : Finset ι) {F : ι → ℍ → ℂ} (hF : ∀ i ∈ s, NiceQ (F i)) :
    NiceQ (∏ i ∈ s, F i) :=
  Finset.prod_induction _ NiceQ (fun _ _ h1 h2 => h1.mul h2) one hF

private lemma qExp_mul (hf : NiceQ f) (hg : NiceQ g) :
    qExpansion 1 (f * g) = qExpansion 1 f * qExpansion 1 g :=
  qExpansion_mul hf.analytic hg.analytic

private lemma qExp_add (hf : NiceQ f) (hg : NiceQ g) :
    qExpansion 1 (f + g) = qExpansion 1 f + qExpansion 1 g :=
  qExpansion_add hf.analytic hg.analytic

private lemma qExp_sub (hf : NiceQ f) (hg : NiceQ g) :
    qExpansion 1 (f - g) = qExpansion 1 f - qExpansion 1 g :=
  qExpansion_sub hf.analytic hg.analytic

private lemma qExp_smul (c : ℂ) (hf : NiceQ f) :
    qExpansion 1 (c • f) = PowerSeries.C c * qExpansion 1 f := by
  rw [qExpansion_smul hf.analytic, PowerSeries.smul_eq_C_mul]

private lemma qExp_const (c : ℂ) : qExpansion 1 (fun _ : ℍ => c) = PowerSeries.C c := by
  have h : (fun _ : ℍ => c) = c • (1 : ℍ → ℂ) := by ext τ; simp
  rw [h, qExp_smul c one, qExpansion_one, mul_one]

private lemma qExp_pow (hf : NiceQ f) (n : ℕ) : qExpansion 1 (f ^ n) = qExpansion 1 f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, qExpansion_one]
  | succ n ih => rw [pow_succ, pow_succ, qExp_mul (hf.pow n) hf, ih]

private lemma qExp_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) {F : ι → ℍ → ℂ}
    (hF : ∀ i ∈ s, NiceQ (F i)) :
    qExpansion 1 (∑ i ∈ s, F i) = ∑ i ∈ s, qExpansion 1 (F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using qExpansion_zero 1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      qExp_add (hF a (Finset.mem_insert_self a s))
        (sum s fun i hi => hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

private lemma qExp_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) {F : ι → ℍ → ℂ}
    (hF : ∀ i ∈ s, NiceQ (F i)) :
    qExpansion 1 (∏ i ∈ s, F i) = ∏ i ∈ s, qExpansion 1 (F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using qExpansion_one 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      qExp_mul (hF a (Finset.mem_insert_self a s))
        (prod s fun i hi => hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

end NiceQ

/-- A holomorphic function with an everywhere-convergent `q`-expansion is `NiceQ`, and its
`q`-expansion is the given one. -/
private lemma niceQ_of_hasSum {f : ℍ → ℂ} {c : ℕ → ℂ} (hf : MDiff f)
    (hs : ∀ τ : ℍ, HasSum (fun m => c m • Periodic.qParam 1 τ ^ m) (f τ)) :
    NiceQ f ∧ qExpansion 1 f = PowerSeries.mk c := by
  have hper : Periodic (f ∘ ofComplex) 1 := by
    intro z
    by_cases hz : 0 < z.im
    · have hz1 : 0 < (z + 1).im := by simpa using hz
      simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz1]
      have e : Periodic.qParam 1 ((⟨z + 1, hz1⟩ : ℍ) : ℂ) =
          Periodic.qParam 1 ((⟨z, hz⟩ : ℍ) : ℂ) := by
        exact qParam_add_one z
      have h1 := hs ⟨z + 1, hz1⟩
      rw [e] at h1
      exact h1.unique (hs ⟨z, hz⟩)
    · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
      simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hz),
        ofComplex_apply_of_im_nonpos (not_lt.mp hz1)]
  have hN : NiceQ f := ⟨hper, hf, isBoundedAtImInfty_of_hasSum_qExpansion one_pos hs⟩
  refine ⟨hN, ?_⟩
  ext m
  rw [PowerSeries.coeff_mk]
  exact (qExpansion_coeff_unique_fun hN.analytic hs m).symm

/-- Composition of a function holomorphic on the unit disc with `q = e^{2πiτ}`. -/
private lemma niceQ_comp_qParam {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) :
    NiceQ (fun τ : ℍ => F (Periodic.qParam 1 τ)) ∧
      ∀ m, (qExpansion 1 (fun τ : ℍ => F (Periodic.qParam 1 τ))).coeff m =
        (m.factorial : ℂ)⁻¹ * iteratedDeriv m F 0 := by
  set f : ℍ → ℂ := fun τ => F (Periodic.qParam 1 τ) with hfdef
  have hper : Periodic (f ∘ ofComplex) 1 := by
    intro z
    by_cases hz : 0 < z.im
    · have hz1 : 0 < (z + 1).im := by simpa using hz
      simp only [hfdef, Function.comp_apply, ofComplex_apply_of_im_pos hz,
        ofComplex_apply_of_im_pos hz1, UpperHalfPlane.coe_mk, qParam_add_one]
    · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
      simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hz),
        ofComplex_apply_of_im_nonpos (not_lt.mp hz1)]
  have hmaps : Set.MapsTo (Periodic.qParam 1) upperHalfPlaneSet (Metric.ball 0 1) :=
    fun z hz => mem_ball_zero_iff.mpr (Periodic.norm_qParam_lt_one one_pos hz)
  have hmd : MDiff f := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine (hF.comp (Periodic.differentiable_qParam.differentiableOn) hmaps).congr fun z hz => ?_
    simp [hfdef, Function.comp_apply, ofComplex_apply_of_im_pos hz]
  have hcont : ContinuousAt F 0 :=
    hF.continuousOn.continuousAt (Metric.ball_mem_nhds (0 : ℂ) one_pos)
  have hbdd : IsBoundedAtImInfty f :=
    (hcont.tendsto.comp (UpperHalfPlane.qParam_tendsto_atImInfty one_pos)).isBigO_one ℝ
  have hN : NiceQ f := ⟨hper, hmd, hbdd⟩
  refine ⟨hN, fun m => ?_⟩
  have hev : cuspFunction 1 f =ᶠ[𝓝 (0 : ℂ)] F := by
    refine (hN.analytic.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hcont).mp ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hq0 hq
    have him := Periodic.im_invQParam_pos_of_norm_lt_one one_pos
      (by simpa [dist_zero_right] using hq) hq0
    simp only [cuspFunction, Periodic.cuspFunction_eq_of_nonzero 1 _ hq0, Function.comp_apply,
      ofComplex_apply_of_im_pos him, hfdef, UpperHalfPlane.coe_mk,
      Periodic.qParam_right_inv one_ne_zero hq0]
  rw [qExpansion_coeff, hev.iteratedDeriv_eq]

/-- Affine maps `τ ↦ a τ + b` of the upper half-plane (`a > 0`, `b` real). -/
private def affH (a : ℝ) (ha : 0 < a) (b : ℝ) (τ : ℍ) : ℍ :=
  ⟨(a : ℂ) * τ + b, by simpa using mul_pos ha τ.im_pos⟩

@[simp]
private lemma coe_affH (a : ℝ) (ha : 0 < a) (b : ℝ) (τ : ℍ) :
    (affH a ha b τ : ℂ) = (a : ℂ) * τ + b := rfl

private lemma mdiff_comp_affH {f : ℍ → ℂ} (hf : MDiff f) (a : ℝ) (ha : 0 < a) (b : ℝ) :
    MDiff (fun τ : ℍ => f (affH a ha b τ)) := by
  rw [UpperHalfPlane.mdifferentiable_iff] at hf ⊢
  have h2 : DifferentiableOn ℂ (fun z : ℂ => (a : ℂ) * z + b) upperHalfPlaneSet := by fun_prop
  have hmaps : Set.MapsTo (fun z : ℂ => (a : ℂ) * z + b) upperHalfPlaneSet upperHalfPlaneSet :=
    fun z hz => by
      change 0 < ((a : ℂ) * z + b).im
      have : 0 < z.im := hz
      simpa using mul_pos ha this
  refine (hf.comp h2 hmaps).congr fun z hz => ?_
  have hz2 : 0 < ((a : ℂ) * z + b).im := hmaps hz
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz2]
  rfl

/-- Scaling `τ ↦ n τ`. -/
private noncomputable def smulN (n : ℕ) [NeZero n] (τ : ℍ) : ℍ :=
  affH n (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)) 0 τ

@[simp]
private lemma coe_smulN (n : ℕ) [NeZero n] (τ : ℍ) : (smulN n τ : ℂ) = (n : ℂ) * τ := by
  simp [smulN]

private lemma qParam_smulN (n : ℕ) [NeZero n] (τ : ℍ) :
    Periodic.qParam 1 (smulN n τ : ℂ) = Periodic.qParam 1 τ ^ n := by
  rw [coe_smulN, qParam_one_eq_cexp, qParam_one_eq_cexp, ← Complex.exp_nat_mul]
  congr 1; ring

private lemma NiceQ.comp_smulN {f : ℍ → ℂ} (hf : NiceQ f) (n : ℕ) [NeZero n] :
    NiceQ (fun τ => f (smulN n τ)) ∧
      qExpansion 1 (fun τ => f (smulN n τ)) =
        PowerSeries.expand n (NeZero.ne n) (qExpansion 1 f) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hmd : MDiff (fun τ => f (smulN n τ)) := mdiff_comp_affH hf.mdiff _ _ 0
  have hs : ∀ τ : ℍ, HasSum (fun m => ((PowerSeries.expand n (NeZero.ne n) (qExpansion 1 f)).coeff m) •
      Periodic.qParam 1 τ ^ m) (f (smulN n τ)) := by
    intro τ
    have h0 := hasSum_qExpansion one_pos hf.per hf.mdiff hf.bdd (smulN n τ)
    rw [qParam_smulN] at h0
    have hinj : Function.Injective (fun k : ℕ => n * k) := fun a b h => by
      simpa [hn.ne'] using h
    rw [← hasSum_extend_zero hinj] at h0
    convert h0 using 1
    ext m
    rw [PowerSeries.coeff_expand]
    split_ifs with hdvd
    · obtain ⟨k, rfl⟩ := hdvd
      rw [hinj.extend_apply, Nat.mul_div_cancel_left _ hn, ← pow_mul]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨k, rfl⟩; exact hdvd ⟨k, rfl⟩)]
      simp
  obtain ⟨hN, hq⟩ := niceQ_of_hasSum hmd hs
  refine ⟨hN, ?_⟩
  rw [hq]
  ext m; simp

/-- The shifts `τ ↦ (τ + j)/p`. -/
private noncomputable def shiftH (p : ℕ) [NeZero p] (j : ℕ) (τ : ℍ) : ℍ :=
  affH (1 / p) (by
    have : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
    positivity) (j / p) τ

@[simp]
private lemma coe_shiftH (p : ℕ) [NeZero p] (j : ℕ) (τ : ℍ) :
    (shiftH p j τ : ℂ) = ((τ : ℂ) + j) / p := by
  simp [shiftH]
  ring

private lemma smulN_shiftH (p : ℕ) [NeZero p] (j : ℕ) (τ : ℍ) :
    (smulN p (shiftH p j τ) : ℂ) = (τ : ℂ) + j := by
  have : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [coe_smulN, coe_shiftH]; field_simp

/-- `∑_{j < p} F((τ + j)/p)`. -/
private noncomputable def shiftSum (p : ℕ) [NeZero p] (F : ℍ → ℂ) (τ : ℍ) : ℂ :=
  ∑ j ∈ Finset.range p, F (shiftH p j τ)

private lemma sum_qParam_shift_pow (p : ℕ) [NeZero p] (hp : p.Prime) (τ : ℍ) (n : ℕ) :
    ∑ j ∈ Finset.range p, Periodic.qParam 1 (shiftH p j τ : ℂ) ^ n =
      if p ∣ n then (p : ℂ) * Periodic.qParam 1 τ ^ (n / p) else 0 := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set ζ : ℂ := Complex.exp (2 * π * I / p) with hζ
  have hterm (j : ℕ) : Periodic.qParam 1 (shiftH p j τ : ℂ) ^ n =
      Complex.exp (2 * π * I * τ * n / p) * (ζ ^ n) ^ j := by
    rw [coe_shiftH, qParam_one_eq_cexp, ← Complex.exp_nat_mul, hζ, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; field_simp
  simp only [hterm, ← Finset.mul_sum]
  have hprim : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have h1 : ζ ^ (p * k) = 1 := by rw [pow_mul, hprim.pow_eq_one, one_pow]
    rw [h1]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [Nat.mul_div_cancel_left _ hp.pos, qParam_one_eq_cexp, ← Complex.exp_nat_mul, mul_comm]
    congr 2; push_cast; field_simp
  · have hcop : Nat.Coprime n p := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hdvd))
    have hprim' : IsPrimitiveRoot (ζ ^ n) p := hprim.pow_of_coprime n hcop
    rw [hprim'.geom_sum_eq_zero hp.one_lt, mul_zero]

private lemma NiceQ.shift_sum {F : ℍ → ℂ} (hF : NiceQ F) (p : ℕ) [NeZero p] (hp : p.Prime) :
    NiceQ (OMA.Q20M.shiftSum p F) ∧
      qExpansion 1 (OMA.Q20M.shiftSum p F) =
        PowerSeries.mk fun m => (p : ℂ) * (qExpansion 1 F).coeff (p * m) := by
  have hmd : MDiff (OMA.Q20M.shiftSum p F) := by
    have : OMA.Q20M.shiftSum p F = ∑ j ∈ Finset.range p, fun τ => F (shiftH p j τ) := by
      ext τ; simp [shiftSum, Finset.sum_apply]
    rw [this]
    exact Finset.sum_induction _ (fun f : ℍ → ℂ => MDiff f) (fun f g hf hg => hf.add hg)
      mdifferentiable_const (fun j _ => mdiff_comp_affH hF.mdiff _ _ _)
  have hs : ∀ τ : ℍ, HasSum (fun m => ((p : ℂ) * (qExpansion 1 F).coeff (p * m)) •
      Periodic.qParam 1 τ ^ m) (OMA.Q20M.shiftSum p F τ) := by
    intro τ
    have h0 : HasSum (fun n => ∑ j ∈ Finset.range p,
        (qExpansion 1 F).coeff n • Periodic.qParam 1 (shiftH p j τ : ℂ) ^ n) (OMA.Q20M.shiftSum p F τ) :=
      hasSum_sum fun j _ => hasSum_qExpansion one_pos hF.per hF.mdiff hF.bdd (shiftH p j τ)
    simp only [smul_eq_mul, ← Finset.mul_sum, sum_qParam_shift_pow p hp τ] at h0
    have hinj : Function.Injective (fun k : ℕ => p * k) := fun a b h => by
      simpa [hp.ne_zero] using h
    rw [← hasSum_extend_zero hinj]
    convert h0 using 1
    ext n
    split_ifs with hdvd
    · obtain ⟨k, rfl⟩ := hdvd
      rw [hinj.extend_apply, Nat.mul_div_cancel_left _ hp.pos, smul_eq_mul]
      ring
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨k, rfl⟩; exact hdvd ⟨k, rfl⟩)]
      simp
  exact niceQ_of_hasSum hmd hs

/-- The power `q^k` of the uniformizer. -/
private lemma niceQ_qParam_pow (k : ℕ) :
    NiceQ (fun τ : ℍ => Periodic.qParam 1 τ ^ k) ∧
      qExpansion 1 (fun τ : ℍ => Periodic.qParam 1 τ ^ k) = PowerSeries.X ^ k := by
  have hmd : MDiff (fun τ : ℍ => Periodic.qParam 1 τ ^ k) := by
    have h := (niceQ_comp_qParam (F := fun q : ℂ => q ^ k) (by fun_prop)).1.mdiff
    exact h
  have hs : ∀ τ : ℍ, HasSum (fun m => (if m = k then (1 : ℂ) else 0) • Periodic.qParam 1 τ ^ m)
      (Periodic.qParam 1 τ ^ k) := by
    intro τ
    convert hasSum_ite_eq k (Periodic.qParam 1 (τ : ℂ) ^ k) using 1
    ext m
    split_ifs with h <;> simp [h]
  obtain ⟨hN, hq⟩ := niceQ_of_hasSum hmd hs
  refine ⟨hN, ?_⟩
  rw [hq]
  ext m
  simp [PowerSeries.coeff_X_pow]

/-- Integral `q`-expansions. -/
private def HasIntQ (f : ℍ → ℂ) (F : PowerSeries ℤ) : Prop :=
  NiceQ f ∧ qExpansion 1 f = F.map (Int.castRingHom ℂ)

namespace HasIntQ

variable {f g : ℍ → ℂ} {F G : PowerSeries ℤ}

private lemma mul (hf : HasIntQ f F) (hg : HasIntQ g G) : HasIntQ (f * g) (F * G) :=
  ⟨hf.1.mul hg.1, by rw [hf.1.qExp_mul hg.1, hf.2, hg.2, map_mul]⟩

private lemma add (hf : HasIntQ f F) (hg : HasIntQ g G) : HasIntQ (f + g) (F + G) :=
  ⟨hf.1.add hg.1, by rw [hf.1.qExp_add hg.1, hf.2, hg.2, map_add]⟩

private lemma sub (hf : HasIntQ f F) (hg : HasIntQ g G) : HasIntQ (f - g) (F - G) :=
  ⟨hf.1.sub hg.1, by rw [hf.1.qExp_sub hg.1, hf.2, hg.2, map_sub]⟩

private lemma const (c : ℤ) : HasIntQ (fun _ => (c : ℂ)) (PowerSeries.C c) :=
  ⟨NiceQ.const _, by rw [NiceQ.qExp_const, PowerSeries.map_C]; rfl⟩

private lemma one : HasIntQ 1 1 := ⟨NiceQ.one, by rw [qExpansion_one, map_one]⟩

private lemma zsmul (c : ℤ) (hf : HasIntQ f F) : HasIntQ ((c : ℂ) • f) (PowerSeries.C c * F) :=
  ⟨hf.1.smul _, by rw [NiceQ.qExp_smul _ hf.1, hf.2, map_mul, PowerSeries.map_C]; rfl⟩

private lemma pow (hf : HasIntQ f F) (n : ℕ) : HasIntQ (f ^ n) (F ^ n) :=
  ⟨hf.1.pow n, by rw [hf.1.qExp_pow n, hf.2, map_pow]⟩

private lemma sum {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → ℍ → ℂ} {F : ι → PowerSeries ℤ}
    (hf : ∀ i ∈ s, HasIntQ (f i) (F i)) : HasIntQ (∑ i ∈ s, f i) (∑ i ∈ s, F i) :=
  ⟨NiceQ.sum s fun i hi => (hf i hi).1, by
    rw [NiceQ.qExp_sum s fun i hi => (hf i hi).1, map_sum]
    exact Finset.sum_congr rfl fun i hi => (hf i hi).2⟩

private lemma prod {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → ℍ → ℂ} {F : ι → PowerSeries ℤ}
    (hf : ∀ i ∈ s, HasIntQ (f i) (F i)) : HasIntQ (∏ i ∈ s, f i) (∏ i ∈ s, F i) :=
  ⟨NiceQ.prod s fun i hi => (hf i hi).1, by
    rw [NiceQ.qExp_prod s fun i hi => (hf i hi).1, map_prod]
    exact Finset.prod_congr rfl fun i hi => (hf i hi).2⟩

private lemma congr_fun (hf : HasIntQ f F) (h : f = g) : HasIntQ g F := h ▸ hf

private lemma comp_smulN (hf : HasIntQ f F) (n : ℕ) [NeZero n] :
    HasIntQ (fun τ => f (smulN n τ)) (PowerSeries.expand n (NeZero.ne n) F) := by
  obtain ⟨hN, hq⟩ := hf.1.comp_smulN n
  exact ⟨hN, by rw [hq, hf.2, PowerSeries.map_expand]⟩

private lemma shift_sum (hf : HasIntQ f F) (p : ℕ) [NeZero p] (hp : p.Prime) :
    HasIntQ (OMA.Q20M.shiftSum p f) (PowerSeries.mk fun m => (p : ℤ) * F.coeff (p * m)) := by
  obtain ⟨hN, hq⟩ := hf.1.shift_sum p hp
  refine ⟨hN, ?_⟩
  rw [hq, hf.2]
  ext m
  simp

private lemma qParam_pow (k : ℕ) :
    HasIntQ (fun τ : ℍ => Periodic.qParam 1 τ ^ k) (PowerSeries.X ^ k) :=
  ⟨(niceQ_qParam_pow k).1, by rw [(niceQ_qParam_pow k).2, map_pow, PowerSeries.map_X]⟩

private lemma unique (hf : HasIntQ f F) (hg : HasIntQ f G) : F = G := by
  apply int_map_inj
  rw [← hf.2, ← hg.2]

end HasIntQ

private lemma IsBoundedAtImInfty.comp_affH {f : ℍ → ℂ} (hf : IsBoundedAtImInfty f) (a : ℝ) (ha : 0 < a)
    (b : ℝ) : IsBoundedAtImInfty (fun τ => f (affH a ha b τ)) := by
  have ht : Tendsto (affH a ha b) atImInfty atImInfty := by
    refine tendsto_comap_iff.mpr ?_
    have h1 : Tendsto (fun τ : ℍ => a * τ.im) atImInfty atTop :=
      Tendsto.const_mul_atTop ha tendsto_comap
    refine h1.congr fun τ => ?_
    change a * τ.im = ((a : ℂ) * τ + b).im
    simp
  exact hf.comp_tendsto ht


end Infra


section E4Delta
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup EisensteinSeries
open scoped Real Topology Manifold MatrixGroups ModularForm

lemma niceQ_E4 : NiceQ (E₄ : ℍ → ℂ) :=
  ⟨SlashInvariantFormClass.periodic_comp_ofComplex (f := E₄) one_mem_strictPeriods_SL,
    ModularFormClass.holo E₄, ModularFormClass.bdd_at_infty E₄⟩

noncomputable def E4ser : PowerSeries ℤ := PowerSeries.mk e4Coeff

lemma hasIntQ_E4 : HasIntQ (E₄ : ℍ → ℂ) E4ser := by
  refine ⟨niceQ_E4, ?_⟩
  ext m
  rw [E4_qExpansion_coeff, E4ser, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  rfl

end E4Delta


section DeltaQ
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup EisensteinSeries
open scoped Real Topology Manifold MatrixGroups ModularForm

/-- `∏ (1 - x^{n+1})^24`. -/
noncomputable def F1 (x : ℂ) : ℂ := ∏' n : ℕ, (1 - (x ^ 1) ^ (n + 1)) ^ 24

lemma F1_differentiableOn : DifferentiableOn ℂ F1 (Metric.ball 0 1) := by
  have h := ModularForm.differentiableOn_tprod_one_sub_pow_pow 24
  refine h.congr fun x _ => ?_
  simp [F1]

/-- Integer coefficients of `∏ (1 - X^{n+1})^24`. -/
noncomputable def P24 : PowerSeries ℤ := PowerSeries.mk fun m =>
  ((∏ n ∈ Finset.range (m + 1), (1 - Polynomial.X ^ (1 * (n + 1))) ^ 24 : Polynomial ℤ)).coeff m

lemma hasIntQ_F1 : HasIntQ (fun τ : ℍ => F1 (Periodic.qParam 1 τ)) P24 := by
  obtain ⟨hN, hc⟩ := niceQ_comp_qParam F1_differentiableOn
  refine ⟨hN, ?_⟩
  ext m
  rw [PowerSeries.coeff_map, Int.coe_castRingHom]
  refine (hc m).trans ?_
  rw [P24, PowerSeries.coeff_mk]
  exact tprod_one_sub_pow_taylor_int 1 24 (by norm_num) m

/-- The integral `q`-expansion of `Δ`. -/
noncomputable def Dser : PowerSeries ℤ := PowerSeries.X * P24

lemma discriminant_eq_F1 (τ : ℍ) :
    ModularForm.discriminant τ = Periodic.qParam 1 (τ : ℂ) ^ 1 * F1 (Periodic.qParam 1 τ) := by
  rw [ModularForm.discriminant_eq_q_prod, pow_one]
  refine congrArg (Periodic.qParam 1 (τ : ℂ) * ·) ?_
  show _ = ∏' n : ℕ, (1 - (Periodic.qParam 1 (τ : ℂ) ^ 1) ^ (n + 1)) ^ 24
  refine tprod_congr fun n => ?_
  rw [ModularForm.eta_q_eq_pow, pow_one, qParam_one_eq_cexp]

lemma hasIntQ_Delta : HasIntQ (ModularForm.discriminant : ℍ → ℂ) Dser := by
  have h := (HasIntQ.qParam_pow 1).mul hasIntQ_F1
  have hD : Dser = PowerSeries.X ^ 1 * P24 := by rw [pow_one]; rfl
  have hfun : (ModularForm.discriminant : ℍ → ℂ) =
      (fun τ : ℍ => Periodic.qParam 1 (τ : ℂ) ^ 1) * (fun τ : ℍ => F1 (Periodic.qParam 1 τ)) := by
    funext τ; exact discriminant_eq_F1 τ
  rw [hD, hfun]; exact h

end DeltaQ


section Mod2
open PowerSeries
open scoped Classical

lemma coeff_mul_eq_of_le' {R : Type*} [Semiring R] {f f' g g' : PowerSeries R} {d : ℕ}
    (hf : ∀ m ≤ d, f.coeff m = f'.coeff m) (hg : ∀ m ≤ d, g.coeff m = g'.coeff m) :
    (f * g).coeff d = (f' * g').coeff d := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

lemma coeff_pow_eq_of_le {R : Type*} [CommSemiring R] {f f' : PowerSeries R} {d : ℕ}
    (hf : ∀ m ≤ d, f.coeff m = f'.coeff m) (n : ℕ) : ∀ m ≤ d, (f ^ n).coeff m = (f' ^ n).coeff m := by
  induction n with
  | zero => intro m _; simp
  | succ n ih =>
    intro m hm
    rw [pow_succ, pow_succ]
    exact coeff_mul_eq_of_le' (fun j hj => ih j (by omega)) (fun j hj => hf j (by omega))

lemma binary_power' (series : PowerSeries (ZMod 2)) (exponent : ℕ) :
    series ^ (2 ^ exponent) = PowerSeries.expand (2 ^ exponent) (by positivity) series := by
  have same : iterateFrobenius (ZMod 2) 2 exponent = RingHom.id (ZMod 2) := Subsingleton.elim _ _
  have power := MvPowerSeries.map_iterateFrobenius_expand 2 (by decide) series exponent
  rw [same, MvPowerSeries.map_id] at power
  exact power.symm

lemma triangular_iff' (degree : ℕ) :
    (∃ root : ℕ, degree + 1 = (2 * root + 1) ^ 2) ↔
    8 ∣ degree ∧ ∃ root : ℕ, 2 * (degree / 8) = root * (root + 1) := by
  constructor
  · rintro ⟨root, square⟩
    obtain ⟨half, twice⟩ := Nat.two_dvd_mul_add_one root
    have shape : degree = 8 * half := by nlinarith [square, twice]
    subst degree
    exact ⟨dvd_mul_right _ _, root, by simpa using twice.symm⟩
  · rintro ⟨⟨half, rfl⟩, root, triangle⟩
    simp at triangle
    exact ⟨root, by nlinarith [triangle]⟩

lemma delta_coeff' (degree : ℕ) :
    PowerSeries.coeff degree (PowerSeries.X * PowerSeries.pentagonalSeries (ZMod 2) ^ 24) =
      if ∃ root : ℕ, degree = (2 * root + 1) ^ 2 then 1 else 0 := by
  have jacobi := OMA.Q20Jacobi.jacobi_cube_mod_two
  let euler := PowerSeries.pentagonalSeries (ZMod 2)
  have expanded : euler ^ 24 = PowerSeries.expand 8 (by decide) (euler ^ 3) := by
    calc
      euler ^ 24 = (euler ^ 3) ^ (2 ^ 3) := by rw [← pow_mul]; norm_num
      _ = _ := binary_power' _ 3
  change PowerSeries.coeff degree (PowerSeries.X * euler ^ 24) = _
  rw [expanded]
  cases degree with
  | zero =>
    have absent : ¬ ∃ root : ℕ, 0 = (2 * root + 1) ^ 2 := by
      rintro ⟨root, same⟩
      have positive : 0 < (2 * root + 1) ^ 2 := by positivity
      omega
    simp [PowerSeries.coeff_zero_eq_constantCoeff, absent]
  | succ degree =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand]
    change (if 8 ∣ degree then PowerSeries.coeff (degree / 8)
      (PowerSeries.pentagonalSeries (ZMod 2) ^ 3) else 0) = _
    rw [jacobi]
    by_cases square : ∃ root : ℕ, degree + 1 = (2 * root + 1) ^ 2
    · obtain ⟨divisible, triangle⟩ := (triangular_iff' degree).mp square
      simp [divisible, triangle, square]
    · have incompatible := (triangular_iff' degree).not.mp square
      by_cases divisible : 8 ∣ degree
      · have triangle : ¬ ∃ root : ℕ, 2 * (degree / 8) = root * (root + 1) :=
          fun witness => incompatible ⟨divisible, witness⟩
        rw [if_pos divisible, if_neg triangle, if_neg square]
      · simp [divisible, square]

/-- The odd-square series. -/
noncomputable def Jser : PowerSeries (ZMod 2) := by
  classical exact PowerSeries.mk fun n => if ∃ root : ℕ, n = (2 * root + 1) ^ 2 then 1 else 0

lemma P24_mod2 : P24.map (Int.castRingHom (ZMod 2)) = PowerSeries.pentagonalSeries (ZMod 2) ^ 24 := by
  ext m
  set K := m + 1
  have hpoly : ((((∏ n ∈ Finset.range K, (1 - Polynomial.X ^ (1 * (n + 1))) ^ 24 : Polynomial ℤ)).map
      (Int.castRingHom (ZMod 2)) : Polynomial (ZMod 2)) : PowerSeries (ZMod 2)) =
      (∏ i ∈ Finset.range K, (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (i + 1))) ^ 24 := by
    rw [Polynomial.map_prod, ← Finset.prod_pow]
    have := map_prod (Polynomial.coeToPowerSeries.ringHom (R := ZMod 2))
      (fun n => Polynomial.map (Int.castRingHom (ZMod 2)) ((1 - Polynomial.X ^ (1 * (n + 1))) ^ 24))
      (Finset.range K)
    simp only [Polynomial.coeToPowerSeries.ringHom_apply] at this
    rw [this]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp
  rw [PowerSeries.coeff_map, P24, PowerSeries.coeff_mk]
  have h1 : (Int.castRingHom (ZMod 2))
      (((∏ n ∈ Finset.range K, (1 - Polynomial.X ^ (1 * (n + 1))) ^ 24 : Polynomial ℤ)).coeff m) =
      ((((∏ n ∈ Finset.range K, (1 - Polynomial.X ^ (1 * (n + 1))) ^ 24 : Polynomial ℤ)).map
      (Int.castRingHom (ZMod 2)) : Polynomial (ZMod 2)) : PowerSeries (ZMod 2)).coeff m := by
    rw [Polynomial.coeff_coe, Polynomial.coeff_map]
  rw [h1, hpoly]
  exact (coeff_pow_eq_of_le (fun j hj => (OMA.Q20Jacobi.pentagonal_coeff_eq_prod j K (by omega)).symm)
    24 m le_rfl)

lemma Dser_mod2 : Dser.map (Int.castRingHom (ZMod 2)) = Jser := by
  ext n
  rw [Dser, map_mul, PowerSeries.map_X, P24_mod2, delta_coeff', Jser, PowerSeries.coeff_mk]

lemma E4ser_mod2 : E4ser.map (Int.castRingHom (ZMod 2)) = 1 := by
  ext m
  rw [PowerSeries.coeff_map, E4ser, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  unfold e4Coeff
  split_ifs with h
  · simp
  · simp only [eq_intCast, Int.cast_mul]
    have : ((240 : ℤ) : ZMod 2) = 0 := by decide
    rw [this, zero_mul]

end Mod2


section Sturm
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm

lemma hasSum_div_pow {c : ℕ → ℂ} {x s : ℂ} (hx : x ≠ 0) (N : ℕ) (hc : ∀ n < N, c n = 0)
    (h : HasSum (fun n => c n * x ^ n) s) : HasSum (fun n => c (n + N) * x ^ n) (s / x ^ N) := by
  have h1 := (hasSum_nat_add_iff' N).mpr h
  have hfin : ∑ i ∈ Finset.range N, c i * x ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hc i (Finset.mem_range.mp hi), zero_mul]
  rw [hfin, sub_zero] at h1
  have h2 := h1.div_const (x ^ N)
  have he : (fun n => c (n + N) * x ^ n) = fun i => c (i + N) * x ^ (i + N) / x ^ N := by
    funext n; rw [pow_add]; field_simp
  rw [he]; exact h2

/-- Pointwise form of a weight-`w` slash invariance. -/
lemma smul_eq_of_slash {f : ℍ → ℂ} {w : ℕ} (γ : SL(2, ℤ)) (h : f ∣[(w : ℤ)] γ = f) (τ : ℍ) :
    f (γ • τ) = denom (mapGL ℝ γ) τ ^ w * f τ := by
  have h1 := congrFun h τ
  rw [ModularForm.SL_slash_apply] at h1
  have hd : denom (mapGL ℝ γ) τ ≠ 0 := denom_ne_zero _ τ
  rw [zpow_neg, zpow_natCast] at h1
  field_simp at h1
  exact h1

lemma Delta_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    ModularForm.discriminant (γ • τ) = denom (mapGL ℝ γ) τ ^ 12 * ModularForm.discriminant τ := by
  have h := SlashInvariantFormClass.slash_action_eq CuspForm.discriminant (mapGL ℝ γ) ⟨γ, rfl⟩
  have h2 : (CuspForm.discriminant : ℍ → ℂ) ∣[((12 : ℕ) : ℤ)] γ = CuspForm.discriminant := h
  exact smul_eq_of_slash γ h2 τ

/-- Level-one Sturm bound: a weight-`12k` level-one form with vanishing `q`-coefficients up to
`q^k` is zero. -/
lemma sturm (k : ℕ) {f : ℍ → ℂ} (hslash : ∀ γ : SL(2, ℤ), f ∣[((12 * k : ℕ) : ℤ)] γ = f)
    (hN : NiceQ f) (hc : ∀ m ≤ k, (qExpansion 1 f).coeff m = 0) : f = 0 := by
  have hD0 : ∀ τ, ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero
  set g : ℍ → ℂ := fun τ => f τ / ModularForm.discriminant τ ^ (k + 1) with hg
  -- slash invariance of g in weight -12
  have hgslash : ∀ γ : SL(2, ℤ), g ∣[(-12 : ℤ)] γ = g := by
    intro γ
    ext τ
    rw [ModularForm.SL_slash_apply]
    have hd : denom (mapGL ℝ γ) τ ≠ 0 := denom_ne_zero _ τ
    simp only [hg]
    have e : denom (toGL ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) τ =
        denom (mapGL ℝ γ) τ := rfl
    rw [e, smul_eq_of_slash γ (hslash γ) τ, Delta_smul γ τ]
    rw [neg_neg, show ((12 : ℤ)) = ((12 : ℕ) : ℤ) by rfl, zpow_natCast]
    have := hD0 τ
    field_simp
    ring
  -- holomorphy
  have hgmd : MDiff g := by
    have hDmd : MDiff (ModularForm.discriminant : ℍ → ℂ) := (CuspForm.discriminant).holo'
    have hf := hN.mdiff
    rw [UpperHalfPlane.mdifferentiable_iff] at hf hDmd ⊢
    refine (hf.div (hDmd.pow (k + 1)) fun z hz => ?_).congr fun z hz => ?_
    · exact pow_ne_zero _ (hD0 _)
    · rfl
  -- boundedness at infinity
  have hA : IsBoundedAtImInfty (fun τ : ℍ => f τ / Periodic.qParam 1 (τ : ℂ) ^ (k + 1)) := by
    apply isBoundedAtImInfty_of_hasSum_qExpansion
      (c := fun n => (qExpansion 1 f).coeff (n + (k + 1))) one_pos
    intro τ
    have h0 := hasSum_qExpansion one_pos hN.per hN.mdiff hN.bdd τ
    have h1 := hasSum_div_pow (Periodic.qParam_ne_zero (τ : ℂ)) (k + 1)
      (c := fun n => (qExpansion 1 f).coeff n) (fun n hn => hc n (by omega))
      (by simpa [smul_eq_mul] using h0)
    simpa [smul_eq_mul] using h1
  have hB : IsBoundedAtImInfty (fun τ : ℍ => (∏' n : ℕ, (1 - ModularForm.eta_q n τ) ^ 24)⁻¹) := by
    have ht := (ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow).inv₀ one_ne_zero
    rw [inv_one] at ht
    exact ht.isBigO_one ℝ
  have hgb : IsBoundedAtImInfty g := by
    have hBk : ∀ n : ℕ, IsBoundedAtImInfty
        (fun τ : ℍ => (∏' n : ℕ, (1 - ModularForm.eta_q n τ) ^ 24)⁻¹ ^ n) := by
      intro n
      induction n with
      | zero =>
        simp only [pow_zero]
        exact Filter.const_boundedAtFilter _ _
      | succ n ih =>
        have := ih.mul hB
        refine this.congr_left fun τ => ?_
        simp [pow_succ]
    have h := hA.mul (hBk (k + 1))
    refine h.congr_left fun τ => ?_
    simp only [hg, Pi.mul_apply]
    rw [ModularForm.discriminant_eq_q_prod]
    have hq : Periodic.qParam 1 (τ : ℂ) ≠ 0 := Periodic.qParam_ne_zero (τ : ℂ)
    have hP : (∏' n : ℕ, (1 - ModularForm.eta_q n τ) ^ 24) ≠ 0 := by
      intro h0
      apply hD0 τ
      rw [ModularForm.discriminant_eq_q_prod, h0, mul_zero]
    generalize (∏' n : ℕ, (1 - ModularForm.eta_q n τ) ^ 24) = P at hP ⊢
    generalize Periodic.qParam 1 (τ : ℂ) = q at hq ⊢
    rw [mul_pow, div_mul_eq_mul_div, inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  let G : ModularForm 𝒮ℒ (-12) :=
    { toFun := g
      slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ hgslash γ
      holo' := hgmd
      bdd_at_cusps' := fun {c} hc => by
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [hgslash γ]
        exact hgb }
  have hG := ModularFormClass.levelOne_neg_weight_eq_zero (by norm_num : (-12 : ℤ) < 0) G
  ext τ
  have h1 : g τ = 0 := by
    have := congrFun hG τ
    exact this
  simp only [hg] at h1
  rw [div_eq_zero_iff] at h1
  rcases h1 with h1 | h1
  · exact h1
  · exact absurd h1 (pow_ne_zero _ (hD0 τ))

end Sturm


section Phi
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm

/-- `Δ` as a function on `ℂ` (zero off the upper half-plane). -/
noncomputable def Dc (w : ℂ) : ℂ := if hw : 0 < w.im then ModularForm.discriminant ⟨w, hw⟩ else 0

lemma Dc_coe (z : ℍ) : Dc (z : ℂ) = ModularForm.discriminant z := by
  unfold Dc
  split_ifs with h
  · rfl
  · exact absurd z.im_pos h

def mkSL' (a b c d : ℤ) (h : a * d - b * c = 1) : SL(2, ℤ) :=
  ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact h⟩

lemma denom_SL' (A : SL(2, ℤ)) (z : ℍ) :
    denom (mapGL ℝ A) z = ((A 1 0 : ℤ) : ℂ) * z + ((A 1 1 : ℤ) : ℂ) := by
  rw [denom]
  change ((A 1 0 : ℝ) : ℂ) * z + ((A 1 1 : ℝ) : ℂ) = _
  push_cast; rfl

lemma Dc_mob (a b c d : ℤ) (h : a * d - b * c = 1) (w : ℂ) (hw : 0 < w.im) :
    Dc ((a * w + b) / (c * w + d)) = ((c : ℂ) * w + d) ^ 12 * Dc w := by
  have h1 := Delta_smul (mkSL' a b c d h) ⟨w, hw⟩
  have hcoe := UpperHalfPlane.coe_specialLinearGroup_apply (mkSL' a b c d h) ⟨w, hw⟩
  rw [← Dc_coe, ← Dc_coe, hcoe, denom_SL'] at h1
  simpa [mkSL'] using h1

lemma Dc_add_nat (w : ℂ) (hw : 0 < w.im) (m : ℕ) : Dc (w + m) = Dc w := by
  have h := Dc_mob 1 m 0 1 (by ring) w hw
  simpa using h

variable (p : ℕ) [hp : Fact p.Prime]

instance : NeZero p := ⟨hp.out.ne_zero⟩

/-- The `p + 1` translates: `p^12 Δ(pτ)` and `Δ((τ + j)/p)`. -/
noncomputable def phi : Option (ZMod p) → ℍ → ℂ
  | none => fun τ => (p : ℂ) ^ 12 * ModularForm.discriminant (smulN p τ)
  | some j => fun τ => ModularForm.discriminant (shiftH p j.val τ)

lemma phi_none (τ : ℍ) : phi p none τ = (p : ℂ) ^ 12 * Dc (p * τ) := by
  simp only [phi]; rw [← Dc_coe, coe_smulN]

lemma phi_some (j : ZMod p) (τ : ℍ) : phi p (some j) τ = Dc ((τ + j.val) / p) := by
  simp only [phi]; rw [← Dc_coe, coe_shiftH]

lemma p_ne_zero_C : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero

lemma coe_T_smul (τ : ℍ) : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
  rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]; push_cast; ring

lemma coe_S_smul (τ : ℍ) : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
  rw [UpperHalfPlane.modular_S_smul]; ring

/-- The permutation induced by `T`. -/
def sigT : Option (ZMod p) ≃ Option (ZMod p) := Equiv.optionCongr (Equiv.addRight 1)

lemma phi_T (i : Option (ZMod p)) (τ : ℍ) :
    phi p i (ModularGroup.T • τ) = phi p (sigT p i) τ := by
  cases i with
  | none =>
    simp only [sigT, Equiv.optionCongr_apply, Option.map_none]
    rw [phi_none, phi_none, coe_T_smul, mul_add, mul_one]
    have hw : 0 < ((p : ℂ) * τ).im := by
      have : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
      simpa using mul_pos this τ.im_pos
    rw [Dc_add_nat _ hw p]
  | some j =>
    simp only [sigT, Equiv.optionCongr_apply, Option.map_some, Equiv.coe_addRight]
    rw [phi_some, phi_some, coe_T_smul]
    have h1 : (p : ℕ) > 1 := hp.out.one_lt
    haveI : Fact (1 < p) := ⟨h1⟩
    have hval : (j + 1).val = (j.val + 1) % p := by
      rw [ZMod.val_add, ZMod.val_one]
    have hdiv : j.val + 1 = p * ((j.val + 1) / p) + (j + 1).val := by
      rw [hval]; exact (Nat.div_add_mod _ _).symm
    have hw : 0 < (((τ : ℂ) + (j + 1).val) / p).im := by
      have : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
      have h2 : (((τ : ℂ) + (j + 1).val) / p).im = τ.im / p := by
        rw [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]; rfl
      rw [h2]; exact div_pos τ.im_pos this
    have he : ((τ : ℂ) + 1 + j.val) / p = ((τ : ℂ) + (j + 1).val) / p + ((j.val + 1) / p : ℕ) := by
      have hp0 := p_ne_zero_C p
      have hc : ((j.val + 1 : ℕ) : ℂ) = p * (((j.val + 1) / p : ℕ) : ℂ) + ((j + 1).val : ℂ) := by
        exact_mod_cast hdiv
      push_cast at hc
      field_simp
      linear_combination hc
    rw [he, Dc_add_nat _ hw]

/-- The permutation induced by `S`. -/
def sigSf : Option (ZMod p) → Option (ZMod p)
  | none => some 0
  | some j => if j = 0 then none else some (-j⁻¹)

lemma sigSf_invol : Function.Involutive (sigSf p) := by
  intro i
  cases i with
  | none => simp [sigSf]
  | some j =>
    by_cases hj : j = 0
    · simp [sigSf, hj]
    · have h2 : -j⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hj)
      simp [sigSf, hj, h2]

def sigS : Option (ZMod p) ≃ Option (ZMod p) := (sigSf_invol p).toPerm _

lemma phi_S (i : Option (ZMod p)) (τ : ℍ) :
    phi p i (ModularGroup.S • τ) = (τ : ℂ) ^ 12 * phi p (sigS p i) τ := by
  have hp0 := p_ne_zero_C p
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  cases i with
  | none =>
    simp only [sigS, Function.Involutive.coe_toPerm, sigSf]
    rw [phi_none, phi_some, coe_S_smul]
    have hw : 0 < ((τ : ℂ) / p).im := by
      rw [Complex.div_natCast_im]; exact div_pos τ.im_pos hpos
    have h := Dc_mob 0 (-1) 1 0 (by ring) _ hw
    have e1 : ((((0 : ℤ) : ℂ) * ((τ : ℂ) / p) + ((-1 : ℤ) : ℂ)) / (((1 : ℤ) : ℂ) * ((τ : ℂ) / p) + ((0 : ℤ) : ℂ))) =
        (p : ℂ) * (-1 / (τ : ℂ)) := by
      simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, zero_add, one_mul, add_zero]
      field_simp
    rw [e1] at h
    rw [h, ZMod.val_zero, Nat.cast_zero, add_zero]
    simp only [Int.cast_zero, Int.cast_one, one_mul, add_zero, div_pow]
    field_simp
  | some j =>
    by_cases hj : j = 0
    · subst hj
      simp only [sigS, Function.Involutive.coe_toPerm, sigSf, ↓reduceIte]
      rw [phi_some, phi_none, coe_S_smul, ZMod.val_zero, Nat.cast_zero, add_zero]
      have hw : 0 < ((p : ℂ) * τ).im := by simpa using mul_pos hpos τ.im_pos
      have h := Dc_mob 0 (-1) 1 0 (by ring) _ hw
      have e1 : ((((0 : ℤ) : ℂ) * ((p : ℂ) * τ) + ((-1 : ℤ) : ℂ)) / (((1 : ℤ) : ℂ) * ((p : ℂ) * τ) + ((0 : ℤ) : ℂ))) =
          (-1 / (τ : ℂ)) / p := by
        simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, zero_add, one_mul, add_zero]
        field_simp
      rw [e1] at h
      rw [h]
      simp only [Int.cast_one, one_mul, Int.cast_zero, add_zero]
      ring
    · simp only [sigS, Function.Involutive.coe_toPerm, sigSf, if_neg hj]
      rw [phi_some, phi_some, coe_S_smul]
      set j' : ZMod p := -j⁻¹ with hj'
      set a := j.val with ha
      set b := j'.val with hb
      have hdvd : p ∣ a * b + 1 := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        rw [ha, hb, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hj', mul_neg, mul_inv_cancel₀ hj]
        ring
      obtain ⟨m, hm⟩ := hdvd
      have hw : 0 < (((τ : ℂ) + b) / p).im := by
        rw [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
        exact div_pos τ.im_pos hpos
      have hmZ : (a : ℤ) * b + 1 = p * m := by exact_mod_cast hm
      have h := Dc_mob a (-m) p (-b) (by linear_combination (-1 : ℤ) * hmZ) _ hw
      have hmC : (a : ℂ) * b + 1 = p * m := by exact_mod_cast hm
      have e2 : ((p : ℤ) : ℂ) * (((τ : ℂ) + b) / p) + ((-(b : ℤ) : ℤ) : ℂ) = τ := by
        push_cast; field_simp; ring
      have e1 : (((a : ℤ) : ℂ) * (((τ : ℂ) + b) / p) + ((-(m : ℤ) : ℤ) : ℂ)) /
          (((p : ℤ) : ℂ) * (((τ : ℂ) + b) / p) + ((-(b : ℤ) : ℤ) : ℂ)) = (-1 / (τ : ℂ) + a) / p := by
        rw [e2]
        push_cast
        field_simp
        linear_combination hmC
      rw [e1, e2] at h
      rw [h]

end Phi


section Ek
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm

variable (p : ℕ) [hp : Fact p.Prime]

/-- Elementary symmetric functions of the translates. -/
noncomputable def ek (k : ℕ) (τ : ℍ) : ℂ :=
  ∑ t ∈ (Finset.univ : Finset (Option (ZMod p))).powersetCard k, ∏ i ∈ t, phi p i τ

lemma ek_eq_esymm (k : ℕ) (τ : ℍ) :
    ek p k τ = ((Finset.univ : Finset (Option (ZMod p))).val.map (fun i => phi p i τ)).esymm k := by
  rw [Finset.esymm_map_val]; rfl

lemma esymm_perm {ι : Type*} [Fintype ι] (σ : ι ≃ ι) (f : ι → ℂ) (k : ℕ) :
    ((Finset.univ : Finset ι).val.map (fun i => f (σ i))).esymm k =
      ((Finset.univ : Finset ι).val.map f).esymm k := by
  have : (Finset.univ : Finset ι).val.map (fun i => f (σ i)) =
      ((Finset.univ : Finset ι).val.map σ).map f := by rw [Multiset.map_map]; rfl
  rw [this, Multiset.map_univ_val_equiv]

lemma ek_T (k : ℕ) (τ : ℍ) : ek p k (ModularGroup.T • τ) = ek p k τ := by
  rw [ek_eq_esymm, ek_eq_esymm]
  simp_rw [phi_T]
  exact esymm_perm (sigT p) (fun i => phi p i τ) k

lemma ek_S (k : ℕ) (τ : ℍ) : ek p k (ModularGroup.S • τ) = (τ : ℂ) ^ (12 * k) * ek p k τ := by
  unfold ek
  simp_rw [phi_S]
  have h1 : ∀ t ∈ (Finset.univ : Finset (Option (ZMod p))).powersetCard k,
      ∏ i ∈ t, (τ : ℂ) ^ 12 * phi p (sigS p i) τ = (τ : ℂ) ^ (12 * k) * ∏ i ∈ t, phi p (sigS p i) τ := by
    intro t ht
    rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp ht).2, ← pow_mul]
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  congr 1
  have h2 := esymm_perm (sigS p) (fun i => phi p i τ) k
  rw [Finset.esymm_map_val, Finset.esymm_map_val] at h2
  exact h2

lemma slash_of_smul {f : ℍ → ℂ} {w : ℕ} (γ : SL(2, ℤ))
    (h : ∀ τ : ℍ, f (γ • τ) = denom (mapGL ℝ γ) τ ^ w * f τ) : f ∣[(w : ℤ)] γ = f := by
  ext τ
  rw [ModularForm.SL_slash_apply]
  have e : denom (toGL ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) τ =
      denom (mapGL ℝ γ) τ := rfl
  have hd : denom (mapGL ℝ γ) τ ≠ 0 := denom_ne_zero _ τ
  rw [e, h τ, zpow_neg, zpow_natCast]
  field_simp

lemma denom_S' (τ : ℍ) : denom (mapGL ℝ ModularGroup.S) τ = τ := by
  rw [denom_SL']; simp [ModularGroup.S]

lemma denom_T' (τ : ℍ) : denom (mapGL ℝ ModularGroup.T) τ = 1 := by
  rw [denom_SL']; simp [ModularGroup.T]

lemma ek_slash (k : ℕ) : ∀ γ : SL(2, ℤ), ek p k ∣[((12 * k : ℕ) : ℤ)] γ = ek p k := by
  refine SlashInvariantForm.slash_action_generators_SL2Z ?_ ?_
  · exact slash_of_smul _ fun τ => by rw [ek_S, denom_S']
  · exact slash_of_smul _ fun τ => by rw [ek_T, denom_T', one_pow, one_mul]

lemma Delta_mdiff : MDiff (ModularForm.discriminant : ℍ → ℂ) := (CuspForm.discriminant).holo'

lemma Delta_bdd : IsBoundedAtImInfty (ModularForm.discriminant : ℍ → ℂ) := hasIntQ_Delta.1.bdd

lemma phi_good (i : Option (ZMod p)) : MDiff (phi p i) ∧ IsBoundedAtImInfty (phi p i) := by
  cases i with
  | none =>
    refine ⟨?_, ?_⟩
    · exact mdifferentiable_const.mul (mdiff_comp_affH Delta_mdiff _ _ 0)
    · exact (Filter.const_boundedAtFilter _ _).mul (IsBoundedAtImInfty.comp_affH Delta_bdd _ _ 0)
  | some j =>
    exact ⟨mdiff_comp_affH Delta_mdiff _ _ _, IsBoundedAtImInfty.comp_affH Delta_bdd _ _ _⟩

lemma ek_good (k : ℕ) : MDiff (ek p k) ∧ IsBoundedAtImInfty (ek p k) := by
  have he : ek p k = ∑ t ∈ (Finset.univ : Finset (Option (ZMod p))).powersetCard k,
      ∏ i ∈ t, phi p i := by
    ext τ; simp [ek, Finset.sum_apply, Finset.prod_apply]
  rw [he]
  refine Finset.sum_induction _ (fun g : ℍ → ℂ => MDiff g ∧ IsBoundedAtImInfty g)
    (fun f g hf hg => ⟨hf.1.add hg.1, hf.2.add hg.2⟩)
    ⟨mdifferentiable_const, Filter.const_boundedAtFilter _ _⟩ fun t _ => ?_
  exact Finset.prod_induction _ (fun g : ℍ → ℂ => MDiff g ∧ IsBoundedAtImInfty g)
    (fun f g hf hg => ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩)
    ⟨mdifferentiable_const, Filter.const_boundedAtFilter _ _⟩ fun i _ => phi_good p i

lemma ek_niceQ (k : ℕ) : NiceQ (ek p k) := by
  refine ⟨?_, (ek_good p k).1, (ek_good p k).2⟩
  intro z
  by_cases hz : 0 < z.im
  · have hz1 : 0 < (z + 1).im := by simpa using hz
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz1]
    have e : (⟨z + 1, hz1⟩ : ℍ) = ModularGroup.T • (⟨z, hz⟩ : ℍ) := by
      ext; rw [coe_T_smul]
    rw [e, ek_T]
  · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
    simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hz),
      ofComplex_apply_of_im_nonpos (not_lt.mp hz1)]

end Ek


section AQ
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup
open scoped Real Topology Manifold MatrixGroups ModularForm

/-- `q`-expansions with coefficients in a ring `A` mapping to `ℂ`. -/
def HasAQ {A : Type*} [CommRing A] (ev : A →+* ℂ) (f : ℍ → ℂ) (F : PowerSeries A) : Prop :=
  NiceQ f ∧ qExpansion 1 f = F.map ev

namespace HasAQ

variable {A : Type*} [CommRing A] {ev : A →+* ℂ} {f g : ℍ → ℂ} {F G : PowerSeries A}

lemma mul (hf : HasAQ ev f F) (hg : HasAQ ev g G) : HasAQ ev (f * g) (F * G) :=
  ⟨hf.1.mul hg.1, by rw [hf.1.qExp_mul hg.1, hf.2, hg.2, map_mul]⟩

lemma add (hf : HasAQ ev f F) (hg : HasAQ ev g G) : HasAQ ev (f + g) (F + G) :=
  ⟨hf.1.add hg.1, by rw [hf.1.qExp_add hg.1, hf.2, hg.2, map_add]⟩

lemma sub (hf : HasAQ ev f F) (hg : HasAQ ev g G) : HasAQ ev (f - g) (F - G) :=
  ⟨hf.1.sub hg.1, by rw [hf.1.qExp_sub hg.1, hf.2, hg.2, map_sub]⟩

lemma csmul (c : A) (hf : HasAQ ev f F) : HasAQ ev (ev c • f) (PowerSeries.C c * F) :=
  ⟨hf.1.smul _, by rw [NiceQ.qExp_smul _ hf.1, hf.2, map_mul, PowerSeries.map_C]⟩

lemma sum {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → ℍ → ℂ} {F : ι → PowerSeries A}
    (hf : ∀ i ∈ s, HasAQ ev (f i) (F i)) : HasAQ ev (∑ i ∈ s, f i) (∑ i ∈ s, F i) :=
  ⟨NiceQ.sum s fun i hi => (hf i hi).1, by
    rw [NiceQ.qExp_sum s fun i hi => (hf i hi).1, map_sum]
    exact Finset.sum_congr rfl fun i hi => (hf i hi).2⟩

lemma prod {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → ℍ → ℂ} {F : ι → PowerSeries A}
    (hf : ∀ i ∈ s, HasAQ ev (f i) (F i)) : HasAQ ev (∏ i ∈ s, f i) (∏ i ∈ s, F i) :=
  ⟨NiceQ.prod s fun i hi => (hf i hi).1, by
    rw [NiceQ.qExp_prod s fun i hi => (hf i hi).1, map_prod]
    exact Finset.prod_congr rfl fun i hi => (hf i hi).2⟩

lemma of_int (hf : HasIntQ f F') : HasAQ ev f (F'.map (Int.castRingHom A)) := by
  refine ⟨hf.1, ?_⟩
  rw [hf.2]
  ext m
  simp [PowerSeries.coeff_map]

lemma congr_fun (hf : HasAQ ev f F) (h : f = g) : HasAQ ev g F := h ▸ hf

end HasAQ

variable (p : ℕ) [hp : Fact p.Prime]

/-- The primitive `p`-th root of unity. -/
noncomputable def zetaC : ℂ := Complex.exp (2 * π * I / p)

/-- Evaluation `ℤ[z] → ℂ`, `z ↦ ζ_p`. -/
noncomputable def evZ : Polynomial ℤ →+* ℂ := Polynomial.eval₂RingHom (Int.castRingHom ℂ) (zetaC p)

/-- Formal `q`-expansion of `σ ↦ φ_i(pσ)` over `ℤ[z]`. -/
noncomputable def Psi : Option (ZMod p) → PowerSeries (Polynomial ℤ)
  | none => PowerSeries.C ((p : Polynomial ℤ) ^ 12) *
      (PowerSeries.expand (p * p) (by have := hp.out.ne_zero; positivity) Dser).map
        (Int.castRingHom (Polynomial ℤ))
  | some j => PowerSeries.mk fun n => Polynomial.C (Dser.coeff n) * Polynomial.X ^ (j.val * n)

lemma qParam_shift (σ : ℍ) (j n : ℕ) :
    Periodic.qParam 1 ((σ : ℂ) + j / p) ^ n = zetaC p ^ (j * n) * Periodic.qParam 1 (σ : ℂ) ^ n := by
  rw [qParam_one_eq_cexp, qParam_one_eq_cexp, zetaC, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma smulN_smulN (σ : ℍ) : smulN p (smulN p σ) = smulN (p * p) σ := by
  ext; rw [coe_smulN, coe_smulN, coe_smulN]; push_cast; ring

lemma hasAQ_psi (i : Option (ZMod p)) :
    HasAQ (evZ p) (fun σ => phi p i (smulN p σ)) (Psi p i) := by
  cases i with
  | none =>
    have h := (HasAQ.of_int (A := Polynomial ℤ) (ev := evZ p)
      (hasIntQ_Delta.comp_smulN (p * p))).csmul ((p : Polynomial ℤ) ^ 12)
    refine h.congr_fun ?_
    ext σ
    simp only [Pi.smul_apply, smul_eq_mul, phi, smulN_smulN, map_pow, map_natCast]
  | some j =>
    have hmd : MDiff (fun σ => phi p (some j) (smulN p σ)) :=
      mdiff_comp_affH (phi_good p (some j)).1 _ _ 0
    have hs : ∀ σ : ℍ, HasSum (fun n => (evZ p (Polynomial.C (Dser.coeff n) *
        Polynomial.X ^ (j.val * n))) • Periodic.qParam 1 (σ : ℂ) ^ n) (phi p (some j) (smulN p σ)) := by
      intro σ
      have h0 := hasSum_qExpansion one_pos hasIntQ_Delta.1.per hasIntQ_Delta.1.mdiff
        hasIntQ_Delta.1.bdd (shiftH p j.val (smulN p σ))
      rw [hasIntQ_Delta.2] at h0
      have hc : ((shiftH p j.val (smulN p σ) : ℍ) : ℂ) = (σ : ℂ) + j.val / p := by
        rw [coe_shiftH, coe_smulN]
        have := p_ne_zero_C p
        field_simp
      simp only [hc, qParam_shift] at h0
      refine h0.congr_fun fun n => ?_
      rw [smul_eq_mul, smul_eq_mul, map_mul, map_pow, evZ, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, Polynomial.eval₂_X, PowerSeries.coeff_map, eq_intCast]
      ring
    obtain ⟨hN, hq⟩ := niceQ_of_hasSum hmd hs
    exact ⟨hN, by rw [hq]; ext n; simp [Psi]⟩

/-- Formal expansion of `e_k(pσ)`. -/
noncomputable def EkA (k : ℕ) : PowerSeries (Polynomial ℤ) :=
  ∑ t ∈ (Finset.univ : Finset (Option (ZMod p))).powersetCard k, ∏ i ∈ t, Psi p i

lemma hasAQ_ek (k : ℕ) : HasAQ (evZ p) (fun σ => ek p k (smulN p σ)) (EkA p k) := by
  have h := HasAQ.sum ((Finset.univ : Finset (Option (ZMod p))).powersetCard k)
    (fun t _ => HasAQ.prod t (fun i _ => hasAQ_psi p i))
  refine h.congr_fun ?_
  ext σ
  simp [ek, Finset.sum_apply, Finset.prod_apply]

lemma qExp_ek_coeff (k m : ℕ) :
    (qExpansion 1 (ek p k)).coeff m = evZ p ((EkA p k).coeff (p * m)) := by
  have h1 := ((ek_niceQ p k).comp_smulN p).2
  have h2 := (hasAQ_ek p k).2
  rw [h1] at h2
  have := congrArg (PowerSeries.coeff (p * m)) h2
  rw [PowerSeries.coeff_expand, if_pos (dvd_mul_right _ _),
    Nat.mul_div_cancel_left _ hp.out.pos, PowerSeries.coeff_map] at this
  exact this

end AQ


section Ker
open Polynomial

variable (p : ℕ) [hp : Fact p.Prime] [hodd : Fact (p ≠ 2)]

lemma p_cast_two : ((p : ℕ) : ZMod 2) = 1 :=
  (ZMod.natCast_eq_one_iff_odd).2 (hp.out.odd_of_ne_two hodd.out)

instance neZero_p_two : NeZero ((p : ℕ) : ZMod 2) := ⟨by rw [p_cast_two p]; exact one_ne_zero⟩

/-- The residue field containing a primitive `p`-th root of unity. -/
abbrev FF := CyclotomicField p (ZMod 2)

noncomputable def omegaF : FF p := IsCyclotomicExtension.zeta p (ZMod 2) (FF p)

lemma omegaF_spec : IsPrimitiveRoot (omegaF p) p := IsCyclotomicExtension.zeta_spec p (ZMod 2) (FF p)

/-- Evaluation `ℤ[z] → F`, `z ↦ ω`. -/
noncomputable def evW : Polynomial ℤ →+* FF p := Polynomial.eval₂RingHom (Int.castRingHom (FF p)) (omegaF p)

lemma zetaC_spec : IsPrimitiveRoot (zetaC p) p := by
  have := Complex.isPrimitiveRoot_exp p hp.out.ne_zero
  simpa [zetaC] using this

lemma ker_le (P : Polynomial ℤ) (h : evZ p P = 0) : evW p P = 0 := by
  have hpos := hp.out.pos
  have hint : IsIntegral ℤ (zetaC p) := (zetaC_spec p).isIntegral hpos
  have ha : Polynomial.aeval (zetaC p) P = 0 := by
    rw [Polynomial.aeval_def, algebraMap_int_eq]; exact h
  have hdvd := minpoly.isIntegrallyClosed_dvd hint ha
  rw [← Polynomial.cyclotomic_eq_minpoly (zetaC_spec p) hpos] at hdvd
  obtain ⟨Q, rfl⟩ := hdvd
  rw [map_mul]
  have h0 : evW p (cyclotomic p ℤ) = 0 := by
    rw [evW, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact (omegaF_spec p).isRoot_cyclotomic hpos
  rw [h0, zero_mul]

end Ker


section Ident
open UpperHalfPlane hiding I
open Complex Filter Function ModularForm ModularGroup CongruenceSubgroup EisensteinSeries
open Matrix.SpecialLinearGroup
open scoped Real Topology Manifold MatrixGroups ModularForm

lemma E4_smul' (γ : SL(2, ℤ)) (τ : ℍ) :
    E₄ (γ • τ) = denom (mapGL ℝ γ) τ ^ 4 * E₄ τ := by
  have h := SlashInvariantFormClass.slash_action_eq E₄ (mapGL ℝ γ) ⟨γ, rfl⟩
  have h2 : (E₄ : ℍ → ℂ) ∣[((4 : ℕ) : ℤ)] γ = E₄ := h
  exact smul_eq_of_slash γ h2 τ

/-- The basis `E₄^{3(k-i)} Δ^i` of level-one forms of weight `12k`. -/
noncomputable def Gser (k i : ℕ) : PowerSeries ℤ := E4ser ^ (3 * (k - i)) * Dser ^ i

noncomputable def Gfun (k i : ℕ) : ℍ → ℂ :=
  (E₄ : ℍ → ℂ) ^ (3 * (k - i)) * (ModularForm.discriminant : ℍ → ℂ) ^ i

lemma hasIntQ_G (k i : ℕ) : HasIntQ (Gfun k i) (Gser k i) :=
  (hasIntQ_E4.pow _).mul (hasIntQ_Delta.pow _)

lemma Gfun_smul (k i : ℕ) (hi : i ≤ k) (γ : SL(2, ℤ)) (τ : ℍ) :
    Gfun k i (γ • τ) = denom (mapGL ℝ γ) τ ^ (12 * k) * Gfun k i τ := by
  simp only [Gfun, Pi.mul_apply, Pi.pow_apply]
  rw [E4_smul', Delta_smul, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  have : 12 * k = 4 * (3 * (k - i)) + 12 * i := by omega
  rw [this, pow_add]
  ring

lemma P24_coeff_zero : P24.coeff 0 = 1 := by
  rw [P24, PowerSeries.coeff_mk, Polynomial.coeff_zero_eq_eval_zero]
  simp

lemma Gser_coeff (k i m : ℕ) :
    (Gser k i).coeff m = if i ≤ m then (E4ser ^ (3 * (k - i)) * P24 ^ i).coeff (m - i) else 0 := by
  rw [Gser, Dser, mul_pow, mul_left_comm, PowerSeries.coeff_X_pow_mul']

lemma Gser_coeff_lt (k i m : ℕ) (h : m < i) : (Gser k i).coeff m = 0 := by
  rw [Gser_coeff, if_neg (by omega)]

lemma Gser_coeff_self (k i : ℕ) : (Gser k i).coeff i = 1 := by
  rw [Gser_coeff, if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
    map_pow, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
    P24_coeff_zero, E4ser, PowerSeries.coeff_mk]
  simp [e4Coeff]

variable (p : ℕ) [hp : Fact p.Prime]

noncomputable def aa (k m : ℕ) : Polynomial ℤ := (EkA p k).coeff (p * m)

/-- Triangular solve for the coefficients of `e_k` in the basis `E₄^{3(k-i)} Δ^i`. -/
noncomputable def cc (k : ℕ) : ℕ → Polynomial ℤ
  | m => aa p k m - ∑ i : Fin m, cc k i * (((Gser k i).coeff m : ℤ) : Polynomial ℤ)
termination_by m => m
decreasing_by exact i.isLt

lemma cc_eq (k m : ℕ) :
    cc p k m = aa p k m - ∑ i ∈ Finset.range m, cc p k i * (((Gser k i).coeff m : ℤ) : Polynomial ℤ) := by
  rw [cc, Fin.sum_univ_eq_sum_range (fun i => cc p k i * (((Gser k i).coeff m : ℤ) : Polynomial ℤ))]

lemma cc_sum (k m : ℕ) (hm : m ≤ k) :
    ∑ i ∈ Finset.range (k + 1), cc p k i * (((Gser k i).coeff m : ℤ) : Polynomial ℤ) = aa p k m := by
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (by omega : m + 1 ≤ k + 1))]
  · rw [Finset.sum_range_succ, Gser_coeff_self, Int.cast_one, mul_one, cc_eq p k m]
    ring
  · intro i hi hni
    rw [Finset.mem_range] at hi hni
    rw [Gser_coeff_lt k i m (by omega), Int.cast_zero, mul_zero]

/-- `e_k = ∑ c_i E₄^{3(k-i)} Δ^i` (Sturm bound). -/
lemma ek_decomp (k : ℕ) :
    ek p k = ∑ i ∈ Finset.range (k + 1), evZ p (cc p k i) • Gfun k i := by
  set R := ∑ i ∈ Finset.range (k + 1), evZ p (cc p k i) • Gfun k i with hR
  have hRN : NiceQ R := NiceQ.sum _ fun i _ => (hasIntQ_G k i).1.smul _
  have hRs : ∀ γ : SL(2, ℤ), ∀ τ : ℍ, R (γ • τ) = denom (mapGL ℝ γ) τ ^ (12 * k) * R τ := by
    intro γ τ
    simp only [hR, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Gfun_smul k i (by rw [Finset.mem_range] at hi; omega)]
    ring
  have hes : ∀ γ : SL(2, ℤ), ∀ τ : ℍ, ek p k (γ • τ) = denom (mapGL ℝ γ) τ ^ (12 * k) * ek p k τ :=
    fun γ τ => smul_eq_of_slash γ (ek_slash p k γ) τ
  have h := sturm k (f := ek p k - R) (fun γ => slash_of_smul (w := 12 * k) γ fun τ => by
      show ek p k (γ • τ) - R (γ • τ) = _ * (ek p k τ - R τ)
      rw [hes, hRs]; ring)
    ((ek_niceQ p k).sub hRN) (fun m hm => by
      rw [NiceQ.qExp_sub (ek_niceQ p k) hRN, map_sub, qExp_ek_coeff, hR,
        NiceQ.qExp_sum _ fun i _ => (hasIntQ_G k i).1.smul _, map_sum]
      have hterm : ∀ i ∈ Finset.range (k + 1),
          (qExpansion 1 (evZ p (cc p k i) • Gfun k i)).coeff m =
            evZ p (cc p k i * (((Gser k i).coeff m : ℤ) : Polynomial ℤ)) := by
        intro i _
        rw [NiceQ.qExp_smul _ (hasIntQ_G k i).1, (hasIntQ_G k i).2, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_map, map_mul, map_intCast, eq_intCast]
      rw [Finset.sum_congr rfl hterm, ← map_sum, cc_sum p k m hm, aa, sub_self])
  exact sub_eq_zero.mp h

/-- The formal `ℤ[z]`-identity behind `ek_decomp`. -/
noncomputable def RkA (k : ℕ) : PowerSeries (Polynomial ℤ) :=
  ∑ i ∈ Finset.range (k + 1), PowerSeries.C (cc p k i) *
    (PowerSeries.expand p hp.out.ne_zero (Gser k i)).map (Int.castRingHom (Polynomial ℤ))

lemma EkA_evZ (k : ℕ) : (EkA p k).map (evZ p) = (RkA p k).map (evZ p) := by
  have h1 := (hasAQ_ek p k).2
  have h2 : HasAQ (evZ p) (fun σ => ek p k (smulN p σ)) (RkA p k) := by
    have := HasAQ.sum (ev := evZ p) (Finset.range (k + 1)) fun i _ =>
      (HasAQ.of_int (A := Polynomial ℤ) (ev := evZ p) ((hasIntQ_G k i).comp_smulN p)).csmul (cc p k i)
    refine this.congr_fun ?_
    ext σ
    rw [ek_decomp p k]
    simp [Finset.sum_apply]
  rw [← h1, h2.2]

variable [Fact (p ≠ 2)]

lemma EkA_evW (k : ℕ) : (EkA p k).map (evW p) = (RkA p k).map (evW p) := by
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, ← sub_eq_zero, ← map_sub]
  apply ker_le
  rw [map_sub, sub_eq_zero, ← PowerSeries.coeff_map, ← PowerSeries.coeff_map, EkA_evZ]

end Ident


section Final

lemma expand_inj {R : Type*} [CommRing R] (n : ℕ) (hn : n ≠ 0) :
    Function.Injective (PowerSeries.expand n hn (R := R)) := by
  intro f g h
  ext m
  have := congrArg (PowerSeries.coeff (n * m)) h
  simpa only [PowerSeries.coeff_expand_mul] using this

variable (p : ℕ) [hp : Fact p.Prime] [hodd : Fact (p ≠ 2)]

noncomputable def iota : ZMod 2 →+* FF p := algebraMap (ZMod 2) (FF p)

noncomputable def Jf : PowerSeries (FF p) := Jser.map (iota p)

lemma map_int_F (f : PowerSeries ℤ) :
    (f.map (Int.castRingHom (Polynomial ℤ))).map (evW p) =
      (f.map (Int.castRingHom (ZMod 2))).map (iota p) := by
  ext n
  simp only [PowerSeries.coeff_map, eq_intCast, map_intCast]

lemma p_F : ((p : ℕ) : FF p) = 1 := by
  have : ((p : ℕ) : FF p) = iota p ((p : ℕ) : ZMod 2) := by rw [map_natCast]
  rw [this, p_cast_two, map_one]

lemma Gser_F (k i : ℕ) :
    ((Gser k i).map (Int.castRingHom (Polynomial ℤ))).map (evW p) = Jf p ^ i := by
  rw [map_int_F, Gser, map_mul, map_pow, map_pow, E4ser_mod2, Dser_mod2, one_pow, one_mul,
    map_pow, Jf]

/-- The mod-`2` coefficients `∑ ω(c_i) J^i`. -/
noncomputable def Sk (k : ℕ) : PowerSeries (FF p) :=
  ∑ i ∈ Finset.range (k + 1), PowerSeries.C (evW p (cc p k i)) * Jf p ^ i

lemma EkA_F (k : ℕ) :
    (EkA p k).map (evW p) = PowerSeries.expand p hp.out.ne_zero (Sk p k) := by
  rw [EkA_evW, RkA, map_sum, Sk, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, PowerSeries.map_C, PowerSeries.map_expand, PowerSeries.map_expand, Gser_F, map_mul,
    PowerSeries.expand_C]

lemma Psi_none_F :
    (Psi p none).map (evW p) =
      PowerSeries.expand p hp.out.ne_zero (PowerSeries.expand p hp.out.ne_zero (Jf p)) := by
  rw [Psi, map_mul, PowerSeries.map_C, PowerSeries.map_expand, PowerSeries.map_expand, map_int_F,
    Dser_mod2, map_pow,
    map_natCast, p_F, one_pow, map_one, one_mul, ← Jf, ← PowerSeries.expand_mul]

/-- The descended monic relation. -/
noncomputable def Qp : Polynomial (PowerSeries (FF p)) :=
  ∑ j ∈ Finset.range (p + 1 + 1),
    Polynomial.C ((-1) ^ j * Sk p j) * Polynomial.X ^ (p + 1 - j)

lemma Qp_rel : (Qp p).Monic ∧ (Qp p).eval (PowerSeries.expand p hp.out.ne_zero (Jf p)) = 0 := by
  set E : PowerSeries (FF p) →+* PowerSeries (FF p) :=
    (PowerSeries.expand p hp.out.ne_zero (R := FF p)).toRingHom with hE
  have hEi : Function.Injective E := expand_inj p hp.out.ne_zero
  set G : Option (ZMod p) → PowerSeries (FF p) := fun i => (Psi p i).map (evW p) with hG
  set s := (Finset.univ : Finset (Option (ZMod p))).val.map G with hs
  have hcard : Multiset.card s = p + 1 := by
    rw [hs, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_option, ZMod.card]
  have hes : ∀ j, s.esymm j = E (Sk p j) := by
    intro j
    rw [hs, Finset.esymm_map_val, hE, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← EkA_F, EkA,
      map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_prod]
  have hprod := Multiset.prod_X_sub_X_eq_sum_esymm s
  rw [hcard] at hprod
  have hmap : (s.map fun t => Polynomial.X - Polynomial.C t).prod = (Qp p).map E := by
    rw [hprod, Qp, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hes, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_mul,
      map_pow, map_neg, map_one, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1]
    ring
  have hmon : (s.map fun t => Polynomial.X - Polynomial.C t).prod.Monic :=
    Polynomial.monic_multiset_prod_of_monic _ _ fun t _ => Polynomial.monic_X_sub_C t
  rw [hmap] at hmon
  refine ⟨Polynomial.monic_of_injective hEi hmon, ?_⟩
  have hzero : ((s.map fun t => Polynomial.X - Polynomial.C t).prod).eval (G none) = 0 := by
    rw [Polynomial.eval_multiset_prod]
    apply Multiset.prod_eq_zero
    rw [Multiset.map_map]
    refine Multiset.mem_map.2 ⟨G none, ?_, ?_⟩
    · rw [hs]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
    · simp
  have hGn : G none = E (PowerSeries.expand p hp.out.ne_zero (Jf p)) := Psi_none_F p
  rw [hmap, hGn] at hzero
  apply hEi
  rw [map_zero, ← hzero, Polynomial.eval_map, ← Polynomial.eval₂_hom]

end Final


section Descent

variable (p : ℕ) [hp : Fact p.Prime] [hodd : Fact (p ≠ 2)]

instance FF_fd : FiniteDimensional (ZMod 2) (FF p) :=
  IsCyclotomicExtension.finiteDimensional {p} (ZMod 2) (FF p)

lemma iota_inj : Function.Injective (iota p) := (iota p).injective

lemma Phi_inj : Function.Injective (PowerSeries.map (iota p)) := by
  intro f g h
  ext n
  have := congrArg (PowerSeries.coeff n) h
  simp only [PowerSeries.coeff_map] at this
  exact iota_inj p this

theorem descent :
    ∃ P : Polynomial (Polynomial (ZMod 2)), P.Monic ∧
      P.eval₂ (Polynomial.aeval Jser).toRingHom (Jser.expand p hp.out.ne_zero) = 0 := by
  set Φ : PowerSeries (ZMod 2) →+* PowerSeries (FF p) := PowerSeries.map (iota p) with hΦ
  set φ : Polynomial (ZMod 2) →+* PowerSeries (FF p) := Φ.comp (Polynomial.aeval Jser).toRingHom
    with hφ
  letI : Algebra (Polynomial (ZMod 2)) (PowerSeries (FF p)) := φ.toAlgebra
  set A := integralClosure (Polynomial (ZMod 2)) (PowerSeries (FF p)) with hA
  -- `J` is integral
  have hJ : Jf p ∈ A := by
    have : Jf p = algebraMap (Polynomial (ZMod 2)) (PowerSeries (FF p)) Polynomial.X := by
      rw [RingHom.algebraMap_toAlgebra, hφ, RingHom.comp_apply]
      simp [Jf, hΦ]
    rw [this]
    exact isIntegral_algebraMap
  -- constants are integral
  have hC : ∀ w : FF p, PowerSeries.C w ∈ A := by
    intro w
    obtain ⟨Q, hQm, hQ⟩ := Algebra.IsIntegral.isIntegral (R := ZMod 2) w
    refine ⟨Q.map Polynomial.C, hQm.map _, ?_⟩
    rw [Polynomial.eval₂_map, RingHom.algebraMap_toAlgebra]
    have e : φ.comp Polynomial.C = (PowerSeries.C).comp (algebraMap (ZMod 2) (FF p)) :=
      Subsingleton.elim _ _
    rw [e, ← Polynomial.hom_eval₂, hQ, map_zero]
  have hS : ∀ k, Sk p k ∈ A := by
    intro k
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (hC _) (Subalgebra.pow_mem _ hJ _)
  -- the relation lifts to `A`
  obtain ⟨hmon, hroot⟩ := Qp_rel p
  have hlift : Qp p ∈ Polynomial.lifts (algebraMap A (PowerSeries (FF p))) := by
    rw [Qp]
    refine Subsemiring.sum_mem _ fun j _ => Subsemiring.mul_mem _ ?_ (Polynomial.X_pow_mem_lifts _ _)
    have hm : (-1) ^ j * Sk p j ∈ A :=
      Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _) (hS j)
    have := Polynomial.C_mem_lifts (algebraMap A (PowerSeries (FF p))) ⟨_, hm⟩
    simpa using this
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hmon
  have hint : IsIntegral A (PowerSeries.expand p hp.out.ne_zero (Jf p)) :=
    ⟨q, hqm, by rw [← Polynomial.eval_map, hq, hroot]⟩
  have hint2 := isIntegral_trans (R := Polynomial (ZMod 2)) _ hint
  obtain ⟨P, hPm, hP⟩ := hint2
  refine ⟨P, hPm, ?_⟩
  apply Phi_inj p
  rw [map_zero, ← hP, Polynomial.hom_eval₂, RingHom.algebraMap_toAlgebra]
  congr 1
  rw [Jf, PowerSeries.map_expand]

end Descent


section Main

lemma odd_square_iff (n : ℕ) : (Odd n ∧ IsSquare n) ↔ ∃ r : ℕ, n = (2 * r + 1) ^ 2 := by
  constructor
  · rintro ⟨hodd, r, rfl⟩
    have hr : Odd r := (Nat.odd_mul.mp hodd).1
    obtain ⟨s, rfl⟩ := hr
    exact ⟨s, by ring⟩
  · rintro ⟨r, rfl⟩
    exact ⟨(odd_two_mul_add_one r).pow, ⟨2 * r + 1, sq _⟩⟩

theorem modular_equation_mod_two : ∀ (p : ℕ) (hp : p.Prime), p ≠ 2 →
    ∃ P : Polynomial (Polynomial (ZMod 2)), P.Monic ∧
      P.eval₂ (Polynomial.aeval (by classical exact
        (PowerSeries.mk fun n => if Odd n ∧ IsSquare n then (1 : ZMod 2) else 0))).toRingHom
        ((by classical exact
          (PowerSeries.mk fun n => if Odd n ∧ IsSquare n then (1 : ZMod 2) else 0) :
            PowerSeries (ZMod 2)).expand p hp.ne_zero) = 0 := by
  intro p hp h2
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact (p ≠ 2) := ⟨h2⟩
  have hJ : (by classical exact
      (PowerSeries.mk fun n => if Odd n ∧ IsSquare n then (1 : ZMod 2) else 0) :
        PowerSeries (ZMod 2)) = Jser := by
    classical
    ext n
    simp only [Jser, PowerSeries.coeff_mk]
    exact if_congr (odd_square_iff n) rfl rfl
  rw [hJ]
  exact descent p

end Main

end OMA.Q20M

theorem OMA.solution : OMA.R_PartitionParity_ono_swaminathan_quadratic_R2_H2_R1_H2_R1.H1 := by
  exact OMA.Q20M.modular_equation_mod_two
