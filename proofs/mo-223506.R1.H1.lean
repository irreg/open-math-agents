import OMAReductions.R_mo_223506_R1
import Mathlib

-- Step mo-223506.R1.H1: weak maximum principle for harmonic functions on bounded open sets,
-- applied to the connected component of {|u| > M} through a point; such a component cannot be bounded.

namespace OMA.P_mo_223506_R1_H1

open Set Filter Topology

/-- Second derivative of `u` along the line `t ↦ z + t • e` at `t = 0`. -/
lemma line_deriv2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (hu : ContDiff ℝ 2 u) (z e : E) :
    (∀ t : ℝ, HasDerivAt (fun t : ℝ => u (z + t • e)) (fderiv ℝ u (z + t • e) e) t) ∧
    HasDerivAt (fun t : ℝ => fderiv ℝ u (z + t • e) e) (fderiv ℝ (fderiv ℝ u) z e e) 0 := by
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => z + t • e) e t := by
    intro t
    simpa using ((hasDerivAt_id t).smul_const e).const_add z
  refine ⟨fun t => ?_, ?_⟩
  · have hu' : HasFDerivAt u (fderiv ℝ u (z + t • e)) (z + t • e) :=
      (hu.differentiable (by norm_num) _).hasFDerivAt
    exact hu'.comp_hasDerivAt t (hl t)
  · have hd : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
    have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ u (z + t • e))
        (fderiv ℝ (fderiv ℝ u) z e) 0 := by
      have hz0 : z + (0:ℝ) • e = z := by simp
      have hf : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) z) (z + (0:ℝ) • e) := by
        rw [hz0]
        exact (hd.differentiable (by norm_num) z).hasFDerivAt
      exact hf.comp_hasDerivAt 0 (hl 0)
    have := h3.clm_apply (hasDerivAt_const (0:ℝ) e)
    simpa using this

/-- A `C²` function with vanishing Laplacian, perturbed by `ε ‖y‖²`, has no local maximum. -/
lemma not_isLocalMax {N : ℕ} (hN : 1 ≤ N) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (hu : ContDiff ℝ 2 u) (z : EuclideanSpace ℝ (Fin N))
    (hz : Laplacian.laplacian u z = 0) (ε : ℝ) (hε : 0 < ε) :
    ¬ IsLocalMax (fun y => u y + ε * ‖y‖ ^ 2) z := by
  intro hmax
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hsum : ∑ i, iteratedFDeriv ℝ 2 u z ![b i, b i] = 0 := by
    have := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u b) z
    rw [← this]
    exact hz
  obtain ⟨i, hi⟩ : ∃ i, 0 ≤ iteratedFDeriv ℝ 2 u z ![b i, b i] := by
    by_contra h
    push Not at h
    have : ∑ i, iteratedFDeriv ℝ 2 u z ![b i, b i] < 0 :=
      Finset.sum_neg (fun i _ => h i) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    linarith
  have he : ‖b i‖ = 1 := b.orthonormal.1 i
  set e := b i with he_def
  have hD : iteratedFDeriv ℝ 2 u z ![e, e] = fderiv ℝ (fderiv ℝ u) z e e := by
    rw [iteratedFDeriv_two_apply]
    rfl
  rw [hD] at hi
  obtain ⟨h1, h2⟩ := line_deriv2 u hu z e
  set c := inner ℝ z e
  let g : ℝ → ℝ := fun t => u (z + t • e) + ε * (‖z‖ ^ 2 + 2 * (t * c) + t ^ 2)
  have hg_eq : g = (fun y => u y + ε * ‖y‖ ^ 2) ∘ (fun t : ℝ => z + t • e) := by
    funext t
    simp only [g, Function.comp]
    congr 2
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he]
    ring
  have hg_max : IsLocalMax g 0 := by
    rw [hg_eq]
    apply IsLocalMax.comp_continuous
    · simpa using hmax
    · fun_prop
  have hg' : ∀ t, HasDerivAt g (fderiv ℝ u (z + t • e) e + ε * (2 * c + 2 * t)) t := by
    intro t
    have hp : HasDerivAt (fun t : ℝ => ε * (‖z‖ ^ 2 + 2 * (t * c) + t ^ 2))
        (ε * (2 * c + 2 * t)) t := by
      have h0 : HasDerivAt (fun t : ℝ => ‖z‖ ^ 2 + 2 * (t * c) + t ^ 2)
          (2 * c + 2 * t) t := by
        have := ((((hasDerivAt_id t).mul_const c).const_mul 2).const_add (‖z‖ ^ 2)).add
          (hasDerivAt_pow 2 t)
        have e1 : (2 * (1 * c) + ((2:ℕ):ℝ) * t ^ (2 - 1)) = 2 * c + 2 * t := by norm_num
        rw [e1] at this
        exact this
      have := h0.const_mul ε
      simpa using this
    exact (h1 t).add hp
  have hdg : deriv g = fun t => fderiv ℝ u (z + t • e) e + ε * (2 * c + 2 * t) :=
    funext fun t => (hg' t).deriv
  have hdd : HasDerivAt (deriv g) (fderiv ℝ (fderiv ℝ u) z e e + ε * 2) 0 := by
    rw [hdg]
    have hq : HasDerivAt (fun t : ℝ => ε * (2 * c + 2 * t)) (ε * 2) 0 := by
      have := (((hasDerivAt_id (0:ℝ)).const_mul 2).const_add (2 * c)).const_mul ε
      simpa using this
    exact h2.add hq
  have hpos : deriv (deriv g) 0 > 0 := by
    rw [hdd.deriv]
    linarith
  have hd0 : deriv g 0 = 0 := hg_max.deriv_eq_zero
  have hgc : ContinuousAt g 0 := (hg' 0).continuousAt
  have hmin : IsLocalMin g 0 := isLocalMin_of_deriv_deriv_pos hpos hd0 hgc
  have hconst : g =ᶠ[𝓝 0] fun _ => g 0 := by
    filter_upwards [hmin, hg_max] with t ht1 ht2
    exact le_antisymm ht2 ht1
  have h00 : deriv (deriv g) 0 = 0 := by
    rw [hconst.deriv.deriv_eq]
    simp
  linarith

/-- Weak maximum principle on a bounded open set. -/
lemma weak_max {N : ℕ} (hN : 1 ≤ N) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (hu : ∀ y, InnerProductSpace.HarmonicAt u y)
    (Ω K : Set (EuclideanSpace ℝ (Fin N))) (hΩ : IsOpen Ω) (hK : IsCompact K) (hΩK : Ω ⊆ K)
    (M : ℝ) (hb : ∀ y ∈ closure Ω, y ∉ Ω → u y ≤ M)
    (z0 : EuclideanSpace ℝ (Fin N)) (hz0 : z0 ∈ Ω) : u z0 ≤ M := by
  have hcd : ContDiff ℝ 2 u := contDiff_iff_contDiffAt.mpr (fun y => (hu y).1)
  have hΔ : ∀ y, Laplacian.laplacian u y = 0 := fun y => by
    simpa using (hu y).2.eq_of_nhds
  by_contra hlt
  push Not at hlt
  have hcl : IsCompact (closure Ω) :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal hΩK hK.isClosed)
  have hne : (closure Ω).Nonempty := ⟨z0, subset_closure hz0⟩
  obtain ⟨w, -, hwmax⟩ := hcl.exists_isMaxOn hne
    (show Continuous (fun y : EuclideanSpace ℝ (Fin N) => ‖y‖ ^ 2) by fun_prop).continuousOn
  set R := ‖w‖ ^ 2
  have hR : ∀ y ∈ closure Ω, ‖y‖ ^ 2 ≤ R := fun y hy => hwmax hy
  have hR0 : 0 ≤ R := by positivity
  set δ := u z0 - M
  have hδ : 0 < δ := by simp only [δ]; linarith
  set ε := δ / (2 * (R + 1))
  have hε : 0 < ε := by positivity
  have hεR : ε * R < δ := by
    simp only [ε]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hvc : Continuous (fun y => u y + ε * ‖y‖ ^ 2) := by
    have := hcd.continuous
    fun_prop
  obtain ⟨z, hz, hzmax⟩ := hcl.exists_isMaxOn hne hvc.continuousOn
  by_cases hzΩ : z ∈ Ω
  · apply not_isLocalMax hN u hcd z (hΔ z) ε hε
    exact hzmax.isLocalMax (mem_of_superset (hΩ.mem_nhds hzΩ) subset_closure)
  · have h1 := hb z hz hzΩ
    have h2 : u z0 + ε * ‖z0‖ ^ 2 ≤ u z + ε * ‖z‖ ^ 2 := hzmax (subset_closure hz0)
    have h3 := hR z hz
    have h4 : ε * ‖z‖ ^ 2 ≤ ε * R := mul_le_mul_of_nonneg_left h3 hε.le
    have h5 : 0 ≤ ε * ‖z0‖ ^ 2 := by positivity
    simp only [δ] at hεR
    linarith

theorem main_H1 : ∀ N : ℕ, 1 ≤ N → ∀ u : EuclideanSpace ℝ (Fin N) → ℝ,
  (∀ x, InnerProductSpace.HarmonicAt u x) → ∀ M : ℝ, 0 < M →
  (∀ x ∈ {x | M < |u x|}, ∃ C : Set _, C ⊆ {x | M < |u x|} ∧ x ∈ C ∧ IsConnected C ∧
      (∀ K : Set _, IsCompact K → ∃ y ∈ C, y ∉ K)) := by
  intro N hN u hu M hM x hx
  have hcont : Continuous u :=
    (contDiff_iff_contDiffAt.mpr (fun y => (hu y).1)).continuous
  set s := {x | M < |u x|} with hs_def
  have hs : IsOpen s := isOpen_lt continuous_const (continuous_abs.comp hcont)
  refine ⟨connectedComponentIn s x, connectedComponentIn_subset _ _,
    mem_connectedComponentIn hx, isConnected_connectedComponentIn_iff.mpr hx, ?_⟩
  intro K hK
  by_contra hcon
  push Not at hcon
  set C := connectedComponentIn s x with hC_def
  have hCo : IsOpen C := hs.connectedComponentIn
  have hb : ∀ y ∈ closure C, y ∉ C → |u y| ≤ M := by
    intro y hy hyC
    by_contra h
    push Not at h
    apply hyC
    have hpre : IsPreconnected (insert y C) :=
      isPreconnected_connectedComponentIn.subset_closure (Set.subset_insert _ _)
        (Set.insert_subset hy subset_closure)
    have := hpre.subset_connectedComponentIn
      (Set.mem_insert_of_mem _ (mem_connectedComponentIn hx))
      (Set.insert_subset h (connectedComponentIn_subset _ _))
    exact this (Set.mem_insert _ _)
  have h1 := weak_max hN u hu C K hCo hK hcon M
    (fun y hy hyC => (le_abs_self _).trans (hb y hy hyC)) x (mem_connectedComponentIn hx)
  have h2 := weak_max hN (-u) (fun y => (hu y).neg) C K hCo hK hcon M
    (fun y hy hyC => by
      have := hb y hy hyC
      have := neg_le_abs (u y)
      simp only [Pi.neg_apply]
      linarith) x (mem_connectedComponentIn hx)
  simp only [Pi.neg_apply] at h2
  have : |u x| ≤ M := abs_le.mpr ⟨by linarith, h1⟩
  exact absurd hx (not_lt.mpr this)

end OMA.P_mo_223506_R1_H1

theorem OMA.solution : OMA.R_mo_223506_R1.H1 := by
  exact OMA.P_mo_223506_R1_H1.main_H1
