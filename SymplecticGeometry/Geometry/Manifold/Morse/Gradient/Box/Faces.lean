/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Linearization
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import SymplecticGeometry.Analysis.Calculus.FDeriv.SecondOrderTaylor
import SymplecticGeometry.Analysis.Normed.Module.FiniteDimension
import SymplecticGeometry.Analysis.ODE.ExponentialDichotomy
import SymplecticGeometry.Geometry.Manifold.Riemannian.Gradient.Basic
import SymplecticGeometry.Geometry.Manifold.VectorField.Chart

/-!
# The face inequalities of a box at a critical point

Let `a` be a nondegenerate critical point of a `C²` function `f` on a manifold modelled on a
finite-dimensional real space `E`, `g` a smooth Riemannian metric, `A` the chart derivative at `a`
of `-∇f` and `P` a projection giving an exponential dichotomy of `A`, so that the range of `P` is
the stable subspace of `A` and its kernel the unstable one. Let `q` be a chart at `a` with
`q a = 0` whose derivative at `a`, read in the extended chart at `a`, is the identity, such as the
chart of `SymplecticGeometry.exists_mem_maximalAtlas_negGradientFlow_mem_iff`. Measure the two
components `P z` and `(1 - P) z` of a point `z` by arbitrary norms on the range and on the kernel
of `P`, given as `‖L₁ (P z)‖` and `‖L₂ ((1 - P) z)‖` for continuous linear maps `L₁`, `L₂` that
are injective there. This file shows that for some `r₀ > 0` and `δ > 0`, and every
`0 < r ≤ r₀`, the value of `f` at `q.symm z` is above `f a` when the first component has size `r`
and the second at most `δ * r`, and below `f a` when the second has size `r` and the first at most
`δ * r`. These are the entrance and exit faces of the box `{‖L₁ (P z)‖ ≤ r, ‖L₂ ((1-P) z)‖ ≤ r}`,
near the stable and the unstable factor.

The argument is the second-order Taylor expansion of `f ∘ q.symm` at `0`. The second derivative
`H` of `f` read in the extended chart at `a` is positive definite on the range of `P`
(`IsManifoldNondegenerateCriticalPoint.exists_pos_mul_norm_sq_le_fderiv_fderiv_of_neg_mgradient`):
the Hessian of `-f` is a Lyapunov form of `A`, so it is negative definite on the stable subspace
(`ContinuousLinearMap.apply_self_neg_of_mem_stableSubspace`). Since `q` is tangent to the extended
chart at `a`, `f (q.symm z) - f a = H z z / 2 + o(‖z‖²)`
(`ContDiffAt.isLittleO_comp_sub_sub_fderiv_fderiv`, from Tau Ceti's
`ContDiffAt.isLittleO_sub_taylor_two`). On the entrance face the quadratic term is at least a
fixed multiple of `r²` once `δ` is small
(`Asymptotics.IsLittleO.exists_pos_forall_pos_of_mul_norm_sq_le`).
The exit face is the entrance face for `-f`, `-A` and `1 - P`.

## Main declarations

* `SymplecticGeometry.exists_pos_forall_lt_comp_symm_and_comp_symm_lt`: the face inequalities.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2 (boxes at the critical points, there in Morse charts for
  a metric that is Euclidean there; here for any metric).
-/

public section

open Asymptotics Bundle Filter Function Metric NormedSpace Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold NNReal Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ} {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂]

/-- The entrance face alone: `exists_pos_forall_lt_comp_symm_and_comp_symm_lt` for the face near
the stable factor. The exit face is this statement for `-f`, `-A` and `1 - P`. -/
private theorem exists_pos_forall_lt_comp_symm {a : M}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a) {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) a)
    {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    {q : OpenPartialHomeomorph M E} (haq : a ∈ q.source) (hqa : q a = 0)
    (hq : HasFDerivAt (q ∘ (extChartAt 𝓘(ℝ, E) a).symm) (ContinuousLinearMap.id ℝ E)
      (extChartAt 𝓘(ℝ, E) a a))
    (L₁ : E →L[ℝ] F₁) (L₂ : E →L[ℝ] F₂) (hL₁ : ∀ v, L₁ (P v) = 0 → P v = 0)
    (hL₂ : ∀ v, L₂ ((1 - P) v) = 0 → (1 - P) v = 0) :
    ∃ r₀ > 0, ∃ δ > 0, ∀ r, 0 < r → r ≤ r₀ → ∀ z,
      ‖L₁ (P z)‖ = r → ‖L₂ ((1 - P) z)‖ ≤ δ * r → f a < f (q.symm z) := by
  set e := extChartAt 𝓘(ℝ, E) a
  set H := fderiv ℝ (fderiv ℝ (f ∘ e.symm)) (e a)
  obtain ⟨c, hc, hcH⟩ :=
    ha.exists_pos_mul_norm_sq_le_fderiv_fderiv_of_neg_mgradient g hA hP hAP hα hs hu
  have hφ := (isManifoldNondegenerateCriticalPoint_iff _).1 ha
  -- `q` read against the chart at `a`, and its inverse, tangent to the identity at `0`.
  set χ := (chartAt E a).symm.trans q
  have hqs : q.symm 0 = a := by rw [← hqa, q.left_inv haq]
  have h0 : (0 : E) ∈ χ.target := by
    simp only [χ, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      mem_inter_iff, mem_preimage, hqs]
    exact ⟨hqa ▸ q.map_source haq, mem_chart_source E a⟩
  have hχ0 : χ.symm 0 = e a := by
    simp [χ, hqs, e]
  have hχ : HasFDerivAt χ ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E)
      (χ.symm 0) := by
    rw [hχ0]
    have : (χ : E → E) = q ∘ e.symm := by
      rw [extChartAt_model_symm_eq_chartAt_symm (𝕜 := ℝ), OpenPartialHomeomorph.coe_trans]
    rw [this]
    simpa using hq
  have hψ : HasFDerivAt χ.symm (ContinuousLinearMap.id ℝ E) 0 := by
    simpa using χ.hasFDerivAt_symm h0 hχ
  -- The second-order expansion of `f ∘ q.symm` at `0`.
  have hT := hφ.contDiffAt.isLittleO_comp_sub_sub_fderiv_fderiv hφ.fderiv_eq_zero hψ hχ0
  have hΦ : (fun z ↦ (f (q.symm z) - f a) - ((2⁻¹ : ℝ) • H) z z) =o[𝓝 0]
      fun z ↦ ‖z‖ ^ 2 := by
    refine hT.congr' ?_ EventuallyEq.rfl
    filter_upwards [χ.open_target.mem_nhds h0] with z hz
    have hz' : q.symm z ∈ (chartAt E a).source := by
      simpa [χ, OpenPartialHomeomorph.trans_target] using hz.2
    have hfa : (f ∘ e.symm) (e a) = f a := by
      simp only [comp_apply, e]
      rw [(extChartAt 𝓘(ℝ, E) a).left_inv (mem_extChartAt_source a)]
    have hfz : (f ∘ e.symm) (χ.symm z) = f (q.symm z) := by
      simp only [comp_apply, χ, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.symm_symm, e,
        extChartAt_model_symm_eq_chartAt_symm (𝕜 := ℝ)]
      rw [(chartAt E a).left_inv hz']
    rw [← hfa, ← hfz]
    simp [H, e]
  -- The comparison of the two norms with the norm of `E`.
  obtain ⟨C₁, hC₁, hC₁L⟩ :=
    (isCompact_singleton (x := ())).exists_norm_le_mul_norm_apply_of_continuousOn
      (L := fun _ ↦ L₁ ∘L (LinearMap.range (P : E →ₗ[ℝ] E)).subtypeL) continuousOn_const
      fun _ _ ↦ (injective_iff_map_eq_zero _).2 fun ⟨w, hw⟩ h0 ↦ by
        obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hw
        refine Subtype.ext (hL₁ v ?_)
        simpa only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
          Submodule.coe_subtypeL, Submodule.subtype_apply] using h0
  obtain ⟨C₂, -, hC₂L⟩ :=
    (isCompact_singleton (x := ())).exists_norm_le_mul_norm_apply_of_continuousOn
      (L := fun _ ↦ L₂ ∘L (LinearMap.range ((1 - P : E →L[ℝ] E) : E →ₗ[ℝ] E)).subtypeL)
      continuousOn_const
      fun _ _ ↦ (injective_iff_map_eq_zero _).2 fun ⟨w, hw⟩ h0 ↦ by
        obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hw
        refine Subtype.ext (hL₂ v ?_)
        simpa only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
          Submodule.coe_subtypeL, Submodule.subtype_apply] using h0
  have hC₁P (z : E) : ‖P z‖ ≤ C₁ * ‖L₁ (P z)‖ := by
    simpa only [← Submodule.norm_coe, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      Submodule.coe_subtypeL, Submodule.subtype_apply] using
      hC₁L () rfl ⟨P z, LinearMap.mem_range_self _ z⟩
  have hC₂P (z : E) : ‖(1 - P) z‖ ≤ C₂ * ‖L₂ ((1 - P) z)‖ := by
    simpa only [← Submodule.norm_coe, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      Submodule.coe_subtypeL, Submodule.subtype_apply] using
      hC₂L () rfl ⟨(1 - P) z, LinearMap.mem_range_self _ z⟩
  set C := max ‖L₁‖ (max C₁ C₂)
  have hB (z : E) : c / 2 * ‖P z‖ ^ 2 ≤ ((2⁻¹ : ℝ) • H) (P z) (P z) := by
    rw [smul_apply, smul_apply, smul_eq_mul]
    linarith [hcH z]
  obtain ⟨r₀, hr₀, δ, hδ, h⟩ := hΦ.exists_pos_forall_pos_of_mul_norm_sq_le (half_pos hc) hB
    (lt_max_of_lt_right (lt_max_of_lt_left hC₁))
    (ν₁ := fun z ↦ ‖L₁ (P z)‖) (ν₂ := fun z ↦ ‖L₂ ((1 - P) z)‖)
    (fun z ↦ (L₁.le_opNorm _).trans (by gcongr; exact le_max_left _ _))
    (fun z ↦ (hC₁P z).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)))
    (fun z ↦ (hC₂P z).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)))
  exact ⟨r₀, hr₀, δ, hδ, fun r hr hrr₀ z h1 h2 ↦ sub_pos.1 (h r hr hrr₀ z h1 h2)⟩

/-- **The face inequalities of a box at a critical point.** For a smooth Riemannian metric `g`,
let `a` be a nondegenerate critical point of `f`, `A` the chart derivative at `a` of `-∇f`, and
`P` a projection commuting with `A` such that `exp (t • A)` contracts the range of `P`
exponentially forward in time and the kernel of `P` exponentially backward in time. Let `q` be a
chart with `a` in its source, `q a = 0`, and derivative the identity at `a` when read in the
extended chart at `a`, as the chart of `exists_mem_maximalAtlas_negGradientFlow_mem_iff` is.
Measure `P z` and `(1 - P) z` by `‖L₁ (P z)‖` and `‖L₂ ((1 - P) z)‖`, for continuous linear
maps `L₁` and `L₂` that vanish on no nonzero vector of the range of `P` and of the range of
`1 - P` respectively; every norm on these ranges arises in this way. Then there are `r₀ > 0` and
`δ > 0` such that for every `0 < r ≤ r₀` and every `z`:

* if `‖L₁ (P z)‖ = r` and `‖L₂ ((1 - P) z)‖ ≤ δ * r`, then `f a < f (q.symm z)`;
* if `‖L₂ ((1 - P) z)‖ = r` and `‖L₁ (P z)‖ ≤ δ * r`, then `f (q.symm z) < f a`.

These are the counterparts, for a chart in which `f` need not be a quadratic form, of Tau Ceti's
`TauCeti.MorseChart.lt_apply_of_norm_fst_eq` and `TauCeti.MorseChart.apply_lt_of_norm_snd_eq`,
for a Morse chart. -/
theorem exists_pos_forall_lt_comp_symm_and_comp_symm_lt {a : M}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a) {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) a)
    {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    {q : OpenPartialHomeomorph M E} (haq : a ∈ q.source) (hqa : q a = 0)
    (hq : HasFDerivAt (q ∘ (extChartAt 𝓘(ℝ, E) a).symm) (ContinuousLinearMap.id ℝ E)
      (extChartAt 𝓘(ℝ, E) a a))
    (L₁ : E →L[ℝ] F₁) (L₂ : E →L[ℝ] F₂) (hL₁ : ∀ v, L₁ (P v) = 0 → P v = 0)
    (hL₂ : ∀ v, L₂ ((1 - P) v) = 0 → (1 - P) v = 0) :
    ∃ r₀ > 0, ∃ δ > 0, ∀ r, 0 < r → r ≤ r₀ → ∀ z,
      (‖L₁ (P z)‖ = r → ‖L₂ ((1 - P) z)‖ ≤ δ * r → f a < f (q.symm z)) ∧
      (‖L₂ ((1 - P) z)‖ = r → ‖L₁ (P z)‖ ≤ δ * r → f (q.symm z) < f a) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨r₁, hr₁, δ₁, hδ₁, h₁⟩ :=
    exists_pos_forall_lt_comp_symm g ha hA hP hAP hα hs hu haq hqa hq L₁ L₂ hL₁ hL₂
  -- The exit face is the entrance face for `-f`, `-A` and `1 - P`.
  have hA' : ((-A : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) (-f)) a := by
    rw [mgradient_neg', vectorFieldChartDerivative_neg, ← hA, ContinuousLinearMap.toLinearMap_neg]
  obtain ⟨hs', hu'⟩ := ContinuousLinearMap.exponential_bounds_neg_one_sub hs hu
  obtain ⟨r₂, hr₂, δ₂, hδ₂, h₂⟩ := exists_pos_forall_lt_comp_symm g ha.neg hA' hP.one_sub
    ((Commute.one_right _).sub_right hAP).neg_left hα hs' hu' haq hqa hq L₂ L₁ hL₂
    (fun v ↦ by simpa using hL₁ v)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r hr hrr₀ z ↦
    ⟨fun hz1 hz2 ↦ h₁ r hr (hrr₀.trans (min_le_left _ _)) z hz1
      (hz2.trans (by gcongr; exact min_le_left _ _)), fun hz1 hz2 ↦ ?_⟩⟩
  have := h₂ r hr (hrr₀.trans (min_le_right _ _)) z hz1
    (by simpa using hz2.trans (by gcongr; exact min_le_right _ _))
  simpa using this

end SymplecticGeometry

end
