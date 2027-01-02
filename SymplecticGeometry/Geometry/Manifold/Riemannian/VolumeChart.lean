/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.Geometry.Manifold.Measure.Atlas
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Atlas
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import SymplecticGeometry.Geometry.Manifold.Riemannian.PartialDiffeomorph
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import SymplecticGeometry.Analysis.Calculus.BumpFunction.FiniteDimension
import SymplecticGeometry.Geometry.Manifold.NullSet
import SymplecticGeometry.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-!
# The Riemannian volume read in charts

This file compares measures on a manifold with measures on the model space, carried through the
inverse of a preferred chart.

* `TauCeti.aemeasurable_extChartAt_symm_restrict`: the inverse of the preferred chart at `x` is
  almost everywhere measurable for any measure on the model restricted to a measurable subset of
  the chart target, since it is continuous there.
* `TauCeti.ae_restrict_riemannianVolume_iff_forall_ae_restrict_extChartAt_symm`: a property holds
  almost everywhere on an open set `Ω` for the Riemannian volume exactly when, in every preferred
  chart, it holds almost everywhere on the chart image of `Ω` for a Haar measure on the model.
* `TauCeti.map_restrict_extChartAt_symm_absolutelyContinuous`: Haar measure on the chart image of
  `Ω`, carried to the manifold by the inverse chart, is absolutely continuous with respect to the
  Riemannian volume restricted to `Ω`.
* `TauCeti.aestronglyMeasurable_restrict_riemannianVolume_of_forall_extChartAt_symm`: a function
  whose readings in all preferred charts are almost everywhere strongly measurable on the chart
  images of an open set `Ω`, for a Haar measure on the model, is almost everywhere strongly
  measurable on `Ω` for the Riemannian volume; countably many chart domains cover `M`
  (`MeasureTheory.aestronglyMeasurable_of_forall_nhds`).

The last three rest on Tau Ceti's `TauCeti.ae_riemannianVolume`, which identifies the null sets of
the Riemannian volume with those of the atlas, and on `Manifold.ae_iff_of_isAddHaarMeasure` or the
library's `TauCeti.Manifold.ae_imp_eq_comp_extChartAt_of_ae_restrict`.

* `TauCeti.integrableOn_riemannianVolume_iff_integrableOn_extChartAt_symm` and
  `TauCeti.setIntegral_riemannianVolume_eq_setIntegral_extChartAt_symm`: for a function that
  vanishes on `Ω` off the source of the preferred chart at `x`, integrability on `Ω` and the
  integral over `Ω` for the Riemannian volume are those of its reading through the inverse
  chart on the chart image of `Ω`, weighted by the Riemannian Jacobian of the inverse chart, for
  the Haar measure of a basis. They are Tau Ceti's
  `Module.Basis.integrableOn_riemannianVolume_image_iff_of_injOn` and
  `Module.Basis.setIntegral_riemannianVolume_image_of_injOn` for the inverse chart.
* `TauCeti.setIntegral_riemannianVolume_eq_setIntegral_extChartAt_image_inter`: the same for a
  function that vanishes on `Ω` off a subset `U` of the chart source, with the integral in the
  chart taken over the chart image of `U ∩ Ω`.
* `TauCeti.setIntegral_riemannianVolume_mul_exp_eq_integral_mul_exp`: for weights `ψ` on `M`
  and `ψ'` on the model with `ψ' = ψ ∘ φ.symm - log κ` on the chart image of a set `K`, `κ` being
  the Riemannian Jacobian of `φ.symm`, the integral of `g e^{-ψ}` over `Ω` is that of `G e^{-ψ'}`
  over the model, for `g` vanishing off `K` and `G` equal to `g ∘ φ.symm` on `φ '' K` and to `0`
  elsewhere.

For the density in the chart:

* `TauCeti.contDiffOn_riemannianJacobian_extChartAt_symm`: the Riemannian Jacobian of the inverse
  chart is of class `C^m` on the chart target when the metric is `C^m` and the manifold `C^n`,
  for `m + 1 ≤ n`, by Tau Ceti's `TauCeti.contDiffOn_riemannianJacobian`; so is its logarithm
  (`TauCeti.contDiffOn_log_riemannianJacobian_extChartAt_symm`), and so is `ψ ∘ φ.symm - log κ`
  on `φ.target ∩ φ.symm ⁻¹' Ω` for `ψ` of class `C^m` on `Ω`
  (`TauCeti.contDiffOn_sub_log_riemannianJacobian_extChartAt_symm`).
* `TauCeti.exists_contDiff_eventuallyEq_sub_log_riemannianJacobian_extChartAt_symm`: for `ψ`
  smooth on an open `Ω`, `φ` the preferred chart and `κ` the Riemannian Jacobian of `φ.symm`,
  the function `ψ ∘ φ.symm - log κ` agrees near any compact subset of `φ.target ∩ φ.symm ⁻¹' Ω`
  with a smooth function on the whole model, by the library's
  `ContDiffOn.exists_contDiff_eventuallyEq_nhdsSet`.
* `TauCeti.exists_le_riemannianJacobian_extChartAt_symm_le`: on the chart image of a compact
  subset of the chart source, it is bounded above and away from zero, by
  `PartialDiffeomorph.exists_le_riemannianJacobian_symm_le` for the chart as a partial
  diffeomorphism.

With these, the Riemannian volume on a relatively compact chart domain compares with Lebesgue
measure in the chart, up to constants, as in the local `L²` estimates of Hörmander, §5.2.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, §5.2.
-/

public section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace TauCeti

section Measurable

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E H : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [MeasurableSpace E] [OpensMeasurableSpace E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [MeasurableSpace M] [BorelSpace M]

/-- The inverse of the preferred chart at `x` is almost everywhere measurable for any measure on
the model restricted to a measurable subset of the chart target. -/
theorem aemeasurable_extChartAt_symm_restrict (μ : Measure E) (x : M) {S : Set E}
    (hS : MeasurableSet S) (hSt : S ⊆ (extChartAt I x).target) :
    AEMeasurable (extChartAt I x).symm (μ.restrict S) :=
  ((continuousOn_extChartAt_symm x).mono hSt).aemeasurable hS

end Measurable

section ChartAE

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {Ω : Set M}

/-- A property holds at almost every point of an open set `Ω` for the Riemannian volume exactly
when, in every preferred chart, it holds at the inverse image of almost every point of the chart
image of `Ω`, for a Haar measure `ν` on the model. -/
theorem ae_restrict_riemannianVolume_iff_forall_ae_restrict_extChartAt_symm (ν : Measure E)
    [ν.IsAddHaarMeasure] (hΩ : IsOpen Ω) {P : M → Prop} :
    (∀ᵐ p ∂(riemannianVolume I M).restrict Ω, P p) ↔
      ∀ x : M, ∀ᵐ y ∂ν.restrict ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω),
        P ((extChartAt I x).symm y) := by
  rw [ae_restrict_iff' hΩ.measurableSet]
  rw [ae_riemannianVolume, Manifold.ae_iff_of_isAddHaarMeasure ν]
  refine forall_congr' fun x ↦ ?_
  rw [ae_restrict_iff' (isOpen_extChartAt_target_inter_preimage hΩ _).measurableSet]
  exact Filter.eventually_congr
    (ae_of_all _ fun y ↦ ⟨fun h hy ↦ h hy.1 hy.2, fun h h1 h2 ↦ h ⟨h1, h2⟩⟩)

/-- Haar measure on the chart image of an open set `Ω`, carried to `M` by the inverse of the
preferred chart at `x`, is absolutely continuous with respect to the Riemannian volume restricted
to `Ω`. -/
theorem map_restrict_extChartAt_symm_absolutelyContinuous (ν : Measure E)
    [ν.IsAddHaarMeasure] (hΩ : IsOpen Ω) (x : M) :
    (ν.restrict ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω)).map
      (extChartAt I x).symm ≪ (riemannianVolume I M).restrict Ω := by
  have hm := aemeasurable_extChartAt_symm_restrict ν x
    (isOpen_extChartAt_target_inter_preimage (I := I) hΩ x).measurableSet inter_subset_left
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  rw [Measure.map_apply_of_aemeasurable hm hs, measure_eq_zero_iff_ae_notMem]
  exact (ae_restrict_riemannianVolume_iff_forall_ae_restrict_extChartAt_symm ν hΩ).1
    (measure_eq_zero_iff_ae_notMem.1 h0) x

omit [I.Boundaryless] in
/-- A function on `M` whose reading through the inverse of every preferred chart is almost
everywhere strongly measurable on the chart image of an open set `Ω`, for an additive Haar measure
`ν` on the model, is almost everywhere strongly measurable for the Riemannian volume restricted to
`Ω`. -/
theorem aestronglyMeasurable_restrict_riemannianVolume_of_forall_extChartAt_symm (ν : Measure E)
    [ν.IsAddHaarMeasure] (hΩ : IsOpen Ω) {β : Type*} [TopologicalSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] {u : M → β}
    (hu : ∀ x : M, AEStronglyMeasurable (u ∘ (extChartAt I x).symm)
      (ν.restrict ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω))) :
    AEStronglyMeasurable u ((riemannianVolume I M).restrict Ω) := by
  refine aestronglyMeasurable_of_forall_nhds fun x ↦
    ⟨_, extChartAt_source_mem_nhds (I := I) x, ?_⟩
  have hs : MeasurableSet (extChartAt I x).source := (isOpen_extChartAt_source x).measurableSet
  have hsΩ : IsOpen ((extChartAt I x).source ∩ Ω) := (isOpen_extChartAt_source x).inter hΩ
  -- On the chart source, `u` is `g ∘ extChartAt I x` almost everywhere, for `g` strongly
  -- measurable and equal almost everywhere to the reading of `u` on the chart image of `Ω`.
  obtain ⟨g, hg, hug⟩ := hu x
  rw [Measure.restrict_restrict hs]
  refine (hg.aestronglyMeasurable.comp_aemeasurable
    (((continuousOn_extChartAt x).mono inter_subset_left).aemeasurable
      hsΩ.measurableSet)).congr ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' hsΩ.measurableSet, ae_riemannianVolume]
  filter_upwards [Manifold.ae_imp_eq_comp_extChartAt_of_ae_restrict ν hΩ hug] with q hq hqΩ
  exact (hq hqΩ.1 hqΩ.2).symm

end ChartAE

section ChartChangeOfVariables

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {Ω : Set M}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- For a function `h` that vanishes on an open set `Ω` off the source of the preferred chart at
`x`, integrability on `Ω` for the Riemannian volume is integrability on the chart image of `Ω`,
for the Haar measure of a basis `b`, of `h ∘ φ.symm` weighted by the Riemannian Jacobian of
`φ.symm`, where `φ = extChartAt I x`. -/
theorem integrableOn_riemannianVolume_iff_integrableOn_extChartAt_symm (hΩ : IsOpen Ω)
    (b : Module.Basis ι ℝ E) (x : M) {h : M → G}
    (hh : ∀ y ∈ Ω, y ∉ (extChartAt I x).source → h y = 0) :
    IntegrableOn h Ω (riemannianVolume I M) ↔
      IntegrableOn (fun z ↦ riemannianJacobian (I := I) b (extChartAt I x).symm z •
          h ((extChartAt I x).symm z))
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) b.addHaar := by
  have hD := (isOpen_extChartAt_target_inter_preimage (I := I) hΩ x).measurableSet
  rw [← b.integrableOn_riemannianVolume_image_iff_of_injOn rfl hD
    ((extChartAt I x).symm.injOn.mono inter_subset_left)
    (fun z hz ↦ mdifferentiableAt_extChartAt_symm hz.1) h, image_inter_preimage,
    PartialEquiv.symm_image_target_eq_source, inter_comm]
  exact ⟨fun hi ↦ hi.mono_set inter_subset_left, fun hi ↦
    hi.of_forall_sdiff_eq_zero hΩ.measurableSet fun y hy ↦ hh y hy.1 fun hs ↦ hy.2 ⟨hy.1, hs⟩⟩

/-- For a function `h` that vanishes on an open set `Ω` off the source of the preferred chart at
`x`, the integral of `h` over `Ω` for the Riemannian volume is the integral over the chart image
of `Ω`, for the Haar measure of a basis `b`, of `h ∘ φ.symm` weighted by the Riemannian Jacobian
of `φ.symm`, where `φ = extChartAt I x`. -/
theorem setIntegral_riemannianVolume_eq_setIntegral_extChartAt_symm (hΩ : IsOpen Ω)
    (b : Module.Basis ι ℝ E) (x : M) {h : M → G}
    (hh : ∀ y ∈ Ω, y ∉ (extChartAt I x).source → h y = 0) :
    ∫ y in Ω, h y ∂riemannianVolume I M =
      ∫ z in (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω,
        riemannianJacobian (I := I) b (extChartAt I x).symm z •
          h ((extChartAt I x).symm z) ∂b.addHaar := by
  have hD := (isOpen_extChartAt_target_inter_preimage (I := I) hΩ x).measurableSet
  rw [← b.setIntegral_riemannianVolume_image_of_injOn rfl hD
    ((extChartAt I x).symm.injOn.mono inter_subset_left)
    (fun z hz ↦ mdifferentiableAt_extChartAt_symm hz.1) h, image_inter_preimage,
    PartialEquiv.symm_image_target_eq_source, inter_comm,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet inter_subset_left
      fun y hy ↦ hh y hy.1 fun hs ↦ hy.2 ⟨hy.1, hs⟩]

/-- For a function `h` that vanishes on an open set `Ω` off a subset `U` of the source of the
preferred chart `φ = extChartAt I x`, the integral of `h` over `Ω` for the Riemannian volume is the
integral over `φ '' (U ∩ Ω)`, for the Haar measure of a basis `b`, of `h ∘ φ.symm` weighted by the
Riemannian Jacobian of `φ.symm`. -/
theorem setIntegral_riemannianVolume_eq_setIntegral_extChartAt_image_inter (hΩ : IsOpen Ω)
    (b : Module.Basis ι ℝ E) (x : M) {U : Set M} (hU : U ⊆ (extChartAt I x).source) {h : M → G}
    (hh : ∀ y ∈ Ω, y ∉ U → h y = 0) :
    ∫ y in Ω, h y ∂riemannianVolume I M =
      ∫ z in extChartAt I x '' (U ∩ Ω),
        riemannianJacobian (I := I) b (extChartAt I x).symm z •
          h ((extChartAt I x).symm z) ∂b.addHaar := by
  rw [setIntegral_riemannianVolume_eq_setIntegral_extChartAt_symm hΩ b x
      fun y hy hs ↦ hh y hy fun hyU ↦ hs (hU hyU),
    (extChartAt I x).image_eq_target_inter_inv_preimage (inter_subset_left.trans hU)]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (isOpen_extChartAt_target_inter_preimage (I := I) hΩ x).measurableSet
    (inter_subset_inter_right _ (preimage_mono inter_subset_right)) fun z hz ↦ ?_
  rw [hh _ hz.1.2 fun hzU ↦ hz.2 ⟨hz.1.1, hzU, hz.1.2⟩, smul_zero]

/-- **The change of weight for the volume read in a chart.** Let `Ω ⊆ M` be open, `φ` the
preferred chart at `x`, `κ` the Riemannian Jacobian of `φ.symm` in a basis `b` of the model, and
`K ⊆ φ.source ∩ Ω`. Let `ψ : M → ℝ` and `ψ' : E → ℝ` with `ψ' = ψ ∘ φ.symm - log κ` on `φ '' K`.
If `g : M → ℝ` vanishes on `Ω` off `K`, and `G : E → ℝ` vanishes off `φ '' K` and equals
`g ∘ φ.symm` on `φ '' K`, then `∫_Ω g e^{-ψ}` for the Riemannian volume is `∫_E G e^{-ψ'}` for the
Haar measure of `b`. -/
theorem setIntegral_riemannianVolume_mul_exp_eq_integral_mul_exp (hΩ : IsOpen Ω)
    (b : Module.Basis ι ℝ E) (x : M) {K : Set M} (hK : K ⊆ (extChartAt I x).source ∩ Ω)
    {ψ : M → ℝ} {ψ' : E → ℝ} (hψ' : ∀ z ∈ extChartAt I x '' K,
      ψ' z = ψ ((extChartAt I x).symm z) -
        Real.log (riemannianJacobian (I := I) b (extChartAt I x).symm z))
    {g : M → ℝ} (hg : ∀ y ∈ Ω, y ∉ K → g y = 0) {G : E → ℝ}
    (hG : ∀ z ∉ extChartAt I x '' K, G z = 0)
    (hgG : ∀ z ∈ extChartAt I x '' K, G z = g ((extChartAt I x).symm z)) :
    ∫ y in Ω, g y * Real.exp (-ψ y) ∂riemannianVolume I M =
      ∫ z, G z * Real.exp (-ψ' z) ∂b.addHaar := by
  set D := (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω
  have hKD : extChartAt I x '' K ⊆ D := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(extChartAt I x).map_source (hK hy).1, by
      rw [mem_preimage, (extChartAt I x).left_inv (hK hy).1]; exact (hK hy).2⟩
  rw [setIntegral_riemannianVolume_eq_setIntegral_extChartAt_symm hΩ b x
      fun y hy hs ↦ by rw [hg y hy fun hyK ↦ hs (hK hyK).1, zero_mul],
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
      (f := fun z ↦ G z * Real.exp (-ψ' z)) fun z hz ↦ by rw [hG z fun h ↦ hz (hKD h), zero_mul]]
  refine setIntegral_congr_fun (isOpen_extChartAt_target_inter_preimage hΩ x).measurableSet
    fun z hz ↦ ?_
  rw [smul_eq_mul]
  by_cases hzK : z ∈ extChartAt I x '' K
  · have hκ := riemannianJacobian_pos (I := I) b
      (isInvertible_mfderiv_extChartAt_symm hz.1).injective
    rw [hgG z hzK, hψ' z hzK, show ∀ a c : ℝ, -(a - c) = c + -a from fun _ _ ↦ by ring,
      Real.exp_add, Real.exp_log hκ]
    ring
  · rw [hG z hzK, hg _ hz.2 fun h ↦ hzK ⟨_, h, (extChartAt I x).right_inv hz.1⟩]
    simp

end ChartChangeOfVariables

section Jacobian

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Riemannian Jacobian of the inverse of the preferred chart at `x`, in a basis `b` of the
model, is of class `C^m` on the chart target when the manifold is `C^n` and the metric `C^m`, for
`m + 1 ≤ n`. -/
theorem contDiffOn_riemannianJacobian_extChartAt_symm {m n : ℕ∞ω}
    [IsManifold I n M]
    [IsContMDiffRiemannianBundle I m E (fun x : M ↦ TangentSpace I x)]
    (b : Module.Basis ι ℝ E) (x : M) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (riemannianJacobian (I := I) b (extChartAt I x).symm)
      (extChartAt I x).target :=
  contDiffOn_riemannianJacobian b (contMDiffOn_extChartAt_symm x) hmn
    (isOpen_extChartAt_target x) fun _ hy ↦ (isInvertible_mfderiv_extChartAt_symm hy).injective

/-- The logarithm of the Riemannian Jacobian of the inverse of the preferred chart at `x`, in a
basis `b` of the model, is of class `C^m` on the chart target when the manifold is `C^n` and the
metric `C^m`, for `m + 1 ≤ n`: the Jacobian is positive there. -/
theorem contDiffOn_log_riemannianJacobian_extChartAt_symm {m n : ℕ∞ω}
    [IsManifold I n M]
    [IsContMDiffRiemannianBundle I m E (fun x : M ↦ TangentSpace I x)]
    (b : Module.Basis ι ℝ E) (x : M) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (fun z ↦ Real.log (riemannianJacobian (I := I) b (extChartAt I x).symm z))
      (extChartAt I x).target :=
  (contDiffOn_riemannianJacobian_extChartAt_symm b x hmn).log fun _ hy ↦
    (riemannianJacobian_pos b (isInvertible_mfderiv_extChartAt_symm hy).injective).ne'

/-- Let `ψ` be of class `C^m` on `Ω ⊆ M`, `φ` the preferred chart at `x` and `κ` the Riemannian
Jacobian of `φ.symm` in a basis `b` of the model. When the manifold is `C^n` and the metric `C^m`,
for `m + 1 ≤ n`, the function `ψ ∘ φ.symm - log κ` is of class `C^m` on
`φ.target ∩ φ.symm ⁻¹' Ω`. -/
theorem contDiffOn_sub_log_riemannianJacobian_extChartAt_symm {m n : ℕ∞ω}
    [IsManifold I n M]
    [IsContMDiffRiemannianBundle I m E (fun x : M ↦ TangentSpace I x)]
    (b : Module.Basis ι ℝ E) (x : M) {Ω : Set M} {ψ : M → ℝ} (hψ : ContMDiffOn I 𝓘(ℝ) m ψ Ω)
    (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (fun z ↦ ψ ((extChartAt I x).symm z) -
      Real.log (riemannianJacobian (I := I) b (extChartAt I x).symm z))
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :=
  haveI : IsManifold I m M := .of_le (le_self_add.trans hmn)
  (hψ.contDiffOn_comp_extChartAt_symm x).sub
    ((contDiffOn_log_riemannianJacobian_extChartAt_symm b x hmn).mono inter_subset_left)

/-- **A weight on the model for the volume read in a chart.** Let `Ω ⊆ M` be open, `ψ` smooth on
`Ω`, `φ` the preferred chart at `x` and `κ` the Riemannian Jacobian of `φ.symm` in a basis `b` of
the model. For every compact subset `K` of `φ.target ∩ φ.symm ⁻¹' Ω`, there is a smooth
`ψ' : E → ℝ` equal to `ψ ∘ φ.symm - log κ` on a neighbourhood of `K`. -/
theorem exists_contDiff_eventuallyEq_sub_log_riemannianJacobian_extChartAt_symm
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (b : Module.Basis ι ℝ E) (x : M) {Ω : Set M} (hΩ : IsOpen Ω) {ψ : M → ℝ}
    (hψ : ContMDiffOn I 𝓘(ℝ) ∞ ψ Ω) {K : Set E} (hK : IsCompact K)
    (hKΩ : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ ψ' : E → ℝ, ContDiff ℝ ∞ ψ' ∧ ψ' =ᶠ[𝓝ˢ K] fun z ↦ ψ ((extChartAt I x).symm z) -
      Real.log (riemannianJacobian (I := I) b (extChartAt I x).symm z) :=
  (contDiffOn_sub_log_riemannianJacobian_extChartAt_symm (n := ∞) b x hψ (by simp)
    ).exists_contDiff_eventuallyEq_nhdsSet (n := ⊤) hK
    ((isOpen_extChartAt_target_inter_preimage hΩ x).mem_nhdsSet.2 hKΩ)

/-- On the chart image of a compact subset `K` of the source of the preferred chart at `x`, the
Riemannian Jacobian of the inverse chart, in a basis `b` of the model, is bounded above and away
from zero. -/
theorem exists_le_riemannianJacobian_extChartAt_symm_le
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (b : Module.Basis ι ℝ E) (x : M) {K : Set M} (hK : IsCompact K)
    (hKx : K ⊆ (extChartAt I x).source) :
    ∃ c C, 0 < c ∧ ∀ z ∈ extChartAt I x '' K,
      c ≤ riemannianJacobian (I := I) b (extChartAt I x).symm z ∧
        riemannianJacobian (I := I) b (extChartAt I x).symm z ≤ C := by
  set ψ := extChartPartialDiffeomorph I 1 x
  have hKt : extChartAt I x '' K ⊆ ψ.target := by
    rw [extChartPartialDiffeomorph_target_of_boundaryless]
    exact ((extChartAt I x).mapsTo.mono_left hKx).image_subset
  have hψ : ⇑ψ.symm = (extChartAt I x).symm :=
    funext (extChartPartialDiffeomorph_symm_apply I 1 x)
  simpa only [hψ] using ψ.exists_le_riemannianJacobian_symm_le one_ne_zero b
    (hK.image_of_continuousOn ((continuousOn_extChartAt x).mono hKx)) hKt

end Jacobian

end TauCeti

end
