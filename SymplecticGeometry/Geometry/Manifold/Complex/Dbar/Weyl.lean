/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Weak
import SymplecticGeometry.Analysis.Complex.Wirtinger.Pi.Weak
import TauCeti.Geometry.Manifold.Measure.Atlas
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Chart
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null

/-!
# Weyl's lemma for `∂̄` on a complex manifold

Let `M` be a complex manifold modelled on a finite-dimensional complex space `E`, and `Ω ⊆ M`
open. This file shows that a function `u : M → ℂ` whose weak `∂̄` vanishes on `Ω`
(`SymplecticGeometry.HasWeakDbarOn Ω u 0`) agrees almost everywhere on `Ω` with a function
holomorphic on `Ω`. Almost everywhere is meant chartwise, for Tau Ceti's filter
`TauCeti.Manifold.ae`, and so, on a manifold with a continuous Riemannian metric, for its volume
`TauCeti.riemannianVolume`.

## Main results

* `TauCeti.Manifold.ae_imp_of_ae_extChartAt_symm`: a property that holds at the preimage of almost
  every point of the target of a preferred chart holds almost everywhere on the chart's source.
* `SymplecticGeometry.HasWeakDbarOn.exists_differentiableOn_extChartAt_ae_eq`: the reading of `u`
  in a preferred chart agrees almost everywhere on the chart image of `Ω` with a function
  holomorphic there.
* `SymplecticGeometry.HasWeakDbarOn.exists_mdifferentiableOn_ae_imp_eq`: `u` agrees chartwise
  almost everywhere on `Ω` with a function holomorphic on `Ω`.
* `SymplecticGeometry.HasWeakDbarOn.exists_mdifferentiableOn_ae_eq`: the same, almost everywhere
  for the Riemannian volume.

## The argument

In each preferred chart, the weak equation with right side zero is the hypothesis of Weyl's lemma
for `∂̄` on the model space,
`TauCeti.exists_differentiableOn_ae_eq_of_integral_mul_conjWirtingerDeriv_apply_eq_zero`, which
gives a holomorphic function `G x` on the chart image of `Ω` that agrees almost everywhere with
the reading of `u`. Read on `M`, the functions `G x ∘ φ x` and `G y ∘ φ y` of two charts are
continuous on the overlap of their sources inside `Ω` and agree with `u`, hence with each other,
almost everywhere there; as the complement of a null set is dense, they agree on the whole
overlap. So `p ↦ G p (φ p p)` agrees near each point `x` of `Ω` with `G x ∘ φ x`, which is
holomorphic, and it agrees with `u` almost everywhere in every chart.

## References

* L. Hörmander, *An introduction to complex analysis in several variables*, 3rd ed.,
  North-Holland, 1990, §4.2.
* [J.-P. Demailly, *Complex Analytic and Differential Geometry*][Demailly2012], Chapter VIII,
  §6.
-/

public section

open Bundle Filter MeasureTheory Set
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace TauCeti.Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A property that holds at the preimage of almost every point of the target of the preferred
chart at `x`, for an additive Haar measure on the model, holds almost everywhere on the source of
that chart. -/
theorem ae_imp_of_ae_extChartAt_symm [IsManifold I 1 M] (μ : Measure E) [μ.IsAddHaarMeasure]
    {x : M} {p : M → Prop}
    (h : ∀ᵐ y ∂μ, y ∈ (extChartAt I x).target → p ((extChartAt I x).symm y)) :
    ∀ᶠ q in ae I M, q ∈ (extChartAt I x).source → p q := by
  rw [ae_iff]
  have hsub : {q | ¬(q ∈ (extChartAt I x).source → p q)} ⊆ (chartAt H x).source :=
    fun q hq ↦ by
      rw [← extChartAt_source (I := I)]
      exact (not_imp.1 hq).1
  refine isNullSet_of_measure_extend_image_eq_zero hsub (IsManifold.chart_mem_maximalAtlas x) μ
    (measure_mono_null ?_ (MeasureTheory.ae_iff.1 h))
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨hqs, hpq⟩ := not_imp.1 hq
  refine not_imp.2 ⟨(extChartAt I x).map_source hqs, ?_⟩
  rwa [← extChartAt, (extChartAt I x).left_inv hqs]

end TauCeti.Manifold

namespace SymplecticGeometry

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {Ω : Set M} {u : M → ℂ}

/-- **Weyl's lemma for `∂̄` in a chart.** If the weak `∂̄` of `u` vanishes on an open set `Ω`, then
in the preferred chart `φ = extChartAt 𝓘(ℝ, E) x` the reading `u ∘ φ.symm` agrees almost
everywhere on the chart image `φ.target ∩ φ.symm ⁻¹' Ω` of `Ω`, for Haar measure, with a function
complex differentiable there. -/
theorem HasWeakDbarOn.exists_differentiableOn_extChartAt_ae_eq
    (h : HasWeakDbarOn Ω u (0 : RoughForm 𝓘(ℝ, E) M ℂ 1)) (hΩ : IsOpen Ω) (x : M) :
    ∃ G : E → ℂ, DifferentiableOn ℂ G
        ((extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω) ∧
      ∀ᵐ y ∂(Module.finBasis ℝ E).addHaar.restrict
        ((extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω),
        u ((extChartAt 𝓘(ℝ, E) x).symm y) = G y := by
  refine exists_differentiableOn_ae_eq_of_integral_mul_conjWirtingerDeriv_apply_eq_zero
    (isOpen_extChartAt_target_inter_preimage hΩ x) (hasWeakDbarOn_def.1 h x 0).1
    fun v θ hθ hθc hθD ↦ ?_
  have := (hasWeakDbarOn_def.1 h x v).2.2 θ hθ hθc hθD
  simp only [mpullbackWithin_zero, Pi.zero_apply, ContinuousAlternatingMap.coe_zero, zero_mul,
    integral_zero, neg_zero] at this
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
    simp [conjWirtingerDeriv_apply, fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h ↦ hy (hθD h)]]
    at this

variable [IsManifold 𝓘(ℂ, E) 1 M]

/-- **Weyl's lemma for `∂̄` on a complex manifold.** If the weak `∂̄` of `u` vanishes on an open set
`Ω`, then `u` agrees almost everywhere on `Ω`, chartwise, with a function holomorphic on `Ω`. -/
theorem HasWeakDbarOn.exists_mdifferentiableOn_ae_imp_eq
    (h : HasWeakDbarOn Ω u (0 : RoughForm 𝓘(ℝ, E) M ℂ 1)) (hΩ : IsOpen Ω) :
    ∃ H : M → ℂ, MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) H Ω ∧
      ∀ᶠ p in Manifold.ae 𝓘(ℝ, E) M, p ∈ Ω → u p = H p := by
  choose G hG hGu using h.exists_differentiableOn_extChartAt_ae_eq hΩ
  have hGu' (x : M) : ∀ᵐ y ∂(Module.finBasis ℝ E).addHaar, y ∈ (extChartAt 𝓘(ℝ, E) x).target →
      (extChartAt 𝓘(ℝ, E) x).symm y ∈ Ω → u ((extChartAt 𝓘(ℝ, E) x).symm y) =
        G x (extChartAt 𝓘(ℝ, E) x ((extChartAt 𝓘(ℝ, E) x).symm y)) := by
    filter_upwards [(ae_restrict_iff'
      (isOpen_extChartAt_target_inter_preimage hΩ x).measurableSet).1 (hGu x)] with y hy hyt hyΩ
    rw [(extChartAt 𝓘(ℝ, E) x).right_inv hyt]
    exact hy ⟨hyt, hyΩ⟩
  -- Read on `M`, each local solution agrees with `u` almost everywhere on its chart.
  have hae (x : M) : ∀ᶠ q in Manifold.ae 𝓘(ℝ, E) M, q ∈ (extChartAt 𝓘(ℝ, E) x).source →
      q ∈ Ω → u q = G x (extChartAt 𝓘(ℝ, E) x q) :=
    Manifold.ae_imp_of_ae_extChartAt_symm
      (p := fun q ↦ q ∈ Ω → u q = G x (extChartAt 𝓘(ℝ, E) x q))
      _ (hGu' x)
  have hcont (x : M) : ContinuousOn (fun q ↦ G x (extChartAt 𝓘(ℝ, E) x q))
      ((extChartAt 𝓘(ℝ, E) x).source ∩ Ω) :=
    (hG x).continuousOn.comp ((continuousOn_extChartAt x).mono inter_subset_left)
      fun q hq ↦ ⟨(extChartAt 𝓘(ℝ, E) x).map_source hq.1, by
        rw [mem_preimage, (extChartAt 𝓘(ℝ, E) x).left_inv hq.1]; exact hq.2⟩
  -- Two local solutions agree on the overlap of their charts inside `Ω`.
  have hglue (x y : M) : EqOn (fun q ↦ G x (extChartAt 𝓘(ℝ, E) x q))
      (fun q ↦ G y (extChartAt 𝓘(ℝ, E) y q))
      ((extChartAt 𝓘(ℝ, E) x).source ∩ Ω ∩ (extChartAt 𝓘(ℝ, E) y).source) := by
    have hS : IsOpen ((extChartAt 𝓘(ℝ, E) x).source ∩ Ω ∩ (extChartAt 𝓘(ℝ, E) y).source) :=
      ((isOpen_extChartAt_source x).inter hΩ).inter (isOpen_extChartAt_source y)
    have hA : {q | q ∈ (extChartAt 𝓘(ℝ, E) x).source ∩ Ω ∩ (extChartAt 𝓘(ℝ, E) y).source →
        G x (extChartAt 𝓘(ℝ, E) x q) = G y (extChartAt 𝓘(ℝ, E) y q)} ∈
        Manifold.ae 𝓘(ℝ, E) M := by
      filter_upwards [hae x, hae y] with q hx hy hq
      rw [← hx hq.1.1 hq.1.2, ← hy hq.2 hq.1.2]
    refine EqOn.of_subset_closure ?_ ((hcont x).mono inter_subset_left)
      ((hcont y).mono fun q hq ↦ ⟨hq.2, hq.1.2⟩) inter_subset_left
      ((Manifold.dense_of_mem_ae hA).open_subset_closure_inter hS)
    exact fun q hq ↦ hq.2 hq.1
  have hloc (x : M) {q : M} (hq : q ∈ (extChartAt 𝓘(ℝ, E) x).source) (hqΩ : q ∈ Ω) :
      G q (extChartAt 𝓘(ℝ, E) q q) = G x (extChartAt 𝓘(ℝ, E) x q) :=
    (hglue x q ⟨⟨hq, hqΩ⟩, mem_extChartAt_source q⟩).symm
  refine ⟨fun q ↦ G q (extChartAt 𝓘(ℝ, E) q q), fun x hx ↦ ?_, ?_⟩
  · -- Near `x`, the glued function is `G x ∘ φ x`, which is holomorphic at `x`.
    have hev : (fun q ↦ G q (extChartAt 𝓘(ℝ, E) q q)) =ᶠ[𝓝 x]
        fun q ↦ G x (extChartAt 𝓘(ℝ, E) x q) := by
      filter_upwards [((isOpen_extChartAt_source x).inter hΩ).mem_nhds
        ⟨mem_extChartAt_source (I := 𝓘(ℝ, E)) x, hx⟩] with q hq using hloc x hq.1 hq.2
    have hGx : DifferentiableAt ℂ (G x) (extChartAt 𝓘(ℝ, E) x x) :=
      (hG x).differentiableAt ((isOpen_extChartAt_target_inter_preimage hΩ x).mem_nhds
        ⟨mem_extChartAt_target x, by rwa [mem_preimage, extChartAt_to_inv]⟩)
    have hφ : extChartAt 𝓘(ℝ, E) x = extChartAt 𝓘(ℂ, E) x := by
      rw [← modelWithCornersSelf_restrictScalars (𝕜 := ℝ) (𝕜' := ℂ),
        ModelWithCorners.extChartAt_restrictScalars]
    have hd : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ) (fun q ↦ G x (extChartAt 𝓘(ℝ, E) x q)) x := by
      rw [hφ] at hGx ⊢
      exact hGx.comp_mdifferentiableAt (mdifferentiableAt_extChartAt (mem_chart_source E x))
    exact (hd.congr_of_eventuallyEq hev).mdifferentiableWithinAt
  · -- In each chart, the glued function is the local solution, which agrees with `u`.
    rw [Manifold.ae_iff_of_isAddHaarMeasure (Module.finBasis ℝ E).addHaar]
    intro x
    filter_upwards [hGu' x] with y hy hyt hyΩ
    rw [hy hyt hyΩ, hloc x ((extChartAt 𝓘(ℝ, E) x).map_target hyt) hyΩ]

/-- **Weyl's lemma for `∂̄` on a complex manifold**, for the Riemannian volume. If the weak `∂̄` of
`u` vanishes on an open set `Ω`, then `u` agrees almost everywhere on `Ω`, for the volume of a
continuous Riemannian metric, with a function holomorphic on `Ω`. -/
theorem HasWeakDbarOn.exists_mdifferentiableOn_ae_eq [MeasurableSpace M] [BorelSpace M]
    [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (h : HasWeakDbarOn Ω u (0 : RoughForm 𝓘(ℝ, E) M ℂ 1)) (hΩ : IsOpen Ω) :
    ∃ H : M → ℂ, MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) H Ω ∧
      u =ᵐ[(riemannianVolume 𝓘(ℝ, E) M).restrict Ω] H := by
  obtain ⟨H, hH, hu⟩ := h.exists_mdifferentiableOn_ae_imp_eq hΩ
  refine ⟨H, hH, ?_⟩
  rw [EventuallyEq, ae_restrict_iff' hΩ.measurableSet, ae_riemannianVolume]
  exact hu

end SymplecticGeometry

end
