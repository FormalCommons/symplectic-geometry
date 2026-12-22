/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.SliceRegularity
import SymplecticGeometry.Geometry.Manifold.Transversality.IntersectionContinuation
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Sigma

/-!
# Transverse intersections persist in the thickened spaces

For a thickened map `x₀` with class `c₀` in the thickened space of a finite set `A` of thickening
data, a datum `α ∈ A`, and a fibre chart `σ` of the family of the chart of `α`, the map
`f (c, z) := thickened.chartRead A α c (σ.fiberTransport (thickened.chartBase A α c) (lift z))`,
with `lift z` the lift of `x₀.φ α z` to the smooth locus of the chart, reads every `c` near `c₀`
on the normalization of `x₀`. At `c = c₀` its slice is `x₀.u` near the points that `σ` sees.
This file follows, along `c`, the points where the slices of `f` meet a parametrized divisor
transversally, towards the homeomorphism axiom of the footprint maps in the proof of
[Pardon2016], Theorem 9.2.10.

* `SymplecticGeometry.StableMap.thickened.chartRead_fiberTransport_normalizationLift_mk`: at
  `c₀`, the slice of `f` is `x₀.u` on the points off the flag points whose lift lies in the
  target of `σ`.
* `SymplecticGeometry.StableMap.thickened.exists_transverse_continuation_chartRead_mk`: a point
  `z₀` that `x₀.u` sends transversally to an interior point of a parametrized divisor is followed
  uniquely near `z₀` by a point `ζ c`, continuous in `c` near `c₀`, at which the slice of `f`
  meets the divisor, and meets it transversally. This is
  `SymplecticGeometry.exists_continuousOn_mem_range_transverse_continuation`, whose hypotheses on
  `f` are `thickened.continuousAt_chartRead_fiberTransport` and
  `thickened.eventually_mdifferentiableAt_and_continuousAt_mfderiv_chartRead_fiberTransport`.
  The continuation lemma asks for a manifold, which the disjoint union of the components of the
  normalization is not in the library, so it is applied on the component of `z₀`, and the result
  is carried to the normalization by `TauCeti.mfderiv_sigma`, as in
  `SymplecticGeometry.StableMap.ThickenedMap.exists_contMDiffAt_continuation_mem_markNbhd`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Theorem 9.2.10.
-/

public noncomputable section

open scoped Manifold ContDiff Topology
open TauCeti TauCeti.NodalGluing

namespace SymplecticGeometry

namespace StableMap

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ} {P : Type}
  {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)}

/-- **At the class of a representative, the map read along a fibre transport is its map.** Let
`x₀` be a thickened map and `σ` a partial diffeomorphism from `B × ℂ` to the smooth locus of the
family of the chart of `α`, over the base. For a point `z` of the normalization of `x₀` such that
`x₀.φ α z` is not a flag point and its lift `α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z)`
lies in the target of `σ`, transporting the lift to the fibre over
`thickened.chartBase A α c₀`, for `c₀` the class of `x₀`, and reading `c₀` there gives `x₀.u z`. -/
theorem thickened.chartRead_fiberTransport_normalizationLift_mk (α : A)
    (x₀ : ThickenedMap Jfam β A) (hx₀ : Finite (CategoryTheory.Aut x₀))
    {σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ)) (α.val.chart.B × ℂ) α.val.chart.Y ∞}
    (hσ : ∀ q ∈ σ.source, α.val.chart.family.proj (α.val.chart.family.incl (σ q)) = q.1)
    {z : Σ i, x₀.curve.X i} (hzf : x₀.φ α z ∉ flagPointSet (α.val.chart.fibre (x₀.b α)).data)
    (hzσ : α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z) ∈ σ.target) :
    thickened.chartRead A α (CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀)
      (σ.fiberTransport (thickened.chartBase A α
        (CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀))
        (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z))) = x₀.u z := by
  rw [thickened.chartBase_mk, PartialDiffeomorph.fiberTransport_eq_self hzσ
    ((σ.fst_symm_apply (f := α.val.chart.family.proj ∘ α.val.chart.family.incl) hσ hzσ).trans
      (α.val.chart.proj_incl_normalizationLift (x₀.b α) hzf))]
  exact thickened.chartRead_mk α x₀ hx₀
    (by rw [α.val.chart.incl_normalizationLift (x₀.b α) hzf, ThickenedMap.chartPoint_def])

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ F] [I.Boundaryless]
  [TopologicalSpace.PseudoMetrizableSpace M]
  [∀ γ : A, TopologicalSpace.PseudoMetrizableSpace γ.val.chart.X]

/-- **A transverse intersection point is followed in the thickened space.** Let `Jfam` be the
frozen family of a smooth family of almost complex structures, let the charts of all the data of
`A` have unfoldings, let `x₀` be a thickened map with class `c₀`, and let `σ` be a partial
diffeomorphism from `B × ℂ` to the smooth locus of the family of the chart of `α`, over the base,
with source a box `V ×ˢ D` such that `x₀.b α ∈ V`. Let `Z` be an open set of the normalization of
`x₀` such that, for `z ∈ Z`, `x₀.φ α z` is not a flag point and its lift
`lift z := α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z)` lies in the target of `σ`, and write
`f (c, z) := thickened.chartRead A α c (σ.fiberTransport (thickened.chartBase A α c) (lift z))`.

Let `z₀ ∈ Z` be sent by `x₀.u` to the image `p.ι y₀` of an interior point `y₀` of a parametrized
divisor `p`, with the ranges of the differentials of `x₀.u` at `z₀` and of `p.ι` at `y₀` spanning
the tangent space of `M`. Then for every neighbourhood `U` of `c₀` there are an open
neighbourhood `O ⊆ U` of `c₀`, a neighbourhood `W` of `z₀` and a map `ζ`, continuous on `O`, with
`ζ c₀ = z₀`, such that for `c ∈ O` the point `ζ c` is the only `z ∈ W` with `f (c, z)` in the
image of `p.ι`, and the ranges of the differentials of `f (c, ·)` at `ζ c` and of `p.ι` at each
`y` with `p.ι y = f (c, ζ c)` span the tangent space of `M`. -/
theorem thickened.exists_transverse_continuation_chartRead_mk
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, P) P ⊤, K.freezeSmooth = Jfam)
    (hA : ∀ γ : A, γ.val.chart.HasUnfoldings) (α : A) (x₀ : ThickenedMap Jfam β A)
    (hx₀ : Finite (CategoryTheory.Aut x₀)) {V : Set α.val.chart.B} {D : Set ℂ}
    {σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ)) (α.val.chart.B × ℂ) α.val.chart.Y ∞}
    (hV : IsOpen V) (hb₀ : x₀.b α ∈ V) (hs : σ.source = V ×ˢ D)
    (hσ : ∀ q ∈ σ.source, α.val.chart.family.proj (α.val.chart.family.incl (σ q)) = q.1)
    {Z : Set (Σ i, x₀.curve.X i)} (hZ : IsOpen Z)
    (hZf : ∀ z ∈ Z, x₀.φ α z ∉ flagPointSet (α.val.chart.fibre (x₀.b α)).data)
    (hZσ : ∀ z ∈ Z, α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z) ∈ σ.target)
    {z₀ : Σ i, x₀.curve.X i} (hz₀ : z₀ ∈ Z) (p : Divisor.Parametrization I M) {y₀ : p.N}
    (hy₀ : p.J.IsInteriorPoint y₀) (hu₀ : x₀.u z₀ = p.ι y₀)
    (htr : LinearMap.range (mfderiv 𝓘(ℝ, ℂ) I x₀.u z₀ : ℂ →L[ℝ] F).toLinearMap ⊔
      LinearMap.range (mfderiv p.J I p.ι y₀ : p.F →L[ℝ] F).toLinearMap = ⊤) :
    ∀ U ∈ 𝓝 (CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀),
      ∃ O : Set (thickened Jfam g n β A), IsOpen O ∧
        CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀ ∈ O ∧ O ⊆ U ∧ ∃ W ∈ 𝓝 z₀,
        ∃ ζ : thickened Jfam g n β A → Σ i, x₀.curve.X i,
          ζ (CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀) = z₀ ∧ ContinuousOn ζ O ∧
          ∀ c ∈ O, ζ c ∈ W ∧
            thickened.chartRead A α c (σ.fiberTransport (thickened.chartBase A α c)
              (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α (ζ c)))) ∈ Set.range p.ι ∧
            (∀ z ∈ W, thickened.chartRead A α c (σ.fiberTransport (thickened.chartBase A α c)
              (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z))) ∈ Set.range p.ι →
                z = ζ c) ∧
            ∀ y, p.ι y = thickened.chartRead A α c (σ.fiberTransport (thickened.chartBase A α c)
              (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α (ζ c)))) →
              LinearMap.range (mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ thickened.chartRead A α c
                (σ.fiberTransport (thickened.chartBase A α c)
                  (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z)))) (ζ c) :
                    ℂ →L[ℝ] F).toLinearMap ⊔
                LinearMap.range (mfderiv p.J I p.ι y : p.F →L[ℝ] F).toLinearMap = ⊤ := by
  set c₀ : thickened Jfam g n β A := CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀
  -- The library has no manifold structure on the normalization, a disjoint union, so the point
  -- is followed on its component `X i`, which is a real manifold.
  obtain ⟨i, w₀⟩ := z₀
  have : IsManifold 𝓘(ℝ, ℂ) 1 (x₀.curve.X i) :=
    IsManifold.restrictScalars_of_ne_zero 1 (m := ∞) (by simp) inferInstance
  set Z' : Set (x₀.curve.X i) := Sigma.mk i ⁻¹' Z
  have hZ' : IsOpen Z' := hZ.preimage continuous_sigmaMk
  have hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w : x₀.curve.X i ↦ x₀.φ α ⟨i, w⟩) :=
    (x₀.φ α).contMDiff_real.comp (contMDiff_sigmaMk i)
  have hlift : ContinuousOn
      (fun w : x₀.curve.X i ↦ α.val.chart.normalizationLift (x₀.b α) (x₀.φ α ⟨i, w⟩)) Z' :=
    (α.val.chart.continuousOn_normalizationLift (x₀.b α)).comp hφ.continuous.continuousOn
      fun w hw ↦ hZf _ hw
  -- The fibre coordinate of the lift is smooth off the flag points, by the unfoldings.
  have hψ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun w : x₀.curve.X i ↦
      (σ.symm (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α ⟨i, w⟩))).2) Z' := fun w hw ↦ by
    have hL := ((hA α).unfolding (x₀.b α)).contMDiffAt_normalizationLift (hZf _ hw)
    exact ((contMDiffAt_snd.comp w ((σ.symm.contMDiffAt (by simpa using hZσ _ hw)).comp w
      (hL.comp w (hφ w)))).of_le (by simp)).contMDiffWithinAt
  obtain ⟨hd, hc⟩ :=
    thickened.eventually_mdifferentiableAt_and_continuousAt_mfderiv_chartRead_fiberTransport
      hJ hA α hV (by rwa [thickened.chartBase_mk]) hs hσ hZ' hlift (fun w hw ↦ hZσ _ hw) hψ hz₀
      BoundarylessManifold.isInteriorPoint
  obtain ⟨hf, hfp⟩ := thickened.continuousAt_chartRead_fiberTransport α hV
    (by rwa [thickened.chartBase_mk]) hs hσ hZ' hlift (fun w hw ↦ hZσ _ hw) hz₀
  -- Near `w₀`, the slice at `c₀` is `x₀.u`, so its differential at `w₀` is that of `x₀.u`.
  have heq : (fun w : x₀.curve.X i ↦ thickened.chartRead A α c₀
      (σ.fiberTransport (thickened.chartBase A α c₀)
        (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α ⟨i, w⟩)))) =ᶠ[𝓝 w₀]
      x₀.u ∘ Sigma.mk i :=
    Filter.eventually_of_mem (hZ'.mem_nhds hz₀) fun w hw ↦
      thickened.chartRead_fiberTransport_normalizationLift_mk α x₀ hx₀ hσ (hZf _ hw) (hZσ _ hw)
  have htr' : LinearMap.range (mfderiv 𝓘(ℝ, ℂ) I (fun w : x₀.curve.X i ↦
      thickened.chartRead A α c₀ (σ.fiberTransport (thickened.chartBase A α c₀)
        (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α ⟨i, w⟩)))) w₀ :
          ℂ →L[ℝ] F).toLinearMap ⊔
      LinearMap.range (mfderiv p.J I p.ι y₀ : p.F →L[ℝ] F).toLinearMap = ⊤ := by
    rwa [heq.mfderiv_eq, ← mfderiv_sigma]
  intro U hU
  obtain ⟨O, hO, hc₀O, hOU, W, hW, ζ, hζ₀, hζc, hζ⟩ :=
    exists_continuousOn_mem_range_transverse_continuation p.ι.isEmbedding.isInducing
      (p.ι.contMDiff.contMDiffAt.of_le (by simp)) (heq.self_of_nhds.trans hu₀) hf hfp hd hc
      BoundarylessManifold.isInteriorPoint hy₀ htr' (p.finrank_real_complex_add_finrank ⟨y₀⟩)
      U hU
  refine ⟨O, hO, hc₀O, hOU, Sigma.mk i '' W, ?_, fun c ↦ ⟨i, ζ c⟩, congrArg (Sigma.mk i) hζ₀,
    continuous_sigmaMk.comp_continuousOn hζc, fun c hc ↦ ?_⟩
  · rw [← Topology.IsOpenEmbedding.sigmaMk.map_nhds_eq]
    exact Filter.image_mem_map hW
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hζ c hc
  refine ⟨Set.mem_image_of_mem _ h₁, h₂, ?_, fun y hy ↦ ?_⟩
  · rintro _ ⟨w, hw, rfl⟩ h
    exact congrArg (Sigma.mk i) (h₃ w hw h)
  · rw [mfderiv_sigma]
    exact h₄ y hy

end StableMap

end SymplecticGeometry

end
