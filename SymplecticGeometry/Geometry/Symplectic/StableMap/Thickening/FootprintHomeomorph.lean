/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.SliceRegularity
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.Transversality.IntersectionContinuation
import SymplecticGeometry.Geometry.Symplectic.StableMap.FibreChart
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Extension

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

* `SymplecticGeometry.StableMap.thickened.fiberTransport_chartBase_normalizationLift_mk`: at
  `c₀`, the transport along `σ` fixes the lift of each point off the flag points whose lift
  lies in the target of `σ`.
* `SymplecticGeometry.StableMap.thickened.chartRead_fiberTransport_normalizationLift_mk`: at
  `c₀`, the slice of `f` is `x₀.u` on the points off the flag points whose lift lies in the
  target of `σ`.
* `SymplecticGeometry.StableMap.thickened.exists_transverse_continuation_chartRead_mk`: a point
  `z₀` that `x₀.u` sends transversally to an interior point of a parametrized divisor is followed
  uniquely near `z₀` by a point `ζ c`, continuous in `c` near `c₀`, at which the slice of `f`
  meets the divisor, and meets it transversally. This is
  `SymplecticGeometry.exists_continuousOn_mem_range_transverse_continuation`, applied on the
  normalization with Tau Ceti's scoped manifold structure on it. The regularity of the slices of
  `f` comes from
  `thickened.eventually_mdifferentiableAt_and_continuousAt_mfderiv_chartRead_fiberTransport_mk`,
  the continuity of `f` from `thickened.continuousAt_chartRead_fiberTransport`, and the
  transversality at `c₀` from the slice there being `x₀.u`.
* `SymplecticGeometry.StableMap.thickened.exists_transverse_continuation_chartPoint`: the same
  point, read in the total space of the chart of `α` and stated for every representative of
  every class near `c₀`, where the continued point lies in `W` and in the fibre over the base
  point of the class. A fibre chart `σ` around the lift of `x₀.φ α z₀`
  (`SymplecticGeometry.NodalCurveFamily.exists_fibreChart`) supplies the map `f`; the continued
  point is transported along `σ`; an open set `W` of the total space around
  `x₀.chartPoint α z₀` is cut out by the fibre coordinate of `σ`, which is a local
  diffeomorphism on the normalization of `x₀`; `thickened.chartRead_mk` turns the statement on
  the normalization of `x₀` into one for any representative `x`; and
  `ThickenedMap.range_mfderiv_u_eq_range_mfderiv_chartRead_fiberTransport` carries
  transversality over to `x.u`.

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

/-- **At the class of a representative, the fibre transport fixes the lift.** Let `x₀` be a
thickened map and `σ` a partial diffeomorphism from `B × ℂ` to the smooth locus of the family of the
chart of `α`, over the base. For a point `z` of the normalization of `x₀` such that `x₀.φ α z` is
not a flag point and its lift `α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z)` lies in the
target of `σ`, transporting the lift to the fibre over `thickened.chartBase A α c₀`, for `c₀` the
class of `x₀`, gives the lift back. -/
theorem thickened.fiberTransport_chartBase_normalizationLift_mk (α : A)
    (x₀ : ThickenedMap Jfam β A) (hx₀ : Finite (CategoryTheory.Aut x₀))
    {σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ)) (α.val.chart.B × ℂ) α.val.chart.Y ∞}
    (hσ : ∀ q ∈ σ.source, α.val.chart.family.proj (α.val.chart.family.incl (σ q)) = q.1)
    {z : Σ i, x₀.curve.X i} (hzf : x₀.φ α z ∉ flagPointSet (α.val.chart.fibre (x₀.b α)).data)
    (hzσ : α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z) ∈ σ.target) :
    σ.fiberTransport (thickened.chartBase A α
        (CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀))
      (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z)) =
      α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z) := by
  rw [thickened.chartBase_mk]
  exact PartialDiffeomorph.fiberTransport_eq_self hzσ
    ((σ.fst_symm_apply (f := α.val.chart.family.proj ∘ α.val.chart.family.incl) hσ hzσ).trans
      (α.val.chart.proj_incl_normalizationLift (x₀.b α) hzf))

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
  rw [thickened.fiberTransport_chartBase_normalizationLift_mk α x₀ hx₀ hσ hzf hzσ]
  exact thickened.chartRead_mk α x₀ hx₀
    (by rw [α.val.chart.incl_normalizationLift (x₀.b α) hzf, ThickenedMap.chartPoint_def])

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ F] [I.Boundaryless]
  [TopologicalSpace.PseudoMetrizableSpace M]
  [∀ γ : A, TopologicalSpace.PseudoMetrizableSpace γ.val.chart.X]

open scoped TauCeti.ComplexManifold in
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
  obtain ⟨hd, hc⟩ :=
    thickened.eventually_mdifferentiableAt_and_continuousAt_mfderiv_chartRead_fiberTransport_mk
      hJ hA α x₀ hx₀ hV hb₀ hs hσ hZ hZf hZσ hz₀
  obtain ⟨hf, hfp⟩ := thickened.continuousAt_chartRead_fiberTransport α hV
    (by rwa [thickened.chartBase_mk]) hs hσ hZ ((α.val.chart.continuousOn_normalizationLift
      (x₀.b α)).comp (x₀.φ α).contMDiff_real.continuous.continuousOn hZf) hZσ hz₀
  -- Near `z₀`, the slice at `c₀` is `x₀.u`, so its differential at `z₀` is that of `x₀.u`.
  have heq : (fun z ↦ thickened.chartRead A α c₀ (σ.fiberTransport (thickened.chartBase A α c₀)
      (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z)))) =ᶠ[𝓝 z₀] x₀.u :=
    Filter.eventually_of_mem (hZ.mem_nhds hz₀) fun z hz ↦
      thickened.chartRead_fiberTransport_normalizationLift_mk α x₀ hx₀ hσ (hZf z hz) (hZσ z hz)
  exact exists_continuousOn_mem_range_transverse_continuation
    (f := fun q : thickened Jfam g n β A × (Σ i, x₀.curve.X i) ↦ thickened.chartRead A α q.1
      (σ.fiberTransport (thickened.chartBase A α q.1)
        (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α q.2))))
    p.ι.isEmbedding.isInducing (p.ι.contMDiff.contMDiffAt.of_le (by simp))
    (heq.self_of_nhds.trans hu₀) hf hfp hd hc BoundarylessManifold.isInteriorPoint hy₀
    (by rwa [heq.mfderiv_eq]) (p.finrank_real_complex_add_finrank ⟨y₀⟩)

open scoped TauCeti.ComplexManifold in
/-- **A transverse intersection point, followed in the chart for every representative.** Let
`Jfam` be the frozen family of a smooth family of almost complex structures, let the charts of
all the data of `A` have unfoldings, let `α ∈ A`, and let `x₀` be a thickened map with class
`c₀`. Let `z₀` be a point of the normalization of `x₀` such that `x₀.φ α z₀` is not a flag point
and `x₀.u z₀ = p.ι y₀` for an interior point `y₀` of a parametrized divisor `p`, with the ranges
of the differentials of `x₀.u` at `z₀` and of `p.ι` at `y₀` spanning the tangent space of `M`.

Then for every neighbourhood `U` of `c₀` there are an open neighbourhood `O ⊆ U` of `c₀`, an open
set `W` of the total space of the chart of `α` containing `x₀.chartPoint α z₀`, and a map `ζ`
from the thickened space to the smooth locus of that chart, continuous on `O`, whose value at
`c₀` is sent to `x₀.chartPoint α z₀` by the inclusion of the smooth locus, such that for every
`c ∈ O` the image of `ζ c` lies in `W`, in the fibre over `thickened.chartBase A α c`, and the
following holds for every thickened map `x` of class `c` and every point `z` of its normalization
with `x.chartPoint α z ∈ W`: `x.u z` lies in the image of `p.ι` exactly when
`x.chartPoint α z` is the image of `ζ c`; and then `x.φ α z` is not a flag point, and the ranges
of the differentials of `x.u` at `z` and of `p.ι` at each `y` with `p.ι y = x.u z` span the
tangent space of `M`.

This is a step of the proof of [Pardon2016], Theorem 9.2.10. -/
theorem thickened.exists_transverse_continuation_chartPoint
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, P) P ⊤, K.freezeSmooth = Jfam)
    (hA : ∀ γ : A, γ.val.chart.HasUnfoldings) (α : A) (x₀ : ThickenedMap Jfam β A)
    (hx₀ : Finite (CategoryTheory.Aut x₀)) {z₀ : Σ i, x₀.curve.X i}
    (hz₀ : x₀.φ α z₀ ∉ flagPointSet (α.val.chart.fibre (x₀.b α)).data)
    (p : Divisor.Parametrization I M) {y₀ : p.N}
    (hy₀ : p.J.IsInteriorPoint y₀) (hu₀ : x₀.u z₀ = p.ι y₀)
    (htr : LinearMap.range (mfderiv 𝓘(ℝ, ℂ) I x₀.u z₀ : ℂ →L[ℝ] F).toLinearMap ⊔
      LinearMap.range (mfderiv p.J I p.ι y₀ : p.F →L[ℝ] F).toLinearMap = ⊤) :
    ∀ U ∈ 𝓝 (CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀),
      ∃ O : Set (thickened Jfam g n β A), IsOpen O ∧
        CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀ ∈ O ∧ O ⊆ U ∧
        ∃ W : Set α.val.chart.X, IsOpen W ∧ x₀.chartPoint α z₀ ∈ W ∧
        ∃ ζ : thickened Jfam g n β A → α.val.chart.Y, ContinuousOn ζ O ∧
          α.val.chart.family.incl (ζ (CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀)) =
            x₀.chartPoint α z₀ ∧
          (∀ c ∈ O, α.val.chart.family.proj (α.val.chart.family.incl (ζ c)) =
              thickened.chartBase A α c ∧ α.val.chart.family.incl (ζ c) ∈ W) ∧
          ∀ c ∈ O, ∀ (x : ThickenedMap Jfam β A) (hx : Finite (CategoryTheory.Aut x)),
            CategoryTheory.ObjectProperty.IsoClasses.mk x hx = c →
            ∀ z, x.chartPoint α z ∈ W →
              (x.u z ∈ Set.range p.ι ↔ x.chartPoint α z = α.val.chart.family.incl (ζ c)) ∧
              (x.chartPoint α z = α.val.chart.family.incl (ζ c) →
                x.φ α z ∉ flagPointSet (α.val.chart.fibre (x.b α)).data ∧
                ∀ y, p.ι y = x.u z →
                  LinearMap.range (mfderiv 𝓘(ℝ, ℂ) I x.u z : ℂ →L[ℝ] F).toLinearMap ⊔
                    LinearMap.range (mfderiv p.J I p.ι y : p.F →L[ℝ] F).toLinearMap = ⊤) := by
  intro U hU
  set c₀ : thickened Jfam g n β A := CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀
  set L : (Σ i, x₀.curve.X i) → α.val.chart.Y :=
    fun z ↦ α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z) with hL
  -- A fibre chart `σ` around the lift of `x₀.φ α z₀`, and the points `Z` that it sees.
  obtain ⟨V, D, σ, hV, hbV, -, hs, hzσ, hσ⟩ := α.val.chart.family.exists_fibreChart (L z₀)
  rw [α.val.chart.proj_incl_normalizationLift (x₀.b α) hz₀] at hbV
  set Z : Set (Σ i, x₀.curve.X i) := x₀.φ α ⁻¹'
    ((flagPointSet (α.val.chart.fibre (x₀.b α)).data)ᶜ ∩
      α.val.chart.normalizationLift (x₀.b α) ⁻¹' σ.target)
  have hZ : IsOpen Z := (α.val.chart.isOpen_compl_flagPointSet_inter_preimage_normalizationLift
    (x₀.b α) σ.open_target).preimage (x₀.φ α).continuous
  have hz₀Z : z₀ ∈ Z := ⟨hz₀, hzσ⟩
  have hLZ : ∀ z ∈ Z, α.val.chart.family.incl (L z) = x₀.chartPoint α z := fun z hz ↦ by
    rw [hL, α.val.chart.incl_normalizationLift (x₀.b α) hz.1, ThickenedMap.chartPoint_def]
  -- The continuation on the normalization of `x₀`, over the classes whose base lies in `V`.
  have hU' : U ∩ thickened.chartBase A α ⁻¹' V ∈ 𝓝 c₀ :=
    Filter.inter_mem hU ((thickened.continuous_chartBase α).continuousAt.preimage_mem_nhds
      (by rw [thickened.chartBase_mk]; exact hV.mem_nhds hbV))
  obtain ⟨O₀, hO₀, hc₀O₀, hO₀U, W₀, hW₀, ζ₀, hζ₀, hζ₀c, hζ₀O⟩ :=
    thickened.exists_transverse_continuation_chartRead_mk hJ hA α x₀ hx₀ hV hbV hs hσ hZ
      (fun z hz ↦ hz.1) (fun z hz ↦ hz.2) hz₀Z p hy₀ hu₀ htr _ hU'
  have hbO : ∀ c ∈ O₀, thickened.chartBase A α c ∈ V := fun c hc ↦ (hO₀U hc).2
  -- The fibre coordinate `ψ` of the lift is a local diffeomorphism at `z₀`, so it sends the
  -- neighbourhood `W₀ ∩ Z` of `z₀` onto a neighbourhood of `ψ z₀`.
  set ψ : (Σ i, x₀.curve.X i) → ℂ := fun z ↦ (σ.symm (L z)).2
  have hψl := ((hA α).unfolding (x₀.b α)).isLocalDiffeomorphAt_snd_symm_normalizationLift_comp
    hσ (x₀.φ α) hz₀ hzσ
  have hT : ψ '' (W₀ ∩ Z) ∈ 𝓝 (ψ z₀) :=
    hψl.image_mem_nhds (Filter.inter_mem hW₀ (hZ.mem_nhds hz₀Z))
  obtain ⟨T, hTψ, hTo, hψT⟩ := mem_nhds_iff.mp hT
  -- The open set of the smooth locus whose fibre coordinate lies in `T`, and its image `W`.
  set S : Set α.val.chart.Y := σ.target ∩ σ.symm ⁻¹' (Set.univ ×ˢ T)
  have hS : IsOpen S := σ.isOpen_inter_preimage_symm (isOpen_univ.prod hTo)
  -- A point of `S` is the transport, to the point of the base under it, of the lift of a point
  -- of `W₀ ∩ Z`.
  have hSψ : ∀ y ∈ S, ∃ w ∈ W₀ ∩ Z, y = σ.fiberTransport
      (α.val.chart.family.proj (α.val.chart.family.incl y)) (L w) := by
    rintro y ⟨hyt, -, hyT⟩
    obtain ⟨w, hw, hwy⟩ := hTψ hyT
    exact ⟨w, hw, σ.eq_fiberTransport_of_snd_symm_eq
      (f := α.val.chart.family.proj ∘ α.val.chart.family.incl) hσ hyt hwy⟩
  -- The classes whose continued point lies in `Z` and has fibre coordinate in `T`.
  have hLc : ContinuousOn L Z :=
    (α.val.chart.continuousOn_normalizationLift (x₀.b α)).comp
      (x₀.φ α).continuous.continuousOn fun z (hz : z ∈ Z) ↦ hz.1
  have hψc : ContinuousOn ψ Z :=
    continuous_snd.comp_continuousOn (σ.symm.contMDiffOn.continuousOn.comp hLc fun z hz ↦ hz.2)
  have hO : IsOpen (O₀ ∩ ζ₀ ⁻¹' (Z ∩ ψ ⁻¹' T)) :=
    hζ₀c.isOpen_inter_preimage hO₀ (hψc.isOpen_inter_preimage hZ hTo)
  refine ⟨O₀ ∩ ζ₀ ⁻¹' (Z ∩ ψ ⁻¹' T), hO,
    ⟨hc₀O₀, by rw [Set.mem_preimage, hζ₀]; exact ⟨hz₀Z, hψT⟩⟩,
    fun c hc ↦ (hO₀U hc.1).1, α.val.chart.family.incl '' S,
    α.val.chart.family.isOpenEmbedding_incl.isOpenMap _ hS,
    ⟨L z₀, ⟨hzσ, trivial, hψT⟩, hLZ z₀ hz₀Z⟩,
    fun c ↦ σ.fiberTransport (thickened.chartBase A α c) (L (ζ₀ c)), ?_, ?_, ?_, ?_⟩
  · have hζZ : Set.MapsTo ζ₀ (O₀ ∩ ζ₀ ⁻¹' (Z ∩ ψ ⁻¹' T)) Z := fun c hc ↦ hc.2.1
    exact (σ.contMDiffOn_fiberTransport hs).continuousOn.comp
      ((thickened.continuous_chartBase α).continuousOn.prodMk
        (hLc.comp (hζ₀c.mono Set.inter_subset_left) hζZ))
      fun c hc ↦ ⟨hbO c hc.1, (hζZ hc).2⟩
  · dsimp only
    rw [hζ₀, thickened.fiberTransport_chartBase_normalizationLift_mk α x₀ hx₀ hσ hz₀ hzσ]
    exact hLZ z₀ hz₀Z
  · -- The continued point lies over the base point of `c`, and in `W`.
    rintro c ⟨hcO, hcZ, hcT⟩
    have hb := hbO c hcO
    refine ⟨σ.apply_fiberTransport (f := α.val.chart.family.proj ∘ α.val.chart.family.incl) hσ
      hs hb hcZ.2, _, ⟨σ.fiberTransport_mem_target hs hb hcZ.2, trivial, ?_⟩, rfl⟩
    rw [σ.symm_fiberTransport hs hb hcZ.2]
    exact hcT
  rintro c ⟨hcO, hcZ, -⟩ x hx rfl z ⟨y, hyS, hyz⟩
  dsimp only
  have hb : x.b α ∈ V := by simpa only [thickened.chartBase_mk] using hbO _ hcO
  -- At a point whose image in the chart is the transport of the lift of `w`, the map of `x` is
  -- the slice at `w`.
  have hux : ∀ w, x.chartPoint α z = α.val.chart.family.incl (σ.fiberTransport (x.b α) (L w)) →
      x.u z = thickened.chartRead A α (CategoryTheory.ObjectProperty.IsoClasses.mk x hx)
        (σ.fiberTransport (thickened.chartBase A α
          (CategoryTheory.ObjectProperty.IsoClasses.mk x hx)) (L w)) := fun w h ↦ by
    rw [thickened.chartBase_mk]
    exact (thickened.chartRead_mk α x hx h).symm
  rw [thickened.chartBase_mk]
  obtain ⟨w, ⟨hwW, -⟩, hwy⟩ := hSψ y hyS
  rw [hyz, x.proj_chartPoint] at hwy
  have hzw : x.chartPoint α z = α.val.chart.family.incl (σ.fiberTransport (x.b α) (L w)) := by
    rw [← hyz, hwy]
  obtain ⟨-, hζr, hζu, hζt⟩ := hζ₀O _ hcO
  refine ⟨⟨fun hr ↦ ?_, fun h ↦ ?_⟩, fun h ↦ ?_⟩
  · rw [← hζu w hwW (hux w hzw ▸ hr)]
    exact hzw
  · rw [hux _ h]
    exact hζr
  -- The image of `z` in the chart lies in the smooth locus, so `z` is not a flag point.
  have hz : z ∉ flagPointSet x.curve.data :=
    (x.chartPoint_mem_smoothLocus_iff α z).mp
      (α.val.chart.family.mem_smoothLocus_iff.mpr ⟨_, h.symm⟩)
  have hzf : x.φ α z ∉ flagPointSet (α.val.chart.fibre (x.b α)).data :=
    (AuxiliaryIso.apply_mem_flagPointSet_iff _ _).not.mpr hz
  refine ⟨hzf, fun y' hy' ↦ ?_⟩
  have hr := ThickenedMap.range_mfderiv_u_eq_range_mfderiv_chartRead_fiberTransport (hA α) x hx
    hσ hcZ.1 hcZ.2 (PartialDiffeomorph.mk_snd_symm_mem_source hs hb hcZ.2) hzf h
  have := hζt y' (hy'.trans (hux _ h))
  rwa [hr]

end StableMap

end SymplecticGeometry

end
