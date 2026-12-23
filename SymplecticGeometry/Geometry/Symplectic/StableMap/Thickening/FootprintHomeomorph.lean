/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.SliceRegularity
import SymplecticGeometry.Geometry.Manifold.Transversality.IntersectionContinuation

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
  `SymplecticGeometry.exists_continuousOn_mem_range_transverse_continuation`, applied on the
  normalization with Tau Ceti's scoped manifold structure on it. The regularity of the slices of
  `f` comes from
  `thickened.eventually_mdifferentiableAt_and_continuousAt_mfderiv_chartRead_fiberTransport_mk`,
  the continuity of `f` from `thickened.continuousAt_chartRead_fiberTransport`, and the
  transversality at `c₀` from the slice there being `x₀.u`.
* `SymplecticGeometry.StableMap.thickened.eventually_forall_u_notMem`: if `x₀.u` misses a closed
  set `K` of `M`, so does `x.u` for every representative `x` of every class near `c₀`. This is
  `thickened.eventually_inter_subset` with `S = K ×ˢ univ` and `W = ∅`.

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

section Avoidance

variable [TopologicalSpace P]

/-- **Representatives of nearby classes keep missing a closed set.** Let `x₀` be a thickened map
of the thickened space of `A`, for `A` with a datum `α`, and let `K` be a closed subset of `M`
that `x₀.u` misses. Then for every class `c` in a neighbourhood of the class of `x₀`, every
thickened map `x` of class `c` has `x.u` missing `K`. -/
theorem thickened.eventually_forall_u_notMem (α : A) (x₀ : ThickenedMap Jfam β A)
    (hx₀ : Finite (CategoryTheory.Aut x₀)) {K : Set M} (hK : IsClosed K)
    (h : ∀ z, x₀.u z ∉ K) :
    ∀ᶠ c in 𝓝 (CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀),
      ∀ (x : ThickenedMap Jfam β A) (hx : Finite (CategoryTheory.Aut x)),
        CategoryTheory.ObjectProperty.IsoClasses.mk x hx = c → ∀ z, x.u z ∉ K := by
  -- The points of the image in the charts over `K` have their `α`-coordinates in `∅`.
  have h₀ : ((graph Jfam β A (CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀)).2.1 :
      Set (M × ((γ : A) → γ.val.chart.X))) ∩ K ×ˢ Set.univ ⊆
        (fun q ↦ q.2 α) ⁻¹' (∅ : Set α.val.chart.X) := by
    rintro q ⟨hq, hqK, -⟩
    rw [graph_mk] at hq
    obtain ⟨w, rfl⟩ := x₀.mem_chartImage_iff.mp hq
    exact h w hqK
  filter_upwards [thickened.eventually_inter_subset α (hK.prod isClosed_univ) isOpen_empty h₀]
    with c hc x hx hxc z hz
  subst hxc
  have hm : (x.u z, fun γ ↦ x.chartPoint γ z) ∈
      (graph Jfam β A (CategoryTheory.ObjectProperty.IsoClasses.mk x hx)).2.1 :=
    graph_mk x hx ▸ x.mk_mem_chartImage z
  exact hc ⟨hm, hz, Set.mem_univ _⟩

end Avoidance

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

end StableMap

end SymplecticGeometry

end
