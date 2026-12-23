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
* `SymplecticGeometry.StableMap.ThickenedMap.exists_isOpen_pairwise_disjoint_chartPoint_mem`:
  finitely many distinct points of the normalization of `x₀`, off the nodes and the marks, have
  pairwise disjoint open neighbourhoods in the total space of the chart of `α` that meet the
  points of no ordered mark of any thickened map. The points in the chart of distinct points off
  the nodes are distinct (`ThickenedMap.eq_of_chartPoint_eq`), and those of the ordered marks are
  the values of the closed sections of the marks (`ThickenedMap.chartPoint_marking_point_inl`,
  `CurveChart.isClosed_range_incl_markSection`).
* `SymplecticGeometry.StableMap.thickened.exists_continuousOn_isTransverse`: if `x₀.u` is
  transverse to the divisor of a datum `δ` and sends exactly `δ.r` points into it, these points
  are followed by continuous maps `ζ k` into the chart of `α` over a neighbourhood `O` of `c₀`, and
  every representative of every class in `O` is transverse to that divisor, with the points that
  it sends into the divisor exactly those whose points in the chart are the `ζ k c`. Each point
  is followed by `thickened.exists_transverse_continuation_chartPoint`, inside disjoint
  neighbourhoods; `thickened.eventually_inter_subset`, with the closed set of the points over the
  divisor, rules out other points near `c₀`, and `thickened.eventually_forall_u_notMem` keeps the
  boundary of the divisor missed.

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

/-- **An ordered mark in the chart.** The point that a thickened map `x` assigns in the chart of
`α` to its `i`-th ordered mark is the value at `x.b α` of the section of the `i`-th ordered mark
of that chart. -/
theorem ThickenedMap.chartPoint_marking_point_inl (x : ThickenedMap Jfam β A) (α : A)
    (i : Fin n) :
    x.chartPoint α (x.curve.marking.point (.inl i)) =
      α.val.chart.family.incl (α.val.chart.markSection (.inl i) (x.b α)) := by
  rw [α.val.chart.incl_markSection, ThickenedMap.chartPoint_def, ← x.marking_point_inl α i,
    AuxiliaryIso.apply_inl]

/-- **Off the nodes, the point in the chart determines the point of the normalization.** If two
points of the normalization of a thickened map have the same point in the chart of `α` and the
first is not a flag point, they are equal. -/
theorem ThickenedMap.eq_of_chartPoint_eq (x : ThickenedMap Jfam β A) (α : A)
    {w w' : Σ i, x.curve.X i} (hw : w ∉ flagPointSet x.curve.data)
    (h : x.chartPoint α w = x.chartPoint α w') : w = w' :=
  eq_of_mk_eq_of_notMem_flagPointSet hw ((x.chartPoint_eq_chartPoint_iff α).mp h)

/-- **Disjoint neighbourhoods in the chart of points off the nodes and the marks.** For finitely
many distinct points `z₀ k` of the normalization of a thickened map `x₀`, none of them a flag point
or an ordered mark, there are pairwise disjoint open sets `W k` of the total space of the chart of
`α` with `x₀.chartPoint α (z₀ k) ∈ W k`, such that no point of the normalization of any thickened
map whose point in the chart of `α` lies in some `W k` is an ordered mark. -/
theorem ThickenedMap.exists_isOpen_pairwise_disjoint_chartPoint_mem (x₀ : ThickenedMap Jfam β A)
    (α : A) {ι : Type*} [Finite ι] {z₀ : ι → Σ i, x₀.curve.X i} (hz₀ : Function.Injective z₀)
    (hf : ∀ k, z₀ k ∉ flagPointSet x₀.curve.data ∪ Set.range x₀.curve.marking.point) :
    ∃ W : ι → Set α.val.chart.X, (∀ k, IsOpen (W k) ∧ x₀.chartPoint α (z₀ k) ∈ W k) ∧
      Pairwise (Function.onFun Disjoint W) ∧
      ∀ (x : ThickenedMap Jfam β A) (z : Σ i, x.curve.X i) (k : ι), x.chartPoint α z ∈ W k →
        z ∉ Set.range x.curve.marking.point := by
  -- The values of the ordered marks in the total space form a closed set `K`.
  set K : Set α.val.chart.X := ⋃ i : Fin n,
    Set.range (α.val.chart.family.incl ∘ α.val.chart.markSection (.inl i))
  have hK : IsClosed K :=
    isClosed_iUnion_of_finite fun i ↦ α.val.chart.isClosed_range_incl_markSection (.inl i)
  have hK₀ (k : ι) : x₀.chartPoint α (z₀ k) ∉ K := by
    intro hk
    obtain ⟨i, b, hb⟩ := Set.mem_iUnion.mp hk
    obtain rfl : b = x₀.b α := by
      rw [← α.val.chart.proj_incl_markSection (.inl i) b, ← x₀.proj_chartPoint α (z₀ k)]
      exact congrArg _ hb
    rw [Function.comp_apply, ← x₀.chartPoint_marking_point_inl] at hb
    exact hf k (Or.inr ⟨.inl i,
      x₀.eq_of_chartPoint_eq α (x₀.curve.marking.point_notMem_flagPointSet _) hb⟩)
  have hinj : Function.Injective fun k ↦ x₀.chartPoint α (z₀ k) := fun k l h ↦
    hz₀ (x₀.eq_of_chartPoint_eq α (fun h' ↦ hf k (Or.inl h')) h)
  obtain ⟨U, hU, hUd⟩ := (Set.finite_range fun k ↦ x₀.chartPoint α (z₀ k)).t2_separation
  refine ⟨fun k ↦ U (x₀.chartPoint α (z₀ k)) ∩ Kᶜ, fun k ↦ ⟨(hU _).2.inter hK.isOpen_compl,
    (hU _).1, hK₀ k⟩, fun k l hkl ↦ (hUd (Set.mem_range_self k) (Set.mem_range_self l)
      (hinj.ne hkl)).mono Set.inter_subset_left Set.inter_subset_left, ?_⟩
  rintro x z k ⟨-, hz⟩ ⟨i | e, rfl⟩
  · exact hz (Set.mem_iUnion.mpr ⟨i, x.b α, (x.chartPoint_marking_point_inl α i).symm⟩)
  · exact e.elim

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

variable [T2Space M]

open scoped TauCeti.ComplexManifold in
/-- **Transverse intersections persist in the thickened space.** Let `Jfam` be the frozen family
of a smooth family of almost complex structures, let the charts of all the data of `A` have
unfoldings, let `α ∈ A`, and let `x₀` be a thickened map with class `c₀`. Let `δ` be a thickening
datum such that `x₀.u` is transverse to the divisor of `δ` and sends exactly `δ.r` points into it,
listed without repetition by `z₀ : Fin δ.r → _`.

Then there are an open neighbourhood `O` of `c₀` and maps `ζ k` from the thickened space to the
smooth locus of the chart of `α`, for `k : Fin δ.r`, continuous on `O`, with `ζ k c₀` sent to
`x₀.chartPoint α (z₀ k)` by the inclusion of the smooth locus, such that for every `c ∈ O` the
images of the `ζ k c` in the total space lie over `thickened.chartBase A α c` and are pairwise
distinct, and every thickened map `x` of class `c` is transverse to the divisor of `δ`, with the
points that `x.u` sends into the divisor exactly those whose point in the chart of `α` is the
image of some `ζ k c`. Transversality includes that these points are neither flag points nor
ordered marks.

This is a step of the proof of [Pardon2016], Theorem 9.2.10. -/
theorem thickened.exists_continuousOn_isTransverse
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, P) P ⊤, K.freezeSmooth = Jfam)
    (hA : ∀ γ : A, γ.val.chart.HasUnfoldings) (α : A) (x₀ : ThickenedMap Jfam β A)
    (hx₀ : Finite (CategoryTheory.Aut x₀)) (δ : Datum I M g n)
    (hT : IsTransverse x₀.curve.marking x₀.u δ.divisor) {z₀ : Fin δ.r → Σ i, x₀.curve.X i}
    (hz₀ : Function.Injective z₀) (hz₀D : Set.range z₀ = transversePoints x₀.u δ.divisor) :
    ∃ O : Set (thickened Jfam g n β A), IsOpen O ∧
      CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀ ∈ O ∧
      ∃ ζ : Fin δ.r → thickened Jfam g n β A → α.val.chart.Y, (∀ k, ContinuousOn (ζ k) O) ∧
        (∀ k, α.val.chart.family.incl (ζ k (CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀)) =
          x₀.chartPoint α (z₀ k)) ∧
        ∀ c ∈ O, (∀ k, α.val.chart.family.proj (α.val.chart.family.incl (ζ k c)) =
            thickened.chartBase A α c) ∧
          Function.Injective (fun k ↦ α.val.chart.family.incl (ζ k c)) ∧
          ∀ (x : ThickenedMap Jfam β A) (hx : Finite (CategoryTheory.Aut x)),
            CategoryTheory.ObjectProperty.IsoClasses.mk x hx = c →
            IsTransverse x.curve.marking x.u δ.divisor ∧
            ∀ z, x.u z ∈ δ.divisor.carrier ↔
              ∃ k, x.chartPoint α z = α.val.chart.family.incl (ζ k c) := by
  classical
  set c₀ : thickened Jfam g n β A := CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀
  obtain ⟨p, hpc, hpb⟩ := δ.divisor.exists_parametrization
  have hmem (k : Fin δ.r) : x₀.u (z₀ k) ∈ δ.divisor.carrier :=
    mem_transversePoints.mp (hz₀D ▸ Set.mem_range_self k)
  have hnf (k : Fin δ.r) : z₀ k ∉ flagPointSet x₀.curve.data ∪ Set.range x₀.curve.marking.point :=
    hT.notMem_flagPointSet_union_range _ (hmem k)
  choose y hy using fun k ↦ (hpc ▸ hmem k : x₀.u (z₀ k) ∈ Set.range p.ι)
  -- Disjoint open neighbourhoods `W' k` of the points of `x₀` in the chart, away from the marks.
  obtain ⟨W', hW', hW'd, hKx⟩ := x₀.exists_isOpen_pairwise_disjoint_chartPoint_mem α hz₀ hnf
  -- Each point is followed in the chart.
  choose O hO hc₀O _ W hW hzW ζ hζc hζ₀ hζO hζx using fun k ↦
    thickened.exists_transverse_continuation_chartPoint hJ hA α x₀ hx₀ (z₀ := z₀ k)
      (fun h ↦ hnf k (Or.inl ((AuxiliaryIso.apply_mem_flagPointSet_iff _ _).mp h))) p
      ((p.J.isInteriorPoint_or_isBoundaryPoint (y k)).resolve_right fun hb ↦
        hT.notMem_boundary (z₀ k) (hpb ▸ ⟨y k, hb, hy k⟩))
      (hy k).symm (hT.range_mfderiv_sup_range_mfderiv (z₀ k) p hpc (y k) (hy k))
      Set.univ Filter.univ_mem
  -- Near `c₀`, the boundary of the divisor stays missed, and the points sent into the divisor
  -- have their points in the chart in the union of the `W k ∩ W' k`.
  have hbd : IsClosed δ.divisor.boundary := by
    rw [← hpb]
    exact ((ModelWithCorners.isClosed_boundary (I := p.J) (M := p.N) (n := ∞)
      (by simp)).isCompact.image (map_continuous p.ι)).isClosed
  have hS : IsClosed (Prod.fst ⁻¹' δ.divisor.carrier : Set (M × ((γ : A) → γ.val.chart.X))) :=
    δ.divisor.isCompact_carrier.isClosed.preimage continuous_fst
  have hev := (thickened.eventually_forall_u_notMem (Finset.ne_empty_of_mem α.property) x₀ hx₀
    hbd hT.notMem_boundary).and (thickened.eventually_inter_subset α hS
      (isOpen_iUnion fun k ↦ (hW k).inter (hW' k).1) (W := ⋃ k, W k ∩ W' k) (c₀ := c₀) (by
        rw [graph_mk]
        rintro q ⟨hq, hqS⟩
        obtain ⟨w, rfl⟩ := x₀.mem_chartImage_iff.mp hq
        obtain ⟨k, rfl⟩ : w ∈ Set.range z₀ := hz₀D ▸ mem_transversePoints.mpr hqS
        exact Set.mem_iUnion.mpr ⟨k, hzW k, (hW' k).2⟩))
  obtain ⟨O', hO'ev, hO', hc₀O'⟩ := mem_nhds_iff.mp hev
  have hζc' (k : Fin δ.r) : ContinuousOn (fun c ↦ α.val.chart.family.incl (ζ k c)) (O k) :=
    α.val.chart.family.isOpenEmbedding_incl.continuous.comp_continuousOn (hζc k)
  refine ⟨O' ∩ ⋂ k, O k ∩ (fun c ↦ α.val.chart.family.incl (ζ k c)) ⁻¹' W' k,
    hO'.inter (isOpen_iInter_of_finite fun k ↦ (hζc' k).isOpen_inter_preimage (hO k) (hW' k).1),
    ⟨hc₀O', Set.mem_iInter.mpr fun k ↦ ⟨hc₀O k, by
      rw [Set.mem_preimage, hζ₀ k]; exact (hW' k).2⟩⟩, ζ,
    fun k ↦ (hζc k).mono fun c hc ↦ (Set.mem_iInter.mp hc.2 k).1, hζ₀, ?_⟩
  rintro c ⟨hcO', hcO⟩
  have hcO (k : Fin δ.r) := Set.mem_iInter.mp hcO k
  refine ⟨fun k ↦ (hζO k c (hcO k).1).1, fun k l hkl ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (hW'd hne) (hcO k).2 (hkl ▸ (hcO l).2), ?_⟩
  rintro x hx rfl
  obtain ⟨hbx, hsub⟩ := hO'ev hcO'
  -- A point sent into the divisor has its point in the chart in some `W k ∩ W' k`.
  have hkey (z : Σ i, x.curve.X i) (hz : x.u z ∈ δ.divisor.carrier) :
      ∃ k, x.chartPoint α z ∈ W k ∩ W' k := by
    have hm := x.mk_mem_chartImage z
    rw [graph_mk] at hsub
    exact Set.mem_iUnion.mp (hsub ⟨hm, hz⟩)
  have hiff (z : Σ i, x.curve.X i) : x.u z ∈ δ.divisor.carrier ↔
      ∃ k, x.chartPoint α z =
        α.val.chart.family.incl (ζ k (CategoryTheory.ObjectProperty.IsoClasses.mk x hx)) := by
    refine ⟨fun hz ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · obtain ⟨k, hkW, -⟩ := hkey z hz
      exact ⟨k, ((hζx k _ (hcO k).1 x hx rfl z hkW).1.mp (hpc ▸ hz))⟩
    · rw [← hpc]
      exact (hζx k _ (hcO k).1 x hx rfl z (hk ▸ (hζO k _ (hcO k).1).2)).1.mpr hk
  refine ⟨(isTransverse_iff_of_range_eq hpc).mpr ⟨hbx x hx rfl, fun z hz ↦ ?_, fun z y' hy' ↦ ?_⟩,
    hiff⟩
  · obtain ⟨k, hkW, hkW'⟩ := hkey z hz
    have h := (hζx k _ (hcO k).1 x hx rfl z hkW).1.mp (hpc ▸ hz)
    obtain ⟨hφ, -⟩ := (hζx k _ (hcO k).1 x hx rfl z hkW).2 h
    rintro (hf | hm)
    · exact hφ ((AuxiliaryIso.apply_mem_flagPointSet_iff _ _).mpr hf)
    · exact hKx x z k hkW' hm
  · have hz : x.u z ∈ δ.divisor.carrier := hpc ▸ ⟨y', hy'⟩
    obtain ⟨k, hkW, -⟩ := hkey z hz
    have h := (hζx k _ (hcO k).1 x hx rfl z hkW).1.mp (hpc ▸ hz)
    exact ((hζx k _ (hcO k).1 x hx rfl z hkW).2 h).2 y' hy'

end StableMap

end SymplecticGeometry

end
