/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.SliceRegularity
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Transition
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.Transversality.IntersectionContinuation
import SymplecticGeometry.Geometry.Symplectic.StableMap.FibreChart
import SymplecticGeometry.Geometry.Symplectic.StableMap.NormalizationLift
import TauCeti.Topology.ContinuousOn.Extension

/-!
# Transverse intersections persist for presented maps
For a presented map `x₀` over a finite set `A` of thickening data, a datum `α ∈ A`, and a fibre
chart `σ` of the family of the chart of `α`, the map
`f (x, z) := x.chartRead α (σ.fiberTransport (x.presentation α).b (lift z))`, with `lift z` the lift
of `(x₀.presentation α).φ z` to the smooth locus of the chart, reads every presented map `x` near
`x₀` on the normalization of `x₀`. At `x = x₀` its slice is `x₀.u` near the points that `σ` sees.
This file follows, along `x`, the points where the slices of `f` meet a parametrized divisor
transversally, towards the homeomorphism axiom of the footprint maps in the proof of [Pardon2016],
Theorem 9.2.10. The statements concern presented maps (`SymplecticGeometry.StableMap.PresentedMap`),
and so apply to the thickened maps, whose classes are read through
`SymplecticGeometry.StableMap.thickened.toPresented`.

* `SymplecticGeometry.StableMap.PresentedMap.chartRead_fiberTransport_normalizationLift`: the
  slice of `f` at `x₀` is `x₀.u` on the points off the flag points whose lift lies in the target
  of `σ`.
* `SymplecticGeometry.StableMap.PresentedMap.exists_transverse_continuation_chartRead`: a point
  `z₀` that `x₀.u` sends transversally to an interior point of a parametrized divisor is followed
  uniquely near `z₀` by a point `ζ x`, continuous in `x` near `x₀`, at which the slice of `f`
  meets the divisor, and meets it transversally. This is
  `SymplecticGeometry.exists_continuousOn_mem_range_transverse_continuation`, applied on the
  normalization with Tau Ceti's scoped manifold structure on it. The regularity of the slices of
  `f` comes from
  `PresentedMap.eventually_mdifferentiableAt_and_continuousAt_mfderiv_chartRead_fiberTransport`,
  the continuity of `f` from `PresentedMap.continuousAt_chartRead_fiberTransport`, and the
  transversality at `x₀` from the slice there being `x₀.u`.
* `SymplecticGeometry.StableMap.PresentedMap.exists_transverse_continuation_chartPoint`: the same
  point, read in the total space of the chart of `α`, where the continued point lies in an open
  set `W` and in the fibre over `(x.presentation α).b`, and the statement is about the points of the
  normalization of each `x`. A fibre chart `σ` around the lift of `(x₀.presentation α).φ z₀`
  (`SymplecticGeometry.NodalCurveFamily.exists_fibreChart`) supplies the map `f`; the continued
  point is transported along `σ`; the set `W` is cut out by the fibre coordinate of `σ`, which is
  a local diffeomorphism on the normalization of `x₀`; `PresentedMap.chartRead_eq_of_chartPoint_eq`
  turns the statement on the normalization of `x₀` into one on that of `x`; and
  `PresentedMap.range_mfderiv_u_eq_range_mfderiv_chartRead_fiberTransport` carries
  transversality over to `x.u`.
* `SymplecticGeometry.StableMap.PresentedMap.exists_isOpen_pairwise_disjoint_chartPoint_mem`:
  finitely many distinct points of the normalization of `x₀`, off the nodes and the marks, have
  pairwise disjoint open neighbourhoods in the total space of the chart of `α` that meet the points
  of no ordered mark of any presented map. The points in the chart of distinct points off the nodes
  are distinct (`CurveChart.Presentation.eq_of_chartPoint_eq`), and those of the ordered marks are
  the values of the closed sections of the marks
  (`CurveChart.Presentation.chartPoint_marking_point_inl`,
  `CurveChart.isClosed_range_incl_markSection`).
* `SymplecticGeometry.StableMap.PresentedMap.exists_continuousOn_isTransverse`: if `x₀.u` is
  transverse to the divisor of a datum `δ` and sends exactly `δ.r` points into it, these points
  are followed by continuous maps `ζ k` into the chart of `α` over a neighbourhood `O` of `x₀`,
  and every presented map in `O` is transverse to that divisor, with the points that it sends
  into the divisor exactly those whose points in the chart are the `ζ k x`. Each point is
  followed by `PresentedMap.exists_transverse_continuation_chartPoint`, inside disjoint
  neighbourhoods; `PresentedMap.eventually_inter_subset`, with the closed set of the points over
  the divisor, rules out other points near `x₀`, and `PresentedMap.eventually_forall_u_notMem`
  keeps the boundary of the divisor missed.
* `SymplecticGeometry.StableMap.PresentedMap.newMarkingIso`: for a presented map `x` and a position
  `((x.presentation α).b, y)` of new marks of the chart of `α` (`CurveChart.newMarkPositions`), the
  isomorphism `(x.presentation α).φ`, read from the curve of `x` marked by its ordered marks and the
  points `PresentedMap.newMarkPoint` over the `y k` (`PresentedMap.newMarking`) to the fibre of the
  chart over `(x.presentation α).b` with the new marks `y` (`CurveChart.fibreWithMarks`). Its point
  in the total space of the chart is `(x.presentation α).chartPoint`
  (`PresentedMap.fibreHomeomorph_mk_newMarkingIso`). The arrow `AuxiliaryIso.withAuxiliary` does not
  apply, since the new marks are labelled by `Fin r'` and the extra marks of
  `(x.presentation α).marking` by `Fin α.val.r`; `AuxiliaryIso.withAuxiliaryOfApplyEq` allows new
  labels.
* `SymplecticGeometry.StableMap.PresentedMap.mk_mem_newMarkPositions`: pairwise distinct points
  of the smooth locus that are the points in the chart of points of `x` off the ordered marks
  form, with `(x.presentation α).b`, a position of new marks.
* `SymplecticGeometry.StableMap.PresentedMap.exists_transition_newMarkingIso`: given, in
  addition, a family of charts with transitions (`StableMap.HasTransitions`) that contains the
  chart of `δ` and an arrow `ψ₀` from the curve of `x₀`, with the `z₀ k` as extra marks, to a
  fibre of the chart of `δ`, every presented map near `x₀`, marked by the points over the
  `ζ k x`, gets an arrow to a fibre of the chart of `δ` over a base point that depends
  continuously on `x` and agrees with `ψ₀` at `x₀`. The arrow is `PresentedMap.newMarkingIso`
  followed by the arrow of one transition (`CurveChart.Transition`), taken through the arrow at
  `x₀` made of the inverse of `x₀.newMarkingIso` and `ψ₀`; the neighbourhood is shrunk to the
  presented maps whose position of new marks lies in the open set of the transition.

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

namespace PresentedMap

/-- **The map read along a fibre transport at `x₀` is the map of `x₀`.** Let `x₀` be a presented map
and `σ` a partial diffeomorphism from `B × ℂ` to the smooth locus of the family of the chart of `α`,
over the base. For a point `z` of the normalization of `x₀` such that `(x₀.presentation α).φ z` is
not a flag point and its lift
`α.val.chart.normalizationLift (x₀.presentation α).b ((x₀.presentation α).φ z)` lies in the target
of `σ`, transporting the lift to the fibre over `(x₀.presentation α).b` and reading `x₀` there gives
`x₀.u z`. -/
theorem chartRead_fiberTransport_normalizationLift (x₀ : PresentedMap Jfam β A) (α : A)
    {σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ)) (α.val.chart.B × ℂ) α.val.chart.Y ∞}
    (hσ : ∀ q ∈ σ.source, α.val.chart.family.proj (α.val.chart.family.incl (σ q)) = q.1)
    {z : Σ i, x₀.curve.X i}
        (hzf : (x₀.presentation α).φ z ∉ flagPointSet
            (α.val.chart.fibre (x₀.presentation α).b).data)
    (hzσ : α.val.chart.normalizationLift (x₀.presentation α).b ((x₀.presentation α).φ z) ∈
        σ.target) :
    x₀.chartRead α (σ.fiberTransport (x₀.presentation α).b
      (α.val.chart.normalizationLift (x₀.presentation α).b ((x₀.presentation α).φ z))) =
          x₀.u z := by
  rw [PartialDiffeomorph.fiberTransport_def,
    (α.val.chart.apply_mk_snd_symm_normalizationLift hσ hzf hzσ).2]
  exact x₀.chartRead_eq_of_chartPoint_eq α
    (by rw [α.val.chart.incl_normalizationLift_eq_pointOf _ hzf,
        CurveChart.Presentation.chartPoint_apply])

/-- **Disjoint neighbourhoods in the chart of points off the nodes and the marks.** For finitely
many distinct points `z₀ k` of the normalization of a presented map `x₀`, none of them a flag point
or an ordered mark, there are pairwise disjoint open sets `W k` of the total space of the chart of
`α` with `(x₀.presentation α).chartPoint (z₀ k) ∈ W k`, such that no point of the normalization of
any presented map whose point in the chart of `α` lies in some `W k` is an ordered mark. -/
theorem exists_isOpen_pairwise_disjoint_chartPoint_mem (x₀ : PresentedMap Jfam β A)
    (α : A) {ι : Type*} [Finite ι] {z₀ : ι → Σ i, x₀.curve.X i} (hz₀ : Function.Injective z₀)
    (hf : ∀ k, z₀ k ∉ flagPointSet x₀.curve.data ∪ Set.range x₀.curve.marking.point) :
    ∃ W : ι → Set α.val.chart.X, (∀ k, IsOpen (W k) ∧ (x₀.presentation α).chartPoint (z₀ k) ∈ W k) ∧
      Pairwise (Function.onFun Disjoint W) ∧
      ∀ (x : PresentedMap Jfam β A) (z : Σ i, x.curve.X i) (k : ι), (x.presentation α).chartPoint z
          ∈ W k →
        z ∉ Set.range x.curve.marking.point := by
  -- The values of the ordered marks in the total space form a closed set `K`.
  set K : Set α.val.chart.X := ⋃ i : Fin n,
    Set.range (α.val.chart.family.incl ∘ α.val.chart.markSection (.inl i))
  have hK : IsClosed K :=
    isClosed_iUnion_of_finite fun i ↦ α.val.chart.isClosed_range_incl_markSection (.inl i)
  have hK₀ (k : ι) : (x₀.presentation α).chartPoint (z₀ k) ∉ K := by
    intro hk
    obtain ⟨i, b, hb⟩ := Set.mem_iUnion.mp hk
    obtain rfl : b = (x₀.presentation α).b := by
      rw [← α.val.chart.proj_incl_markSection (.inl i) b, ← (x₀.presentation α).proj_chartPoint
          (z₀ k)]
      exact congrArg _ hb
    rw [Function.comp_apply, ← (x₀.presentation α).chartPoint_marking_point_inl] at hb
    exact hf k (Or.inr ⟨.inl i,
      (x₀.presentation α).eq_of_chartPoint_eq (x₀.curve.marking.point_notMem_flagPointSet _) hb⟩)
  have hinj : Function.Injective fun k ↦ (x₀.presentation α).chartPoint (z₀ k) := fun k l h ↦
    hz₀ ((x₀.presentation α).eq_of_chartPoint_eq (fun h' ↦ hf k (Or.inl h')) h)
  obtain ⟨U, hU, hUd⟩ :=
      (Set.finite_range fun k ↦ (x₀.presentation α).chartPoint (z₀ k)).t2_separation
  refine ⟨fun k ↦ U ((x₀.presentation α).chartPoint (z₀ k)) ∩ Kᶜ,
      fun k ↦ ⟨(hU _).2.inter hK.isOpen_compl,
    (hU _).1, hK₀ k⟩, fun k l hkl ↦ (hUd (Set.mem_range_self k) (Set.mem_range_self l)
      (hinj.ne hkl)).mono Set.inter_subset_left Set.inter_subset_left, ?_⟩
  rintro x z k ⟨-, hz⟩ ⟨i | e, rfl⟩
  · exact hz (Set.mem_iUnion.mpr
      ⟨i, (x.presentation α).b, ((x.presentation α).chartPoint_marking_point_inl i).symm⟩)
  · exact e.elim

/-! ### The points over new marks in the chart of a datum -/

section NewMarks

variable (x : PresentedMap Jfam β A) (α : A) {r' : ℕ} {y : Fin r' → α.val.chart.Y}
  (hy : ((x.presentation α).b, y) ∈ α.val.chart.newMarkPositions r')

/-- **The points over new marks.** For a position `((x.presentation α).b, y)` of new marks of the
chart of `α`, the point `k` is the point of the normalization of `x` that `(x.presentation α).φ`
sends to the point of the normalization of the fibre over `y k` (`CurveChart.fibrePoint`); its point
in the chart is `y k` (`PresentedMap.chartPoint_newMarkPoint`). -/
def newMarkPoint (k : Fin r') : Σ i, x.curve.X i :=
  (x.presentation α).φ.symm (α.val.chart.fibrePoint (x.presentation α).b (y k)
    (CurveChart.proj_incl_of_mem_newMarkPositions hy k))

/-- The isomorphism `(x.presentation α).φ` sends the point over the new mark `k` to the point of the
normalization of the fibre over `y k`. -/
@[simp]
theorem φ_newMarkPoint (k : Fin r') :
    (x.presentation α).φ (x.newMarkPoint α hy k) =
      α.val.chart.fibrePoint (x.presentation α).b (y k)
          (CurveChart.proj_incl_of_mem_newMarkPositions hy k) :=
  (x.presentation α).φ.apply_symm_apply _

/-- **The point in the chart of the point over a new mark is that mark.** -/
@[simp]
theorem chartPoint_newMarkPoint (k : Fin r') :
    (x.presentation α).chartPoint (x.newMarkPoint α hy k) = α.val.chart.family.incl (y k) := by
  rw [CurveChart.Presentation.chartPoint_apply, CurveChart.pointOf_def, φ_newMarkPoint,
      CurveChart.fibreHomeomorph_mk_fibrePoint]

/-- **The points over new marks can replace the extra marks of a datum**: they are pairwise
distinct, and none is a flag point or an ordered mark. -/
theorem newMarkPoint_mem_auxiliaryPositions :
    x.newMarkPoint α hy ∈ (x.presentation α).marking.auxiliaryPositions := by
  rw [← (x.presentation α).φ.comp_mem_auxiliaryPositions_iff]
  convert CurveChart.fibrePoint_mem_auxiliaryPositions hy using 1
  exact funext (x.φ_newMarkPoint α hy)

/-- **The point over a new mark is the only point with that point in the chart.**
A point of the normalization of `x` whose point in the chart of `α` is `y k` is the point over
the new mark `k`. -/
theorem eq_newMarkPoint_iff {z : Σ i, x.curve.X i} {k : Fin r'} :
    z = x.newMarkPoint α hy k ↔ (x.presentation α).chartPoint z =
        α.val.chart.family.incl (y k) := by
  refine ⟨fun h ↦ h ▸ x.chartPoint_newMarkPoint α hy k, fun h ↦ ?_⟩
  refine ((x.presentation α).eq_of_chartPoint_eq
    ((Marking.mem_auxiliaryPositions_iff.mp (x.newMarkPoint_mem_auxiliaryPositions α hy)).2 k).1
    ?_).symm
  rw [chartPoint_newMarkPoint, h]

/-- **The marking by the points over new marks**: the marking of the curve of `x` that keeps the
ordered marks and has the points over the new marks as its extra marks, labelled by `Fin r'`
(`Marking.withAuxiliary`). -/
def newMarking : Marking x.curve.data (Fin n ⊕ Fin r') :=
  (x.presentation α).marking.withAuxiliary _ (x.newMarkPoint_mem_auxiliaryPositions α hy)

/-- The marking by the points over new marks replaces the extra marks of
`(x.presentation α).marking` by the points over the new marks. -/
theorem newMarking_def :
    x.newMarking α hy =
      (x.presentation α).marking.withAuxiliary _ (x.newMarkPoint_mem_auxiliaryPositions α hy) :=
  (rfl)

/-- The marking by the points over new marks keeps the ordered marks. -/
@[simp]
theorem newMarking_point_inl (i : Fin n) :
    (x.newMarking α hy).point (.inl i) = x.curve.marking.point (.inl i) := by
  rw [newMarking_def, Marking.point_withAuxiliary_inl, (x.presentation α).marking_point_inl]

/-- The extra mark `k` of the marking by the points over new marks is the point over the new mark
`k`. -/
@[simp]
theorem newMarking_point_inr (k : Fin r') :
    (x.newMarking α hy).point (.inr k) = x.newMarkPoint α hy k := by
  rw [newMarking_def, Marking.point_withAuxiliary_inr]

/-- **The extra marks of the marking by the points over new marks are the points sent into a
divisor** `D`, when the points that `x.u` sends into `D` are those whose points in the chart of
`α` are the new marks `y k`. -/
theorem range_newMarking_point_inr {D : Divisor I M}
    (h : ∀ z, x.u z ∈ D.carrier ↔ ∃ k, (x.presentation α).chartPoint z = α.val.chart.family.incl
        (y k)) :
    Set.range (fun k ↦ (x.newMarking α hy).point (.inr k)) = transversePoints x.u D := by
  ext z
  simp only [newMarking_point_inr, Set.mem_range, mem_transversePoints, h z]
  exact exists_congr fun k ↦ eq_comm.trans (x.eq_newMarkPoint_iff α hy)

/-- **The curve of `x`, marked by the points over new marks, is the fibre with these new marks.**
The isomorphism `(x.presentation α).φ`, read from the marking by the points over the new marks to
the fibre of the chart of `α` over `(x.presentation α).b` with the new marks `y`
(`AuxiliaryIso.withAuxiliaryOfApplyEq`, `CurveChart.fibreWithMarks`). -/
def newMarkingIso :
    AuxiliaryIso 𝓘(ℂ) ∞ (x.newMarking α hy)
        (α.val.chart.fibreWithMarks (x.presentation α).b y hy).marking :=
  (x.presentation α).φ.withAuxiliaryOfApplyEq (x.newMarkPoint_mem_auxiliaryPositions α hy)
      (Equiv.refl _)
    fun k ↦ x.φ_newMarkPoint α hy k

/-- The isomorphism of nodal curves underlying `x.newMarkingIso α hy` is that of
`(x.presentation α).φ`. -/
@[simp]
theorem toIso_newMarkingIso :
    -- Stated at the type of the right side: the type of the left side agrees with it only up
    -- to unfolding `fibreWithMarks`, so `simp` could not close the `a = a` it leaves at that type.
    @Eq (Iso 𝓘(ℂ) ∞ x.curve.data (α.val.chart.fibre (x.presentation α).b).data)
      (x.newMarkingIso α hy).toIso (x.presentation α).φ.toIso :=
  AuxiliaryIso.toIso_withAuxiliaryOfApplyEq ..

/-- The isomorphism `x.newMarkingIso α hy` acts as `(x.presentation α).φ`. -/
@[simp]
theorem coe_newMarkingIso :
    -- Stated at the type of the right side: the type of the left side agrees with it only up
    -- to unfolding `fibreWithMarks`, so `simp` could not close the `a = a` it leaves at that type.
    @Eq ((Σ i, x.curve.X i) → Σ i, (α.val.chart.fibre (x.presentation α).b).X i)
      ⇑(x.newMarkingIso α hy) ⇑(x.presentation α).φ :=
  AuxiliaryIso.coe_withAuxiliaryOfApplyEq ..

/-- **The point in the chart through the curve with new marks is the point in the chart**: the image
in the total space of the chart of `α` of `x.newMarkingIso α hy z` is
`(x.presentation α).chartPoint z`. -/
theorem fibreHomeomorph_mk_newMarkingIso (z : Σ i, x.curve.X i) :
    (α.val.chart.fibreHomeomorph (x.presentation α).b (Quotient.mk _ (x.newMarkingIso α hy z)) :
      α.val.chart.X) = (x.presentation α).chartPoint z := by
  rw [coe_newMarkingIso, CurveChart.Presentation.chartPoint_apply, CurveChart.pointOf_def]

end NewMarks

/-- **Points in the chart of points off the ordered marks are positions of new marks.** If the `y k`
are pairwise distinct and each `y k` is the point in the chart of `α` of a point of the
normalization of `x` that is not an ordered mark, then `((x.presentation α).b, y)` is a position of
new marks of the chart of `α`. -/
theorem mk_mem_newMarkPositions (x : PresentedMap Jfam β A) (α : A) {r' : ℕ}
    {y : Fin r' → α.val.chart.Y} (hy : Function.Injective y) {z : Fin r' → Σ i, x.curve.X i}
    (hz : ∀ k, (x.presentation α).chartPoint (z k) = α.val.chart.family.incl (y k))
    (hzm : ∀ k, z k ∉ Set.range x.curve.marking.point) :
    ((x.presentation α).b, y) ∈ α.val.chart.newMarkPositions r' := by
  refine α.val.chart.mem_newMarkPositions_iff.mpr
    ⟨fun k ↦ hz k ▸ (x.presentation α).proj_chartPoint (z k), hy, fun k a h ↦ hzm k ⟨.inl a, ?_⟩⟩
  refine (x.presentation α).eq_of_chartPoint_eq (x.curve.marking.point_notMem_flagPointSet _) ?_
  rw [CurveChart.Presentation.chartPoint_marking_point_inl, hz, h]

variable [TopologicalSpace P] {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [ChartedSpace HP P] [IsManifold IP ∞ P]
  [FiniteDimensional ℝ F] [I.Boundaryless] [TopologicalSpace.PseudoMetrizableSpace M]

open scoped TauCeti.ComplexManifold in
/-- **A transverse intersection point is followed along presented maps.** Let `Jfam` be the frozen
family of a smooth family of almost complex structures, let `x₀` be a presented map, and let `σ` be
a partial diffeomorphism from `B × ℂ` to the smooth locus of the family of the chart of `α`, over
the base, with source a box `V ×ˢ D` such that `(x₀.presentation α).b ∈ V`. Let `Z` be an open set
of the normalization of `x₀` such that, for `z ∈ Z`, `(x₀.presentation α).φ z` is not a flag point
and its lift
`lift z := α.val.chart.normalizationLift (x₀.presentation α).b ((x₀.presentation α).φ z)` lies in
the target of `σ`, and write
`f (x, z) := x.chartRead α (σ.fiberTransport (x.presentation α).b (lift z))`.

Let `z₀ ∈ Z` be sent by `x₀.u` to the image `p.ι y₀` of an interior point `y₀` of a parametrized
divisor `p`, with the ranges of the differentials of `x₀.u` at `z₀` and of `p.ι` at `y₀` spanning
the tangent space of `M`. Then for every neighbourhood `U` of `x₀` there are an open
neighbourhood `O ⊆ U` of `x₀`, a neighbourhood `W` of `z₀` and a map `ζ`, continuous on `O`, with
`ζ x₀ = z₀`, such that for `x ∈ O` the point `ζ x` is the only `z ∈ W` with `f (x, z)` in the
image of `p.ι`, and the ranges of the differentials of `f (x, ·)` at `ζ x` and of `p.ι` at each
`y` with `p.ι y = f (x, ζ x)` span the tangent space of `M`. -/
theorem exists_transverse_continuation_chartRead
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M IP P ⊤, K.freezeSmooth = Jfam)
    (α : A) (x₀ : PresentedMap Jfam β A) {V : Set α.val.chart.B} {D : Set ℂ}
    {σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ)) (α.val.chart.B × ℂ) α.val.chart.Y ∞}
    (hV : IsOpen V) (hb₀ : (x₀.presentation α).b ∈ V) (hs : σ.source = V ×ˢ D)
    (hσ : ∀ q ∈ σ.source, α.val.chart.family.proj (α.val.chart.family.incl (σ q)) = q.1)
    {Z : Set (Σ i, x₀.curve.X i)} (hZ : IsOpen Z)
    (hZf : ∀ z ∈ Z, (x₀.presentation α).φ z ∉ flagPointSet
        (α.val.chart.fibre (x₀.presentation α).b).data)
    (hZσ : ∀ z ∈ Z, α.val.chart.normalizationLift (x₀.presentation α).b ((x₀.presentation α).φ z) ∈
        σ.target)
    {z₀ : Σ i, x₀.curve.X i} (hz₀ : z₀ ∈ Z) (p : Divisor.Parametrization I M) {y₀ : p.N}
    (hy₀ : p.J.IsInteriorPoint y₀) (hu₀ : x₀.u z₀ = p.ι y₀)
    (htr : LinearMap.range (mfderiv 𝓘(ℝ, ℂ) I x₀.u z₀ : ℂ →L[ℝ] F).toLinearMap ⊔
      LinearMap.range (mfderiv p.J I p.ι y₀ : p.F →L[ℝ] F).toLinearMap = ⊤) :
    ∀ U ∈ 𝓝 x₀, ∃ O : Set (PresentedMap Jfam β A), IsOpen O ∧ x₀ ∈ O ∧ O ⊆ U ∧ ∃ W ∈ 𝓝 z₀,
      ∃ ζ : PresentedMap Jfam β A → Σ i, x₀.curve.X i, ζ x₀ = z₀ ∧ ContinuousOn ζ O ∧
        ∀ x ∈ O, ζ x ∈ W ∧
          x.chartRead α (σ.fiberTransport (x.presentation α).b
            (α.val.chart.normalizationLift (x₀.presentation α).b ((x₀.presentation α).φ (ζ x)))) ∈
                Set.range p.ι ∧
          (∀ z ∈ W, x.chartRead α (σ.fiberTransport (x.presentation α).b
            (α.val.chart.normalizationLift (x₀.presentation α).b ((x₀.presentation α).φ z))) ∈
                Set.range p.ι → z = ζ x) ∧
          ∀ y, p.ι y = x.chartRead α (σ.fiberTransport (x.presentation α).b
              (α.val.chart.normalizationLift (x₀.presentation α).b ((x₀.presentation α).φ (ζ x)))) →
            LinearMap.range (mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ x.chartRead α
              (σ.fiberTransport (x.presentation α).b
                (α.val.chart.normalizationLift (x₀.presentation α).b ((x₀.presentation α).φ z))))
                    (ζ x) :
                  ℂ →L[ℝ] F).toLinearMap ⊔
              LinearMap.range (mfderiv p.J I p.ι y : p.F →L[ℝ] F).toLinearMap = ⊤ := by
  have hlift : ContinuousOn
      (fun z ↦ α.val.chart.normalizationLift (x₀.presentation α).b ((x₀.presentation α).φ z)) Z :=
    (α.val.chart.continuousOn_normalizationLift (x₀.presentation α).b).comp
      (x₀.presentation α).φ.contMDiff_real.continuous.continuousOn hZf
  obtain ⟨hd, hc⟩ := eventually_mdifferentiableAt_and_continuousAt_mfderiv_chartRead_fiberTransport
    hJ α x₀ hV hb₀ hs hσ hZ hZf hZσ hz₀
  obtain ⟨hf, hfp⟩ := continuousAt_chartRead_fiberTransport α hV hb₀ hs hσ hZ hlift hZσ hz₀
  -- Near `z₀`, the slice at `x₀` is `x₀.u`, so its differential at `z₀` is that of `x₀.u`.
  have heq : (fun z ↦ x₀.chartRead α (σ.fiberTransport (x₀.presentation α).b
      (α.val.chart.normalizationLift (x₀.presentation α).b ((x₀.presentation α).φ z)))) =ᶠ[𝓝 z₀]
          x₀.u :=
    Filter.eventually_of_mem (hZ.mem_nhds hz₀) fun z hz ↦
      x₀.chartRead_fiberTransport_normalizationLift α hσ (hZf z hz) (hZσ z hz)
  exact exists_continuousOn_mem_range_transverse_continuation
    (f := fun q : PresentedMap Jfam β A × (Σ i, x₀.curve.X i) ↦ q.1.chartRead α
      (σ.fiberTransport (q.1.presentation α).b
          (α.val.chart.normalizationLift (x₀.presentation α).b ((x₀.presentation α).φ q.2))))
    p.ι.isEmbedding.isInducing (p.ι.contMDiff.contMDiffAt.of_le (by simp))
    (heq.self_of_nhds.trans hu₀) hf hfp hd hc BoundarylessManifold.isInteriorPoint hy₀
    (by rwa [heq.mfderiv_eq]) (p.finrank_real_complex_add_finrank ⟨y₀⟩)

open scoped TauCeti.ComplexManifold in
/-- **A transverse intersection point, followed in the chart along presented maps.** Let `Jfam` be
the frozen family of a smooth family of almost complex structures, let `α ∈ A`, and let `x₀` be a
presented map. Let `z₀` be a point of the normalization of `x₀` such that `(x₀.presentation α).φ z₀`
is not a flag point and `x₀.u z₀ = p.ι y₀` for an interior point `y₀` of a parametrized divisor `p`,
with the ranges of the differentials of `x₀.u` at `z₀` and of `p.ι` at `y₀` spanning the tangent
space of `M`.
Then for every neighbourhood `U` of `x₀` there are an open neighbourhood `O ⊆ U` of `x₀`, an open
set `W` of the total space of the chart of `α` containing `(x₀.presentation α).chartPoint z₀`, and a
map `ζ` from the presented maps to the smooth locus of that chart, continuous on `O`, whose value at
`x₀` is sent to `(x₀.presentation α).chartPoint z₀` by the inclusion of the smooth locus, such that
for every `x ∈ O` the image of `ζ x` lies in `W`, in the fibre over `(x.presentation α).b`, and the
following holds for every point `z` of the normalization of `x` with
`(x.presentation α).chartPoint z ∈ W`: `x.u z` lies in the image of `p.ι` exactly when
`(x.presentation α).chartPoint z` is the image of `ζ x`; and then `(x.presentation α).φ z` is not a
flag point, and the ranges of the differentials of `x.u` at `z` and of `p.ι` at each `y` with
`p.ι y = x.u z` span the tangent space of `M`.

This is a step of the proof of [Pardon2016], Theorem 9.2.10. -/
theorem exists_transverse_continuation_chartPoint
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M IP P ⊤, K.freezeSmooth = Jfam)
    (α : A) (x₀ : PresentedMap Jfam β A) {z₀ : Σ i, x₀.curve.X i}
    (hz₀ : (x₀.presentation α).φ z₀ ∉ flagPointSet (α.val.chart.fibre (x₀.presentation α).b).data)
    (p : Divisor.Parametrization I M) {y₀ : p.N}
    (hy₀ : p.J.IsInteriorPoint y₀) (hu₀ : x₀.u z₀ = p.ι y₀)
    (htr : LinearMap.range (mfderiv 𝓘(ℝ, ℂ) I x₀.u z₀ : ℂ →L[ℝ] F).toLinearMap ⊔
      LinearMap.range (mfderiv p.J I p.ι y₀ : p.F →L[ℝ] F).toLinearMap = ⊤) :
    ∀ U ∈ 𝓝 x₀, ∃ O : Set (PresentedMap Jfam β A), IsOpen O ∧ x₀ ∈ O ∧ O ⊆ U ∧
      ∃ W : Set α.val.chart.X, IsOpen W ∧ (x₀.presentation α).chartPoint z₀ ∈ W ∧
      ∃ ζ : PresentedMap Jfam β A → α.val.chart.Y, ContinuousOn ζ O ∧
        α.val.chart.family.incl (ζ x₀) = (x₀.presentation α).chartPoint z₀ ∧
        (∀ x ∈ O, α.val.chart.family.proj (α.val.chart.family.incl (ζ x)) = (x.presentation α).b ∧
          α.val.chart.family.incl (ζ x) ∈ W) ∧
        ∀ x ∈ O, ∀ z, (x.presentation α).chartPoint z ∈ W →
          (x.u z ∈ Set.range p.ι ↔ (x.presentation α).chartPoint z = α.val.chart.family.incl (ζ x))
              ∧
          ((x.presentation α).chartPoint z = α.val.chart.family.incl (ζ x) →
            (x.presentation α).φ z ∉ flagPointSet (α.val.chart.fibre (x.presentation α).b).data ∧
            ∀ y, p.ι y = x.u z →
              LinearMap.range (mfderiv 𝓘(ℝ, ℂ) I x.u z : ℂ →L[ℝ] F).toLinearMap ⊔
                LinearMap.range (mfderiv p.J I p.ι y : p.F →L[ℝ] F).toLinearMap = ⊤) := by
  intro U hU
  set L : (Σ i, x₀.curve.X i) → α.val.chart.Y :=
    fun z ↦ α.val.chart.normalizationLift (x₀.presentation α).b ((x₀.presentation α).φ z) with hL
  -- A fibre chart `σ` around the lift of `(x₀.presentation α).φ z₀`, and the points `Z` that it
  -- sees.
  obtain ⟨V, D, σ, hV, hbV, -, hs, hzσ, hσ⟩ := α.val.chart.family.exists_fibreChart (L z₀)
  rw [α.val.chart.proj_incl_normalizationLift (x₀.presentation α).b hz₀] at hbV
  set Z : Set (Σ i, x₀.curve.X i) := (x₀.presentation α).φ ⁻¹'
    ((flagPointSet (α.val.chart.fibre (x₀.presentation α).b).data)ᶜ ∩
      α.val.chart.normalizationLift (x₀.presentation α).b ⁻¹' σ.target)
  have hZ : IsOpen Z := (α.val.chart.isOpen_compl_flagPointSet_inter_preimage_normalizationLift
    (x₀.presentation α).b σ.open_target).preimage (x₀.presentation α).φ.continuous
  have hz₀Z : z₀ ∈ Z := ⟨hz₀, hzσ⟩
  have hLZ : ∀ z ∈ Z, α.val.chart.family.incl (L z) = (x₀.presentation α).chartPoint z :=
      fun z hz ↦ by
    rw [hL, α.val.chart.incl_normalizationLift_eq_pointOf _ hz.1,
        CurveChart.Presentation.chartPoint_apply]
  -- The continuation on the normalization of `x₀`, over the presented maps whose base lies in
  -- `V`.
  have hU' : U ∩ (fun x : PresentedMap Jfam β A ↦ (x.presentation α).b) ⁻¹' V ∈ 𝓝 x₀ :=
    Filter.inter_mem hU ((continuous_b α).continuousAt.preimage_mem_nhds (hV.mem_nhds hbV))
  obtain ⟨O₀, hO₀, hx₀O₀, hO₀U, W₀, hW₀, ζ₀, hζ₀, hζ₀c, hζ₀O⟩ :=
    exists_transverse_continuation_chartRead hJ α x₀ hV hbV hs hσ hZ
      (fun z hz ↦ hz.1) (fun z hz ↦ hz.2) hz₀Z p hy₀ hu₀ htr _ hU'
  have hbO : ∀ x ∈ O₀, (x.presentation α).b ∈ V := fun x hx ↦ (hO₀U hx).2
  -- The fibre coordinate `ψ` of the lift is a local diffeomorphism at `z₀`, so it sends the
  -- neighbourhood `W₀ ∩ Z` of `z₀` onto a neighbourhood of `ψ z₀`.
  set ψ : (Σ i, x₀.curve.X i) → ℂ := fun z ↦ (σ.symm (L z)).2
  have hψl := CurveChart.isLocalDiffeomorphAt_snd_symm_normalizationLift_comp hσ
      (x₀.presentation α).φ hz₀ hzσ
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
  -- The presented maps whose continued point lies in `Z` and has fibre coordinate in `T`.
  have hLc : ContinuousOn L Z :=
    (α.val.chart.continuousOn_normalizationLift (x₀.presentation α).b).comp
      (x₀.presentation α).φ.continuous.continuousOn fun z (hz : z ∈ Z) ↦ hz.1
  have hψc : ContinuousOn ψ Z :=
    continuous_snd.comp_continuousOn (σ.symm.contMDiffOn.continuousOn.comp hLc fun z hz ↦ hz.2)
  have hO : IsOpen (O₀ ∩ ζ₀ ⁻¹' (Z ∩ ψ ⁻¹' T)) :=
    hζ₀c.isOpen_inter_preimage hO₀ (hψc.isOpen_inter_preimage hZ hTo)
  refine ⟨O₀ ∩ ζ₀ ⁻¹' (Z ∩ ψ ⁻¹' T), hO,
    ⟨hx₀O₀, by rw [Set.mem_preimage, hζ₀]; exact ⟨hz₀Z, hψT⟩⟩,
    fun x hx ↦ (hO₀U hx.1).1, α.val.chart.family.incl '' S,
    α.val.chart.family.isOpenEmbedding_incl.isOpenMap _ hS,
    ⟨L z₀, ⟨hzσ, trivial, hψT⟩, hLZ z₀ hz₀Z⟩,
    fun x ↦ σ.fiberTransport (x.presentation α).b (L (ζ₀ x)), ?_, ?_, ?_, ?_⟩
  · have hζZ : Set.MapsTo ζ₀ (O₀ ∩ ζ₀ ⁻¹' (Z ∩ ψ ⁻¹' T)) Z := fun x hx ↦ hx.2.1
    exact (σ.contMDiffOn_fiberTransport hs).continuousOn.comp
      ((continuous_b α).continuousOn.prodMk (hLc.comp (hζ₀c.mono Set.inter_subset_left) hζZ))
      fun x hx ↦ ⟨hbO x hx.1, (hζZ hx).2⟩
  · dsimp only
    rw [hζ₀, PartialDiffeomorph.fiberTransport_def,
      (α.val.chart.apply_mk_snd_symm_normalizationLift hσ hz₀ hzσ).2]
    exact hLZ z₀ hz₀Z
  · -- The continued point lies over the base point of `x`, and in `W`.
    rintro x ⟨hxO, hxZ, hxT⟩
    have hb := hbO x hxO
    refine ⟨σ.apply_fiberTransport (f := α.val.chart.family.proj ∘ α.val.chart.family.incl) hσ
      hs hb hxZ.2, _, ⟨σ.fiberTransport_mem_target hs hb hxZ.2, trivial, ?_⟩, rfl⟩
    rw [σ.symm_fiberTransport hs hb hxZ.2]
    exact hxT
  rintro x ⟨hxO, hxZ, -⟩ z ⟨y, hyS, hyz⟩
  dsimp only
  have hb : (x.presentation α).b ∈ V := hbO x hxO
  -- At a point whose image in the chart is the transport of the lift of `w`, the map of `x` is
  -- the slice at `w`.
  have hux : ∀ w, (x.presentation α).chartPoint z = α.val.chart.family.incl
      (σ.fiberTransport (x.presentation α).b (L w)) →
      x.u z = x.chartRead α (σ.fiberTransport (x.presentation α).b (L w)) := fun w h ↦
    (x.chartRead_eq_of_chartPoint_eq α h).symm
  obtain ⟨w, ⟨hwW, -⟩, hwy⟩ := hSψ y hyS
  rw [hyz, (x.presentation α).proj_chartPoint] at hwy
  have hzw : (x.presentation α).chartPoint z = α.val.chart.family.incl
      (σ.fiberTransport (x.presentation α).b (L w)) := by
    rw [← hyz, hwy]
  obtain ⟨-, hζr, hζu, hζt⟩ := hζ₀O _ hxO
  refine ⟨⟨fun hr ↦ ?_, fun h ↦ ?_⟩, fun h ↦ ?_⟩
  · rw [← hζu w hwW (hux w hzw ▸ hr)]
    exact hzw
  · rw [hux _ h]
    exact hζr
  -- The image of `z` in the chart lies in the smooth locus, so `z` is not a flag point.
  have hz : z ∉ flagPointSet x.curve.data :=
    ((x.presentation α).chartPoint_mem_smoothLocus_iff z).mp
      (α.val.chart.family.mem_smoothLocus_iff.mpr ⟨_, h.symm⟩)
  have hzf : (x.presentation α).φ z ∉ flagPointSet (α.val.chart.fibre (x.presentation α).b).data :=
    (AuxiliaryIso.apply_mem_flagPointSet_iff _ _).not.mpr hz
  refine ⟨hzf, fun y' hy' ↦ ?_⟩
  have hr := range_mfderiv_u_eq_range_mfderiv_chartRead_fiberTransport x
    hσ hxZ.1 hxZ.2 (PartialDiffeomorph.mk_snd_symm_mem_source hs hb hxZ.2) hzf h
  have := hζt y' (hy'.trans (hux _ h))
  rwa [hr]

variable [T2Space M]

open scoped TauCeti.ComplexManifold in
/-- **Transverse intersections persist along presented maps.** Let `Jfam` be the frozen family
of a smooth family of almost complex structures, let `α ∈ A`, and let `x₀` be a presented map.
Let `δ` be a thickening datum such that `x₀.u` is transverse to the divisor of `δ` and sends
exactly `δ.r` points into it, listed without repetition by `z₀ : Fin δ.r → _`.
Then there are an open neighbourhood `O` of `x₀` and maps `ζ k` from the presented maps to the
smooth locus of the chart of `α`, for `k : Fin δ.r`, continuous on `O`, with `ζ k x₀` sent to
`(x₀.presentation α).chartPoint (z₀ k)` by the inclusion of the smooth locus, such that for every
`x ∈ O` the images of the `ζ k x` in the total space lie over `(x.presentation α).b` and are
pairwise distinct, and `x.u` is transverse to the divisor of `δ`, with the points that it sends into
the divisor exactly those whose point in the chart of `α` is the image of some `ζ k x`.
Transversality includes that these points are neither flag points nor ordered marks.

This is a step of the proof of [Pardon2016], Theorem 9.2.10. -/
theorem exists_continuousOn_isTransverse
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M IP P ⊤, K.freezeSmooth = Jfam)
    (α : A) (x₀ : PresentedMap Jfam β A) (δ : Datum I M g n)
    (hT : IsTransverse x₀.curve.marking x₀.u δ.divisor) {z₀ : Fin δ.r → Σ i, x₀.curve.X i}
    (hz₀ : Function.Injective z₀) (hz₀D : Set.range z₀ = transversePoints x₀.u δ.divisor) :
    ∃ O : Set (PresentedMap Jfam β A), IsOpen O ∧ x₀ ∈ O ∧
      ∃ ζ : Fin δ.r → PresentedMap Jfam β A → α.val.chart.Y, (∀ k, ContinuousOn (ζ k) O) ∧
        (∀ k, α.val.chart.family.incl (ζ k x₀) = (x₀.presentation α).chartPoint (z₀ k)) ∧
        (∀ x ∈ O, (∀ k, α.val.chart.family.proj (α.val.chart.family.incl (ζ k x)) =
            (x.presentation α).b) ∧ Function.Injective (fun k ↦ α.val.chart.family.incl (ζ k x)) ∧
          IsTransverse x.curve.marking x.u δ.divisor ∧
          ∀ z, x.u z ∈ δ.divisor.carrier ↔
            ∃ k, (x.presentation α).chartPoint z = α.val.chart.family.incl (ζ k x)) := by
  obtain ⟨p, hpc, hpb⟩ := δ.divisor.exists_parametrization
  have hmem (k : Fin δ.r) : x₀.u (z₀ k) ∈ δ.divisor.carrier :=
    mem_transversePoints.mp (hz₀D ▸ Set.mem_range_self k)
  have hnf (k : Fin δ.r) : z₀ k ∉ flagPointSet x₀.curve.data ∪ Set.range x₀.curve.marking.point :=
    hT.notMem_flagPointSet_union_range _ (hmem k)
  choose y hy using fun k ↦ (hpc ▸ hmem k : x₀.u (z₀ k) ∈ Set.range p.ι)
  -- Disjoint open neighbourhoods `W' k` of the points of `x₀` in the chart, away from the marks.
  obtain ⟨W', hW', hW'd, hKx⟩ := x₀.exists_isOpen_pairwise_disjoint_chartPoint_mem α hz₀ hnf
  -- Each point is followed in the chart.
  choose O hO hx₀O _ W hW hzW ζ hζc hζ₀ hζO hζx using fun k ↦
    exists_transverse_continuation_chartPoint hJ α x₀ (z₀ := z₀ k)
      (fun h ↦ hnf k (Or.inl ((AuxiliaryIso.apply_mem_flagPointSet_iff _ _).mp h))) p
      ((p.J.isInteriorPoint_or_isBoundaryPoint (y k)).resolve_right fun hb ↦
        hT.notMem_boundary (z₀ k) (hpb ▸ ⟨y k, hb, hy k⟩))
      (hy k).symm (hT.range_mfderiv_sup_range_mfderiv (z₀ k) p hpc (y k) (hy k))
      Set.univ Filter.univ_mem
  -- Near `x₀`, the boundary of the divisor stays missed, and the points sent into the divisor
  -- have their points in the chart in the union of the `W k ∩ W' k`.
  have hS : IsClosed (Prod.fst ⁻¹' δ.divisor.carrier : Set (M × ((γ : A) → γ.val.chart.X))) :=
    δ.divisor.isCompact_carrier.isClosed.preimage continuous_fst
  have hev := (x₀.eventually_forall_u_notMem δ.divisor.isCompact_boundary.isClosed
      hT.notMem_boundary).and
    (eventually_inter_subset α hS (isOpen_iUnion fun k ↦ (hW k).inter (hW' k).1)
      (W := ⋃ k, W k ∩ W' k) (x₀ := x₀) (by
        rintro q ⟨hq, hqS⟩
        obtain ⟨w, rfl⟩ := x₀.mem_chartImage_iff.mp hq
        obtain ⟨k, rfl⟩ : w ∈ Set.range z₀ := hz₀D ▸ mem_transversePoints.mpr hqS
        exact Set.mem_iUnion.mpr ⟨k, hzW k, (hW' k).2⟩))
  obtain ⟨O', hO'ev, hO', hx₀O'⟩ := mem_nhds_iff.mp hev
  have hζc' (k : Fin δ.r) : ContinuousOn (fun x ↦ α.val.chart.family.incl (ζ k x)) (O k) :=
    α.val.chart.family.isOpenEmbedding_incl.continuous.comp_continuousOn (hζc k)
  set O'' := O' ∩ ⋂ k, O k ∩ (fun x ↦ α.val.chart.family.incl (ζ k x)) ⁻¹' W' k
  have hO''O {x} (hx : x ∈ O'') (k : Fin δ.r) :
      x ∈ O k ∧ α.val.chart.family.incl (ζ k x) ∈ W' k :=
    Set.mem_iInter.mp hx.2 k
  have hmain (x) (hx : x ∈ O'') :
      (∀ k, α.val.chart.family.proj (α.val.chart.family.incl (ζ k x)) = (x.presentation α).b) ∧
        Function.Injective (fun k ↦ α.val.chart.family.incl (ζ k x)) ∧
        IsTransverse x.curve.marking x.u δ.divisor ∧
        ∀ z, x.u z ∈ δ.divisor.carrier ↔
          ∃ k, (x.presentation α).chartPoint z = α.val.chart.family.incl (ζ k x) := by
    have hxO := hO''O hx
    refine ⟨fun k ↦ (hζO k x (hxO k).1).1, fun k l hkl ↦ by_contra fun hne ↦
      Set.disjoint_left.mp (hW'd hne) (hxO k).2
        ((show α.val.chart.family.incl (ζ k x) = α.val.chart.family.incl (ζ l x) from hkl) ▸
          (hxO l).2), ?_⟩
    obtain ⟨hbx, hsub⟩ := hO'ev hx.1
    -- A point sent into the divisor has its point in the chart in some `W k ∩ W' k`.
    have hkey (z : Σ i, x.curve.X i) (hz : x.u z ∈ δ.divisor.carrier) :
        ∃ k, (x.presentation α).chartPoint z ∈ W k ∩ W' k :=
      Set.mem_iUnion.mp (hsub ⟨x.mk_mem_chartImage z, hz⟩)
    have hiff (z : Σ i, x.curve.X i) : x.u z ∈ δ.divisor.carrier ↔
        ∃ k, (x.presentation α).chartPoint z = α.val.chart.family.incl (ζ k x) := by
      refine ⟨fun hz ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
      · obtain ⟨k, hkW, -⟩ := hkey z hz
        exact ⟨k, (hζx k x (hxO k).1 z hkW).1.mp (hpc ▸ hz)⟩
      · rw [← hpc]
        exact (hζx k x (hxO k).1 z (hk ▸ (hζO k x (hxO k).1).2)).1.mpr hk
    refine ⟨(isTransverse_iff_of_range_eq hpc).mpr ⟨hbx, fun z hz ↦ ?_, fun z y' hy' ↦ ?_⟩,
      hiff⟩
    · obtain ⟨k, hkW, hkW'⟩ := hkey z hz
      have h := (hζx k x (hxO k).1 z hkW).1.mp (hpc ▸ hz)
      obtain ⟨hφ, -⟩ := (hζx k x (hxO k).1 z hkW).2 h
      rintro (hf | hm)
      · exact hφ ((AuxiliaryIso.apply_mem_flagPointSet_iff _ _).mpr hf)
      · exact hKx x z k hkW' hm
    · have hz : x.u z ∈ δ.divisor.carrier := hpc ▸ ⟨y', hy'⟩
      obtain ⟨k, hkW, -⟩ := hkey z hz
      have h := (hζx k x (hxO k).1 z hkW).1.mp (hpc ▸ hz)
      exact ((hζx k x (hxO k).1 z hkW).2 h).2 y' hy'
  refine ⟨O'', hO'.inter (isOpen_iInter_of_finite fun k ↦
      (hζc' k).isOpen_inter_preimage (hO k) (hW' k).1),
    ⟨hx₀O', Set.mem_iInter.mpr fun k ↦ ⟨hx₀O k, by
      rw [Set.mem_preimage, hζ₀ k]; exact (hW' k).2⟩⟩, ζ,
    fun k ↦ (hζc k).mono fun x hx ↦ (hO''O hx k).1, hζ₀, hmain⟩

open scoped TauCeti.ComplexManifold in
/-- **The fields at one new datum along presented maps.** Let `Jfam`, `A`, `α ∈ A`, the
presented map `x₀`, the datum `δ` and the points `z₀ k` be as in
`PresentedMap.exists_continuousOn_isTransverse`. Let `𝒰` be a family of charts with transitions
containing the chart of `δ`, and let `ψ₀` be an arrow from the curve of `x₀`, marked by its
ordered marks and by the `z₀ k` as extra marks (the marking `m₀`), to the fibre of the chart of
`δ` over `b'₀`.
Then there are an open neighbourhood `O` of `x₀`, maps `ζ k` to the smooth locus of the chart of
`α`, continuous on `O`, with `ζ k x₀` the point in the chart of `z₀ k`, an arrow `e` from the fibre
of the chart of `α` over `(x₀.presentation α).b` with the new marks `ζ · x₀` to the fibre over `b'₀`
such that `x₀.newMarkingIso` (which acts as `(x₀.presentation α).φ`) followed by `e` acts as `ψ₀`, a
transition `t` from the chart of `α` to that of `δ` through `e` (in the proof, the one that
`HasTransitions.transition` chooses), and a map `b`, continuous on `O`, with `b x₀ = b'₀`, such
that:

* at `x₀`, the arrow `x₀.newMarkingIso` followed by the arrow of `t` at the centre agrees with
  `ψ₀` in the total space of the chart of `δ`;
* for every `x ∈ O`, the map `x.u` is transverse to the divisor of `δ`, the points that it sends
  there are those whose points in the chart of `α` are the `ζ k x`, the pair
  `((x.presentation α).b, ζ · x)` is a position of new marks in the open set of `t`, and `t` sends
  it to `b x`. So `x.newMarkingIso` followed by the arrow of `t` there is an arrow from the curve of
  `x`, marked by its ordered marks and the points over the `ζ k x` (`PresentedMap.newMarking`), to
  the fibre of the chart of `δ` over `b x`.

This is a step of the proof of [Pardon2016], Theorem 9.2.10. -/
theorem exists_transition_newMarkingIso
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M IP P ⊤, K.freezeSmooth = Jfam)
    (α : A) (x₀ : PresentedMap Jfam β A) (δ : Datum I M g n)
    (hT : IsTransverse x₀.curve.marking x₀.u δ.divisor) {z₀ : Fin δ.r → Σ i, x₀.curve.X i}
    (hz₀ : Function.Injective z₀) (hz₀D : Set.range z₀ = transversePoints x₀.u δ.divisor)
    {𝒰 : ∀ r, Set (CurveChart g n r)} (h𝒰 : HasTransitions 𝒰) (hδ : δ.chart ∈ 𝒰 δ.r)
    {b'₀ : δ.chart.B} {m₀ : Marking x₀.curve.data (Fin n ⊕ Fin δ.r)}
    (hm₀l : ∀ a, m₀.point (.inl a) = x₀.curve.marking.point (.inl a))
    (hm₀r : ∀ k, m₀.point (.inr k) = z₀ k)
    (ψ₀ : AuxiliaryIso 𝓘(ℂ) ∞ m₀ (δ.chart.fibre b'₀).marking) :
    ∃ O : Set (PresentedMap Jfam β A), IsOpen O ∧ x₀ ∈ O ∧
      ∃ ζ : Fin δ.r → PresentedMap Jfam β A → α.val.chart.Y, (∀ k, ContinuousOn (ζ k) O) ∧
        (∀ k, α.val.chart.family.incl (ζ k x₀) = (x₀.presentation α).chartPoint (z₀ k)) ∧
        ∃ (h₀ : ((x₀.presentation α).b, fun k ↦ ζ k x₀) ∈ α.val.chart.newMarkPositions δ.r)
          (e : α.val.chart.fibreWithMarks (x₀.presentation α).b _ h₀ ⟶ δ.chart.fibre b'₀)
          (t : α.val.chart.Transition δ.chart (x₀.presentation α).b _ h₀ b'₀ e),
          (∀ z, e.toIso (x₀.newMarkingIso α h₀ z) = ψ₀ z) ∧
          (∀ z, δ.chart.pointOf (t.iso ⟨_, t.center_mem⟩) (x₀.newMarkingIso α h₀ z) =
            δ.chart.pointOf ψ₀ z) ∧
          ∃ b : PresentedMap Jfam β A → δ.chart.B, ContinuousOn b O ∧ b x₀ = b'₀ ∧
            (∀ x ∈ O, IsTransverse x.curve.marking x.u δ.divisor ∧
              (∀ z, x.u z ∈ δ.divisor.carrier ↔
                ∃ k, (x.presentation α).chartPoint z = α.val.chart.family.incl (ζ k x)) ∧
              ∃ (hy : ((x.presentation α).b, fun k ↦ ζ k x) ∈ α.val.chart.newMarkPositions δ.r)
                (hO : ⟨_, hy⟩ ∈ t.O), t.base ⟨_, hO⟩ = b x) := by
  obtain ⟨O, hO, hx₀O, ζ, hζc, hζ₀, hζ⟩ :=
    exists_continuousOn_isTransverse hJ α x₀ δ hT hz₀ hz₀D
  -- For every presented map of `O`, the `ζ k` give a position of new marks.
  have hpos (x : PresentedMap Jfam β A) (hx : x ∈ O) :
      ((x.presentation α).b, fun k ↦ ζ k x) ∈ α.val.chart.newMarkPositions δ.r := by
    obtain ⟨hproj, hinj, hTx, hiff⟩ := hζ x hx
    refine α.val.chart.mem_newMarkPositions_iff.mpr ⟨hproj,
      fun k l h ↦ hinj (congrArg α.val.chart.family.incl h), fun k a h ↦ ?_⟩
    have hm := (hiff (x.curve.marking.point (.inl a))).mpr
      ⟨k, by rw [(x.presentation α).chartPoint_marking_point_inl, ← h]⟩
    exact hTx.notMem_flagPointSet_union_range _ hm (Or.inr ⟨.inl a, rfl⟩)
  have h₀ := hpos x₀ hx₀O
  -- The marking `m₀` is the marking of `x₀` by the points over the new marks `ζ · x₀`.
  obtain rfl : m₀ = x₀.newMarking α h₀ := Marking.ext fun l ↦ by
    rcases l with a | k
    · rw [hm₀l, newMarking_point_inl]
    · rw [hm₀r, newMarking_point_inr, x₀.eq_newMarkPoint_iff, hζ₀]
  -- The arrow to which the transition applies: `ψ₀` read through `(x₀.presentation α).φ`.
  have heφ (z : Σ i, x₀.curve.X i) :
      ((x₀.newMarkingIso α h₀).symm.trans ψ₀).toIso (x₀.newMarkingIso α h₀ z) = ψ₀ z := by
    rw [AuxiliaryIso.coe_toIso, AuxiliaryIso.trans_apply, AuxiliaryIso.symm_apply_apply]
  set t := h𝒰.transition hδ ((x₀.newMarkingIso α h₀).symm.trans ψ₀)
  -- The map `F x = ((x.presentation α).b, ζ · x)` is continuous on `O`, with values in the
  -- positions of new marks.
  set F : PresentedMap Jfam β A → α.val.chart.B × (Fin δ.r → α.val.chart.Y) :=
    fun x ↦ ((x.presentation α).b, fun k ↦ ζ k x)
  have hF : ContinuousOn F O :=
    (continuous_b α).continuousOn.prodMk (continuousOn_pi.mpr hζc)
  -- Shrink `O` to the presented maps whose position of new marks lies in the open set of `t`.
  set O' := {x | ∃ hx : x ∈ O, (⟨F x, hpos x hx⟩ : α.val.chart.newMarkPositions δ.r) ∈ t.O}
  have hx₀O' : x₀ ∈ O' := t.mem_setOf_mem_O_of_eq hpos hx₀O rfl
  set b : PresentedMap Jfam β A → δ.chart.B := Function.extend Subtype.val
    (t.base ∘ fun x : ↥O' ↦ ⟨⟨F x, hpos x x.property.1⟩, x.property.2⟩) fun _ ↦ b'₀
  have hbx (x : PresentedMap Jfam β A) (hx : x ∈ O') :
      b x = t.base ⟨⟨F x, hpos x hx.1⟩, hx.2⟩ :=
    Function.extend_val_apply hx
  refine ⟨O', t.isOpen_setOf_mem_O hO hF hpos, hx₀O', ζ, fun k ↦ (hζc k).mono
    (fun _ hx ↦ hx.1), hζ₀, h₀, _, t, heφ, fun z ↦ ?_, b, ?_, ?_, fun x hx ↦
    ⟨(hζ x hx.1).2.2.1, (hζ x hx.1).2.2.2, hpos x hx.1, hx.2, (hbx x hx).symm⟩⟩
  · rw [t.pointOf_iso_center, CurveChart.pointOf_trans, AuxiliaryIso.symm_apply_apply]
  · exact (t.continuous_base.comp (((hF.mono fun _ (hx : _ ∈ O') ↦ hx.1).domRestrict.subtype_mk
      _).subtype_mk _)).continuousOn_extend_subtypeVal _
  · rw [hbx x₀ hx₀O']
    exact t.base_center

end PresentedMap

end StableMap

end SymplecticGeometry

end
