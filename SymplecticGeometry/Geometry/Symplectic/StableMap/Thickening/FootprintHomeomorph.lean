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

/-!
# Transverse intersections persist in the thickened spaces

For a thickened map `x₀` with class `c₀` in the thickened space of a finite set `A` of thickening
data, a datum `α ∈ A`, and a fibre chart `σ` of the family of the chart of `α`, the map
`f (c, z) := (c.toPresented A).chartRead α (σ.fiberTransport ((c.toPresented A).b α) (lift z))`,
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
  `eventually_mdifferentiableAt_and_continuousAt_mfderiv_chartRead_fiberTransport_of_contMDiffOn`,
  in the namespace `PresentedMap`, at the presented map of `c₀`, the continuity of `f` from
  `PresentedMap.continuousAt_chartRead_fiberTransport`, and the
  transversality at `c₀` from the slice there being `x₀.u`.
* `SymplecticGeometry.StableMap.thickened.exists_transverse_continuation_chartPoint`: the same
  point, read in the total space of the chart of `α` and stated for every representative of
  every class near `c₀`, where the continued point lies in `W` and in the fibre over the base
  point of the class. A fibre chart `σ` around the lift of `x₀.φ α z₀`
  (`SymplecticGeometry.NodalCurveFamily.exists_fibreChart`) supplies the map `f`; the continued
  point is transported along `σ`; an open set `W` of the total space around
  `x₀.chartPoint α z₀` is cut out by the fibre coordinate of `σ`, which is a local
  diffeomorphism on the normalization of `x₀`;
  `PresentedMap.chartRead_eq_of_mem` turns the statement on
  the normalization of `x₀` into one for any representative `x`; and
  `PresentedMap.range_mfderiv_u_eq_range_mfderiv_chartRead_fiberTransport`, with the map read in
  the chart at the class of `x` being the one read at `x`
  (`PresentedMap.chartRead_eq_of_chartImage_eq`), carries transversality over to `x.u`.
* `SymplecticGeometry.StableMap.ThickenedMap.exists_isOpen_pairwise_disjoint_chartPoint_mem`:
  finitely many distinct points of the normalization of `x₀`, off the nodes and the marks, have
  pairwise disjoint open neighbourhoods in the total space of the chart of `α` that meet the
  points of no ordered mark of any thickened map. The points in the chart of distinct points off
  the nodes are distinct (`PresentedMap.eq_of_chartPoint_eq`), and those of the ordered marks are
  the values of the closed sections of the marks (`PresentedMap.chartPoint_marking_point_inl`,
  `CurveChart.isClosed_range_incl_markSection`).
* `SymplecticGeometry.StableMap.thickened.exists_continuousOn_isTransverse`: if `x₀.u` is
  transverse to the divisor of a datum `δ` and sends exactly `δ.r` points into it, these points
  are followed by continuous maps `ζ k` into the chart of `α` over a neighbourhood `O` of `c₀`, and
  every representative of every class in `O` is transverse to that divisor, with the points that
  it sends into the divisor exactly those whose points in the chart are the `ζ k c`. Each point
  is followed by `thickened.exists_transverse_continuation_chartPoint`, inside disjoint
  neighbourhoods; `PresentedMap.eventually_inter_subset`, with the closed set of the points over the
  divisor, rules out other points near `c₀`, and `PresentedMap.eventually_forall_u_notMem` keeps the
  boundary of the divisor missed.
* `SymplecticGeometry.StableMap.ThickenedMap.newMarkingIso`: for a thickened map `x` and a
  position `(x.b α, y)` of new marks of the chart of `α` (`CurveChart.newMarkPositions`), the
  isomorphism `x.φ α`, read from the curve of `x` marked by its ordered marks and the points
  `ThickenedMap.newMarkPoint` over the `y k` (`ThickenedMap.newMarking`) to the fibre of the chart
  over `x.b α` with the new marks `y` (`CurveChart.fibreWithMarks`). Its point in the total space
  of the chart is `x.chartPoint α` (`ThickenedMap.fibreHomeomorph_mk_newMarkingIso`). The arrow
  `AuxiliaryIso.withAuxiliary` does not apply, since the new marks are labelled by `Fin r'` and
  the extra marks of `x.marking α` by `Fin α.val.r`; `AuxiliaryIso.withAuxiliaryOfApplyEq` allows
  new labels.
* `SymplecticGeometry.StableMap.ThickenedMap.mk_mem_newMarkPositions`: pairwise distinct points of
  the smooth locus that are the points in the chart of points of `x` off the ordered marks form,
  with `x.b α`, a position of new marks.
* `SymplecticGeometry.StableMap.thickened.exists_transition_newMarkingIso`: given, in addition, a
  family of charts with transitions (`StableMap.HasTransitions`) that contains the chart of `δ`
  and an arrow `ψ₀` from the curve of `x₀`, with the `z₀ k` as extra marks, to a fibre of the
  chart of `δ`, every representative of every class near `c₀`, marked by the points over the
  `ζ k c`, gets an arrow to a fibre of the chart of `δ` over a base point that depends
  continuously on the class and agrees with `ψ₀` at `x₀`. The arrow is
  `ThickenedMap.newMarkingIso` followed by the arrow of one transition (`CurveChart.Transition`),
  taken through the arrow at `c₀` made of the inverse of `x₀.newMarkingIso` and `ψ₀`; the
  neighbourhood is shrunk to the classes whose position of new marks lies in the open set of the
  transition.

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
target of `σ`, transporting the lift to the fibre over `(c₀.toPresented A).b α`, for `c₀` the
class of `x₀`, gives the lift back. -/
theorem thickened.fiberTransport_chartBase_normalizationLift_mk (α : A)
    (x₀ : ThickenedMap Jfam β A) (hx₀ : Finite (CategoryTheory.Aut x₀))
    {σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ)) (α.val.chart.B × ℂ) α.val.chart.Y ∞}
    (hσ : ∀ q ∈ σ.source, α.val.chart.family.proj (α.val.chart.family.incl (σ q)) = q.1)
    {z : Σ i, x₀.curve.X i} (hzf : x₀.φ α z ∉ flagPointSet (α.val.chart.fibre (x₀.b α)).data)
    (hzσ : α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z) ∈ σ.target) :
    σ.fiberTransport ((thickened.toPresented A
        (CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀)).b α)
      (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z)) =
      α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z) := by
  rw [thickened.b_toPresented_mk, PartialDiffeomorph.fiberTransport_def]
  exact (α.val.chart.apply_mk_snd_symm_normalizationLift hσ hzf hzσ).2

/-- **At the class of a representative, the map read along a fibre transport is its map.** Let
`x₀` be a thickened map and `σ` a partial diffeomorphism from `B × ℂ` to the smooth locus of the
family of the chart of `α`, over the base. For a point `z` of the normalization of `x₀` such that
`x₀.φ α z` is not a flag point and its lift `α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z)`
lies in the target of `σ`, transporting the lift to the fibre over
`(c₀.toPresented A).b α`, for `c₀` the class of `x₀`, and reading `c₀` there gives `x₀.u z`. -/
theorem thickened.chartRead_fiberTransport_normalizationLift_mk (α : A)
    (x₀ : ThickenedMap Jfam β A) (hx₀ : Finite (CategoryTheory.Aut x₀))
    {σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ)) (α.val.chart.B × ℂ) α.val.chart.Y ∞}
    (hσ : ∀ q ∈ σ.source, α.val.chart.family.proj (α.val.chart.family.incl (σ q)) = q.1)
    {z : Σ i, x₀.curve.X i} (hzf : x₀.φ α z ∉ flagPointSet (α.val.chart.fibre (x₀.b α)).data)
    (hzσ : α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z) ∈ σ.target) :
    (thickened.toPresented A (CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀)).chartRead α
      (σ.fiberTransport ((thickened.toPresented A
        (CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀)).b α)
        (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z))) = x₀.u z := by
  rw [thickened.fiberTransport_chartBase_normalizationLift_mk α x₀ hx₀ hσ hzf hzσ]
  exact PresentedMap.chartRead_eq_of_mem (q := (x₀.u z, fun γ ↦ x₀.chartPoint γ z)) _ α
    (by rw [thickened.chartImage_toPresented_mk]; exact x₀.mk_mem_chartImage z)
    (by
      dsimp only
      rw [α.val.chart.incl_normalizationLift (x₀.b α) hzf, PresentedMap.chartPoint_def])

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

/-! ### The points over new marks in the chart of a datum -/

namespace ThickenedMap

variable (x : ThickenedMap Jfam β A) (α : A) {r' : ℕ} {y : Fin r' → α.val.chart.Y}
  (hy : (x.b α, y) ∈ α.val.chart.newMarkPositions r')

/-- **The points over new marks.** For a position `(x.b α, y)` of new marks of the chart of `α`,
the point `k` is the point of the normalization of `x` that `x.φ α` sends to the point of the
normalization of the fibre over `y k` (`CurveChart.fibrePoint`); its point in the chart is `y k`
(`ThickenedMap.chartPoint_newMarkPoint`). -/
def newMarkPoint (k : Fin r') : Σ i, x.curve.X i :=
  (x.φ α).symm (α.val.chart.fibrePoint (x.b α) (y k)
    (CurveChart.proj_incl_of_mem_newMarkPositions hy k))

/-- The isomorphism `x.φ α` sends the point over the new mark `k` to the point of the
normalization of the fibre over `y k`. -/
@[simp]
theorem φ_newMarkPoint (k : Fin r') :
    x.φ α (x.newMarkPoint α hy k) =
      α.val.chart.fibrePoint (x.b α) (y k) (CurveChart.proj_incl_of_mem_newMarkPositions hy k) :=
  (x.φ α).apply_symm_apply _

/-- **The point in the chart of the point over a new mark is that mark.** -/
@[simp]
theorem chartPoint_newMarkPoint (k : Fin r') :
    x.chartPoint α (x.newMarkPoint α hy k) = α.val.chart.family.incl (y k) := by
  rw [PresentedMap.chartPoint_def, φ_newMarkPoint, CurveChart.fibreHomeomorph_mk_fibrePoint]

/-- **The points over new marks can replace the extra marks of a datum**: they are pairwise
distinct, and none is a flag point or an ordered mark. -/
theorem newMarkPoint_mem_auxiliaryPositions :
    x.newMarkPoint α hy ∈ (x.marking α).auxiliaryPositions := by
  rw [← (x.φ α).comp_mem_auxiliaryPositions_iff]
  convert CurveChart.fibrePoint_mem_auxiliaryPositions hy using 1
  exact funext (x.φ_newMarkPoint α hy)

/-- **The point over a new mark is the only point with that point in the chart.**
A point of the normalization of `x` whose point in the chart of `α` is `y k` is the point over
the new mark `k`. -/
theorem eq_newMarkPoint_iff {z : Σ i, x.curve.X i} {k : Fin r'} :
    z = x.newMarkPoint α hy k ↔ x.chartPoint α z = α.val.chart.family.incl (y k) := by
  refine ⟨fun h ↦ h ▸ x.chartPoint_newMarkPoint α hy k, fun h ↦ ?_⟩
  refine (x.eq_of_chartPoint_eq α
    ((Marking.mem_auxiliaryPositions_iff.mp (x.newMarkPoint_mem_auxiliaryPositions α hy)).2 k).1
    ?_).symm
  rw [chartPoint_newMarkPoint, h]

/-- **The marking by the points over new marks**: the marking of the curve of `x` that keeps the
ordered marks and has the points over the new marks as its extra marks, labelled by `Fin r'`
(`Marking.withAuxiliary`). -/
def newMarking : Marking x.curve.data (Fin n ⊕ Fin r') :=
  (x.marking α).withAuxiliary _ (x.newMarkPoint_mem_auxiliaryPositions α hy)

/-- The marking by the points over new marks replaces the extra marks of `x.marking α` by the
points over the new marks. -/
theorem newMarking_def :
    x.newMarking α hy =
      (x.marking α).withAuxiliary _ (x.newMarkPoint_mem_auxiliaryPositions α hy) :=
  (rfl)

/-- The marking by the points over new marks keeps the ordered marks. -/
@[simp]
theorem newMarking_point_inl (i : Fin n) :
    (x.newMarking α hy).point (.inl i) = x.curve.marking.point (.inl i) := by
  rw [newMarking_def, Marking.point_withAuxiliary_inl, x.marking_point_inl]

/-- The extra mark `k` of the marking by the points over new marks is the point over the new mark
`k`. -/
@[simp]
theorem newMarking_point_inr (k : Fin r') :
    (x.newMarking α hy).point (.inr k) = x.newMarkPoint α hy k := by
  rw [newMarking_def, Marking.point_withAuxiliary_inr]

/-- **The curve of `x`, marked by the points over new marks, is the fibre with these new
marks.** The isomorphism `x.φ α`, read from the marking by the points over the new marks to the
fibre of the chart of `α` over `x.b α` with the new marks `y`
(`AuxiliaryIso.withAuxiliaryOfApplyEq`, `CurveChart.fibreWithMarks`). -/
def newMarkingIso :
    AuxiliaryIso 𝓘(ℂ) ∞ (x.newMarking α hy) (α.val.chart.fibreWithMarks (x.b α) y hy).marking :=
  (x.φ α).withAuxiliaryOfApplyEq (x.newMarkPoint_mem_auxiliaryPositions α hy) (Equiv.refl _)
    fun k ↦ x.φ_newMarkPoint α hy k

/-- The isomorphism of nodal curves underlying `x.newMarkingIso α hy` is that of `x.φ α`. -/
@[simp]
theorem toIso_newMarkingIso : (x.newMarkingIso α hy).toIso = (x.φ α).toIso :=
  AuxiliaryIso.toIso_withAuxiliaryOfApplyEq ..

/-- The isomorphism `x.newMarkingIso α hy` acts as `x.φ α`. -/
@[simp]
theorem coe_newMarkingIso : ⇑(x.newMarkingIso α hy) = x.φ α :=
  AuxiliaryIso.coe_withAuxiliaryOfApplyEq ..

/-- **The point in the chart through the curve with new marks is the point in the chart**: the
image in the total space of the chart of `α` of `x.newMarkingIso α hy z` is `x.chartPoint α z`. -/
theorem fibreHomeomorph_mk_newMarkingIso (z : Σ i, x.curve.X i) :
    (α.val.chart.fibreHomeomorph (x.b α) (Quotient.mk _ (x.newMarkingIso α hy z)) :
      α.val.chart.X) = x.chartPoint α z := by
  rw [coe_newMarkingIso, PresentedMap.chartPoint_def]

end ThickenedMap

/-- **Points in the chart of points off the ordered marks are positions of new marks.** If the
`y k` are pairwise distinct and each `y k` is the point in the chart of `α` of a point of the
normalization of `x` that is not an ordered mark, then `(x.b α, y)` is a position of new marks of
the chart of `α`. -/
theorem ThickenedMap.mk_mem_newMarkPositions (x : ThickenedMap Jfam β A) (α : A) {r' : ℕ}
    {y : Fin r' → α.val.chart.Y} (hy : Function.Injective y) {z : Fin r' → Σ i, x.curve.X i}
    (hz : ∀ k, x.chartPoint α (z k) = α.val.chart.family.incl (y k))
    (hzm : ∀ k, z k ∉ Set.range x.curve.marking.point) :
    (x.b α, y) ∈ α.val.chart.newMarkPositions r' := by
  refine α.val.chart.mem_newMarkPositions_iff.mpr
    ⟨fun k ↦ hz k ▸ x.proj_chartPoint α (z k), hy, fun k a h ↦ hzm k ⟨.inl a, ?_⟩⟩
  refine x.eq_of_chartPoint_eq α (x.curve.marking.point_notMem_flagPointSet _) ?_
  rw [PresentedMap.chartPoint_marking_point_inl, hz, h]

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ F] [I.Boundaryless]
  [TopologicalSpace.PseudoMetrizableSpace M]

open PresentedMap in
open scoped TauCeti.ComplexManifold in
/-- **A transverse intersection point is followed in the thickened space.** Let `Jfam` be the
frozen family of a smooth family of almost complex structures, let `x₀` be a thickened map with
class `c₀`, and let `σ` be a partial diffeomorphism from `B × ℂ` to the smooth locus of the family
of the chart of `α`, over the base, with source a box `V ×ˢ D` such that `x₀.b α ∈ V`. Let `Z` be an
open set of the normalization of `x₀` such that, for `z ∈ Z`, `x₀.φ α z` is not a flag point and its
lift `lift z := α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z)` lies in the target of `σ`, and
write
`f (c, z) := (c.toPresented A).chartRead α (σ.fiberTransport ((c.toPresented A).b α) (lift z))`.

Let `z₀ ∈ Z` be sent by `x₀.u` to the image `p.ι y₀` of an interior point `y₀` of a parametrized
divisor `p`, with the ranges of the differentials of `x₀.u` at `z₀` and of `p.ι` at `y₀` spanning
the tangent space of `M`. Then for every neighbourhood `U` of `c₀` there are an open
neighbourhood `O ⊆ U` of `c₀`, a neighbourhood `W` of `z₀` and a map `ζ`, continuous on `O`, with
`ζ c₀ = z₀`, such that for `c ∈ O` the point `ζ c` is the only `z ∈ W` with `f (c, z)` in the
image of `p.ι`, and the ranges of the differentials of `f (c, ·)` at `ζ c` and of `p.ι` at each
`y` with `p.ι y = f (c, ζ c)` span the tangent space of `M`. -/
theorem thickened.exists_transverse_continuation_chartRead_mk
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, P) P ⊤, K.freezeSmooth = Jfam)
    (α : A) (x₀ : ThickenedMap Jfam β A)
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
            (c.toPresented A).chartRead α (σ.fiberTransport ((c.toPresented A).b α)
              (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α (ζ c)))) ∈ Set.range p.ι ∧
            (∀ z ∈ W, (c.toPresented A).chartRead α (σ.fiberTransport ((c.toPresented A).b α)
              (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z))) ∈ Set.range p.ι →
                z = ζ c) ∧
            ∀ y, p.ι y = (c.toPresented A).chartRead α (σ.fiberTransport ((c.toPresented A).b α)
              (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α (ζ c)))) →
              LinearMap.range (mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ (c.toPresented A).chartRead α
                (σ.fiberTransport ((c.toPresented A).b α)
                  (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z)))) (ζ c) :
                    ℂ →L[ℝ] F).toLinearMap ⊔
                LinearMap.range (mfderiv p.J I p.ι y : p.F →L[ℝ] F).toLinearMap = ⊤ := by
  set c₀ : thickened Jfam g n β A := CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀
  have hb₀' : (c₀.toPresented A).b α ∈ V := by rwa [thickened.b_toPresented_mk]
  have hlift : ContinuousOn (fun z ↦ α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z)) Z :=
    (α.val.chart.continuousOn_normalizationLift (x₀.b α)).comp
      (x₀.φ α).contMDiff_real.continuous.continuousOn hZf
  -- The fibre coordinate of the lift is smooth off the flag points.
  have hψ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1
      (fun z ↦ (σ.symm (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z))).2) Z :=
    fun z hz ↦ ((CurveChart.contMDiffAt_snd_symm_normalizationLift_comp (hZf z hz)
      (hZσ z hz)).of_le (by simp)).contMDiffWithinAt
  obtain ⟨hd, hc⟩ :=
    eventually_mdifferentiableAt_and_continuousAt_mfderiv_chartRead_fiberTransport_of_contMDiffOn
      hJ α hV hb₀' hs hσ hZ hlift hZσ hψ hz₀ BoundarylessManifold.isInteriorPoint
  obtain ⟨hf, hfp⟩ := PresentedMap.continuousAt_chartRead_fiberTransport α hV hb₀' hs hσ hZ
    hlift hZσ hz₀
  -- Read the classes through their presented maps.
  have hT : Continuous fun q : thickened Jfam g n β A × (Σ i, x₀.curve.X i) ↦
      (q.1.toPresented A, q.2) :=
    ((thickened.continuous_toPresented (Finset.ne_empty_of_mem α.property)).comp
      continuous_fst).prodMk continuous_snd
  replace hd := (hT.continuousAt (x := (c₀, z₀))).tendsto.eventually hd
  replace hc := hc.comp (x := (c₀, z₀)) hT.continuousAt
  replace hf := hf.comp (x := (c₀, z₀)) hT.continuousAt
  replace hfp : ∀ᶠ q in 𝓝 (c₀, z₀), ContinuousAt (fun c : thickened Jfam g n β A ↦
      (c.toPresented A).chartRead α (σ.fiberTransport ((c.toPresented A).b α)
        (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α q.2)))) q.1 :=
    ((hT.continuousAt (x := (c₀, z₀))).tendsto.eventually hfp).mono fun q hq ↦
      hq.comp_of_eq ((thickened.continuous_toPresented
        (Finset.ne_empty_of_mem α.property)).continuousAt (x := q.1)) rfl
  -- Near `z₀`, the slice at `c₀` is `x₀.u`, so its differential at `z₀` is that of `x₀.u`.
  have heq : (fun z ↦ (c₀.toPresented A).chartRead α (σ.fiberTransport ((c₀.toPresented A).b α)
      (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z)))) =ᶠ[𝓝 z₀] x₀.u :=
    Filter.eventually_of_mem (hZ.mem_nhds hz₀) fun z hz ↦
      thickened.chartRead_fiberTransport_normalizationLift_mk α x₀ hx₀ hσ (hZf z hz) (hZσ z hz)
  exact exists_continuousOn_mem_range_transverse_continuation
    (f := fun q : thickened Jfam g n β A × (Σ i, x₀.curve.X i) ↦ (q.1.toPresented A).chartRead α
      (σ.fiberTransport ((q.1.toPresented A).b α)
        (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α q.2))))
    p.ι.isEmbedding.isInducing (p.ι.contMDiff.contMDiffAt.of_le (by simp))
    (heq.self_of_nhds.trans hu₀) hf hfp hd hc BoundarylessManifold.isInteriorPoint hy₀
    (by rwa [heq.mfderiv_eq]) (p.finrank_real_complex_add_finrank ⟨y₀⟩)

open scoped TauCeti.ComplexManifold in
/-- **A transverse intersection point, followed in the chart for every representative.** Let
`Jfam` be the frozen family of a smooth family of almost complex structures, let `α ∈ A`, and let
`x₀` be a thickened map with class `c₀`. Let `z₀` be a point of the normalization of `x₀` such that
`x₀.φ α z₀` is not a flag point and `x₀.u z₀ = p.ι y₀` for an interior point `y₀` of a parametrized
divisor `p`, with the ranges of the differentials of `x₀.u` at `z₀` and of `p.ι` at `y₀` spanning
the tangent space of `M`.

Then for every neighbourhood `U` of `c₀` there are an open neighbourhood `O ⊆ U` of `c₀`, an open
set `W` of the total space of the chart of `α` containing `x₀.chartPoint α z₀`, and a map `ζ`
from the thickened space to the smooth locus of that chart, continuous on `O`, whose value at
`c₀` is sent to `x₀.chartPoint α z₀` by the inclusion of the smooth locus, such that for every
`c ∈ O` the image of `ζ c` lies in `W`, in the fibre over `(c.toPresented A).b α`, and the
following holds for every thickened map `x` of class `c` and every point `z` of its normalization
with `x.chartPoint α z ∈ W`: `x.u z` lies in the image of `p.ι` exactly when
`x.chartPoint α z` is the image of `ζ c`; and then `x.φ α z` is not a flag point, and the ranges
of the differentials of `x.u` at `z` and of `p.ι` at each `y` with `p.ι y = x.u z` span the
tangent space of `M`.

This is a step of the proof of [Pardon2016], Theorem 9.2.10. -/
theorem thickened.exists_transverse_continuation_chartPoint
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, P) P ⊤, K.freezeSmooth = Jfam)
    (α : A) (x₀ : ThickenedMap Jfam β A)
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
              (c.toPresented A).b α ∧ α.val.chart.family.incl (ζ c) ∈ W) ∧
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
    rw [hL, α.val.chart.incl_normalizationLift (x₀.b α) hz.1, PresentedMap.chartPoint_def]
  -- The continuation on the normalization of `x₀`, over the classes whose base lies in `V`.
  have hU' : U ∩ (fun c : thickened Jfam g n β A ↦ (c.toPresented A).b α) ⁻¹' V ∈ 𝓝 c₀ :=
    Filter.inter_mem hU ((thickened.continuous_b_toPresented α).continuousAt.preimage_mem_nhds
      (by rw [thickened.b_toPresented_mk]; exact hV.mem_nhds hbV))
  obtain ⟨O₀, hO₀, hc₀O₀, hO₀U, W₀, hW₀, ζ₀, hζ₀, hζ₀c, hζ₀O⟩ :=
    thickened.exists_transverse_continuation_chartRead_mk hJ α x₀ hx₀ hV hbV hs hσ hZ
      (fun z hz ↦ hz.1) (fun z hz ↦ hz.2) hz₀Z p hy₀ hu₀ htr _ hU'
  have hbO : ∀ c ∈ O₀, (c.toPresented A).b α ∈ V := fun c hc ↦ (hO₀U hc).2
  -- The fibre coordinate `ψ` of the lift is a local diffeomorphism at `z₀`, so it sends the
  -- neighbourhood `W₀ ∩ Z` of `z₀` onto a neighbourhood of `ψ z₀`.
  set ψ : (Σ i, x₀.curve.X i) → ℂ := fun z ↦ (σ.symm (L z)).2
  have hψl := CurveChart.isLocalDiffeomorphAt_snd_symm_normalizationLift_comp hσ (x₀.φ α) hz₀ hzσ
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
    fun c ↦ σ.fiberTransport ((c.toPresented A).b α) (L (ζ₀ c)), ?_, ?_, ?_, ?_⟩
  · have hζZ : Set.MapsTo ζ₀ (O₀ ∩ ζ₀ ⁻¹' (Z ∩ ψ ⁻¹' T)) Z := fun c hc ↦ hc.2.1
    exact (σ.contMDiffOn_fiberTransport hs).continuousOn.comp
      ((thickened.continuous_b_toPresented α).continuousOn.prodMk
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
  have hb : x.b α ∈ V := by simpa only [thickened.b_toPresented_mk] using hbO _ hcO
  -- At a point whose image in the chart is the transport of the lift of `w`, the map of `x` is
  -- the slice at `w`.
  have hux : ∀ w, x.chartPoint α z = α.val.chart.family.incl (σ.fiberTransport (x.b α) (L w)) →
      x.u z =
        (thickened.toPresented A (CategoryTheory.ObjectProperty.IsoClasses.mk x hx)).chartRead α
        (σ.fiberTransport ((thickened.toPresented A
          (CategoryTheory.ObjectProperty.IsoClasses.mk x hx)).b α) (L w)) := fun w h ↦ by
    rw [thickened.b_toPresented_mk]
    exact (PresentedMap.chartRead_eq_of_mem (q := (x.u z, fun γ ↦ x.chartPoint γ z)) _ α
      (by rw [thickened.chartImage_toPresented_mk]; exact x.mk_mem_chartImage z) h).symm
  rw [thickened.b_toPresented_mk]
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
  have hr := PresentedMap.range_mfderiv_u_eq_range_mfderiv_chartRead_fiberTransport x.toPresentedMap
    hσ hcZ.1 hcZ.2 (PartialDiffeomorph.mk_snd_symm_mem_source hs hb hcZ.2) hzf h
  -- The class of `x` reads the same map in the chart as `x`.
  have hread : (fun w ↦ x.chartRead α (σ.fiberTransport (x.b α) (L w))) = fun w ↦
      (thickened.toPresented A (CategoryTheory.ObjectProperty.IsoClasses.mk x hx)).chartRead α
        (σ.fiberTransport ((thickened.toPresented A
          (CategoryTheory.ObjectProperty.IsoClasses.mk x hx)).b α) (L w)) :=
    funext fun w ↦ by
      rw [thickened.b_toPresented_mk, PresentedMap.chartRead_eq_of_chartImage_eq
        (thickened.chartImage_toPresented_mk x hx)]
  rw [hread] at hr
  have := hζt y' (hy'.trans (hux _ h))
  rwa [hr]

variable [T2Space M]

open scoped TauCeti.ComplexManifold in
/-- **Transverse intersections persist in the thickened space.** Let `Jfam` be the frozen family
of a smooth family of almost complex structures, let `α ∈ A`, and let `x₀` be a thickened map with
class `c₀`. Let `δ` be a thickening datum such that `x₀.u` is transverse to the divisor of `δ` and
sends exactly `δ.r` points into it, listed without repetition by `z₀ : Fin δ.r → _`.

Then there are an open neighbourhood `O` of `c₀` and maps `ζ k` from the thickened space to the
smooth locus of the chart of `α`, for `k : Fin δ.r`, continuous on `O`, with `ζ k c₀` sent to
`x₀.chartPoint α (z₀ k)` by the inclusion of the smooth locus, such that for every `c ∈ O` the
images of the `ζ k c` in the total space lie over `(c.toPresented A).b α` and are pairwise
distinct, and every thickened map `x` of class `c` is transverse to the divisor of `δ`, with the
points that `x.u` sends into the divisor exactly those whose point in the chart of `α` is the
image of some `ζ k c`. Transversality includes that these points are neither flag points nor
ordered marks.

This is a step of the proof of [Pardon2016], Theorem 9.2.10. -/
theorem thickened.exists_continuousOn_isTransverse
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, P) P ⊤, K.freezeSmooth = Jfam)
    (α : A) (x₀ : ThickenedMap Jfam β A)
    (hx₀ : Finite (CategoryTheory.Aut x₀)) (δ : Datum I M g n)
    (hT : IsTransverse x₀.curve.marking x₀.u δ.divisor) {z₀ : Fin δ.r → Σ i, x₀.curve.X i}
    (hz₀ : Function.Injective z₀) (hz₀D : Set.range z₀ = transversePoints x₀.u δ.divisor) :
    ∃ O : Set (thickened Jfam g n β A), IsOpen O ∧
      CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀ ∈ O ∧
      ∃ ζ : Fin δ.r → thickened Jfam g n β A → α.val.chart.Y, (∀ k, ContinuousOn (ζ k) O) ∧
        (∀ k, α.val.chart.family.incl (ζ k (CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀)) =
          x₀.chartPoint α (z₀ k)) ∧
        ∀ c ∈ O, (∀ k, α.val.chart.family.proj (α.val.chart.family.incl (ζ k c)) =
            (c.toPresented A).b α) ∧
          Function.Injective (fun k ↦ α.val.chart.family.incl (ζ k c)) ∧
          ∀ (x : ThickenedMap Jfam β A) (hx : Finite (CategoryTheory.Aut x)),
            CategoryTheory.ObjectProperty.IsoClasses.mk x hx = c →
            IsTransverse x.curve.marking x.u δ.divisor ∧
            ∀ z, x.u z ∈ δ.divisor.carrier ↔
              ∃ k, x.chartPoint α z = α.val.chart.family.incl (ζ k c) := by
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
    thickened.exists_transverse_continuation_chartPoint hJ α x₀ hx₀ (z₀ := z₀ k)
      (fun h ↦ hnf k (Or.inl ((AuxiliaryIso.apply_mem_flagPointSet_iff _ _).mp h))) p
      ((p.J.isInteriorPoint_or_isBoundaryPoint (y k)).resolve_right fun hb ↦
        hT.notMem_boundary (z₀ k) (hpb ▸ ⟨y k, hb, hy k⟩))
      (hy k).symm (hT.range_mfderiv_sup_range_mfderiv (z₀ k) p hpc (y k) (hy k))
      Set.univ Filter.univ_mem
  -- Near `c₀`, the boundary of the divisor stays missed, and the points sent into the divisor
  -- have their points in the chart in the union of the `W k ∩ W' k`.
  have hS : IsClosed (Prod.fst ⁻¹' δ.divisor.carrier : Set (M × ((γ : A) → γ.val.chart.X))) :=
    δ.divisor.isCompact_carrier.isClosed.preimage continuous_fst
  have hcont := (thickened.continuous_toPresented (A := A) (Jfam := Jfam) (β := β)
    (Finset.ne_empty_of_mem α.property)).continuousAt (x := c₀)
  -- The map of the presented map of `c₀` takes the values of `x₀.u`.
  have hu₀ (z : Σ i, (c₀.toPresented A).curve.X i) : ∃ w, x₀.u w = (c₀.toPresented A).u z := by
    obtain ⟨w, hw⟩ := x₀.mem_chartImage_iff.mp
      (thickened.chartImage_toPresented_mk x₀ hx₀ ▸ (c₀.toPresented A).mk_mem_chartImage z)
    exact ⟨w, congrArg Prod.fst hw⟩
  have hev := (hcont.eventually ((c₀.toPresented A).eventually_forall_u_notMem
    δ.divisor.isCompact_boundary.isClosed fun z ↦ by
      obtain ⟨w, hw⟩ := hu₀ z
      exact hw ▸ hT.notMem_boundary w)).and
    (hcont.eventually (PresentedMap.eventually_inter_subset α hS
      (isOpen_iUnion fun k ↦ (hW k).inter (hW' k).1) (W := ⋃ k, W k ∩ W' k)
      (x₀ := c₀.toPresented A) (by
        rw [thickened.chartImage_toPresented_mk]
        rintro q ⟨hq, hqS⟩
        obtain ⟨w, rfl⟩ := x₀.mem_chartImage_iff.mp hq
        obtain ⟨k, rfl⟩ : w ∈ Set.range z₀ := hz₀D ▸ mem_transversePoints.mpr hqS
        exact Set.mem_iUnion.mpr ⟨k, hzW k, (hW' k).2⟩)))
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
  -- The map of `x` takes the values of the map of the presented map of its class.
  replace hbx (z : Σ i, x.curve.X i) : x.u z ∉ δ.divisor.boundary := by
    obtain ⟨w, hw⟩ := (thickened.toPresented A _).mem_chartImage_iff.mp
      ((thickened.chartImage_toPresented_mk x hx).symm ▸ x.mk_mem_chartImage z)
    have hw' : (thickened.toPresented A _).u w = x.u z := congrArg Prod.fst hw
    exact hw' ▸ hbx w
  -- A point sent into the divisor has its point in the chart in some `W k ∩ W' k`.
  have hkey (z : Σ i, x.curve.X i) (hz : x.u z ∈ δ.divisor.carrier) :
      ∃ k, x.chartPoint α z ∈ W k ∩ W' k := by
    have hm := x.mk_mem_chartImage z
    rw [thickened.chartImage_toPresented_mk] at hsub
    exact Set.mem_iUnion.mp (hsub ⟨hm, hz⟩)
  have hiff (z : Σ i, x.curve.X i) : x.u z ∈ δ.divisor.carrier ↔
      ∃ k, x.chartPoint α z =
        α.val.chart.family.incl (ζ k (CategoryTheory.ObjectProperty.IsoClasses.mk x hx)) := by
    refine ⟨fun hz ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · obtain ⟨k, hkW, -⟩ := hkey z hz
      exact ⟨k, ((hζx k _ (hcO k).1 x hx rfl z hkW).1.mp (hpc ▸ hz))⟩
    · rw [← hpc]
      exact (hζx k _ (hcO k).1 x hx rfl z (hk ▸ (hζO k _ (hcO k).1).2)).1.mpr hk
  refine ⟨(isTransverse_iff_of_range_eq hpc).mpr ⟨hbx, fun z hz ↦ ?_, fun z y' hy' ↦ ?_⟩,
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

open scoped TauCeti.ComplexManifold in
/-- **The fields of a thickened map at one new datum near a class.** Let `Jfam`, `A`, `α ∈ A`,
`x₀` with class `c₀`, the datum `δ` and the points `z₀ k` be as in
`thickened.exists_continuousOn_isTransverse`. Let `𝒰` be a family of charts with transitions
containing the chart of `δ`, and let `ψ₀` be an arrow from the curve of `x₀`, marked by its
ordered marks and by the `z₀ k` as extra marks (the marking `m₀`), to the fibre of the chart of
`δ` over `b'₀`.

Then there are an open neighbourhood `O` of `c₀`, maps `ζ k` to the smooth locus of the chart
of `α`, continuous on `O`, with `ζ k c₀` the point in the chart of `z₀ k`, an arrow `e` from the
fibre of the chart of `α` over `x₀.b α` with the new marks `ζ · c₀` to the fibre over `b'₀` such
that `x₀.newMarkingIso` (which acts as `x₀.φ α`) followed by `e` acts as `ψ₀`, a transition `t`
from the chart of `α` to that of `δ` through `e` (in the proof, the one that
`HasTransitions.transition` chooses), and a map `b`, continuous on `O`, with `b c₀ = b'₀`, such
that:

* at `x₀`, the arrow `x₀.newMarkingIso` followed by the arrow of `t` at the centre agrees with
  `ψ₀` in the total space of the chart of `δ`;
* for every `c ∈ O` and every thickened map `x` of class `c`, the map `x.u` is transverse to the
  divisor of `δ`, the points that it sends there are those whose points in the chart of `α` are
  the `ζ k c`, the pair `(x.b α, ζ · c)` is a position of new marks in the open set of `t`, and
  `t` sends it to `b c`. So `x.newMarkingIso` followed by the arrow of `t` there is an arrow from
  the curve of `x`, marked by its ordered marks and the points over the `ζ k c`
  (`ThickenedMap.newMarking`), to the fibre of the chart of `δ` over `b c`.

This is a step of the proof of [Pardon2016], Theorem 9.2.10. -/
theorem thickened.exists_transition_newMarkingIso
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, P) P ⊤, K.freezeSmooth = Jfam)
    (α : A) (x₀ : ThickenedMap Jfam β A)
    (hx₀ : Finite (CategoryTheory.Aut x₀)) (δ : Datum I M g n)
    (hT : IsTransverse x₀.curve.marking x₀.u δ.divisor) {z₀ : Fin δ.r → Σ i, x₀.curve.X i}
    (hz₀ : Function.Injective z₀) (hz₀D : Set.range z₀ = transversePoints x₀.u δ.divisor)
    {𝒰 : ∀ r, Set (CurveChart g n r)} (h𝒰 : HasTransitions 𝒰) (hδ : δ.chart ∈ 𝒰 δ.r)
    {b'₀ : δ.chart.B} {m₀ : Marking x₀.curve.data (Fin n ⊕ Fin δ.r)}
    (hm₀l : ∀ a, m₀.point (.inl a) = x₀.curve.marking.point (.inl a))
    (hm₀r : ∀ k, m₀.point (.inr k) = z₀ k)
    (ψ₀ : AuxiliaryIso 𝓘(ℂ) ∞ m₀ (δ.chart.fibre b'₀).marking) :
    ∃ O : Set (thickened Jfam g n β A), IsOpen O ∧
      CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀ ∈ O ∧
      ∃ ζ : Fin δ.r → thickened Jfam g n β A → α.val.chart.Y, (∀ k, ContinuousOn (ζ k) O) ∧
        (∀ k, α.val.chart.family.incl (ζ k (CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀)) =
          x₀.chartPoint α (z₀ k)) ∧
        ∃ (h₀ : (x₀.b α, fun k ↦ ζ k (CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀)) ∈
            α.val.chart.newMarkPositions δ.r)
          (e : α.val.chart.fibreWithMarks (x₀.b α) _ h₀ ⟶ δ.chart.fibre b'₀)
          (t : α.val.chart.Transition δ.chart (x₀.b α) _ h₀ b'₀ e),
          (∀ z, e.toIso (x₀.newMarkingIso α h₀ z) = ψ₀ z) ∧
          (∀ z, (δ.chart.fibreHomeomorph (t.base ⟨_, t.center_mem⟩)
              (Quotient.mk _ ((t.iso ⟨_, t.center_mem⟩).toIso (x₀.newMarkingIso α h₀ z))) :
                δ.chart.X) = δ.chart.fibreHomeomorph b'₀ (Quotient.mk _ (ψ₀ z))) ∧
          ∃ b : thickened Jfam g n β A → δ.chart.B, ContinuousOn b O ∧
            b (CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀) = b'₀ ∧
            ∀ c ∈ O, ∀ (x : ThickenedMap Jfam β A) (hx : Finite (CategoryTheory.Aut x)),
              CategoryTheory.ObjectProperty.IsoClasses.mk x hx = c →
              IsTransverse x.curve.marking x.u δ.divisor ∧
              (∀ z, x.u z ∈ δ.divisor.carrier ↔
                ∃ k, x.chartPoint α z = α.val.chart.family.incl (ζ k c)) ∧
              ∃ (hy : (x.b α, fun k ↦ ζ k c) ∈ α.val.chart.newMarkPositions δ.r)
                (hO : ⟨_, hy⟩ ∈ t.O), t.base ⟨_, hO⟩ = b c := by
  set c₀ : thickened Jfam g n β A := CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀
  obtain ⟨O, hO, hc₀O, ζ, hζc, hζ₀, hζ⟩ :=
    thickened.exists_continuousOn_isTransverse hJ α x₀ hx₀ δ hT hz₀ hz₀D
  -- For every representative of a class in `O`, the `ζ k` give a position of new marks.
  have hpos (c : thickened Jfam g n β A) (hc : c ∈ O) (x : ThickenedMap Jfam β A)
      (hx : Finite (CategoryTheory.Aut x))
      (hxc : CategoryTheory.ObjectProperty.IsoClasses.mk x hx = c) :
      (x.b α, fun k ↦ ζ k c) ∈ α.val.chart.newMarkPositions δ.r := by
    subst hxc
    obtain ⟨hproj, hinj, hx'⟩ := hζ _ hc
    obtain ⟨hTx, hiff⟩ := hx' x hx rfl
    refine α.val.chart.mem_newMarkPositions_iff.mpr ⟨fun k ↦ (hproj k).trans
      (congrFun (thickened.b_toPresented_mk x hx) α),
      fun k l h ↦ hinj (congrArg α.val.chart.family.incl h),
      fun k a h ↦ ?_⟩
    have hm := (hiff (x.curve.marking.point (.inl a))).mpr
      ⟨k, by rw [x.chartPoint_marking_point_inl, ← h]⟩
    exact hTx.notMem_flagPointSet_union_range _ hm (Or.inr ⟨.inl a, rfl⟩)
  have h₀ := hpos c₀ hc₀O x₀ hx₀ rfl
  -- The marking `m₀` is the marking of `x₀` by the points over the new marks `ζ · c₀`.
  obtain rfl : m₀ = x₀.newMarking α h₀ := Marking.ext fun l ↦ by
    rcases l with a | k
    · rw [hm₀l, ThickenedMap.newMarking_point_inl]
    · rw [hm₀r, ThickenedMap.newMarking_point_inr, x₀.eq_newMarkPoint_iff, hζ₀]
  -- The arrow to which the transition applies: `ψ₀` read through `x₀.φ α`.
  have heφ (z : Σ i, x₀.curve.X i) :
      ((x₀.newMarkingIso α h₀).symm.trans ψ₀).toIso (x₀.newMarkingIso α h₀ z) = ψ₀ z := by
    rw [AuxiliaryIso.coe_toIso, AuxiliaryIso.trans_apply, AuxiliaryIso.symm_apply_apply]
  set t := h𝒰.transition hδ ((x₀.newMarkingIso α h₀).symm.trans ψ₀)
  -- The map `F c = ((c.toPresented A).b α, ζ · c)` is continuous on `O`, with values in the
  -- positions of new marks.
  obtain ⟨F, hFdef⟩ : ∃ F : thickened Jfam g n β A → α.val.chart.B × (Fin δ.r → α.val.chart.Y),
      ∀ c, F c = ((c.toPresented A).b α, fun k ↦ ζ k c) := ⟨_, fun _ ↦ rfl⟩
  have hF : ContinuousOn F O := by
    rw [show F = _ from funext hFdef]
    exact (thickened.continuous_b_toPresented α).continuousOn.prodMk (continuousOn_pi.mpr hζc)
  have hFx {c : thickened Jfam g n β A} {x : ThickenedMap Jfam β A}
      {hx : Finite (CategoryTheory.Aut x)}
      (hxc : CategoryTheory.ObjectProperty.IsoClasses.mk x hx = c) :
      F c = (x.b α, fun k ↦ ζ k c) := by
    rw [hFdef, ← hxc, thickened.b_toPresented_mk]
  have hFO (c : thickened Jfam g n β A) (hc : c ∈ O) : F c ∈ α.val.chart.newMarkPositions δ.r := by
    induction c using CategoryTheory.ObjectProperty.IsoClasses.ind with | h x hx => ?_
    rw [hFx rfl]
    exact hpos _ hc x hx rfl
  -- Shrink `O` to the classes whose position of new marks lies in the open set of `t`.
  set O' := {c | ∃ hc : c ∈ O, (⟨F c, hFO c hc⟩ : α.val.chart.newMarkPositions δ.r) ∈ t.O}
  have hmem (c : thickened Jfam g n β A) (hc : c ∈ O') : ⟨F c, hFO c hc.1⟩ ∈ t.O := hc.2
  have hc₀O' : c₀ ∈ O' := t.mem_setOf_mem_O_of_eq hFO hc₀O (hFx rfl)
  classical
  obtain ⟨b, hbdef⟩ : ∃ b : thickened Jfam g n β A → δ.chart.B, ∀ c (hc : c ∈ O'),
      b c = t.base ⟨⟨F c, hFO c hc.1⟩, hmem c hc⟩ :=
    ⟨fun c ↦ if hc : c ∈ O' then t.base ⟨⟨F c, hFO c hc.1⟩, hmem c hc⟩ else b'₀,
      fun c hc ↦ by simp only [hc, ↓reduceDIte]⟩
  -- At a class of the smaller set, `t` sends the position of new marks of every representative
  -- to `b c`.
  have hbx (c : thickened Jfam g n β A) (hc : c ∈ O') (x : ThickenedMap Jfam β A)
      (hx : Finite (CategoryTheory.Aut x))
      (hxc : CategoryTheory.ObjectProperty.IsoClasses.mk x hx = c) :
      ∃ (hy : (x.b α, fun k ↦ ζ k c) ∈ α.val.chart.newMarkPositions δ.r)
        (hO : ⟨_, hy⟩ ∈ t.O), t.base ⟨_, hO⟩ = b c := by
    have hy := hFx hxc ▸ hFO c hc.1
    have hO : ⟨_, hy⟩ ∈ t.O := by
      convert hmem c hc using 2
      exact (hFx hxc).symm
    refine ⟨hy, hO, ?_⟩
    rw [hbdef c hc]
    congr 2
    exact Subtype.ext (hFx hxc).symm
  refine ⟨O', t.isOpen_setOf_mem_O hO hF hFO, hc₀O', ζ, fun k ↦ (hζc k).mono
    (fun _ hc ↦ hc.1), hζ₀, h₀, _, t, heφ, fun z ↦ ?_, b, ?_, ?_, fun c hc x hx hxc ↦
    ⟨((hζ c hc.1).2.2 x hx hxc).1, ((hζ c hc.1).2.2 x hx hxc).2, hbx c hc x hx hxc⟩⟩
  · rw [t.fibreHomeomorph_iso_center, heφ]
  · rw [continuousOn_iff_continuous_domRestrict]
    have hb : O'.domRestrict b =
        t.base ∘ fun c : ↥O' ↦ ⟨⟨F c, hFO c c.property.1⟩, hmem c c.property⟩ :=
      funext fun c ↦ by rw [Set.domRestrict_apply, hbdef c c.property, Function.comp_apply]
    rw [hb]
    exact t.continuous_base.comp
      (((hF.mono fun _ (hc : _ ∈ O') ↦ hc.1).domRestrict.subtype_mk _).subtype_mk _)
  · obtain ⟨_, _, h⟩ := hbx c₀ hc₀O' x₀ hx₀ rfl
    rw [← h]
    exact t.base_center

end StableMap

end SymplecticGeometry

end
