/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
public import SymplecticGeometry.Geometry.Symplectic.StableMap.DomainCurve
import SymplecticGeometry.Topology.ContinuousOn
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Topology.Constructions.Pi

/-!
# Transitions of charts of stable curves

A chart of stable curves (`SymplecticGeometry.CurveChart`) gives a family of curves over its base.
Given a point `b` of the base and points `y k` of the smooth locus over `b`, pairwise distinct and
off the distinguished marks, one gets a new marked curve: the curve over `b` with its distinguished
marks, its own auxiliary marks forgotten, and the points over the `y k` as auxiliary marks. Pardon
compares such a curve with a fibre of another chart in the proof of the homeomorphism axiom of his
implicit atlas on stable maps ([Pardon2016], proof of Theorem 9.2.10): the new marks are the points
where a map meets the divisor of a further thickening datum. A transition follows a given
isomorphism of this curve onto a fibre of the second chart as the base point and the new marks
move: over a neighbourhood, a continuous map to the base of the second chart, and isomorphisms onto
its fibres whose images in the total spaces depend continuously on the point, nodes included.

For Pardon's charts, orbifold charts of the Deligne–Mumford spaces with the universal curve, such
transitions exist; a chart in the sense of `CurveChart` need not be universal in this sense, so the
existence of transitions into a family of charts is a property of the family,
`SymplecticGeometry.StableMap.HasTransitions`. The fields of `CurveChart.Transition` are parallel to
those of `SymplecticGeometry.CurveChart.Unfolding`, which moves the auxiliary marks on one fixed
curve; here the curve moves along the base of the first chart.

## Main definitions

* `SymplecticGeometry.CurveChart.fibrePoint c b y hy`: the point of the normalization of the curve
  over `b` that lies over a point `y` of the smooth locus in the fibre over `b`.
* `SymplecticGeometry.CurveChart.newMarkPositions c r'`: the pairs `(b, y)` of a point of the base
  and an `r'`-tuple of points of the smooth locus over `b`, pairwise distinct and off the
  distinguished marks.
* `SymplecticGeometry.CurveChart.fibreWithMarks c b y hy`: the curve over `b` with its
  distinguished marks, and with the points over the `y k` as its auxiliary marks
  (`TauCeti.NodalGluing.AuxiliaryMarkedCurve.withAuxiliary`).
* `SymplecticGeometry.CurveChart.Transition c c' b₀ y₀ h₀ b'₀ ψ₀`: a transition from the first
  chart to the second, near `(b₀, y₀)`, through an arrow `ψ₀` from `c.fibreWithMarks b₀ y₀ h₀` to
  `c'.fibre b'₀`.
* `SymplecticGeometry.StableMap.HasTransitions 𝒰`: every such arrow, from a curve of any chart
  with new marks to a fibre of a chart of the family `𝒰`, has a transition.
* `SymplecticGeometry.CurveChart.Transition.fibreMap t`: the continuous map of a transition `t`,
  from the pairs of a position in its open set and a point of the total space of the first chart
  over it, to the total space of the second chart.

## Main results

* `SymplecticGeometry.CurveChart.fibreWithMarks_markSection_inr`: marking the curve over `b` by
  the chart's own auxiliary marks gives the curve over `b` back.
* `SymplecticGeometry.CurveChart.exists_contMDiffOn_mem_newMarkPositions`: a position of new
  marks continues, smoothly, over a neighbourhood of its point in the base.
* `SymplecticGeometry.CurveChart.incl_normalizationLift_mem_markSet_iff`: off the flag points, the
  lift of the normalization meets the marks of the chart exactly at the marks of the curve.
* `SymplecticGeometry.CurveChart.Transition.base_center`: a transition sends the centre to `b'₀`.
* `SymplecticGeometry.CurveChart.Transition.fibreHomeomorph_iso_eq_fibreMap`: the arrows of a
  transition, read in the total space of the second chart, are values of its continuous map.
* `SymplecticGeometry.CurveChart.Transition.continuous_fibreMap_comp`: the map of a transition,
  at new marks that move continuously with a point `x` of a space `X` and applied to a point of
  the total space that moves continuously with a point `y` of a space `Y`, is continuous in
  `(x, y)`.
* `SymplecticGeometry.CurveChart.Transition.isOpen_setOf_mem_O`: where a position of new marks
  depends continuously on a point of an open set, the points at which it lies in the open set of a
  transition form an open set.
* `SymplecticGeometry.StableMap.HasTransitions.mono`: a subfamily of a family with transitions has
  transitions.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Definition 9.2.1 and the proof
  of Theorem 9.2.10.
* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], §§5–6.
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.NodalGluing
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

namespace CurveChart

variable {g n r r' : ℕ} (c : CurveChart g n r)

/-! ### Points of the smooth locus as points of the normalization -/

section FibrePoint

/-- **Off the flag points, a point of the normalization is determined by its image in the total
space**: if `z` is not a flag point and has the image of `z'`, then `z = z'`. -/
theorem eq_of_fibreHomeomorph_mk_eq {b : c.B} {z z' : Σ i, (c.fibre b).X i}
    (hz : z ∉ flagPointSet (c.fibre b).data)
    (h : (c.fibreHomeomorph b (Quotient.mk _ z) : c.X) = c.fibreHomeomorph b (Quotient.mk _ z')) :
    z = z' :=
  eq_of_mk_eq_of_notMem_flagPointSet hz ((c.fibreHomeomorph b).injective (Subtype.ext h))

variable (b : c.B) {y : c.Y} (hy : c.family.proj (c.family.incl y) = b)

/-- **The point of the normalization over a point of the smooth locus**: for a point `y` of the
smooth locus that lies over `b`, a point of the normalization of `c.fibre b` whose image in the
total space is `y` (`CurveChart.fibreHomeomorph_mk_fibrePoint`). It is not a flag point, so it is
the only such point. -/
def fibrePoint (y : c.Y) (hy : c.family.proj (c.family.incl y) = b) : Σ i, (c.fibre b).X i :=
  ((c.fibreHomeomorph b).symm ⟨c.family.incl y, c.family.mem_fibre_iff.mpr hy⟩).out

/-- The image of `c.fibrePoint b y hy` in the total space is `y`. -/
@[simp]
theorem fibreHomeomorph_mk_fibrePoint :
    (c.fibreHomeomorph b (Quotient.mk _ (c.fibrePoint b y hy)) : c.X) = c.family.incl y := by
  rw [fibrePoint, Quotient.out_eq, Homeomorph.apply_symm_apply]

/-- The point of the normalization over a point of the smooth locus is not a flag point. -/
theorem fibrePoint_notMem_flagPointSet :
    c.fibrePoint b y hy ∉ flagPointSet (c.fibre b).data := by
  rw [← c.fibreHomeomorph_mk_mem_nodes_iff, fibreHomeomorph_mk_fibrePoint,
    c.family.mem_nodes_iff]
  exact fun h ↦ h y rfl

/-- The lift `CurveChart.normalizationLift` sends the point of the normalization over `y` back
to `y`. -/
@[simp]
theorem normalizationLift_fibrePoint : c.normalizationLift b (c.fibrePoint b y hy) = y :=
  c.family.isOpenEmbedding_incl.injective <|
    (c.incl_normalizationLift b (c.fibrePoint_notMem_flagPointSet b hy)).trans
      (c.fibreHomeomorph_mk_fibrePoint b hy)

/-- Two points of the smooth locus over `b` have the same point of the normalization exactly when
they are equal. -/
theorem fibrePoint_inj {y' : c.Y} (hy' : c.family.proj (c.family.incl y') = b) :
    c.fibrePoint b y hy = c.fibrePoint b y' hy' ↔ y = y' := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  rw [← c.normalizationLift_fibrePoint b hy, h, normalizationLift_fibrePoint]

/-- A point of the smooth locus over `b` that is not the value of a mark at `b` lies over a point
of the normalization other than that mark. -/
theorem fibrePoint_ne_point (k : Fin n ⊕ Fin r) (h : y ≠ c.markSection k b) :
    c.fibrePoint b y hy ≠ (c.fibre b).marking.point k := fun h' ↦ h <|
  c.family.isOpenEmbedding_incl.injective <| by
    rw [← c.fibreHomeomorph_mk_fibrePoint b hy, h', c.incl_markSection]

/-- The point of the normalization over the value of a mark at `b` is that mark. -/
theorem fibrePoint_markSection (k : Fin n ⊕ Fin r) :
    c.fibrePoint b (c.markSection k b) (c.proj_incl_markSection k b) =
      (c.fibre b).marking.point k :=
  (c.eq_of_fibreHomeomorph_mk_eq ((c.fibre b).marking.point_notMem_flagPointSet k) <| by
    rw [fibreHomeomorph_mk_fibrePoint, c.incl_markSection]).symm

/-- The marks of a chart take pairwise distinct values at each point of the base. -/
theorem markSection_inj {k k' : Fin n ⊕ Fin r} :
    c.markSection k b = c.markSection k' b ↔ k = k' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have := congrArg c.family.incl h
  rw [c.incl_markSection, c.incl_markSection] at this
  exact (c.fibre b).marking.point_injective <|
    c.eq_of_fibreHomeomorph_mk_eq ((c.fibre b).marking.point_notMem_flagPointSet _) this


/-- **The lift of the normalization is injective off the flag points**: there the glued curve
identifies no points, and the fibre homeomorphism and the inclusion of the smooth locus are
injective. -/
theorem injOn_normalizationLift :
    Set.InjOn (c.normalizationLift b) (flagPointSet (c.fibre b).data)ᶜ :=
  fun z hz z' hz' h ↦ c.eq_of_fibreHomeomorph_mk_eq hz <| by
    rw [← c.incl_normalizationLift b hz, h, c.incl_normalizationLift b hz']

/-- **The lift of the normalization sends the marks to the mark sections.** -/
theorem normalizationLift_point (k : Fin n ⊕ Fin r) :
    c.normalizationLift b ((c.fibre b).marking.point k) = c.markSection k b := by
  rw [← c.fibrePoint_markSection b k, normalizationLift_fibrePoint]

/-- The lift of the normalization sends the auxiliary marks over `b` to the values at `b` of the
sections of the auxiliary marks. -/
theorem normalizationLift_comp_point_comp_inr :
    c.normalizationLift b ∘ (c.fibre b).marking.point ∘ Sum.inr =
      fun j ↦ c.markSection (.inr j) b :=
  funext fun j ↦ c.normalizationLift_point b (.inr j)

/-- **The lift of the normalization meets the marks only at the marks.** A point `z` of the
normalization of the curve over `b` that is not a flag point lifts to a point of the smooth locus
whose image in the total space is a mark (`CurveChart.markSet`) if and only if `z` is a mark of
the curve over `b`. -/
theorem incl_normalizationLift_mem_markSet_iff {z : Σ i, (c.fibre b).X i}
    (hz : z ∉ flagPointSet (c.fibre b).data) :
    c.family.incl (c.normalizationLift b z) ∈ c.markSet ↔
      z ∈ Set.range (c.fibre b).marking.point := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · obtain ⟨k, b', hk⟩ := c.mem_markSet_iff.1 h
    obtain rfl : b' = b := by
      rw [← c.proj_incl_markSection k b', hk, c.proj_incl_normalizationLift b hz]
    refine ⟨k, c.injOn_normalizationLift b'
      ((c.fibre b').marking.point_notMem_flagPointSet k) hz ?_⟩
    rw [normalizationLift_point]
    exact c.family.isOpenEmbedding_incl.injective hk
  · rw [← hk, normalizationLift_point]
    exact c.incl_markSection_mem_markSet k b

variable {b}

/-- **Lifting positions of the auxiliary marks is continuous**, since the lift of the
normalization is continuous off the flag points. -/
theorem continuousOn_normalizationLift_comp :
    ContinuousOn (fun x : Fin r' → Σ i, (c.fibre b).X i ↦ c.normalizationLift b ∘ x)
      (c.fibre b).marking.auxiliaryPositions :=
  continuousOn_pi.2 fun j ↦
    (c.continuousOn_normalizationLift b).comp (continuous_apply j).continuousOn fun _ hx ↦
      (Marking.mem_auxiliaryPositions_iff.1 hx |>.2 j).1

end FibrePoint

/-! ### New marks on a fibre -/

/-- **The positions of new marks**: the pairs `(b, y)` of a point `b` of the base and a tuple
`y` of `r'` points of the smooth locus, each over `b`, pairwise distinct, and none of them the
value at `b` of a distinguished mark. These are the tuples that can serve as the auxiliary marks of
the curve over `b` (`CurveChart.fibreWithMarks`). -/
def newMarkPositions (r' : ℕ) : Set (c.B × (Fin r' → c.Y)) :=
  {s | (∀ k, c.family.proj (c.family.incl (s.2 k)) = s.1) ∧ Function.Injective s.2 ∧
    ∀ k a, s.2 k ≠ c.markSection (.inl a) s.1}

/-- A pair `(b, y)` is a position of new marks when every `y k` lies over `b`, the `y k` are
pairwise distinct, and none is the value at `b` of a distinguished mark. -/
theorem mem_newMarkPositions_iff {b : c.B} {y : Fin r' → c.Y} :
    (b, y) ∈ c.newMarkPositions r' ↔ (∀ k, c.family.proj (c.family.incl (y k)) = b) ∧
      Function.Injective y ∧ ∀ k a, y k ≠ c.markSection (.inl a) b :=
  Iff.rfl

/-- The values at `b` of the chart's own auxiliary marks are a position of new marks. -/
theorem markSection_inr_mem_newMarkPositions (b : c.B) :
    (b, fun j : Fin r ↦ c.markSection (.inr j) b) ∈ c.newMarkPositions r := by
  refine ⟨fun j ↦ c.proj_incl_markSection _ b, fun j j' h ↦ ?_, fun j a h ↦ ?_⟩
  · exact Sum.inr_injective ((c.markSection_inj b).mp h)
  · exact Sum.inr_ne_inl ((c.markSection_inj b).mp h)

/-- **A position of new marks in the normalization, lifted to the smooth locus, is a position of
new marks.** -/
theorem mk_normalizationLift_comp_mem_newMarkPositions {b : c.B}
    {x : Fin r' → Σ i, (c.fibre b).X i} (hx : x ∈ (c.fibre b).marking.auxiliaryPositions) :
    (b, c.normalizationLift b ∘ x) ∈ c.newMarkPositions r' := by
  rw [Marking.mem_auxiliaryPositions_iff] at hx
  refine ⟨fun j ↦ c.proj_incl_normalizationLift b (hx.2 j).1,
    fun i i' h ↦ hx.1 (c.injOn_normalizationLift b (hx.2 i).1 (hx.2 i').1 h), fun j a h ↦
    (hx.2 j).2 a ?_⟩
  rw [← c.normalizationLift_point b (.inl a)] at h
  exact c.injOn_normalizationLift b (hx.2 j).1
    ((c.fibre b).marking.point_notMem_flagPointSet _) h

/-- **A position of new marks continues over a neighbourhood in the base.** For a position
`(b₀, y₀)` of new marks there are an open set `V ∋ b₀` of the base and a map `σ` from the base to
`r'`-tuples of points of the smooth locus, each entry smooth on `V`, with `σ b₀ = y₀` and
`(b, σ b)` a position of new marks for every `b ∈ V`. The entries are local sections of the
submersion `c.family.proj ∘ c.family.incl` through the `y₀ k`; the other two conditions on a
position are open, since the smooth locus is Hausdorff. -/
theorem exists_contMDiffOn_mem_newMarkPositions {b₀ : c.B} {y₀ : Fin r' → c.Y}
    (h₀ : (b₀, y₀) ∈ c.newMarkPositions r') :
    ∃ V : Set c.B, IsOpen V ∧ b₀ ∈ V ∧ ∃ σ : c.B → Fin r' → c.Y, σ b₀ = y₀ ∧
      (∀ k, ContMDiffOn 𝓘(ℝ, CurveChartModel g n r) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
        ∞ (σ · k) V) ∧ ∀ b ∈ V, (b, σ b) ∈ c.newMarkPositions r' := by
  obtain ⟨hproj, hinj, hmark⟩ := c.mem_newMarkPositions_iff.mp h₀
  choose U hU hbU s hs₀ hs hsec using
    fun k ↦ c.family.isSubmersion_proj_comp_incl.exists_contMDiffOn_section (y₀ k)
  simp only [Function.comp_apply, hproj] at hbU hs₀ hsec
  have hU₀ : ⋂ k, U k ∈ 𝓝 b₀ := (isOpen_iInter_of_finite hU).mem_nhds (Set.mem_iInter.2 hbU)
  have hcont (k : Fin r') : ContinuousAt (s k) b₀ :=
    ((hs k).continuousOn.mono (Set.iInter_subset _ k)).continuousAt hU₀
  have hP : ∀ᶠ b in 𝓝 b₀, b ∈ ⋂ k, U k ∧ Function.Injective (fun k ↦ s k b) ∧
      ∀ k a, s k b ≠ c.markSection (.inl a) b := by
    refine Filter.eventually_and.2 ⟨hU₀, Filter.eventually_and.2 ⟨?_, ?_⟩⟩
    · exact (continuousAt_pi.2 hcont).preimage_mem_nhds
        (TauCeti.isOpen_setOf_injective.mem_nhds (by rwa [funext hs₀]))
    · refine Filter.eventually_all.2 fun k ↦ Filter.eventually_all.2 fun a ↦ ?_
      refine ((hcont k).ne_iff_eventually_ne
        (c.contMDiff_markSection (.inl a)).continuous.continuousAt).1 ?_
      rw [hs₀]
      exact hmark k a
  obtain ⟨V, hPV, hV, hbV⟩ := eventually_nhds_iff.1 hP
  refine ⟨V, hV, hbV, fun b k ↦ s k b, funext hs₀, fun k ↦ (hs k).mono fun b hb ↦
    Set.mem_iInter.1 (hPV b hb).1 k, fun b hb ↦ ?_⟩
  obtain ⟨hbU', hne, hnm⟩ := hPV b hb
  exact ⟨fun k ↦ hsec k b (Set.mem_iInter.1 hbU' k), hne, hnm⟩

variable {c} {b : c.B} {y : Fin r' → c.Y} (hy : (b, y) ∈ c.newMarkPositions r')

include hy in
/-- Every entry of a position `(b, y)` of new marks lies over `b`. -/
theorem proj_incl_of_mem_newMarkPositions (k : Fin r') :
    c.family.proj (c.family.incl (y k)) = b :=
  (c.mem_newMarkPositions_iff.mp hy).1 k

include hy in
/-- **The points over a position of new marks can replace the auxiliary marks of the fibre**:
for a position `(b, y)` of new marks, the points of the normalization over the `y k` are pairwise
distinct, and none is a flag point or a distinguished mark of `c.fibre b`. -/
theorem fibrePoint_mem_auxiliaryPositions :
    (fun k ↦ c.fibrePoint b (y k) (proj_incl_of_mem_newMarkPositions hy k)) ∈
      (c.fibre b).marking.auxiliaryPositions :=
  Marking.mem_auxiliaryPositions_iff.mpr
    ⟨fun _ _ h ↦ (c.mem_newMarkPositions_iff.mp hy).2.1 ((c.fibrePoint_inj b _ _).mp h),
      fun k ↦ ⟨c.fibrePoint_notMem_flagPointSet b _, fun a ↦
        c.fibrePoint_ne_point b _ (.inl a) ((c.mem_newMarkPositions_iff.mp hy).2.2 k a)⟩⟩

variable (c b y) in
/-- **A fibre with new marks.** For a position `(b, y)` of new marks, the nodal curve of
`c.fibre b` with its distinguished marks, its auxiliary marks forgotten, and the point of the
normalization over `y k` as the auxiliary mark `k` (`AuxiliaryMarkedCurve.withAuxiliary`). -/
@[expose]
def fibreWithMarks (hy : (b, y) ∈ c.newMarkPositions r') :
    AuxiliaryMarkedCurve 𝓘(ℂ) ∞ (Fin n) (Fin r') :=
  (c.fibre b).withAuxiliary _ (fibrePoint_mem_auxiliaryPositions hy)

/-- A fibre with new marks is the fibre with its auxiliary marks replaced by the points of the
normalization over the new marks. -/
theorem fibreWithMarks_def :
    c.fibreWithMarks b y hy = (c.fibre b).withAuxiliary _ (fibrePoint_mem_auxiliaryPositions hy) :=
  (rfl)

/-- The distinguished marks of a fibre with new marks are those of the fibre. -/
@[simp]
theorem point_fibreWithMarks_inl (a : Fin n) :
    (c.fibreWithMarks b y hy).marking.point (.inl a) = (c.fibre b).marking.point (.inl a) :=
  Marking.point_withAuxiliary_inl ..

/-- The auxiliary mark `k` of a fibre with new marks is the point of the normalization over
`y k`. -/
@[simp]
theorem point_fibreWithMarks_inr (k : Fin r') :
    (c.fibreWithMarks b y hy).marking.point (.inr k) =
      c.fibrePoint b (y k) (proj_incl_of_mem_newMarkPositions hy k) :=
  Marking.point_withAuxiliary_inr ..

variable (c b) in
/-- **Marking the curve over `b` by the chart's own auxiliary marks gives it back.** -/
@[simp]
theorem fibreWithMarks_markSection_inr :
    c.fibreWithMarks b (fun j ↦ c.markSection (.inr j) b)
      (c.markSection_inr_mem_newMarkPositions b) = c.fibre b := by
  have h : (fun j : Fin r ↦ c.fibrePoint b (c.markSection (.inr j) b)
      (c.proj_incl_markSection _ b)) = (c.fibre b).marking.point ∘ Sum.inr :=
    funext fun j ↦ c.fibrePoint_markSection b (.inr j)
  simp only [fibreWithMarks_def, h, AuxiliaryMarkedCurve.withAuxiliary_point_comp_inr]

/-! ### Transitions -/

variable (c) in
/-- **A transition from a chart to another**, near a position `(b₀, y₀)` of new marks of the
first chart `c`, through an arrow `ψ₀` from the fibre of `c` over `b₀` with the new marks `y₀`
(`CurveChart.fibreWithMarks`) to the fibre of the second chart `c'` over `b'₀`.

* `O` is an open neighbourhood of `(b₀, y₀)` in the set of positions of new marks.
* `base` is a continuous map from `O` to the base of `c'`.
* For each `s ∈ O`, `iso s` is an arrow, which may permute the new marks, from the fibre of `c`
  with the new marks given by `s` to the fibre of `c'` over `base s`.
* At `(b₀, y₀)`, `iso` is `ψ₀`, read in the total space of `c'`; hence `base` sends `(b₀, y₀)` to
  `b'₀` (`Transition.base_center`).
* The point of the total space of `c'` that `iso s` gives to a point `x` of the total space of `c`
  over the base point of `s` depends continuously on `(s, x)`, nodes included.

Only continuity is asked, so a chart pulled back along a homeomorphism of its base keeps its
transitions. The fields are those of `CurveChart.Unfolding`, which moves the auxiliary marks on
the fixed curve over a point, with the smoothness left out. -/
structure Transition (c' : CurveChart g n r') (b₀ : c.B) (y₀ : Fin r' → c.Y)
    (h₀ : (b₀, y₀) ∈ c.newMarkPositions r') (b'₀ : c'.B)
    (ψ₀ : c.fibreWithMarks b₀ y₀ h₀ ⟶ c'.fibre b'₀) where
  /-- The open neighbourhood of `(b₀, y₀)` in the positions of new marks. -/
  O : TopologicalSpace.Opens (c.newMarkPositions r')
  /-- The position `(b₀, y₀)` is in `O`. -/
  center_mem : ⟨(b₀, y₀), h₀⟩ ∈ O
  /-- The point of the base of `c'` over which the fibre with the new marks given by `s` lies. -/
  base : O → c'.B
  /-- The map `base` is continuous. -/
  continuous_base : Continuous base
  /-- The arrow from the fibre with the new marks given by `s` to the fibre over `base s`. -/
  iso : ∀ s : O, c.fibreWithMarks s.val.val.1 s.val.val.2 s.val.property ⟶ c'.fibre (base s)
  /-- At `(b₀, y₀)`, `iso` is `ψ₀`, read in the total space of `c'`. -/
  fibreHomeomorph_iso_center : ∀ z,
    (c'.fibreHomeomorph (base ⟨_, center_mem⟩)
        (Quotient.mk _ ((iso ⟨_, center_mem⟩).toIso z)) : c'.X) =
      c'.fibreHomeomorph b'₀ (Quotient.mk _ (ψ₀.toIso z))
  /-- The image under `iso s` of a point of the total space of `c` over the base point of `s`
  depends continuously on the pair, nodes included. -/
  continuous_fibreHomeomorph_iso :
    Continuous fun p : {p : O × c.X // c.family.proj p.2 = p.1.val.val.1} ↦
      (c'.fibreHomeomorph (base p.val.1) ((iso p.val.1).toIso.gluedCurveHomeomorph
        ((c.fibreHomeomorph p.val.1.val.val.1).symm
          ⟨p.val.2, c.family.mem_fibre_iff.mpr p.property⟩)) : c'.X)

namespace Transition

variable {c' : CurveChart g n r'} {b₀ : c.B} {y₀ : Fin r' → c.Y}
  {h₀ : (b₀, y₀) ∈ c.newMarkPositions r'} {b'₀ : c'.B}
  {ψ₀ : c.fibreWithMarks b₀ y₀ h₀ ⟶ c'.fibre b'₀}

/-- **A transition sends `(b₀, y₀)` to `b'₀`.** -/
@[simp]
theorem base_center (t : c.Transition c' b₀ y₀ h₀ b'₀ ψ₀) : t.base ⟨_, t.center_mem⟩ = b'₀ :=
  c'.eq_of_fibreHomeomorph (fun z ↦ (t.iso ⟨_, t.center_mem⟩).toIso (ψ₀.toIso.symm z)) fun z ↦ by
    rw [t.fibreHomeomorph_iso_center, Iso.apply_symm_apply]

variable (t : c.Transition c' b₀ y₀ h₀ b'₀ ψ₀)

/-- **The continuous map of a transition.** At a position `s ∈ O` and a point `x` of the total
space of `c` over the base point of `s`, it is the image, in the total space of `c'`, of the point
of the glued curve over `x` under the homeomorphism of glued curves that the arrow `iso s` gives.
It is continuous, nodes included (`Transition.continuous_fibreMap`). -/
def fibreMap : {p : t.O × c.X // c.family.proj p.2 = p.1.val.val.1} → c'.X := fun p ↦
  (c'.fibreHomeomorph (t.base p.val.1) ((t.iso p.val.1).toIso.gluedCurveHomeomorph
    ((c.fibreHomeomorph p.val.1.val.val.1).symm
      ⟨p.val.2, c.family.mem_fibre_iff.mpr p.property⟩)) : c'.X)

theorem fibreMap_def (p : {p : t.O × c.X // c.family.proj p.2 = p.1.val.val.1}) :
    t.fibreMap p =
      (c'.fibreHomeomorph (t.base p.val.1) ((t.iso p.val.1).toIso.gluedCurveHomeomorph
        ((c.fibreHomeomorph p.val.1.val.val.1).symm
          ⟨p.val.2, c.family.mem_fibre_iff.mpr p.property⟩)) : c'.X) :=
  (rfl)

/-- **The map of a transition is continuous**, nodes included. -/
theorem continuous_fibreMap : Continuous t.fibreMap := by
  rw [show t.fibreMap = _ from funext t.fibreMap_def]
  exact t.continuous_fibreHomeomorph_iso

/-- **The map of a transition along moving new marks is continuous.** Let `bX` be a continuous map
from a space `X` to the base of `c`, and let `ζ` be continuous on a set `O` of `X`, such that for
`x ∈ O` the new marks `ζ x` over `bX x` form a position of new marks that lies in the open set of
`t`. Let `pY` be a continuous map from a space `Y` to the total space of `c`. Then the map of `t`
at the position given by `x`, applied to `pY y`, is continuous in the pairs `(x, y)` with `x ∈ O`
and `pY y` over `bX x`. -/
theorem continuous_fibreMap_comp {X : Type*} [TopologicalSpace X] {bX : X → c.B}
    (hbX : Continuous bX) {O : Set X} {ζ : X → Fin r' → c.Y} (hζ : ContinuousOn ζ O)
    (hp : ∀ x ∈ O, (bX x, ζ x) ∈ c.newMarkPositions r')
    (ht : ∀ x (hx : x ∈ O), ⟨_, hp x hx⟩ ∈ t.O) {Y : Type*} [TopologicalSpace Y] (pY : Y → c.X)
    (hpY : Continuous pY) :
    Continuous fun q : {q : X × Y // q.1 ∈ O ∧ c.family.proj (pY q.2) = bX q.1} ↦
      t.fibreMap ⟨(⟨⟨_, hp _ q.property.1⟩, ht _ q.property.1⟩, pY q.val.2), q.property.2⟩ := by
  have h₁ : Continuous fun q : {q : X × Y // q.1 ∈ O ∧ c.family.proj (pY q.2) = bX q.1} ↦
      q.val.1 :=
    continuous_fst.comp continuous_subtypeVal
  have h₂ := ((hbX.comp h₁).prodMk
    (hζ.comp_continuous h₁ fun q ↦ q.property.1)).subtype_mk (fun q ↦ hp _ q.property.1)
  exact t.continuous_fibreMap.comp (((h₂.subtype_mk fun q ↦ ht _ q.property.1).prodMk
    (hpY.comp (continuous_snd.comp continuous_subtypeVal))).subtype_mk fun q ↦ q.property.2)

/-- **The arrows of a transition through its continuous map.** For `s ∈ O` and a point `w` of the
normalization of the fibre with the new marks given by `s`, the point of the total space of `c'`
that `iso s` gives to `w` is the value of `Transition.fibreMap` at `s` and the point of the total
space of `c` that `w` gives. -/
theorem fibreHomeomorph_iso_eq_fibreMap (s : t.O)
    (w : Σ i, (c.fibreWithMarks s.val.val.1 s.val.val.2 s.val.property).X i) :
    (c'.fibreHomeomorph (t.base s) (Quotient.mk _ ((t.iso s).toIso w)) : c'.X) =
      t.fibreMap ⟨(s, c.fibreHomeomorph s.val.val.1 (Quotient.mk _ w)),
        c.family.mem_fibre_iff.mp (c.fibreHomeomorph s.val.val.1 (Quotient.mk _ w)).property⟩ := by
  rw [fibreMap_def, Subtype.coe_eta, Homeomorph.symm_apply_apply]
  -- The normalization of a fibre with new marks is that of the fibre, up to unfolding
  -- `fibreWithMarks`, so `rw` cannot find the quotient map of `gluedCurveHomeomorph_mk`.
  exact congrArg (fun q ↦ (c'.fibreHomeomorph (t.base s) q : c'.X))
    (Iso.gluedCurveHomeomorph_mk (t.iso s).toIso w).symm

section Shrink

variable {Z : Type*} {σ : Z → c.B × (Fin r' → c.Y)} {V : Set Z}

/-- **The points where a continued position of new marks stays in a transition's open set.**
Let `σ` be continuous on an open set `V` of a space `Z`, with values on `V` in the positions of new
marks of `c`. Then the set of `z ∈ V` at which `σ z` lies in the open set `O` of a transition is
open. -/
theorem isOpen_setOf_mem_O [TopologicalSpace Z] (hV : IsOpen V) (hσ : ContinuousOn σ V)
    (hσV : Set.MapsTo σ V (c.newMarkPositions r')) :
    IsOpen {z | ∃ hz : z ∈ V, (⟨σ z, hσV hz⟩ : c.newMarkPositions r') ∈ t.O} :=
  hσ.isOpen_setOf_mem_of_mapsTo hV hσV t.O.isOpen

/-- A point of `V` at which `σ` takes the value `(b₀, y₀)`, the centre of the transition, lies in
the set of `Transition.isOpen_setOf_mem_O`. -/
theorem mem_setOf_mem_O_of_eq (hσV : Set.MapsTo σ V (c.newMarkPositions r')) {z₀ : Z}
    (hz₀ : z₀ ∈ V) (h : σ z₀ = (b₀, y₀)) :
    z₀ ∈ {z | ∃ hz : z ∈ V, (⟨σ z, hσV hz⟩ : c.newMarkPositions r') ∈ t.O} :=
  ⟨hz₀, by convert t.center_mem⟩

end Shrink

end Transition

end CurveChart

namespace StableMap

variable {g n : ℕ}

/-- **A family of charts with transitions**: for every chart `c`, with any number of auxiliary
marks, and every chart `c'` of the family `𝒰`, every arrow from a fibre of `c` with new marks to
a fibre of `c'` has a transition (`CurveChart.Transition`). The source is any chart, not only one
of `𝒰`. Pardon's orbifold charts of the Deligne–Mumford spaces with the universal curve form such
a family ([Pardon2016], proof of Theorem 9.2.10); a family of charts in the sense of `CurveChart`
need not. -/
def HasTransitions (𝒰 : ∀ r, Set (CurveChart g n r)) : Prop :=
  ∀ ⦃r r' : ℕ⦄ (c : CurveChart g n r) (c' : CurveChart g n r'), c' ∈ 𝒰 r' →
    ∀ (b₀ : c.B) (y₀ : Fin r' → c.Y) (h₀ : (b₀, y₀) ∈ c.newMarkPositions r') (b'₀ : c'.B)
      (ψ₀ : c.fibreWithMarks b₀ y₀ h₀ ⟶ c'.fibre b'₀),
      Nonempty (c.Transition c' b₀ y₀ h₀ b'₀ ψ₀)

/-- A family of charts has transitions exactly when every arrow from a fibre of any chart with
new marks to a fibre of a chart of the family has a transition. -/
theorem hasTransitions_def {𝒰 : ∀ r, Set (CurveChart g n r)} :
    HasTransitions 𝒰 ↔ ∀ ⦃r r' : ℕ⦄ (c : CurveChart g n r) (c' : CurveChart g n r'),
      c' ∈ 𝒰 r' → ∀ (b₀ : c.B) (y₀ : Fin r' → c.Y) (h₀ : (b₀, y₀) ∈ c.newMarkPositions r')
        (b'₀ : c'.B) (ψ₀ : c.fibreWithMarks b₀ y₀ h₀ ⟶ c'.fibre b'₀),
        Nonempty (c.Transition c' b₀ y₀ h₀ b'₀ ψ₀) :=
  Iff.rfl

/-- A chosen transition into a chart of a family with transitions. -/
def HasTransitions.transition {𝒰 : ∀ r, Set (CurveChart g n r)} (h : HasTransitions 𝒰)
    {r r' : ℕ} {c : CurveChart g n r} {c' : CurveChart g n r'} (hc' : c' ∈ 𝒰 r') {b₀ : c.B}
    {y₀ : Fin r' → c.Y} {h₀ : (b₀, y₀) ∈ c.newMarkPositions r'} {b'₀ : c'.B}
    (ψ₀ : c.fibreWithMarks b₀ y₀ h₀ ⟶ c'.fibre b'₀) : c.Transition c' b₀ y₀ h₀ b'₀ ψ₀ :=
  (h c c' hc' b₀ y₀ h₀ b'₀ ψ₀).some

/-- **A subfamily of a family with transitions has transitions.** -/
theorem HasTransitions.mono {𝒰 𝒱 : ∀ r, Set (CurveChart g n r)} (h : HasTransitions 𝒱)
    (h𝒰 : ∀ r, 𝒰 r ⊆ 𝒱 r) : HasTransitions 𝒰 :=
  fun _ _ c c' hc' ↦ h c c' (h𝒰 _ hc')

/-- The empty family of charts has transitions. -/
theorem hasTransitions_empty : HasTransitions fun r ↦ (∅ : Set (CurveChart g n r)) :=
  fun _ _ _ _ hc' ↦ hc'.elim

end StableMap

end SymplecticGeometry

end
