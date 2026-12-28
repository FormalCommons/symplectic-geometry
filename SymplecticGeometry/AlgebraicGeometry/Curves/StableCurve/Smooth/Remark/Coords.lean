/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Remark.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Reconstruction
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.StableTree
import SymplecticGeometry.Data.Fin.Tuple.Injective

/-!
# Moving marks along the universal curve: the chart set and coordinates

The labels are `K ⊕ M`, and `remarkBase`, `remarkMove` and the positions are those of
`Smooth/Remark/Basic.lean`. This file gives an open set of pairs on whose positions the tree with
moved marks is stable, and the cross ratios of both maps in coordinates that need no tree.

Where the tree with moved marks is stable, `remarkMove` is a homeomorphism of fibres
(`remarkFiberHomeomorph`). This holds near the marks of any base point `b₀`. Choose for each `j` a
triple of labels `t j` whose product chart `fibreCoordChart` contains the point of the fibre at the
mark `inr j` of `b₀` (`exists_mem_fibreCoordChart_source`). The set `remarkChartSet h t` consists
of the pairs `(b, y)` such that, for every `j`, the mark `inr j` of `b` and the point `y j` both
lie in the source of the chart for `t j`; it is open, and it imposes none of the conditions of a
position. In a fibre, the points of that source lie on the one component where the marks of `t j`
project to distinct points (`TreeCurve.injective_pointToward_of_mem_fibreCoordChart_source`), so at
the positions in `remarkChartSet h t` each mark moves within its own component, every component
keeps its number of special points, and the tree with moved marks is stable
(`TreeCurve.isStable_moveMarks_iff`, `isStable_remarkTree_of_mem_remarkChartSet`).

At a position, the cross ratios of `remarkBase` are cross ratios of coordinates that need no
tree. For three labels `s`, `remarkCoords s (b, y)` gives a mark `inl k` its normalized coordinate
in `b` with respect to `s`, and a mark `inr j` the fibre coordinate of `y j` for `s`. On a
component `v` of a stable tree `C` that represents `b`, onto which the marks of `s` project apart,
the Möbius map that sends these three projections to `0`, `1`, `∞` sends the projection onto `v`
of each mark of the tree with moved marks to its coordinate
(`exists_pgl_smul_pointToward_remarkTree`); for a mark `inr j` this is
`TreeCurve.crossRatios_addMark_snocNone`. Since Möbius maps keep cross ratios, the cross ratio of
`remarkBase (b, y)` at a quadruple is that of the coordinates of its labels as soon as the first
three of them are distinct (`coe_remarkBase_apply_eq_crossRatio_remarkCoords`), and every
quadruple has such an `s` (`exists_remarkCoords_pairwise_ne`), since every component of `C` has
three labels whose marks project apart onto it.

The same holds for `remarkMove`, with one more coordinate: for a point `w` over the base point,
`remarkMoveCoords s p w` gives the extra mark `none` the fibre coordinate of `w` for `s`, and the
cross ratio of `remarkMove h p w` at a quadruple of `Option (K ⊕ M)` is that of the coordinates of
its labels as soon as the first three are distinct
(`coe_remarkMove_apply_eq_crossRatio_remarkMoveCoords`). Where the point `w` is a node or a mark,
its coordinate meets that of another label, so the first three coordinates of a quadruple need not
be distinct for any `s`. But for every quadruple there are `s` and a position `k` such that the
four coordinates are injective away from `k` (`exists_injOn_remarkMoveCoords`): `k` is the
position of the extra mark if the quadruple has it, and the three other labels lie apart on a
component of the tree with moved marks (`TreeCurve.exists_injOn_compl_pointTowardPoint`). The
cross ratio of `remarkMove` at the quadruple is then the extended cross ratio
`OnePoint.crossRatioExtend` of the coordinates (`coe_remarkMove_apply_eq_crossRatioExtend`, from
`TreeCurve.crossRatios_addMark`).

## Main definitions

* `SymplecticGeometry.StableCurve.remarkChartSet`: an open set of pairs `(b, y)`, containing the
  marks of a base point for suitable triples of labels, such that the tree with moved marks is
  stable at the positions in it.
* `SymplecticGeometry.StableCurve.remarkCoords`: normalized coordinates of the marks at a pair
  `(b, y)`, which do not depend on a tree.
* `SymplecticGeometry.StableCurve.remarkMoveCoords`: the same coordinates, with that of a point of
  the fibre for the extra mark.

## Main results

* `SymplecticGeometry.StableCurve.isOpen_remarkChartSet`,
  `SymplecticGeometry.StableCurve.exists_mem_remarkChartSet_markSection`,
  `SymplecticGeometry.StableCurve.isStable_remarkTree_of_mem_remarkChartSet`: `remarkChartSet` is
  open, contains the marks of a base point, and needs no stabilization at the positions in it.
* `SymplecticGeometry.StableCurve.coe_remarkBase_apply_eq_crossRatio_remarkCoords`,
  `SymplecticGeometry.StableCurve.exists_remarkCoords_pairwise_ne`: at a position, each cross
  ratio of `remarkBase` is the cross ratio of the coordinates `remarkCoords s` of its labels, for
  every `s` in which the first three are distinct, and such an `s` exists.
* `SymplecticGeometry.StableCurve.coe_remarkMove_apply_eq_crossRatio_remarkMoveCoords`: at a
  position, each cross ratio of `remarkMove` is a cross ratio of the coordinates
  `remarkMoveCoords s`.
* `SymplecticGeometry.StableCurve.coe_remarkMove_apply_eq_crossRatioExtend`,
  `SymplecticGeometry.StableCurve.exists_injOn_remarkMoveCoords`: at a position and a point of the
  fibre, nodes allowed, each cross ratio of `remarkMove` is the extended cross ratio of coordinates
  `remarkMoveCoords s` that are injective away from one position, and such `s` exist.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open Set TauCeti NodalGluing

namespace SymplecticGeometry.StableCurve

/-! ### An open set of pairs on whose positions no stabilization is needed -/

section RemarkChartSet

open TreeCurve

variable {K M : Type*} [Fintype K] [Fintype M]

variable (h : 3 ≤ Fintype.card (K ⊕ M)) in
/-- **Pairs that keep each moved mark in the chart of its mark.** For a triple of labels
`t j` for each `j`, the pairs `(b, y)` such that, for every `j`, both the value at `b` of the
section of the mark `inr j` and the point `y j` lie in the source of the product chart
`fibreCoordChart h (t j)`. It is open (`isOpen_remarkChartSet`), it contains the marks of a base
point for suitable triples (`exists_mem_remarkChartSet_markSection`), and at the positions in it
(the members of `remarkPositions h` that it contains) the tree with moved marks is stable
(`isStable_remarkTree_of_mem_remarkChartSet`). It is not contained in `remarkPositions h`. -/
def remarkChartSet (t : M → Fin 3 ↪ K ⊕ M) :
    Set (Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) :=
  {p | ∀ j, markSection (.inr j) p.1 ∈ (fibreCoordChart h (t j)).source ∧
    (p.2 j : Moduli (Option (K ⊕ M))) ∈ (fibreCoordChart h (t j)).source}

variable {h : 3 ≤ Fintype.card (K ⊕ M)}

/-- Membership in `remarkChartSet`, unfolded. -/
theorem mem_remarkChartSet_iff {t : M → Fin 3 ↪ K ⊕ M}
    {p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))} :
    p ∈ remarkChartSet h t ↔ ∀ j, markSection (.inr j) p.1 ∈ (fibreCoordChart h (t j)).source ∧
      (p.2 j : Moduli (Option (K ⊕ M))) ∈ (fibreCoordChart h (t j)).source :=
  Iff.rfl

/-- `remarkChartSet` is open: the sources of the product charts are open, and the sections of the
marks are continuous. -/
theorem isOpen_remarkChartSet (t : M → Fin 3 ↪ K ⊕ M) : IsOpen (remarkChartSet h t) := by
  simp only [remarkChartSet, ofPred_forall, ofPred_and]
  exact isOpen_iInter_of_finite fun j ↦
    ((fibreCoordChart h (t j)).open_source.preimage
      ((continuous_markSection _).comp continuous_fst)).inter
    ((fibreCoordChart h (t j)).open_source.preimage
      (continuous_subtypeVal.comp ((continuous_apply j).comp continuous_snd)))

variable (h) in
/-- **The marks of a base point lie in `remarkChartSet`.** For `b : Moduli (K ⊕ M)` there are
triples `t` such that `remarkChartSet h t` contains `b` with the values at `b` of the sections of
the marks `inr j` (the position of `mem_remarkPositions_markSection`). -/
theorem exists_mem_remarkChartSet_markSection (b : Moduli (K ⊕ M)) :
    ∃ t : M → Fin 3 ↪ K ⊕ M,
      (b, fun j ↦ markSectionSmoothLocus (.inr j) b) ∈ remarkChartSet h t := by
  choose t ht using fun j : M ↦ exists_mem_fibreCoordChart_source h
    (markSection_notMem_nodeLocus (.inr j) b)
  exact ⟨t, fun j ↦ ⟨ht j, by rw [coe_markSectionSmoothLocus]; exact ht j⟩⟩

variable [DecidableEq K] [DecidableEq M]

/-- **No stabilization on `remarkChartSet`.** At a position `p` in `remarkChartSet h t`, for every
stable tree `C` that represents `p.1`, the tree with the marks moved to `p` is stable. So
`remarkMove_eq_fiberHomeomorph`, `remarkFiberHomeomorph` and `remarkMove_mem_nodeLocus_iff` apply
at `p`. -/
theorem isStable_remarkTree_of_mem_remarkChartSet {t : M → Fin 3 ↪ K ⊕ M}
    {p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))} (hp : p ∈ remarkPositions h)
    (ht : p ∈ remarkChartSet h t) {C : TreeCurve (K ⊕ M)} (hC : C.IsStable)
    (hb : C.toModuli hC = p.1) : (remarkTree hC hp hb).IsStable := by
  refine (isStable_moveMarks_iff fun j ↦ ?_).2 hC
  -- The lift of `p.2 j` and the mark `inr j` both lie on the component of `C` where the marks of
  -- `t j` project to distinct points, which is unique.
  have hx := fiberPoints_notMem_nodeSet hC hb (proj_eq_of_mem_remarkPositions hp) j
  refine eq_of_injective_pointToward
    (injective_pointToward_of_mem_fibreCoordChart_source h (t j) hC
      (out_notMem_flagPointSet hx) ?_)
    (injective_pointToward_of_mem_fibreCoordChart_source h (t j) hC
      (C.marking.point_notMem_flagPointSet _) ?_)
  · rw [Quotient.out_eq, ← coe_toFiber hC, ← fiberHomeomorph_apply,
      coe_fiberHomeomorph_fiberPoints]
    exact (ht j).2
  · rw [← coe_toFiber hC, ← fiberHomeomorph_apply, fiberHomeomorph_mark, hb]
    exact (ht j).1

end RemarkChartSet

/-! ### The cross ratios of `remarkBase` in normalized coordinates -/

section RemarkCoords

open TreeCurve OnePoint
open scoped MatrixGroups

variable {K M : Type*} [Fintype K] [Fintype M]

/-- **Normalized coordinates of the marks at a pair.** For three distinct labels `s` and a pair
`p = (b, y)`, the coordinate of a mark `inl k` is its normalized coordinate
`normalizedCoords b s (inl k)` in `b`, and the coordinate of a mark `inr j` is the fibre coordinate
of `y j` for `s`: the normalized coordinate of the extra mark `none` of `y j` with respect to the
marks `some (s 0)`, `some (s 1)`, `some (s 2)`. At a position, the cross ratios of `remarkBase`
are the cross ratios of these coordinates (`coe_remarkBase_apply_eq_crossRatio_remarkCoords`). -/
def remarkCoords (s : Fin 3 ↪ K ⊕ M) (p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) :
    K ⊕ M → OnePoint ℂ :=
  Sum.elim (fun k ↦ normalizedCoords (p.1 : (Fin 4 ↪ K ⊕ M) → OnePoint ℂ) s (.inl k))
    fun j ↦ normalizedCoords ((p.2 j : Moduli (Option (K ⊕ M))) : (Fin 4 ↪ Option (K ⊕ M)) →
      OnePoint ℂ) (s.trans .some) none

/-- The coordinate of a mark `inl k` is its normalized coordinate in the base point. -/
@[simp]
theorem remarkCoords_inl (s : Fin 3 ↪ K ⊕ M)
    (p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) (k : K) :
    remarkCoords s p (.inl k) =
      normalizedCoords (p.1 : (Fin 4 ↪ K ⊕ M) → OnePoint ℂ) s (.inl k) :=
  (rfl)

/-- The coordinate of a mark `inr j` is the fibre coordinate of the point `p.2 j`. -/
@[simp]
theorem remarkCoords_inr (s : Fin 3 ↪ K ⊕ M)
    (p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) (j : M) :
    remarkCoords s p (.inr j) =
      normalizedCoords ((p.2 j : Moduli (Option (K ⊕ M))) : (Fin 4 ↪ Option (K ⊕ M)) →
        OnePoint ℂ) (s.trans .some) none :=
  (rfl)

/-- **Normalized coordinates of the marks at a pair and a point of the fibre.** For three distinct
labels `s`, a pair `p` and a point `w` of `Moduli (Option (K ⊕ M))`, the coordinate of a mark
`some l` is `remarkCoords s p l`, and the coordinate of the extra mark `none` is the fibre
coordinate of `w` for `s`, the normalized coordinate of its mark `none` with respect to the marks
`some (s 0)`, `some (s 1)`, `some (s 2)`. At a position and a point `w` over its base point, the
cross ratios of `remarkMove` are the cross ratios of these coordinates
(`coe_remarkMove_apply_eq_crossRatio_remarkMoveCoords`). -/
def remarkMoveCoords (s : Fin 3 ↪ K ⊕ M) (p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M)))
    (w : Moduli (Option (K ⊕ M))) : Option (K ⊕ M) → OnePoint ℂ :=
  fun l ↦ l.elim (normalizedCoords (w : (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ) (s.trans .some)
    none) (remarkCoords s p)

/-- The coordinate of the extra mark is the fibre coordinate of the point. -/
@[simp]
theorem remarkMoveCoords_none (s : Fin 3 ↪ K ⊕ M)
    (p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) (w : Moduli (Option (K ⊕ M))) :
    remarkMoveCoords s p w none =
      normalizedCoords (w : (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ) (s.trans .some) none :=
  (rfl)

/-- The coordinate of a mark `some l` is `remarkCoords s p l`. -/
@[simp]
theorem remarkMoveCoords_some (s : Fin 3 ↪ K ⊕ M)
    (p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) (w : Moduli (Option (K ⊕ M)))
    (l : K ⊕ M) : remarkMoveCoords s p w (Option.some l) = remarkCoords s p l :=
  (rfl)

variable [DecidableEq K] [DecidableEq M] {h : 3 ≤ Fintype.card (K ⊕ M)}
  {p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))}

/-- **The coordinates of the marks as cross ratios on a component.** Let `C` be a stable tree that
represents `p.1`, and `v` a component onto which the marks of `s` in `C` project to pairwise
distinct points. The coordinate `remarkCoords s p l` is the cross ratio of these three projections
with the projection onto `v` of the mark `l` of the tree with the marks moved to `p`. -/
theorem remarkCoords_eq_crossRatio_pointToward (hp : p ∈ remarkPositions h)
    {C : TreeCurve (K ⊕ M)} (hC : C.IsStable) (hb : C.toModuli hC = p.1) {s : Fin 3 ↪ K ⊕ M}
    {v : C.V} (hv : Function.Injective fun k ↦ C.pointToward v (s k)) (l : K ⊕ M) :
    remarkCoords s p l = crossRatio (C.pointToward v (s 0)) (C.pointToward v (s 1))
      (C.pointToward v (s 2)) ((remarkTree hC hp hb).pointToward v l) := by
  rcases l with k | j
  · rw [remarkCoords_inl, ← hb, coe_toModuli, normalizedCoords_crossRatios_eq_crossRatio hv,
      pointToward_moveMarks_inl]
  · rw [remarkCoords_inr, ← coe_fiberHomeomorph_fiberPoints hC hb
        (proj_eq_of_mem_remarkPositions hp) j, normalizedCoords_fiberHomeomorph_none hC hv,
      pointToward_moveMarks_inr]

/-- **The coordinates of the marks through a component.** Let `C` be a stable tree that represents
`p.1`, and `v` a component onto which the marks of `s` in `C` project to pairwise distinct points.
There is a Möbius map that sends the projection onto `v` of every mark of the tree with the marks
moved to `p` to its coordinate `remarkCoords s p`. -/
theorem exists_pgl_smul_pointToward_remarkTree (hp : p ∈ remarkPositions h)
    {C : TreeCurve (K ⊕ M)} (hC : C.IsStable) (hb : C.toModuli hC = p.1) {s : Fin 3 ↪ K ⊕ M}
    {v : C.V} (hv : Function.Injective fun k ↦ C.pointToward v (s k)) :
    ∃ g : PGL(2, ℂ), ∀ l, remarkCoords s p l = g • (remarkTree hC hp hb).pointToward v l := by
  obtain ⟨h01, h02, h12⟩ := Fin.injective_three_iff.1 hv
  obtain ⟨g, h0, h1, h2⟩ := exists_pgl_smul_eq_zero_one_infty h01 h02 h12
  exact ⟨g, fun l ↦ by
    rw [remarkCoords_eq_crossRatio_pointToward hp hC hb hv, crossRatio_eq_smul _ h0 h1 h2]⟩

/-- **The cross ratios of `remarkBase` in normalized coordinates.** At a position `p`, for a
quadruple `q` and three labels `s` such that the coordinates `remarkCoords s p` of `q 0`, `q 1`,
`q 2` are pairwise distinct, the cross ratio of `remarkBase h p` at `q` is the cross ratio of the
coordinates of `q 0`, `q 1`, `q 2`, `q 3`. Such an `s` exists for every `q`
(`exists_remarkCoords_pairwise_ne`). -/
theorem coe_remarkBase_apply_eq_crossRatio_remarkCoords (hp : p ∈ remarkPositions h)
    (q : Fin 4 ↪ K ⊕ M) {s : Fin 3 ↪ K ⊕ M}
    (h01 : remarkCoords s p (q 0) ≠ remarkCoords s p (q 1))
    (h02 : remarkCoords s p (q 0) ≠ remarkCoords s p (q 2))
    (h12 : remarkCoords s p (q 1) ≠ remarkCoords s p (q 2)) :
    (remarkBase h p : (Fin 4 ↪ K ⊕ M) → OnePoint ℂ) q =
      crossRatio (remarkCoords s p (q 0)) (remarkCoords s p (q 1)) (remarkCoords s p (q 2))
        (remarkCoords s p (q 3)) := by
  obtain ⟨C, hC, hb⟩ := exists_toModuli_eq p.1
  obtain ⟨v, hv⟩ := C.exists_injective_pointToward s
  obtain ⟨g, hg⟩ := exists_pgl_smul_pointToward_remarkTree hp hC hb hv
  simp only [hg, ne_eq, smul_left_cancel_iff] at h01 h02 h12 ⊢
  rw [crossRatio_smul, coe_remarkBase hp hC hb, crossRatios_eq_crossRatio h01 h02 h12]

omit [DecidableEq K] [DecidableEq M] in
/-- **Three labels in which a triple has distinct coordinates.** At a position `p`, for every
triple of labels `t` there are three labels `s` such that the coordinates `remarkCoords s p` of
`t 0`, `t 1`, `t 2` are pairwise distinct. -/
theorem exists_injective_remarkCoords (hp : p ∈ remarkPositions h) (t : Fin 3 ↪ K ⊕ M) :
    ∃ s : Fin 3 ↪ K ⊕ M, Function.Injective fun k ↦ remarkCoords s p (t k) := by
  classical
  obtain ⟨C, hC, hb⟩ := exists_toModuli_eq p.1
  -- A component on which the marks of `t` lie apart in the tree with moved marks, and three
  -- labels whose marks in `C` lie apart on it.
  obtain ⟨v, hv⟩ := (remarkTree hC hp hb).exists_injective_pointToward t
  obtain ⟨s, hs⟩ := exists_embedding_injective_pointToward hC v
  obtain ⟨g, hg⟩ := exists_pgl_smul_pointToward_remarkTree hp hC hb hs
  exact ⟨s, fun i j hij ↦ hv (by simpa only [hg, smul_left_cancel_iff] using hij)⟩

omit [DecidableEq K] [DecidableEq M] in
/-- **Three labels in which a quadruple has distinct coordinates.** At a position `p`, for every
quadruple `q` there are three labels `s` such that the coordinates `remarkCoords s p` of `q 0`,
`q 1`, `q 2` are pairwise distinct, so that `coe_remarkBase_apply_eq_crossRatio_remarkCoords`
applies. -/
theorem exists_remarkCoords_pairwise_ne (hp : p ∈ remarkPositions h) (q : Fin 4 ↪ K ⊕ M) :
    ∃ s : Fin 3 ↪ K ⊕ M, remarkCoords s p (q 0) ≠ remarkCoords s p (q 1) ∧
      remarkCoords s p (q 0) ≠ remarkCoords s p (q 2) ∧
      remarkCoords s p (q 1) ≠ remarkCoords s p (q 2) := by
  obtain ⟨s, hs⟩ := exists_injective_remarkCoords hp (Fin.Embedding.init q)
  exact ⟨s, by simpa using Fin.injective_three_iff.1 hs⟩

/-- **The coordinates of the marks and of a point through a component.** Let `C` be a stable tree
that represents `p.1`, `v` a component onto which the marks of `s` in `C` project to pairwise
distinct points, and `w` a point of the fibre over `p.1`, nodes allowed. There is a Möbius map that
sends the projection onto `v` of every mark of the tree with the marks moved to `p` to its
coordinate `remarkMoveCoords s p w`, and the projection onto `v` of the point of the glued curve
that `fiberHomeomorph` sends to `w` to the coordinate of the extra mark `none`. -/
theorem exists_pgl_smul_remarkMoveCoords (hp : p ∈ remarkPositions h) {C : TreeCurve (K ⊕ M)}
    (hC : C.IsStable) (hb : C.toModuli hC = p.1) {s : Fin 3 ↪ K ⊕ M} {v : C.V}
    (hv : Function.Injective fun k ↦ C.pointToward v (s k)) {w : Moduli (Option (K ⊕ M))}
    (hw : proj h w = p.1) :
    ∃ g : PGL(2, ℂ), ∀ l, remarkMoveCoords s p w l =
      g • l.elim ((remarkTree hC hp hb).pointTowardPoint v
        ((fiberHomeomorph hC).symm ⟨w, hw.trans hb.symm⟩))
        ((remarkTree hC hp hb).pointToward v) := by
  obtain ⟨g0, g1, g2⟩ := Fin.injective_three_iff.1 hv
  obtain ⟨g, h0, h1, h2⟩ := exists_pgl_smul_eq_zero_one_infty g0 g1 g2
  obtain ⟨z, hz⟩ : ∃ z, (fiberHomeomorph hC).symm ⟨w, hw.trans hb.symm⟩ = z := ⟨_, rfl⟩
  refine ⟨g, fun l ↦ ?_⟩
  rw [hz]
  rcases l with _ | l
  · have hwz : w = (fiberHomeomorph hC z : Moduli (Option (K ⊕ M))) := by
      rw [← hz, Homeomorph.apply_symm_apply]
    rw [Option.elim_none, ← crossRatio_eq_smul _ h0 h1 h2, remarkMoveCoords_none, hwz,
      normalizedCoords_fiberHomeomorph_none hC hv]
    exact congrArg _ (pointTowardPoint_withMarking C _ v z).symm
  · rw [Option.elim_some, ← crossRatio_eq_smul _ h0 h1 h2, remarkMoveCoords_some,
      remarkCoords_eq_crossRatio_pointToward hp hC hb hv]

/-- **The cross ratios of `remarkMove` as extended cross ratios.** At a position `p` and a point
`w` of the fibre over `p.1`, nodes allowed, for a quadruple `q` of `Option (K ⊕ M)` and three
labels `s` such that the coordinates `remarkMoveCoords s p w` of the labels of `q` are injective
away from one position `k`, the cross ratio of `remarkMove h p w` at `q` is the extended cross ratio
`OnePoint.crossRatioExtend` of these four coordinates. Such `s` and `k` exist for every `q`
(`exists_injOn_remarkMoveCoords`). -/
theorem coe_remarkMove_apply_eq_crossRatioExtend (hp : p ∈ remarkPositions h)
    {w : Moduli (Option (K ⊕ M))} (hw : proj h w = p.1) (q : Fin 4 ↪ Option (K ⊕ M))
    {s : Fin 3 ↪ K ⊕ M} {k : Fin 4}
    (hinj : InjOn (fun m ↦ remarkMoveCoords s p w (q m)) {k}ᶜ) :
    (remarkMove h p w : (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ) q =
      OnePoint.crossRatioExtend fun m ↦ remarkMoveCoords s p w (q m) := by
  obtain ⟨C, hC, hb⟩ := exists_toModuli_eq p.1
  obtain ⟨v, hv⟩ := C.exists_injective_pointToward s
  obtain ⟨g, hg⟩ := exists_pgl_smul_remarkMoveCoords hp hC hb hv hw
  simp only [hg] at hinj ⊢
  rw [OnePoint.crossRatioExtend_smul, remarkMove_eq hp hC hb hw, coe_toModuli,
    crossRatios_stabilize,
    crossRatios_addMark (remarkTree hC hp hb) _ (v := v)
      (InjOn.noThreeCoincide fun a ha b hb' hab ↦ hinj ha hb' (congrArg (g • ·) hab))]

/-- **The cross ratios of `remarkMove` in normalized coordinates.** At a position `p` and a point
`w` of the fibre over `p.1`, nodes allowed, for a quadruple `q` of `Option (K ⊕ M)` and three
labels `s` such that the coordinates `remarkMoveCoords s p w` of `q 0`, `q 1`, `q 2` are pairwise
distinct, the cross ratio of `remarkMove h p w` at `q` is the cross ratio of the coordinates of
`q 0`, `q 1`, `q 2`, `q 3`. -/
theorem coe_remarkMove_apply_eq_crossRatio_remarkMoveCoords (hp : p ∈ remarkPositions h)
    {w : Moduli (Option (K ⊕ M))} (hw : proj h w = p.1) (q : Fin 4 ↪ Option (K ⊕ M))
    {s : Fin 3 ↪ K ⊕ M}
    (h01 : remarkMoveCoords s p w (q 0) ≠ remarkMoveCoords s p w (q 1))
    (h02 : remarkMoveCoords s p w (q 0) ≠ remarkMoveCoords s p w (q 2))
    (h12 : remarkMoveCoords s p w (q 1) ≠ remarkMoveCoords s p w (q 2)) :
    (remarkMove h p w : (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ) q =
      crossRatio (remarkMoveCoords s p w (q 0)) (remarkMoveCoords s p w (q 1))
        (remarkMoveCoords s p w (q 2)) (remarkMoveCoords s p w (q 3)) := by
  rw [coe_remarkMove_apply_eq_crossRatioExtend hp hw q
      (Fin.injOn_compl_singleton_three_iff.2 ⟨h01, h02, h12⟩),
    OnePoint.crossRatioExtend_of_pairwise_ne h01 h02 h12]

omit [DecidableEq K] [DecidableEq M] in
/-- **Three labels in which a quadruple has coordinates injective away from one position.** At a
position `p` and a point `w` of the fibre over `p.1`, nodes allowed, for every quadruple `q` of
`Option (K ⊕ M)` there are three labels `s` and a position `k` such that the coordinates
`remarkMoveCoords s p w` of the labels of `q` are injective away from `k`, so that
`coe_remarkMove_apply_eq_crossRatioExtend` applies. The first three coordinates need not be
distinct for any `s`, since the point `w` may be a node or a mark, where the coordinate of `none`
meets that of another label. -/
theorem exists_injOn_remarkMoveCoords (hp : p ∈ remarkPositions h) {w : Moduli (Option (K ⊕ M))}
    (hw : proj h w = p.1) (q : Fin 4 ↪ Option (K ⊕ M)) :
    ∃ (s : Fin 3 ↪ K ⊕ M) (k : Fin 4), InjOn (fun m ↦ remarkMoveCoords s p w (q m)) {k}ᶜ := by
  classical
  by_cases hq : ∃ k, q k = none
  · obtain ⟨k, hk⟩ := hq
    obtain ⟨C, hC, hb⟩ := exists_toModuli_eq p.1
    -- A component on which the three other marks of the tree with moved marks lie apart, and
    -- three labels whose marks in `C` lie apart on it.
    obtain ⟨v, hv⟩ := (remarkTree hC hp hb).exists_injOn_compl_pointTowardPoint hk
    obtain ⟨s, hs⟩ := exists_embedding_injective_pointToward hC v
    obtain ⟨g, hg⟩ := exists_pgl_smul_remarkMoveCoords hp hC hb hs hw
    exact ⟨s, k, fun a ha b hb' hab ↦ hv _ ha hb'
      (smul_left_cancel g ((hg (q a)).symm.trans (hab.trans (hg (q b)))))⟩
  · push Not at hq
    obtain ⟨q', rfl⟩ := q.exists_eq_trans_some_of_ne_none hq
    obtain ⟨s, h01, h02, h12⟩ := exists_remarkCoords_pairwise_ne hp q'
    refine ⟨s, 3, Fin.injOn_compl_singleton_three_iff.2 ?_⟩
    simpa only [Function.Embedding.trans_apply, Function.Embedding.some_apply,
      remarkMoveCoords_some] using And.intro h01 (And.intro h02 h12)

end RemarkCoords

end SymplecticGeometry.StableCurve

end
