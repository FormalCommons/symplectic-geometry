/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.CrossRatioTwoPairs

/-!
# Regluing with an extra point at `σ = 0`, `τ = 0`, for every extra point

Let `C` be a stable tree of spheres and `y` homogeneous coordinates of its actual special points
as in `TreeCurve.markVector_branchMatrix_zero_ne_zero`. For `x` near `x₀`, `x₀ j = y (inr (inr j))`,
let `T` be the tree `C.moveMarks` with the marks `inr j` at the points `ofHomogeneous (x j)` of
their components. This file shows that, with node positions `0` and gluing parameters `0`, the
regluing with an extra point `TreeCurve.reglueMove` at any point `ofHomogeneous w` of a component
`v` is `remarkMove` at the position given by these points
(`TreeCurve.eventually_forall_reglueMove_zero_eq_remarkMove`), and states the case of a mark of
`T` (a mark `inl k` of `C`, or a point `ofHomogeneous (x j)` of a mark `inr j` on `v`) on its own
(`TreeCurve.eventually_reglueMove_zero_eq_remarkMove_of_mark`). At a flag point of `v` this is
`TreeCurve.eventually_reglueMove_zero_eq_remarkMove_of_flagPoint`, in `Smooth/Reglue/Basic.lean`.
Off the flag points the argument below covers at once the marks of `T`, the points that are
special in neither `C` nor `T` (as `TreeCurve.eventually_reglueMove_zero_eq_remarkMove` does), and
the old points of the moved marks `inr j` that are not marks of `T`, which neither of those two
theorems reaches.

Off the flag points the extra point is at no node, so `TreeCurve.reglueMove` is given by the cross
ratios `TreeCurve.reglueMoveCrossRatios` of the tree `C.markAt v z _` for a point `z` of `v` that
is not special (`TreeCurve.reglueMove_eq_mkD`). At `σ = 0`, `τ = 0`, the vector `w` of the new
mark is proportional to the vector of the mark `l` of `T` at the same point, if there is one, and
to no other vector of a special point of `v`. So the cross ratios are the extended cross ratios of
the points of the special points at the projections, of which no three coincide
(`TreeCurve.projDiv_crossRatioNum_branchMatrix_zero_eq_crossRatioExtend`,
`TreeCurve.ofHomogeneous_ne_of_ofHomogeneous_eq_of_pair`, for the pair of the new mark and `l`,
or for the new mark alone). These points are the projections of the marks of the tree
`T.addMark P`, `P` the point of the glued curve at `ofHomogeneous w` on `v`, onto the image of a
component of `C` (`TreeCurve.exists_pointToward_addMark`), so they give the cross ratios of
`T.addMark P` (`TreeCurve.crossRatios_eq_crossRatioExtend_of_forall_ne`). That tree is stable
(`TreeCurve.IsStable.addMark`) and its stabilization gives `remarkMove`
(`remarkMove_fiberSmoothPoints`).

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.reglueMoveCrossRatios_zero_eq_crossRatios_addMark`:
  at `σ = 0`, `τ = 0` the cross ratios for the extra point are those of `T.addMark P`, when the
  new mark shares its point with at most one mark.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_forall_reglueMove_zero_eq_remarkMove`:
  at `σ = 0`, `τ = 0` the regluing with an extra point is `remarkMove`, for every extra point.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_reglueMove_zero_eq_remarkMove_of_mark`:
  the same for an extra point at a mark of the tree with the moved marks.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public noncomputable section

open Set Filter Topology TauCeti NodalGluing OnePoint
open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {K M : Type*} [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]
  (C : TreeCurve (K ⊕ M))

section Mark

variable {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])

omit [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M] in
/-- On the tree `C.markAt v z hz`, give the special points the coordinates of `y`, those of the
marks `inr j` being `x j` and that of the new mark being `w`. The point of these coordinates at
the special point at the projection of a mark `o` onto `u` is the projection of the mark `o` of
the tree `T.addMark P` onto the image of `u` given by `TreeCurve.exists_pointToward_addMark`,
where `T = C.moveMarks` with the marks `inr j` at the points `ofHomogeneous (x j)` and `P` is
the point of the glued curve at `ofHomogeneous w` on `v`. -/
private theorem ofHomogeneous_eq_elim_pointToward_moveMarks
    (hyC : ∀ p, ofHomogeneous (y p) = (C.marking.specialPoint p).2) {x : M → Fin 2 → ℂ}
    (hgi : Function.Injective (C.reglueMovedPoints x))
    (hgn : ∀ j, C.reglueMovedPoints x j ∉ nodeSet C.data)
    (hgk : ∀ j k, C.reglueMovedPoints x j ≠ Quotient.mk _ (C.marking.point (.inl k)))
    {v : C.V} {z : OnePoint ℂ} (hz : z ∉ C.marking.specialPoints v) (w : Fin 2 → ℂ) {u : C.V}
    {o : Option (K ⊕ M)} {p : C.Flag × Bool ⊕ Option (K ⊕ M)}
    (hp : (C.markAt v z hz).marking.specialPoint p = ⟨u, (C.markAt v z hz).pointToward u o⟩) :
    ofHomogeneous (Sum.elim (fun e ↦ y (.inl e)) (fun o ↦ o.elim w (C.reglueMarks y x)) p) =
      o.elim ((C.moveMarks _ hgi hgn hgk).pointTowardPoint u
          (Quotient.mk _ ⟨v, ofHomogeneous w⟩))
        ((C.moveMarks _ hgi hgn hgk).pointToward u) := by
  rcases (C.markAt v z hz).eq_inr_or_exists_crosses_of_specialPoint_eq_pointToward hp with
    ⟨ho, rfl⟩ | ⟨e, -, he, rfl⟩
  · -- The mark `o` lies on `u`, and `p` is that mark.
    rcases o with _ | k | j
    · rw [marking_point_markAt_none] at ho
      subst ho
      rw [Sum.elim_inr, Option.elim_none, Option.elim_none, pointTowardPoint_withMarking,
        pointTowardPoint_mk_self]
    · rw [marking_point_markAt_some] at ho
      rw [Sum.elim_inr, Option.elim_some, Option.elim_some, reglueMarks_inl, hyC,
        pointToward_moveMarks_inl, pointToward_of_fst_eq ho, Marking.specialPoint_inr]
    · rw [marking_point_markAt_some] at ho
      rw [Sum.elim_inr, Option.elim_some, Option.elim_some, reglueMarks_inr,
        pointToward_moveMarks_inr, reglueMovedPoints_def, ho, pointTowardPoint_mk_self]
  · -- The mark `o` lies beyond the flag point of `e` on `u`, and `p` is that flag point.
    have hne : ((C.markAt v z hz).marking.point o).1 ≠ u := by
      rintro h
      rw [h] at he
      exact SerreGraph.not_crosses_self _ e he
    -- The point of the coordinates of that flag point is the projection of `o` onto `u`.
    have hf : ofHomogeneous (y (.inl e)) = (C.markAt v z hz).pointToward u o :=
      (hyC (.inl e)).trans (congrArg Sigma.snd ((C.specialPoint_inl_markAt v z hz e).symm.trans hp))
    refine hf.trans ?_
    rcases o with _ | k | j
    · rw [marking_point_markAt_none] at hne
      rw [Option.elim_none, pointTowardPoint_withMarking, pointTowardPoint_mk_of_ne C hne,
        pointToward_markAt_none_of_ne C v z hz (Ne.symm hne)]
    · rw [Option.elim_some, pointToward_markAt_some, pointToward_moveMarks_inl]
    · rw [marking_point_markAt_some] at hne
      rw [Option.elim_some, pointToward_markAt_some, pointToward_moveMarks_inr,
        reglueMovedPoints_def, pointTowardPoint_mk_of_ne C hne, pointToward_of_fst_ne hne]

omit [Fintype K] [Fintype M] in
include hZ in
/-- **At `σ = 0`, `τ = 0` the cross ratios for the extra point are those of the tree with the
moved marks and the new mark there.** Let `y` be coordinates of the actual special points of `C`
(`hyC`), and let `x` be coordinates of the marks `inr j` such that the points
`C.reglueMovedPoints x j` are pairwise distinct, none of them a node or a mark `inl k`. Let `z` be
a point of the component `v` that is not special, and let `w` be coordinates of the new mark such
that, on the tree `C.markAt v z hz`, the coordinates `y`, with those of the marks `inr j` replaced
by `x j` and with `w` at the new mark, are independent at any two distinct special points of one
component, except perhaps at the new mark and a mark `j₀` (`hpair`). Then the cross ratios
`TreeCurve.reglueMoveCrossRatios`, computed on `C.markAt v z hz`, with node positions `0` and
gluing parameters `0`, are those of the tree `C.moveMarks` with these marks `inr j` and the new
mark at the point of the glued curve at `ofHomogeneous w` on `v`. -/
theorem reglueMoveCrossRatios_zero_eq_crossRatios_addMark
    (hyC : ∀ p, ofHomogeneous (y p) = (C.marking.specialPoint p).2) {x : M → Fin 2 → ℂ}
    (hgi : Function.Injective (C.reglueMovedPoints x))
    (hgn : ∀ j, C.reglueMovedPoints x j ∉ nodeSet C.data)
    (hgk : ∀ j k, C.reglueMovedPoints x j ≠ Quotient.mk _ (C.marking.point (.inl k)))
    {v : C.V} {z : OnePoint ℂ} (hz : z ∉ C.marking.specialPoints v) {w : Fin 2 → ℂ}
    {j₀ : Option (K ⊕ M)}
    (hpair : ∀ p q, ((C.markAt v z hz).marking.specialPoint p).1 =
        ((C.markAt v z hz).marking.specialPoint q).1 →
      (Matrix.of ![Sum.elim (fun e ↦ y (.inl e)) (fun o ↦ o.elim w (C.reglueMarks y x)) p,
        Sum.elim (fun e ↦ y (.inl e)) (fun o ↦ o.elim w (C.reglueMarks y x)) q]).det = 0 →
      p = q ∨ p = .inr none ∧ q = .inr j₀ ∨ p = .inr j₀ ∧ q = .inr none) :
    C.reglueMoveCrossRatios hz y Z 0 0 x w =
      ((C.moveMarks _ hgi hgn hgk).addMark (Quotient.mk _ ⟨v, ofHomogeneous w⟩)).crossRatios := by
  -- The coordinates of the special points of `C.markAt v z hz`, those of the marks `inr j` being
  -- `x j` and that of the new mark being `w`.
  set Y' := Sum.elim (fun e ↦ y (.inl e)) fun o : Option (K ⊕ M) ↦ o.elim w (C.reglueMarks y x)
    with hY'
  set T := C.moveMarks _ hgi hgn hgk
  set P : GluedCurve C.data := Quotient.mk _ ⟨v, ofHomogeneous w⟩
  funext q
  rw [reglueMoveCrossRatios_def, branchCrossRatios_def]
  simp only [Pi.zero_apply, branchMatrix_mul_one_fin_two]
  -- The coordinates of the marks are those of `Y'`, by the definition of `Sum.elim`.
  have hm : (fun o : Option (K ⊕ M) ↦ o.elim w (C.reglueMarks y x)) = fun o ↦ Y' (.inr o) :=
    funext fun _ ↦ by rw [hY', Sum.elim_inr]
  rw [hm]
  set D := C.markAt v z hz
  have hZ' (e : (serreGraph C.data).E) : Y' (.inl e) = Z e *ᵥ ![0, 1] := hZ e
  -- The special points of `plumbComponent D q` at the projections of the marks of `q`.
  choose p hp using fun k ↦ (D.marking.mem_specialPoints_iff_exists_specialPoint).1
    (D.pointToward_mem_specialPoints (D.plumbComponent q) (q k))
  replace hp (k : Fin 4) : D.marking.specialPoint (p k) =
      ⟨D.plumbComponent q, D.pointToward (D.plumbComponent q) (q k)⟩ :=
    Sigma.ext (hp k).1 (heq_of_eq (hp k).2)
  rw [D.projDiv_crossRatioNum_branchMatrix_zero_eq_crossRatioExtend Y' (i₀ := Option.none)
    (j₀ := j₀) hpair hZ' q hp]
  obtain ⟨g, hg⟩ := T.exists_pointToward_addMark P
  -- The projections onto the image of `plumbComponent D q` are the points of `p k`.
  have hpt (k : Fin 4) :
      (T.addMark P).pointToward (g (D.plumbComponent q)) (q k) = ofHomogeneous (Y' (p k)) := by
    refine Eq.trans ?_ (C.ofHomogeneous_eq_elim_pointToward_moveMarks y hyC hgi hgn hgk hz w
      (hp k)).symm
    rcases q k with _ | i
    · exact (hg _).1
    · exact (hg _).2 i
  rw [crossRatios_eq_crossRatioExtend_of_forall_ne (v := g (D.plumbComponent q))
    fun a b d hab had hbd h ↦ by
      rw [hpt, hpt] at h ⊢
      exact D.ofHomogeneous_ne_of_ofHomogeneous_eq_of_pair Y' (i₀ := Option.none)
        (j₀ := j₀) hpair q hp hab had hbd h]
  simp only [hpt]

include hy hZ in
/-- **At `σ = 0`, `τ = 0` the regluing with an extra point is `remarkMove`, for every extra
point.** Let `C` be stable, and let `y` be homogeneous coordinates of the special points as in
`TreeCurve.markVector_branchMatrix_zero_ne_zero` that are coordinates of the actual special
points of `C` (`hyC`). For `x` near `x₀`, `x₀ j = y (inr (inr j))`, the points
`C.reglueMovedPoints x` give a position over `C.toModuli hC`, as in
`TreeCurve.eventually_reglueBase_zero_eq_remarkBase`. Let `v` be a component and `w ≠ 0`
homogeneous coordinates of any point `ofHomogeneous w` of `v`. Then the regluing with an extra
point, with node positions `0` and gluing parameters `0`, is `remarkMove` at that position,
applied to the point of the fibre that `fiberHomeomorph hC` gives for the point of the glued curve
at `ofHomogeneous w` on `v`. -/
theorem eventually_forall_reglueMove_zero_eq_remarkMove (hC : C.IsStable)
    (hyC : ∀ p, ofHomogeneous (y p) = (C.marking.specialPoint p).2) :
    ∀ᶠ x in 𝓝 fun j ↦ y (.inr (.inr j)),
      ∃ (_ : Function.Injective (C.reglueMovedPoints x))
        (hgn : ∀ j, C.reglueMovedPoints x j ∉ nodeSet C.data)
        (_ : ∀ j k, C.reglueMovedPoints x j ≠ Quotient.mk _ (C.marking.point (.inl k))),
        ∀ (v : C.V) (w : Fin 2 → ℂ), w ≠ 0 →
          C.reglueMove hC y Z 0 0 x v w = remarkMove (C.three_le_card_of_isStable hC)
            (C.toModuli hC, fiberSmoothPoints hC hgn)
            (fiberHomeomorph hC (Quotient.mk _ ⟨v, ofHomogeneous w⟩)) := by
  filter_upwards [C.eventually_reglueMove_zero_eq_remarkMove_of_flagPoint (Z := Z) y hy hZ hC hyC,
    C.eventually_eq_of_det_reglueMarks_eq_zero y hy] with x hb hx
  obtain ⟨hgi, hgn, hgk, hf⟩ := hb
  refine ⟨hgi, hgn, hgk, fun v w hw ↦ ?_⟩
  -- At a flag point of `v`, the extra point is at a node.
  by_cases he : ∃ e, (flagPoint C.data e).1 = v ∧ ofHomogeneous w = (flagPoint C.data e).2
  · obtain ⟨e, he, hwe⟩ := he
    exact hf v e he w hw hwe
  push Not at he
  -- The coordinates of the special points, those of the marks `inr j` being `x j`.
  set Y := Sum.elim (fun e ↦ y (.inl e)) (C.reglueMarks y x) with hY
  -- The vector `w` is independent of the coordinates of the flag points of `v`.
  have hwe (e : (serreGraph C.data).E) (hev : (flagPoint C.data e).1 = v) :
      (Matrix.of ![y (.inl e), w]).det ≠ 0 := fun hd ↦
    he e hev (((ofHomogeneous_eq_ofHomogeneous_iff
      (C.ne_zero_of_det_eq_zero_imp_eq hC Y hx (.inl e)) hw).2 hd).symm.trans
      ((hyC (.inl e)).trans (congrArg Sigma.snd (C.marking.specialPoint_inl e))))
  -- So the extra point is at no node that stays.
  have hn : ¬ C.IsAtStayingNode Z 0 0 v w := C.not_isAtStayingNode_iff.2 fun e hev _ hd ↦ by
    rw [Pi.zero_apply, ← hZ e] at hd
    exact hwe e hev hd
  -- A point of `v` that is not special, and the pair hypothesis on the tree with the new mark
  -- there: the new mark may share its point only with a mark `l` of `v`.
  obtain ⟨z, hz⟩ := (C.marking.finite_specialPoints v).infinite_compl.nonempty
  obtain ⟨j₀, hpair⟩ : ∃ j₀ : Option (K ⊕ M), ∀ p q,
      ((C.markAt v z hz).marking.specialPoint p).1 =
        ((C.markAt v z hz).marking.specialPoint q).1 →
      (Matrix.of ![Sum.elim (fun e ↦ y (.inl e)) (fun o ↦ o.elim w (C.reglueMarks y x)) p,
        Sum.elim (fun e ↦ y (.inl e)) (fun o ↦ o.elim w (C.reglueMarks y x)) q]).det = 0 →
      p = q ∨ p = .inr none ∧ q = .inr j₀ ∨ p = .inr j₀ ∧ q = .inr none := by
    by_cases hl : ∃ l : K ⊕ M, (C.marking.point l).1 = v ∧
        ofHomogeneous w = ofHomogeneous (C.reglueMarks y x l)
    · obtain ⟨l, hl, hwl⟩ := hl
      exact ⟨Option.some l, C.eq_or_of_det_markAt_eq_zero Y hx hz fun p hp hd ↦
        eq_inr_of_det_eq_zero_of_ofHomogeneous_eq hC Y hx hw (by rw [hY, Sum.elim_inr, hwl])
          (hp.trans hl.symm) hd⟩
    · push Not at hl
      refine ⟨Option.none, fun p q hpq hd ↦ Or.inl (C.eq_of_det_markAt_eq_zero Y hx
        (fun p hp hd ↦ ?_) hz p q hpq hd)⟩
      rcases p with e | l
      · exact hwe e ((congrArg Sigma.fst (C.marking.specialPoint_inl e)).symm.trans hp) hd
      · rw [Marking.specialPoint_inr] at hp
        exact hl l hp ((ofHomogeneous_eq_ofHomogeneous_iff
          (C.ne_zero_of_det_eq_zero_imp_eq hC Y hx (.inr l)) hw).2 hd).symm
  have hst := (hC.moveMarks_reglueMovedPoints hgi hgn hgk).addMark
    (Quotient.mk _ ⟨v, ofHomogeneous w⟩)
  have hcr := C.reglueMoveCrossRatios_zero_eq_crossRatios_addMark y hZ hyC hgi hgn hgk hz hpair
  rw [C.reglueMove_eq_mkD hC hz hn, remarkMove_fiberSmoothPoints hC hgi hgn hgk]
  refine Subtype.ext ?_
  rw [Subtype.coe_mkD_of_pos (hcr ▸ crossRatios_mem_moduliSet _ hst), hcr, coe_toModuli]
  funext q
  rw [crossRatios_stabilize]

include hy hZ in
/-- **At `σ = 0`, `τ = 0` the regluing with an extra point at a mark is `remarkMove`.** Let `C` be
stable, and let `y` be homogeneous coordinates of the special points as in
`TreeCurve.markVector_branchMatrix_zero_ne_zero` that are coordinates of the actual special
points of `C` (`hyC`). For `x` near `x₀`, `x₀ j = y (inr (inr j))`, the points
`C.reglueMovedPoints x` give a position over `C.toModuli hC`, as in
`TreeCurve.eventually_reglueBase_zero_eq_remarkBase`. Let `v` be a component and `w ≠ 0`
homogeneous coordinates of a point `ofHomogeneous w` of `v` that is a mark `inl k` of `C`, or the
point `ofHomogeneous (x j)` of a mark `inr j` on `v`. Then the regluing with an extra point, with
node positions `0` and gluing parameters `0`, is `remarkMove` at that position, applied to the
point of the fibre that `fiberHomeomorph hC` gives for the point of the glued curve at
`ofHomogeneous w` on `v`. This is the case of a mark of
`TreeCurve.eventually_forall_reglueMove_zero_eq_remarkMove`. -/
theorem eventually_reglueMove_zero_eq_remarkMove_of_mark (hC : C.IsStable)
    (hyC : ∀ p, ofHomogeneous (y p) = (C.marking.specialPoint p).2) :
    ∀ᶠ x in 𝓝 fun j ↦ y (.inr (.inr j)),
      ∃ (_ : Function.Injective (C.reglueMovedPoints x))
        (hgn : ∀ j, C.reglueMovedPoints x j ∉ nodeSet C.data)
        (_ : ∀ j k, C.reglueMovedPoints x j ≠ Quotient.mk _ (C.marking.point (.inl k))),
        ∀ (v : C.V) (w : Fin 2 → ℂ), w ≠ 0 →
          ((∃ k, C.marking.point (.inl k) = ⟨v, ofHomogeneous w⟩) ∨
            ∃ j, (C.marking.point (.inr j)).1 = v ∧ ofHomogeneous w = ofHomogeneous (x j)) →
          C.reglueMove hC y Z 0 0 x v w = remarkMove (C.three_le_card_of_isStable hC)
            (C.toModuli hC, fiberSmoothPoints hC hgn)
            (fiberHomeomorph hC (Quotient.mk _ ⟨v, ofHomogeneous w⟩)) :=
  (C.eventually_forall_reglueMove_zero_eq_remarkMove (Z := Z) y hy hZ hC hyC).mono
    fun _ ⟨hgi, hgn, hgk, h⟩ ↦ ⟨hgi, hgn, hgk, fun v w hw _ ↦ h v w hw⟩

end Mark

end TreeCurve

end SymplecticGeometry.StableCurve

end
