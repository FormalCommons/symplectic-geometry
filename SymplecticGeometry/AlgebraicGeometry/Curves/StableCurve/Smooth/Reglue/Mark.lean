/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.CrossRatioTwoPairs

/-!
# Regluing with an extra point at a mark, at `σ = 0`, `τ = 0`

Let `C` be a stable tree of spheres and `y` homogeneous coordinates of its actual special points
as in `TreeCurve.markVector_branchMatrix_zero_ne_zero`. For `x` near `x₀`, `x₀ j = y (inr (inr j))`,
let `T` be the tree `C.moveMarks` with the marks `inr j` at the points `ofHomogeneous (x j)` of
their components. This file shows that, with node positions `0` and gluing parameters `0`, the
regluing with an extra point `TreeCurve.reglueMove` at a point `ofHomogeneous w` of a component
`v` that is a mark of `T` (a mark `inl k` of `C`, or a point `ofHomogeneous (x j)` of a mark
`inr j` on `v`) is `remarkMove` at the position given by these points
(`TreeCurve.eventually_reglueMove_zero_eq_remarkMove_of_mark`). It complements
`TreeCurve.eventually_reglueMove_zero_eq_remarkMove` (off the special points of `C` and of `T`)
and `TreeCurve.eventually_reglueMove_zero_eq_remarkMove_of_flagPoint` (at a node), in
`Smooth/Reglue/Basic.lean`.

The extra point is at no node, so `TreeCurve.reglueMove` is given by the cross ratios
`TreeCurve.reglueMoveCrossRatios` of the tree `C.markAt v z _` for a point `z` of `v` that is not
special (`TreeCurve.reglueMove_eq_mkD`). At `σ = 0`, `τ = 0`, the vector `w` of the new mark is
proportional to the vector of the mark `l` of `T` at the same point, and to no other vector of a
special point of `v`. So the cross ratios are the extended cross ratios of the points of the
special points at the projections, of which no three coincide
(`TreeCurve.projDiv_crossRatioNum_branchMatrix_zero_eq_crossRatioExtend`,
`TreeCurve.ofHomogeneous_ne_of_ofHomogeneous_eq_of_pair`). These points are the projections of
the marks of the tree `T.addMark P`, `P` the point of the glued curve at `ofHomogeneous w` on `v`,
onto the image of a component of `C` (`TreeCurve.exists_pointToward_addMark`), so they give the
cross ratios of `T.addMark P` (`TreeCurve.crossRatios_eq_crossRatioExtend_of_forall_ne`). That
tree is stable (`TreeCurve.IsStable.addMark`) and its stabilization gives `remarkMove`
(`remarkMove_fiberSmoothPoints`).

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.reglueMoveCrossRatios_zero_eq_crossRatios_addMark`:
  at `σ = 0`, `τ = 0` the cross ratios for the extra point at a mark are those of `T.addMark P`.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_reglueMove_zero_eq_remarkMove_of_mark`:
  at `σ = 0`, `τ = 0` the regluing with an extra point at a mark of the tree with the moved marks
  is `remarkMove`.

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
    -- The point of the coordinates of that flag point is the projection of `o` onto `u`. The
    -- flags of `C.markAt v z hz` are those of `C` only after unfolding, so the two sides are
    -- matched by unification rather than by `rw`.
    have hf : ofHomogeneous (y (.inl e)) = (C.markAt v z hz).pointToward u o :=
      ((hyC (.inl e)).trans (congrArg Sigma.snd (Marking.specialPoint_inl C.marking e))).trans
        ((congrArg Sigma.snd (Marking.specialPoint_inl (C.markAt v z hz).marking e)).symm.trans
          (congrArg Sigma.snd hp))
    refine hf.trans ?_
    rcases o with _ | k | j
    · rw [marking_point_markAt_none] at hne
      rw [Option.elim_none, pointTowardPoint_withMarking, pointTowardPoint_mk_of_ne C hne,
        pointToward_markAt_none_of_ne C v z hz (Ne.symm hne)]
    · rw [Option.elim_some, pointToward_markAt_some, pointToward_moveMarks_inl]
    · rw [marking_point_markAt_some] at hne
      rw [Option.elim_some, pointToward_markAt_some, pointToward_moveMarks_inr,
        reglueMovedPoints_def, pointTowardPoint_mk_of_ne C hne, pointToward_of_fst_ne hne]

include hZ in
/-- **At `σ = 0`, `τ = 0` the cross ratios for the extra point at a mark are those of the tree with
the moved marks and the new mark there.** Let `C` be stable, let `y` be coordinates of the actual
special points of `C` (`hyC`), and let `x` be coordinates of the marks `inr j` such that the
coordinates `y`, with those of the marks `inr j` replaced by `x j`, satisfy the hypothesis `hx` of
`TreeCurve.markVector_branchMatrix_zero_ne_zero`. Let the points `C.reglueMovedPoints x j` be
pairwise distinct, none of them a node or a mark `inl k`, and let `w ≠ 0` be coordinates of the
same point as the coordinates `C.reglueMarks y x l` of a mark `l` of the component `v`. Then the
cross ratios `TreeCurve.reglueMoveCrossRatios`, computed on the tree with the new mark at a point
`z` of `v` that is not special, with node positions `0` and gluing parameters `0`, are those of the
tree `C.moveMarks` with these marks `inr j` and the new mark at the point of the glued curve at
`ofHomogeneous w` on `v`. -/
theorem reglueMoveCrossRatios_zero_eq_crossRatios_addMark (hC : C.IsStable)
    (hyC : ∀ p, ofHomogeneous (y p) = (C.marking.specialPoint p).2) {x : M → Fin 2 → ℂ}
    (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![Sum.elim (fun e ↦ y (.inl e)) (C.reglueMarks y x) p,
        Sum.elim (fun e ↦ y (.inl e)) (C.reglueMarks y x) q]).det = 0 → p = q)
    (hgi : Function.Injective (C.reglueMovedPoints x))
    (hgn : ∀ j, C.reglueMovedPoints x j ∉ nodeSet C.data)
    (hgk : ∀ j k, C.reglueMovedPoints x j ≠ Quotient.mk _ (C.marking.point (.inl k)))
    {v : C.V} {z : OnePoint ℂ} (hz : z ∉ C.marking.specialPoints v) {w : Fin 2 → ℂ} (hw : w ≠ 0)
    {l : K ⊕ M} (hl : (C.marking.point l).1 = v)
    (hwl : ofHomogeneous w = ofHomogeneous (C.reglueMarks y x l)) :
    C.reglueMoveCrossRatios hz y Z 0 0 x w =
      ((C.moveMarks _ hgi hgn hgk).addMark (Quotient.mk _ ⟨v, ofHomogeneous w⟩)).crossRatios := by
  -- The coordinates of the special points, those of the marks `inr j` being `x j`, and those of
  -- the special points of `C.markAt v z hz`, the new mark having the coordinates `w`.
  set Y := Sum.elim (fun e ↦ y (.inl e)) (C.reglueMarks y x) with hY
  set Y' := Sum.elim (fun e ↦ Y (.inl e)) fun o : Option (K ⊕ M) ↦ o.elim w fun i ↦ Y (.inr i)
    with hY'
  have hm : (fun o : Option (K ⊕ M) ↦ o.elim w (C.reglueMarks y x)) = fun o ↦ Y' (.inr o) := by
    funext o
    rcases o with _ | i <;> simp [hY', hY]
  -- The vector `w` is dependent on the vector in `Y` of no special point of `v` but the mark `l`.
  have hw' (p) (hp : (C.marking.specialPoint p).1 = v) (hd : (Matrix.of ![Y p, w]).det = 0) :
      p = .inr l :=
    eq_inr_of_det_eq_zero_of_ofHomogeneous_eq hC Y hx hw (by rw [hY, Sum.elim_inr, hwl])
      (hp.trans hl.symm) hd
  set T := C.moveMarks _ hgi hgn hgk
  set P : GluedCurve C.data := Quotient.mk _ ⟨v, ofHomogeneous w⟩
  funext q
  rw [reglueMoveCrossRatios_def, branchCrossRatios_def]
  simp only [Pi.zero_apply, branchMatrix_mul_one_fin_two]
  rw [hm]
  set D := C.markAt v z hz
  have hpair := C.eq_or_of_det_markAt_eq_zero Y hx hz hw'
  have hZ' (e : (serreGraph C.data).E) : Y' (.inl e) = Z e *ᵥ ![0, 1] := hZ e
  -- The special points of `plumbComponent D q` at the projections of the marks of `q`.
  choose p hp using fun k ↦ (D.marking.mem_specialPoints_iff_exists_specialPoint).1
    (D.pointToward_mem_specialPoints (D.plumbComponent q) (q k))
  replace hp (k : Fin 4) : D.marking.specialPoint (p k) =
      ⟨D.plumbComponent q, D.pointToward (D.plumbComponent q) (q k)⟩ :=
    Sigma.ext (hp k).1 (heq_of_eq (hp k).2)
  rw [D.projDiv_crossRatioNum_branchMatrix_zero_eq_crossRatioExtend Y' (i₀ := Option.none)
    (j₀ := Option.some l) hpair hZ' q hp]
  obtain ⟨g, hg⟩ := T.exists_pointToward_addMark P
  -- The projections onto the image of `plumbComponent D q` are the points of `p k`.
  have hpt (k : Fin 4) :
      (T.addMark P).pointToward (g (D.plumbComponent q)) (q k) = ofHomogeneous (Y' (p k)) := by
    have h := C.ofHomogeneous_eq_elim_pointToward_moveMarks y hyC hgi hgn hgk hz w (hp k)
    -- `Y'` is `Y` with `w` at the new mark, and `Y` agrees with `y` at the flag points and with
    -- `C.reglueMarks y x` at the marks, by the definitions of `Sum.elim` and `Y`.
    refine Eq.trans ?_ h.symm
    rcases q k with _ | i
    · exact (hg _).1
    · exact (hg _).2 i
  rw [crossRatios_eq_crossRatioExtend_of_forall_ne (v := g (D.plumbComponent q))
    fun a b d hab had hbd h ↦ by
      rw [hpt, hpt] at h ⊢
      exact D.ofHomogeneous_ne_of_ofHomogeneous_eq_of_pair Y' (i₀ := Option.none)
        (j₀ := Option.some l) hpair hZ' q hp hab had hbd h]
  simp only [hpt]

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
`ofHomogeneous w` on `v`. -/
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
            (fiberHomeomorph hC (Quotient.mk _ ⟨v, ofHomogeneous w⟩)) := by
  filter_upwards [C.eventually_reglueBase_zero_eq_remarkBase (Z := Z) y hy hZ hC hyC,
    C.eventually_eq_of_det_reglueMarks_eq_zero y hy] with x hb hx
  obtain ⟨hgi, hgn, hgk, -⟩ := hb
  refine ⟨hgi, hgn, hgk, fun v w hw hwm ↦ ?_⟩
  -- The point of `w` is that of the coordinates of a mark `l` of `v`.
  obtain ⟨l, hl, hwl⟩ : ∃ l : K ⊕ M, (C.marking.point l).1 = v ∧
      ofHomogeneous w = ofHomogeneous (C.reglueMarks y x l) := by
    rcases hwm with ⟨k, hk⟩ | ⟨j, hj, hwj⟩
    · refine ⟨.inl k, congrArg Sigma.fst hk, ?_⟩
      rw [reglueMarks_inl, hyC, Marking.specialPoint_inr, hk]
    · exact ⟨.inr j, hj, by rw [reglueMarks_inr, hwj]⟩
  -- The extra point is at no flag point of `v`, so at no node that stays.
  have hn : ¬ C.IsAtStayingNode Z 0 0 v w := C.not_isAtStayingNode_iff.2 fun e he _ hd ↦ by
    rw [Pi.zero_apply, ← hZ e] at hd
    exact Sum.inl_ne_inr (eq_inr_of_det_eq_zero_of_ofHomogeneous_eq hC _ hx hw
      (by rw [Sum.elim_inr, hwl])
      (((congrArg Sigma.fst (C.marking.specialPoint_inl e)).trans he).trans hl.symm) hd)
  -- A point of `v` that is not special.
  obtain ⟨z, hz⟩ := (C.marking.finite_specialPoints v).infinite_compl.nonempty
  have hst := (hC.moveMarks_reglueMovedPoints hgi hgn hgk).addMark
    (Quotient.mk _ ⟨v, ofHomogeneous w⟩)
  have hcr := C.reglueMoveCrossRatios_zero_eq_crossRatios_addMark y hZ hC hyC hx hgi hgn hgk hz hw
    hl hwl
  rw [C.reglueMove_eq_mkD hC hz hn, remarkMove_fiberSmoothPoints hC hgi hgn hgk]
  refine Subtype.ext ?_
  rw [Subtype.coe_mkD_of_pos (hcr ▸ crossRatios_mem_moduliSet _ hst), hcr, coe_toModuli]
  funext q
  rw [crossRatios_stabilize]

end Mark

end TreeCurve

end SymplecticGeometry.StableCurve

end
