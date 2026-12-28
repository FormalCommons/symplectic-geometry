/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Basic
import SymplecticGeometry.Combinatorics.Graph.Serre.Between

/-!
# The dual tree of the smoothed tree of spheres and the projections of its marks

Let `C : TreeCurve L` be a tree of spheres and `C.smoothing τ h hy` the tree smoothed at the nodes
with nonzero gluing parameter (`Smoothing/Basic.lean`). Its components are the classes of
components of `C` joined by these nodes, and its nodes are the nodes of `C` with `τ f = 0`. This
file describes its dual tree, and the projections of its marks onto its components, in terms of
`C`.

The Serre graph of the smoothed tree is that of the contraction `C.data.contractNodes`, carried
along `TreeCurve.smoothingComponentEquiv` and `TreeCurve.smoothingNodeEquiv`. So a branch of a
remaining node is crossed between the classes of two components exactly when it is crossed between
the two components (`TreeCurve.crosses_serreGraph_smoothing_iff`, from
`TauCeti.NodalGluing.crosses_serreGraph_contractNodes_iff`), and the class of `v` lies between the
classes of `a` and `b` exactly when some component of the class of `v` lies between `a` and `b`
(`TreeCurve.isBetween_serreGraph_smoothing_iff`, from
`TauCeti.NodalGluing.isBetween_serreGraph_contractNodes_iff`).

Let `l` be a label and `m` the component of its mark. On a component `v`, the projection of the
mark of `l` is a special point `q` of `v`: the mark itself if `v = m`, and otherwise the flag point
of the branch out of `v` toward `m`. If `q` survives the smoothing, that is, `q` is the mark or a
flag point of a node with `τ f = 0`, then the projection of the mark of `l` onto the class of `v`
in the smoothed tree is the position `C.smoothingPoint Z y τ q` of `q` on the class
(`TreeCurve.pointToward_smoothing`): the branch out of `v` toward `m` is then a branch of the
smoothed tree out of the class of `v` toward the class of `m`. Each class has such a component,
the one nearest to `m`: the source of the branch by which the path from the class toward the class
of `m` leaves it, or `m` itself if it lies in the class
(`TreeCurve.exists_forall_isBetween_and_specialPoint_eq_pointToward`). This holds for the
contraction at any set of nodes.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.isBetween_serreGraph_smoothing_iff`: betweenness of
  classes in the dual tree of the smoothed tree.
* `SymplecticGeometry.StableCurve.TreeCurve.crosses_serreGraph_smoothing_iff`: the branches crossed
  between two classes in the dual tree of the smoothed tree.
* `SymplecticGeometry.StableCurve.TreeCurve.dist_serreGraph_smoothing`: the distance between two
  classes in the dual tree of the smoothed tree.
* `SymplecticGeometry.StableCurve.TreeCurve.pointToward_smoothing`: the projection of a mark onto
  a class of the smoothed tree is the position of the projection onto a component of the class,
  when that special point survives the smoothing.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_forall_isBetween_and_specialPoint_eq_pointToward`
  : each class contains a component nearest to the mark, on which the projection of the mark is a
  surviving special point.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open TauCeti NodalGluing

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L : Type*} {C : TreeCurve L}

/-! ### The component of a class nearest to a mark -/

variable (S : Set C.Flag) in
/-- **The component of a class nearest to a mark.** In the contraction of `C` at a set `S` of
nodes, each class `c` contains a component `v` that lies between the component of the mark of `l`
and every component of `c`, and on which the projection of the mark of `l` is a special point `q`
that is the mark itself or a flag point of a node outside `S`. -/
theorem exists_forall_isBetween_and_specialPoint_eq_pointToward (c : C.data.ContractClass S)
    (l : L) :
    ∃ v, C.data.contractClass S v = c ∧
      (∀ w, C.data.contractClass S w = c →
        (serreGraph C.data).IsBetween (C.marking.point l).1 v w) ∧
      ∃ q, C.marking.specialPoint q = ⟨v, C.pointToward v l⟩ ∧ ∀ e, q = .inl e → e.1 ∉ S := by
  set m := (C.marking.point l).1
  obtain ⟨b, rfl⟩ := C.data.contractClass_surjective S c
  rcases eq_or_ne (C.data.contractClass S b) (C.data.contractClass S m) with hbm | hbm
  · -- The mark lies on a component of the class.
    refine ⟨m, hbm.symm, fun w _ ↦ SerreGraph.isBetween_left (C.isTree.nonempty_path m w),
      .inr l, ?_, by rintro _ ⟨⟩⟩
    rw [Marking.specialPoint_inr, pointToward_of_fst_eq rfl]
  -- The path from the class of `b` to the class of `m` leaves it by a branch of a node outside
  -- `S`, which is crossed from every component of the class to `m`.
  obtain ⟨⟨f, s⟩, he, hs⟩ := SerreGraph.exists_crosses_of_isBetween
    (SerreGraph.isBetween_left ((isTree_serreGraph_contractNodes (S := S) C.isTree).nonempty_path
      (C.data.contractClass S b) (C.data.contractClass S m))) hbm
  rw [serreGraph_contractNodes_src] at hs
  have hcr : ∀ w, C.data.contractClass S w = C.data.contractClass S b →
      (serreGraph C.data).Crosses w m (f.val, s) := fun w hw ↦
    (crosses_serreGraph_contractNodes_iff C.isTree.isAcyclic).1 (hw ▸ he)
  refine ⟨_, hs, fun w hw ↦ (hcr w hw).isBetween_src.symm, .inl (f.val, s), ?_,
    fun e he ↦ by cases he; exact f.property⟩
  rw [Marking.specialPoint_inl, pointToward_eq_flagPoint rfl (hcr _ hs)]
  exact flagPoint_eq_mk_of_serreGraph_src_eq rfl

/-! ### The dual tree of the smoothed tree -/

section Smoothing

variable {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  {y : C.Flag × Bool ⊕ L → Fin 2 → ℂ} (τ : C.Flag → ℂ) (h : ∃ r, C.NeckDiscs Z y τ r)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)

/-- The source of a branch of the smoothed tree is the class of the source of the same branch of
the corresponding node of `C`. -/
theorem src_serreGraph_smoothing (e : (C.smoothing τ h hy).Flag × Bool) :
    (serreGraph (C.smoothing τ h hy).data).src e =
      (C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _
        ((serreGraph C.data).src ((C.smoothingNodeEquiv τ h hy e.1 : C.Flag), e.2))) := by
  have := congrArg Sigma.fst (C.specialPoint_smoothing τ h hy (.inl e))
  rwa [Marking.specialPoint_inl, smoothingSpecialPointIndex_inl, Marking.specialPoint_inl] at this

/-- The nodes of the contraction at the nodes with nonzero gluing parameter, as nodes of the
smoothed tree. -/
private noncomputable def contractNodesFlagEquiv :
    {f : C.Flag // f ∉ {f | τ f ≠ 0}} ≃ (C.smoothing τ h hy).Flag :=
  (Equiv.subtypeEquivRight fun _ ↦ not_not).trans (C.smoothingNodeEquiv τ h hy).symm

private theorem coe_smoothingNodeEquiv_contractNodesFlagEquiv
    (f : {f : C.Flag // f ∉ {f | τ f ≠ 0}}) :
    (C.smoothingNodeEquiv τ h hy (contractNodesFlagEquiv τ h hy f) : C.Flag) = f := by
  simp [contractNodesFlagEquiv]

/-- **The Serre graph of the smoothed tree is that of the contraction**, along the bijections of
components and of nodes of `TreeCurve.smoothingComponentEquiv` and
`TreeCurve.smoothingNodeEquiv`. -/
private noncomputable def serreGraphSmoothingIso :
    (serreGraph (C.data.contractNodes {f | τ f ≠ 0})).Iso (serreGraph (C.smoothing τ h hy).data)
    where
  equivV := (C.smoothingComponentEquiv τ h hy).symm
  equivE := (contractNodesFlagEquiv τ h hy).prodCongr (Equiv.refl Bool)
  map_src e := by
    obtain ⟨f, s⟩ := e
    refine (src_serreGraph_smoothing τ h hy (contractNodesFlagEquiv τ h hy f, s)).trans ?_
    rw [coe_smoothingNodeEquiv_contractNodesFlagEquiv, serreGraph_contractNodes_src]
    rfl
  map_rev _ := rfl

variable {τ h hy}

/-- **Betweenness of classes in the smoothed tree.** For components `a`, `v` and `b` of `C`, the
class of `v` lies between the classes of `a` and `b` in the dual tree of the smoothed tree exactly
when some component in the class of `v` lies between `a` and `b` in the dual tree of `C`. -/
theorem isBetween_serreGraph_smoothing_iff {a v b : C.V} :
    (serreGraph (C.smoothing τ h hy).data).IsBetween
        ((C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _ a))
        ((C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _ v))
        ((C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _ b)) ↔
      ∃ v', C.data.contractClass {f | τ f ≠ 0} v' = C.data.contractClass _ v ∧
        (serreGraph C.data).IsBetween a v' b :=
  (serreGraphSmoothingIso τ h hy).isBetween_equivV_iff.trans
    (isBetween_serreGraph_contractNodes_iff C.isTree.isAcyclic)

/-- **The branches crossed between two classes of the smoothed tree.** A branch of a node of the
smoothed tree is crossed from the class of `a` to the class of `b` exactly when the same branch of
the corresponding node of `C` is crossed from `a` to `b`. -/
theorem crosses_serreGraph_smoothing_iff {a b : C.V} {e : (C.smoothing τ h hy).Flag × Bool} :
    (serreGraph (C.smoothing τ h hy).data).Crosses
        ((C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _ a))
        ((C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _ b)) e ↔
      (serreGraph C.data).Crosses a b ((C.smoothingNodeEquiv τ h hy e.1 : C.Flag), e.2) := by
  obtain ⟨g, s⟩ := e
  obtain ⟨f, rfl⟩ := (contractNodesFlagEquiv τ h hy).surjective g
  refine ((serreGraphSmoothingIso τ h hy).crosses_equivV_iff (e := (f, s))).trans ?_
  rw [coe_smoothingNodeEquiv_contractNodesFlagEquiv]
  exact crosses_serreGraph_contractNodes_iff C.isTree.isAcyclic

/-- **Distances between classes in the smoothed tree.** The distance in the dual tree of the
smoothed tree between the classes of `a` and `b` is the number of branches crossed from `a` to `b`
in the dual tree of `C` whose node has vanishing gluing parameter. -/
theorem dist_serreGraph_smoothing (a b : C.V) :
    (serreGraph (C.smoothing τ h hy).data).dist
        ((C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _ a))
        ((C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _ b)) =
      {e : C.Flag × Bool | (serreGraph C.data).Crosses a b e ∧ τ e.1 = 0}.ncard := by
  have hs : {e : C.Flag × Bool | (serreGraph C.data).Crosses a b e ∧ τ e.1 = 0} =
      (fun e : (C.smoothing τ h hy).Flag × Bool ↦
        ((C.smoothingNodeEquiv τ h hy e.1 : C.Flag), e.2)) ''
        {e | (serreGraph (C.smoothing τ h hy).data).Crosses
          ((C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _ a))
          ((C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _ b)) e} := by
    ext ⟨f, s⟩
    refine ⟨fun ⟨hc, hf⟩ ↦ ⟨((C.smoothingNodeEquiv τ h hy).symm ⟨f, hf⟩, s), ?_, by simp⟩, ?_⟩
    · exact crosses_serreGraph_smoothing_iff.2 (by rw [Equiv.apply_symm_apply]; exact hc)
    · rintro ⟨e, he, he'⟩
      rw [← he']
      exact ⟨crosses_serreGraph_smoothing_iff.1 he, (C.smoothingNodeEquiv τ h hy e.1).property⟩
  have hinj : Function.Injective fun e : (C.smoothing τ h hy).Flag × Bool ↦
      ((C.smoothingNodeEquiv τ h hy e.1 : C.Flag), e.2) := by
    intro e e' he
    simp only [Prod.ext_iff] at he ⊢
    exact ⟨(C.smoothingNodeEquiv τ h hy).injective (Subtype.ext he.1), he.2⟩
  rw [hs, Set.ncard_image_of_injective _ hinj, ← Nat.card_coe_set_eq]
  exact ((C.smoothing τ h hy).isTree.isAcyclic.natCard_crosses _ _).symm

/-! ### The projections of the marks onto the classes -/

/-- **The projection of a mark onto a class of the smoothed tree.** If the projection of the mark
of `l` onto the component `v` of `C` is the special point `q` of `v`, and `q` survives the
smoothing, being the mark or a flag point of a node with `τ f = 0`, then the projection of the
mark of `l` onto the class of `v` in the smoothed tree is the position of `q` on the class. -/
theorem pointToward_smoothing {v : C.V} {l : L} {q : C.Flag × Bool ⊕ L}
    (hq : C.marking.specialPoint q = ⟨v, C.pointToward v l⟩)
    (hτ : ∀ e, q = .inl e → τ e.1 = 0) :
    (C.smoothing τ h hy).pointToward
        ((C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _ v)) l =
      C.smoothingPoint Z y τ q := by
  have hm : ((C.smoothing τ h hy).marking.point l).1 =
      (C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _ (C.marking.point l).1) :=
    (Equiv.eq_symm_apply _).2 (C.smoothingComponentEquiv_fst_marking_point_smoothing τ h hy l)
  rcases eq_inr_or_exists_crosses_of_specialPoint_eq_pointToward hq with
    ⟨hl, rfl⟩ | ⟨e, hs, he, rfl⟩
  · -- The projection is the mark itself.
    rw [pointToward_of_fst_eq (hm.trans (by rw [hl])), snd_marking_point_smoothing]
  -- The projection is the flag point of the branch `e` out of `v` toward the mark.
  -- It is a branch of the smoothed tree out of the class of `v` toward the class of the mark.
  set g : (C.smoothing τ h hy).Flag × Bool :=
    ((C.smoothingNodeEquiv τ h hy).symm ⟨e.1, hτ e rfl⟩, e.2) with hg
  have hge : ((C.smoothingNodeEquiv τ h hy g.1 : C.Flag), g.2) = e := by
    rw [hg, Equiv.apply_symm_apply]
    rfl
  have hs' : (serreGraph (C.smoothing τ h hy).data).src g =
      (C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _ v) := by
    rw [src_serreGraph_smoothing, hge, hs]
  have he' : (serreGraph (C.smoothing τ h hy).data).Crosses
      ((C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _ v))
      ((C.smoothing τ h hy).marking.point l).1 g := by
    rw [hm, crosses_serreGraph_smoothing_iff, hge]
    exact he
  rw [pointToward_eq_flagPoint hs' he', ← Marking.specialPoint_inl, specialPoint_smoothing,
    smoothingSpecialPointIndex_inl, hge]

end Smoothing

end TreeCurve

end SymplecticGeometry.StableCurve

end
