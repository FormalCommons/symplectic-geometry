/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Restrict
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Stratum
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree.Iso
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Matching

/-!
# Moving special points, restriction and isomorphisms of trees of spheres

Moving the special points of a tree of spheres (`TreeCurve.moveSpecialPoints`) keeps its
components and its nodes, so it is compatible with the two operations on trees of spheres that
only look at those:

* **Restriction to a convex set of components.** Let `S` be a convex nonempty set of components
  of `C`, `m` marks on the restriction of `C` to `S`, and `x` new positions of the special points
  of `C`. If `x'` are positions of the special points of `C.restrict S hS hne m` that agree with
  `x` at the flag points of the nodes kept, and the marks `m'` on the restriction of the moved tree
  sit at the positions `x'` of the marks of `m`, then restricting the moved tree and moving the
  special points of the restriction give isomorphic trees, by the identity of every component
  and every node (`TreeCurve.moveSpecialPointsRestrictIso`). It is built with
  `TreeCurve.Iso.ofComponentEquiv`, from the flag points of the restricted moved tree
  (`TreeCurve.flagPoint_restrict_moveSpecialPoints`). In applications `x'` is `x` read on the
  special points of `C` at which the marks of `m` sit. The moved tree has the Serre graph of `C`
  (`TreeCurve.serreGraph_moveSpecialPoints`), so `S` is convex in it too.
* **Isomorphisms.** An isomorphism `e : C.Iso C'` acts on each component `v` by the
  biholomorphism `e.toIso.componentDiffeomorph v`. If the new positions `x'` of the special points
  of `C'` are the images under these maps of the new positions `x` of the special points of `C`,
  then `e`, as a map of the normalizations, is also an isomorphism of the moved trees
  (`TreeCurve.Iso.moveSpecialPoints`). It is built with
  `TauCeti.NodalGluing.Iso.ofBranchEquiv` from the components, the maps `componentDiffeomorph`
  and the branches of `e`.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.moveSpecialPointsRestrictIso`: the restriction of the
  moved tree is the moved restriction.
* `SymplecticGeometry.StableCurve.TreeCurve.Iso.moveSpecialPoints`: an isomorphism of trees of
  spheres, carried to the moved trees.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.serreGraph_moveSpecialPoints`: moving the special
  points does not change the Serre graph.
* `SymplecticGeometry.StableCurve.TreeCurve.flagPoint_restrict_moveSpecialPoints`: the flag
  points of the moved tree restricted to `S`.
* `SymplecticGeometry.StableCurve.TreeCurve.moveSpecialPointsRestrictIso_apply` and
  `SymplecticGeometry.StableCurve.TreeCurve.restrictIncl_moveSpecialPointsRestrictIso`: the
  isomorphism of restrictions is the identity on points, so it commutes with the maps into `C`.
* `SymplecticGeometry.StableCurve.TreeCurve.Iso.moveSpecialPoints_apply`: the moved isomorphism
  acts on points as `e` does.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1, for the construction that these
  facts serve.
-/

public noncomputable section

open TauCeti NodalGluing

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L : Type*}

section Restrict

variable {L' : Type*} {C : TreeCurve L} {x : C.Flag × Bool ⊕ L → OnePoint ℂ}
  (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 → x p = x q → p = q)

/-- **Moving the special points keeps the Serre graph**: it depends only on the ends of the
nodes, which do not move. -/
theorem serreGraph_moveSpecialPoints :
    serreGraph (C.moveSpecialPoints x hx).data = serreGraph C.data :=
  FlagPairData.serreGraph_congr (fun _ ↦ rfl) fun _ ↦ rfl

/-- Membership in a set `S` of components of `C` is decidable as membership in `S` as a set of
components of the moved tree, whose components are those of `C`. Instance search does not unfold
`TreeCurve.moveSpecialPoints` to see this, and `TreeCurve.restrict` of the moved tree needs it. -/
instance decidablePred_mem_moveSpecialPoints (S : Set C.V) [h : DecidablePred (· ∈ S)] :
    DecidablePred fun v : (C.moveSpecialPoints x hx).V ↦
      @Membership.mem _ (Set (C.moveSpecialPoints x hx).V) _ S v :=
  h

/-- The flag points of the moved tree, restricted to `S`, are those of the restriction of `C` to
`S`, at their new positions. -/
theorem flagPoint_restrict_moveSpecialPoints (S : Set C.V)
    (e : {f : C.Flag // C.data.fst f ∈ S ∧ C.data.snd f ∈ S} × Bool) :
    flagPoint ((C.moveSpecialPoints x hx).data.restrict S) e =
      ⟨(flagPoint (C.data.restrict S) e).1, x (.inl (e.1.val, e.2))⟩ := by
  -- The ends of the nodes of the moved tree are those of `C`, and their points are the new
  -- positions, by the definition of `TreeCurve.moveSpecialPoints`; the equalities are assembled
  -- as terms, since `rw` cannot see the flags of the moved tree as those of `C`.
  obtain ⟨f, _ | _⟩ := e
  · exact ((flagPoint_false _ _).trans
      (fstPoint_restrict (d := (C.moveSpecialPoints x hx).data) f)).trans
      (Sigma.ext (congrArg Sigma.fst ((flagPoint_false (C.data.restrict S) f).trans
        (fstPoint_restrict f))).symm HEq.rfl)
  · exact ((flagPoint_true _ _).trans
      (sndPoint_restrict (d := (C.moveSpecialPoints x hx).data) f)).trans
      (Sigma.ext (congrArg Sigma.fst ((flagPoint_true (C.data.restrict S) f).trans
        (sndPoint_restrict f))).symm HEq.rfl)

variable {S : Set C.V} [DecidablePred (· ∈ S)] {hS : (serreGraph C.data).IsConvex S}
  (hS' : (serreGraph (C.moveSpecialPoints x hx).data).IsConvex S) {hne : S.Nonempty}
  {m : Marking (C.data.restrict S) L'}
  {m' : Marking ((C.moveSpecialPoints x hx).data.restrict S) L'}
  {x' : (C.restrict S hS hne m).Flag × Bool ⊕ L' → OnePoint ℂ}
  (hx' : ∀ p q, ((C.restrict S hS hne m).marking.specialPoint p).1 =
    ((C.restrict S hS hne m).marking.specialPoint q).1 → x' p = x' q → p = q)
  (hinl : ∀ e, x' (.inl e) = x (.inl (e.1.val, e.2)))
  (hinr : ∀ l, m'.point l = ⟨(m.point l).1, x' (.inr l)⟩)

include hinl hinr in
/-- **Restricting commutes with moving the special points.** For a convex nonempty set `S` of
components of `C`, new positions `x` of the special points of `C`, and new positions `x'` of the
special points of `C.restrict S hS hne m` that agree with `x` at the flag points of the nodes with
both ends in `S`, if each mark of `m'` lies on the component of the mark of `m` with the same
label, at its new position `x'`, then the restriction of the moved tree with marks `m'` is
isomorphic to the restriction with marks `m`, moved by `x'`, by the identity of each component and
of each node. The convexity `hS'` of `S` in the moved tree follows from `hS` by
`TreeCurve.serreGraph_moveSpecialPoints`. -/
def moveSpecialPointsRestrictIso :
    ((C.moveSpecialPoints x hx).restrict S hS' hne m').Iso
      ((C.restrict S hS hne m).moveSpecialPoints x' hx') :=
  Iso.ofComponentEquiv (C := (C.moveSpecialPoints x hx).restrict S hS' hne m')
      (C' := (C.restrict S hS hne m).moveSpecialPoints x' hx') (Equiv.refl _) (Equiv.refl _)
    fun p ↦ Eq.trans (by
      -- The two restrictions have the same components, nodes and marks only up to unfolding
      -- `TreeCurve.moveSpecialPoints`, so `rw` cannot rewrite their special points: the
      -- equalities are assembled as terms, whose types are checked up to unfolding.
      rcases p with e | l
      · have h := (Marking.specialPoint_inl m' e).trans
          (flagPoint_restrict_moveSpecialPoints hx S e)
        exact Sigma.ext ((congrArg Sigma.fst h).trans
            (congrArg Sigma.fst (Marking.specialPoint_inl m e)).symm)
          (heq_of_eq ((congrArg Sigma.snd h).trans (hinl e).symm))
      · have h := (Marking.specialPoint_inr m' l).trans (hinr l)
        exact Sigma.ext ((congrArg Sigma.fst h).trans
            (congrArg Sigma.fst (Marking.specialPoint_inr m l)).symm)
          (heq_of_eq (congrArg Sigma.snd h)))
      (specialPoint_moveSpecialPoints hx' _).symm

/-- The isomorphism `TreeCurve.moveSpecialPointsRestrictIso` is the identity on points: it sends
the point `z` of a component `v` of `S` to the point `z` of `v`. -/
@[simp]
theorem moveSpecialPointsRestrictIso_apply (v : S) (z : OnePoint ℂ) :
    moveSpecialPointsRestrictIso hx hS' hx' hinl hinr ⟨v, z⟩ = (⟨v, z⟩ : Σ _ : S, OnePoint ℂ) :=
  Iso.ofComponentEquiv_apply _ _ _ _

/-- The isomorphism `TreeCurve.moveSpecialPointsRestrictIso` commutes with the maps of
normalizations into `C`: a point and its image have the same image in `C`. -/
theorem restrictIncl_moveSpecialPointsRestrictIso (p : Σ _ : S, OnePoint ℂ) :
    C.restrictIncl S (moveSpecialPointsRestrictIso hx hS' hx' hinl hinr p) = C.restrictIncl S p :=
  congrArg (C.restrictIncl S) (moveSpecialPointsRestrictIso_apply hx hS' hx' hinl hinr p.1 p.2)

/-- The isomorphism `TreeCurve.moveSpecialPointsRestrictIso` is the identity on components. -/
@[simp]
theorem vertexEquiv_moveSpecialPointsRestrictIso :
    (moveSpecialPointsRestrictIso hx hS' hx' hinl hinr).toIso.vertexEquiv = Equiv.refl S :=
  Iso.vertexEquiv_ofComponentEquiv _ _ _

/-- The isomorphism `TreeCurve.moveSpecialPointsRestrictIso` is the identity on branches. -/
@[simp]
theorem branchEquiv_moveSpecialPointsRestrictIso :
    (moveSpecialPointsRestrictIso hx hS' hx' hinl hinr).toIso.branchEquiv =
      Equiv.refl ({f : C.Flag // C.data.fst f ∈ S ∧ C.data.snd f ∈ S} × Bool) :=
  (Iso.branchEquiv_ofComponentEquiv _ _ _).trans (Equiv.prodCongr_refl_refl)

end Restrict

section Iso

variable {C C' : TreeCurve L} (e : C.Iso C') {x : C.Flag × Bool ⊕ L → OnePoint ℂ}
  (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 → x p = x q → p = q)
  {x' : C'.Flag × Bool ⊕ L → OnePoint ℂ}
  (hx' : ∀ p q, (C'.marking.specialPoint p).1 = (C'.marking.specialPoint q).1 →
    x' p = x' q → p = q)
  (hxx' : ∀ p, x' (Sum.map e.toIso.branchEquiv id p) =
    e.toIso.componentDiffeomorph (C.marking.specialPoint p).1 (x p))

include hx hx' hxx' in
/-- **Moving special points along an isomorphism.** Let `e : C.Iso C'` and let `x`, `x'` be new
positions of the special points of `C` and `C'` such that the new position of the image under `e`
of each special point `p` (a branch of a node or a label) is the image of `x p` under the
biholomorphism of `e` on the component of `p`. Then `e`, as a map of the normalizations, is an
isomorphism of the moved trees; it acts on the components and on the branches as `e` does. -/
def Iso.moveSpecialPoints : (C.moveSpecialPoints x hx).Iso (C'.moveSpecialPoints x' hx') :=
  Iso.mk' (NodalGluing.Iso.ofBranchEquiv e.toIso.vertexEquiv e.toIso.componentDiffeomorph
      e.toIso.branchEquiv e.toIso.branchEquiv_swap fun p ↦ by
        -- The moved trees have the components and nodes of `C` and `C'` only up to unfolding
        -- `TreeCurve.moveSpecialPoints`, so the equalities are assembled as terms.
        refine ((Diffeomorph.sigmaCongr_apply _ _ _).trans ?_).trans
          (flagPoint_data_moveSpecialPoints hx' _).symm
        have hp := flagPoint_data_moveSpecialPoints hx p
        have h := (hxx' (.inl p)).trans (congrArg (fun z : Σ _ : C.V, OnePoint ℂ ↦
          e.toIso.componentDiffeomorph z.1 (x (.inl p))) (Marking.specialPoint_inl _ p))
        exact Sigma.ext ((congrArg (fun z : Σ _ : C.V, OnePoint ℂ ↦ e.toIso.vertexEquiv z.1)
            hp).trans (e.toIso.fst_flagPoint_branchEquiv p).symm)
          (heq_of_eq ((congrArg (fun z : Σ _ : C.V, OnePoint ℂ ↦
            e.toIso.componentDiffeomorph z.1 z.2) hp).trans h.symm)))
    fun l ↦ by
      refine (NodalGluing.Iso.ofBranchEquiv_apply _ _ _).trans
        (Eq.trans ?_ (marking_point_moveSpecialPoints hx' l).symm)
      have h := (hxx' (.inr l)).trans (congrArg (fun z : Σ _ : C.V, OnePoint ℂ ↦
        e.toIso.componentDiffeomorph z.1 (x (.inr l))) (Marking.specialPoint_inr _ l))
      exact Sigma.ext (Iso.vertexEquiv_fst_point e l) (heq_of_eq h.symm)

/-- **The moved isomorphism acts on points as `e` does.** -/
@[simp]
theorem Iso.moveSpecialPoints_apply (p : Σ _ : C.V, OnePoint ℂ) :
    e.moveSpecialPoints hx hx' hxx' p = e p := by
  rw [Iso.moveSpecialPoints, Iso.coe_mk', ← AuxiliaryIso.coe_toIso]
  exact (NodalGluing.Iso.ofBranchEquiv_apply _ _ _).trans
    (e.toIso.mk_componentDiffeomorph_apply p.1 p.2)

/-- The moved isomorphism acts on the components as `e` does. -/
@[simp]
theorem Iso.vertexEquiv_moveSpecialPoints :
    (e.moveSpecialPoints hx hx' hxx').toIso.vertexEquiv = e.toIso.vertexEquiv := by
  rw [Iso.moveSpecialPoints, Iso.toIso_mk']
  exact NodalGluing.Iso.vertexEquiv_ofBranchEquiv ..

/-- The moved isomorphism acts on the branches as `e` does. -/
@[simp]
theorem Iso.branchEquiv_moveSpecialPoints :
    (e.moveSpecialPoints hx hx' hxx').toIso.branchEquiv = e.toIso.branchEquiv := by
  rw [Iso.moveSpecialPoints, Iso.toIso_mk']
  exact NodalGluing.Iso.branchEquiv_ofBranchEquiv ..

end Iso

end TreeCurve

end SymplecticGeometry.StableCurve

end
