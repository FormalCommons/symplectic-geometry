/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic
public import TauCeti.Combinatorics.Graph.Serre.Between
public import TauCeti.Combinatorics.Graph.Serre.Tree
import SymplecticGeometry.Combinatorics.Graph.Serre.Between

/-!
# The Serre graph of flag-pair data

Basic API for Tau Ceti's Serre graph `TauCeti.NodalGluing.serreGraph d` of flag-pair data `d`
that Tau Ceti's file `TauCeti/AlgebraicGeometry/Curves/NodalGluing/SerreGraph.lean` does not
have yet: a unification hint that the vertices of the Serre graph are the components
(`TauCeti.NodalGluing.serreGraph_V`), so that `simp` closes an equation of vertices once both sides
are written as components, and a parallel hint that its half-edges are the pairs of a node and
a side (`TauCeti.NodalGluing.serreGraph_E`); the target of a half-edge
(`TauCeti.NodalGluing.serreGraph_tgt`), beside Tau Ceti's `TauCeti.NodalGluing.serreGraph_src`;
the node of the reverse of a half-edge (`TauCeti.NodalGluing.serreGraph_rev_fst`), so that the
half-edges over a set of nodes are closed under reversal
(`TauCeti.NodalGluing.rev_mem_setOf_fst_mem`); the component of the special point
of a branch as the source of its half-edge (`TauCeti.NodalGluing.Marking.fst_specialPoint_inl`);
the fact that two half-edges over the same node are equal or reverses of each other
(`TauCeti.NodalGluing.serreGraph_eq_or_eq_rev_of_fst_eq`), so that in an acyclic Serre graph
two different half-edges with the same source lie over different nodes
(`TauCeti.NodalGluing.fst_ne_fst_of_src_eq`) and the first half-edges of the paths from a
component towards two sides of it lie over different nodes
(`TauCeti.NodalGluing.fst_ne_fst_of_isBetween`); the two ends of a half-edge `(f, b)` as the
components `d.fst f` and `d.snd f` of its node
(`TauCeti.NodalGluing.serreGraph_src_false` and its three siblings), stated as Tau Ceti's
`TauCeti.SerreGraph.ofParent_src_true` states the ends of a half-edge of
`TauCeti.SerreGraph.ofParent`, and in those terms the fact that no path crosses a half-edge
towards its source or away from its target
(`TauCeti.NodalGluing.serreGraph_not_crosses_src_true` and its three siblings); when all components
have the same type, the flag point of a half-edge as a point of its source
(`TauCeti.NodalGluing.flagPoint_eq_mk_of_serreGraph_src_eq`), and in those terms the points
of a component that are flag points (`TauCeti.NodalGluing.mk_mem_flagPointSet_iff`); the
decidability of equality of half-edges when it is decidable for nodes, and their finiteness
when there are finitely many nodes. Carrying flag-pair data along bijections of the components
does not change its Serre graph (`TauCeti.NodalGluing.FlagPairData.serreGraph_mapComponents`),
nor does changing its points while keeping the ends of its nodes
(`TauCeti.NodalGluing.FlagPairData.serreGraph_congr`).

An isomorphism `φ` of the Serre graphs of two flag-pair data, not necessarily induced by an
isomorphism of curves, has a node map `TauCeti.NodalGluing.edgeEquivOfSerreGraphIso φ`: the node
of a half-edge goes to the node of its image, which does not depend on the half-edge, since `φ`
commutes with the reversal (`TauCeti.NodalGluing.fst_equivE_eq_of_fst_eq`). So `φ` lies over its
node map (`TauCeti.NodalGluing.fst_equivE`, `TauCeti.NodalGluing.fst_equivE_symm`), which takes
identities, inverses and composites to the same. This follows Tau Ceti's construction of
`TauCeti.NodalGluing.Iso.edgeEquiv` from the branch map of an isomorphism of curves.
If `φ` sends the component of each mark of a marking to that of the mark of another marking
with the same label, it does the same for all special points
(`TauCeti.NodalGluing.Marking.equivV_fst_specialPoint`).
-/

public section

namespace TauCeti.NodalGluing

/-- The vertices of the Serre graph of `d` are its components. `serreGraph` is not reducible, so
without this hint the types `(serreGraph d).V` and `ι` do not unify when `simp` checks the type
of a term it matches against a lemma: once `serreGraph_src` or `serreGraph_tgt` has rewritten the
left side of an equation of vertices, `simp` could not close the goal `a = a` that remains, whose
sides have type `ι` while the equation is one in `(serreGraph d).V`. A file that uses the hint in
the statement of a public declaration imports this file publicly. -/
unif_hint serreGraph_V {ι Flag : Type*} {X : ι → Type*} (d : FlagPairData ι Flag X) where
  ⊢ (serreGraph d).V =?= ι

/-- The half-edges of the Serre graph of `d` are the pairs of a node and a side. As with
`serreGraph_V`, without this hint `(serreGraph d).E` and `Flag × Bool` do not unify at reducible
transparency, so a lemma about functions on `(serreGraph d).E`, such as `Pi.zero_apply`, would not
rewrite at a half-edge written as a pair `(f, b)`. -/
unif_hint serreGraph_E {ι Flag : Type*} {X : ι → Type*} (d : FlagPairData ι Flag X) where
  ⊢ (serreGraph d).E =?= Flag × Bool

variable {ι Flag : Type*} {X : ι → Type*} {d : FlagPairData ι Flag X}

/-- The half-edge `p` of the Serre graph ends at the component that carries the other side of its
node. -/
@[simp]
theorem serreGraph_tgt (p : Flag × Bool) : (serreGraph d).tgt p = (flagPoint d (p.1, !p.2)).1 :=
  (rfl)

/-- A half-edge of the Serre graph and its reverse lie over the same node. -/
theorem serreGraph_rev_fst (e : (serreGraph d).E) : ((serreGraph d).rev e).1 = e.1 :=
  (rfl)

variable (d) in
/-- The half-edges of the Serre graph over the nodes of a set `S` form a reversal-closed set. -/
theorem rev_mem_setOf_fst_mem (S : Set Flag) :
    ∀ e ∈ {e : (serreGraph d).E | e.1 ∈ S},
      (serreGraph d).rev e ∈ {e : (serreGraph d).E | e.1 ∈ S} :=
  fun e he ↦ by rwa [Set.mem_ofPred_eq, serreGraph_rev_fst]

/-- The special point of a branch `e` lies on the source of `e` in the Serre graph. -/
theorem Marking.fst_specialPoint_inl {L : Type*} (m : Marking d L) (e : (serreGraph d).E) :
    (m.specialPoint (.inl e)).1 = (serreGraph d).src e :=
  (congrArg Sigma.fst (m.specialPoint_inl e)).trans (serreGraph_src e).symm

/-- Two half-edges of the Serre graph over the same node are equal or reverses of each other. -/
theorem serreGraph_eq_or_eq_rev_of_fst_eq {e e' : (serreGraph d).E} (h : e.1 = e'.1) :
    e = e' ∨ e = (serreGraph d).rev e' := by
  obtain ⟨f, b⟩ := e'
  obtain ⟨g, b'⟩ := e
  obtain rfl : g = f := h
  rw [serreGraph_rev]
  cases b <;> cases b' <;> first | exact .inl rfl | exact .inr rfl

/-- In an acyclic Serre graph, two different half-edges with the same source lie over different
nodes: the only other half-edge over the node of `e'` is its reverse, which starts at the target
of `e'`. -/
theorem fst_ne_fst_of_src_eq (hd : (serreGraph d).IsAcyclic) {e e' : (serreGraph d).E}
    (hne : e ≠ e') (h : (serreGraph d).src e = (serreGraph d).src e') : e.1 ≠ e'.1 := fun hf ↦ by
  rcases serreGraph_eq_or_eq_rev_of_fst_eq hf with h' | h'
  · exact hne h'
  · exact hd.src_ne_tgt e' (by rw [← h, h', SerreGraph.src_rev])

/-- **The first half-edges towards two sides lie over different nodes.** If the Serre graph is
acyclic and `m` lies between `u` and `w`, the first half-edge of the path from `m` to `u` and that
of the path from `m` to `w` lie over different nodes. -/
theorem fst_ne_fst_of_isBetween (hd : (serreGraph d).IsAcyclic) {u m w : ι}
    (hm : (serreGraph d).IsBetween u m w) {e e₂ : (serreGraph d).E}
    (hse : (serreGraph d).src e = m) (he : (serreGraph d).Crosses m u e)
    (hse₂ : (serreGraph d).src e₂ = m) (he₂ : (serreGraph d).Crosses m w e₂) : e.1 ≠ e₂.1 := by
  obtain rfl | hne := eq_or_ne e e₂
  · exact fun _ ↦ (hd.isBetween_iff_not_crosses hse he hm.nonempty_path_right).1 hm he₂
  · exact fst_ne_fst_of_src_eq hd hne (hse.trans hse₂.symm)

/-- The half-edge `(f, false)` of the Serre graph starts at the first component of the node `f`. -/
theorem serreGraph_src_false (f : Flag) : (serreGraph d).src (f, false) = d.fst f := by
  rw [serreGraph_src, fst_flagPoint_false]

/-- The half-edge `(f, true)` of the Serre graph starts at the second component of the node `f`. -/
theorem serreGraph_src_true (f : Flag) : (serreGraph d).src (f, true) = d.snd f := by
  rw [serreGraph_src, fst_flagPoint_true]

/-- The half-edge `(f, false)` of the Serre graph ends at the second component of the node `f`. -/
theorem serreGraph_tgt_false (f : Flag) : (serreGraph d).tgt (f, false) = d.snd f := by
  rw [serreGraph_tgt, Bool.not_false, fst_flagPoint_true]

/-- The half-edge `(f, true)` of the Serre graph ends at the first component of the node `f`. -/
theorem serreGraph_tgt_true (f : Flag) : (serreGraph d).tgt (f, true) = d.fst f := by
  rw [serreGraph_tgt, Bool.not_true, fst_flagPoint_false]

/-- No path to the second component of the node `f` crosses the half-edge `(f, true)`, which starts
there. This is `TauCeti.SerreGraph.not_crosses_src` after `serreGraph_src_true`; it is stated
apart so that `simp` finds it once the ends of the half-edge are written as `d.fst f` and
`d.snd f`. -/
@[simp]
theorem serreGraph_not_crosses_src_true (a : ι) (f : Flag) :
    ¬(serreGraph d).Crosses a (d.snd f) (f, true) := by
  rw [← serreGraph_src_true]
  exact SerreGraph.not_crosses_src _ _

/-- No path from the first component of the node `f` crosses the half-edge `(f, true)`, which ends
there. -/
@[simp]
theorem serreGraph_not_crosses_tgt_true (f : Flag) (b : ι) :
    ¬(serreGraph d).Crosses (d.fst f) b (f, true) := by
  rw [← serreGraph_tgt_true]
  exact SerreGraph.not_crosses_tgt _ _

/-- No path to the first component of the node `f` crosses the half-edge `(f, false)`, which starts
there. -/
@[simp]
theorem serreGraph_not_crosses_src_false (a : ι) (f : Flag) :
    ¬(serreGraph d).Crosses a (d.fst f) (f, false) := by
  rw [← serreGraph_src_false]
  exact SerreGraph.not_crosses_src _ _

/-- No path from the second component of the node `f` crosses the half-edge `(f, false)`, which
ends there. -/
@[simp]
theorem serreGraph_not_crosses_tgt_false (f : Flag) (b : ι) :
    ¬(serreGraph d).Crosses (d.snd f) b (f, false) := by
  rw [← serreGraph_tgt_false]
  exact SerreGraph.not_crosses_tgt _ _

section ConstantFamily

variable {Y : Type*} {d : FlagPairData ι Flag fun _ ↦ Y}

/-- When all components have the same type, the flag point of a half-edge `p` of the Serre graph
that starts at the component `v` is the point of `v` given by its second coordinate. -/
theorem flagPoint_eq_mk_of_serreGraph_src_eq {p : Flag × Bool} {v : ι}
    (h : (serreGraph d).src p = v) : flagPoint d p = ⟨v, (flagPoint d p).2⟩ :=
  Sigma.ext ((serreGraph_src p).symm.trans h) HEq.rfl

/-- When all components have the same type, the point `z` of the component `v` is a flag point
exactly when it is the flag point of a half-edge of the Serre graph that starts at `v`. -/
theorem mk_mem_flagPointSet_iff {v : ι} {z : Y} :
    (⟨v, z⟩ : Σ _ : ι, Y) ∈ flagPointSet d ↔
      ∃ e : (serreGraph d).E, (serreGraph d).src e = v ∧ (flagPoint d e).2 = z := by
  rw [flagPointSet_eq_range]
  refine ⟨fun ⟨e, he⟩ ↦ ⟨e, (serreGraph_src e).trans (congrArg Sigma.fst he),
    congrArg Sigma.snd he⟩, fun ⟨e, hv, hz⟩ ↦ ⟨e, ?_⟩⟩
  rw [flagPoint_eq_mk_of_serreGraph_src_eq hv, hz]

/-- When all components have the same type, the two ends of a half-edge `p` of the Serre graph are
glued: the point of `p` on its source and the point of its reverse on its target have the same
class in the glued curve. -/
theorem mk_src_flagPoint_eq_mk_tgt_flagPoint_rev (p : (serreGraph d).E) :
    Quotient.mk (gluedRelSetoid d)
        (⟨(serreGraph d).src p, (flagPoint d p).2⟩ : Σ _ : ι, Y) =
      Quotient.mk (gluedRelSetoid d)
        ⟨(serreGraph d).tgt p, (flagPoint d ((serreGraph d).rev p)).2⟩ := by
  have h₁ : (⟨(serreGraph d).src p, (flagPoint d p).2⟩ : Σ _ : ι, Y) = flagPoint d p :=
    (flagPoint_eq_mk_of_serreGraph_src_eq rfl).symm
  have h₂ : (⟨(serreGraph d).tgt p, (flagPoint d ((serreGraph d).rev p)).2⟩ : Σ _ : ι, Y) =
      flagPoint d ((serreGraph d).rev p) :=
    (flagPoint_eq_mk_of_serreGraph_src_eq (SerreGraph.src_rev _ p)).symm
  rw [h₁, h₂]
  -- Both flag points lie over the node of `p.1`, as the reverse of `p` is `(p.1, !p.2)`
  -- (`serreGraph_rev`).
  exact (mk_flagPoint d p).trans (mk_flagPoint d (p.1, !p.2)).symm

end ConstantFamily

/-- Equality of the half-edges of the Serre graph is decidable when equality of nodes is. -/
instance [DecidableEq Flag] : DecidableEq (serreGraph d).E :=
  inferInstanceAs (DecidableEq (Flag × Bool))

/-- The Serre graph has finitely many half-edges when there are finitely many nodes. -/
instance [Finite Flag] : Finite (serreGraph d).E :=
  inferInstanceAs (Finite (Flag × Bool))

/-- The Serre graph of flag-pair data depends only on the ends of its nodes: two flag-pair data on
the same components and nodes, with the same first and second ends of each node, have the same
Serre graph, whatever their points. -/
theorem FlagPairData.serreGraph_congr {Y : ι → Type*} {d : FlagPairData ι Flag X}
    {d' : FlagPairData ι Flag Y} (hfst : ∀ f, d.fst f = d'.fst f)
    (hsnd : ∀ f, d.snd f = d'.snd f) : serreGraph d = serreGraph d' := by
  simp only [serreGraph]
  congr 1
  funext ⟨f, b⟩
  cases b
  · rw [fst_flagPoint_false, fst_flagPoint_false, hfst]
  · rw [fst_flagPoint_true, fst_flagPoint_true, hsnd]

/-- Carrying flag-pair data along bijections of the components does not change its Serre graph:
the flag points stay on the same components. -/
theorem FlagPairData.serreGraph_mapComponents {Y : ι → Type*} (d : FlagPairData ι Flag X)
    (e : ∀ i, X i ≃ Y i) : serreGraph (d.mapComponents e) = serreGraph d :=
  serreGraph_congr (fun _ ↦ congrFun (d.fst_mapComponents e) _)
    (fun _ ↦ congrFun (d.snd_mapComponents e) _)

/-! ### The node map of an isomorphism of Serre graphs -/

section NodeMap

variable {ι' Flag' : Type*} {X' : ι' → Type*} {d' : FlagPairData ι' Flag' X'}
  {ι'' Flag'' : Type*} {X'' : ι'' → Type*} {d'' : FlagPairData ι'' Flag'' X''}

/-- An isomorphism of Serre graphs sends two half-edges over the same node to half-edges over the
same node: the two half-edges are equal or reverses of each other, and `φ` commutes with the
reversal. -/
theorem fst_equivE_eq_of_fst_eq (φ : (serreGraph d).Iso (serreGraph d'))
    {p q : (serreGraph d).E} (h : p.1 = q.1) : (φ.equivE p).1 = (φ.equivE q).1 := by
  rcases serreGraph_eq_or_eq_rev_of_fst_eq h with rfl | rfl
  · rfl
  · rw [φ.map_rev, serreGraph_rev_fst]

/-- **The node map of an isomorphism of Serre graphs.** An isomorphism `φ` of the Serre graphs of
two flag-pair data sends the node `f` to the node of the image of either of its half-edges; the
inverse is the same construction for `φ.symm`. -/
def edgeEquivOfSerreGraphIso (φ : (serreGraph d).Iso (serreGraph d')) : Flag ≃ Flag' where
  toFun f := (φ.equivE (f, false)).1
  invFun g := (φ.symm.equivE (g, false)).1
  left_inv f := by
    dsimp only
    rw [fst_equivE_eq_of_fst_eq φ.symm (p := ((φ.equivE (f, false)).1, false))
        (q := φ.equivE (f, false)) rfl,
      SerreGraph.Iso.symm_equivE, Equiv.symm_apply_apply]
  right_inv g := by
    dsimp only
    rw [fst_equivE_eq_of_fst_eq φ (p := ((φ.symm.equivE (g, false)).1, false))
        (q := φ.symm.equivE (g, false)) rfl,
      SerreGraph.Iso.symm_equivE, Equiv.apply_symm_apply]

/-- The node map sends a node `f` to the node of the image of the half-edge `(f, false)`. -/
theorem coe_edgeEquivOfSerreGraphIso (φ : (serreGraph d).Iso (serreGraph d')) :
    ⇑(edgeEquivOfSerreGraphIso φ) = fun f ↦ (φ.equivE (f, false)).1 :=
  (rfl)

/-- An isomorphism of Serre graphs lies over its node map: the image of a half-edge `p` lies over
the image of the node of `p`. -/
@[simp]
theorem fst_equivE (φ : (serreGraph d).Iso (serreGraph d')) (p : (serreGraph d).E) :
    (φ.equivE p).1 = edgeEquivOfSerreGraphIso φ p.1 := by
  rw [coe_edgeEquivOfSerreGraphIso]
  exact fst_equivE_eq_of_fst_eq φ rfl

/-- The node map sends a node to the node of the image of either of its half-edges. -/
theorem edgeEquivOfSerreGraphIso_apply (φ : (serreGraph d).Iso (serreGraph d')) (f : Flag)
    (b : Bool) : edgeEquivOfSerreGraphIso φ f = (φ.equivE (f, b)).1 :=
  (fst_equivE φ (f, b)).symm

/-- The identity of a Serre graph fixes every node. -/
@[simp]
theorem edgeEquivOfSerreGraphIso_refl :
    edgeEquivOfSerreGraphIso (SerreGraph.Iso.refl (serreGraph d)) = Equiv.refl Flag :=
  Equiv.ext fun f ↦ by
    rw [edgeEquivOfSerreGraphIso_apply _ f false, SerreGraph.Iso.refl_equivE, Equiv.refl_apply,
      Equiv.refl_apply]

/-- The node map of a composite is the composite of the node maps. -/
@[simp]
theorem edgeEquivOfSerreGraphIso_trans (φ : (serreGraph d).Iso (serreGraph d'))
    (ψ : (serreGraph d').Iso (serreGraph d'')) :
    edgeEquivOfSerreGraphIso (φ.trans ψ) =
      (edgeEquivOfSerreGraphIso φ).trans (edgeEquivOfSerreGraphIso ψ) :=
  Equiv.ext fun f ↦ by
    rw [edgeEquivOfSerreGraphIso_apply _ f false, SerreGraph.Iso.trans_equivE, Equiv.trans_apply,
      fst_equivE, fst_equivE, Equiv.trans_apply]

/-- The node map of the inverse is the inverse of the node map. -/
@[simp]
theorem edgeEquivOfSerreGraphIso_symm (φ : (serreGraph d).Iso (serreGraph d')) :
    edgeEquivOfSerreGraphIso φ.symm = (edgeEquivOfSerreGraphIso φ).symm :=
  Equiv.ext fun g ↦ (Equiv.eq_symm_apply _).mpr <| by
    rw [← Equiv.trans_apply, ← edgeEquivOfSerreGraphIso_trans, SerreGraph.Iso.symm_trans_self,
      edgeEquivOfSerreGraphIso_refl, Equiv.refl_apply]

/-- The inverse of an isomorphism of Serre graphs lies over the inverse of its node map. -/
@[simp]
theorem fst_equivE_symm (φ : (serreGraph d).Iso (serreGraph d')) (p : (serreGraph d').E) :
    (φ.equivE.symm p).1 = (edgeEquivOfSerreGraphIso φ).symm p.1 := by
  rw [← edgeEquivOfSerreGraphIso_symm, ← fst_equivE, SerreGraph.Iso.symm_equivE]

/-- An isomorphism `φ` of Serre graphs that sends the component of each mark of `m` to the
component of the mark of `m'` with the same label sends the component of each special point of
`m` to the component of the special point of `m'` that `Sum.map φ.equivE id` gives: the image of
the half-edge `p` for the special point of a branch `p`, and the mark of the same label for a
mark. -/
theorem Marking.equivV_fst_specialPoint {L : Type*} (m : Marking d L) (m' : Marking d' L)
    (φ : (serreGraph d).Iso (serreGraph d'))
    (hL : ∀ l, φ.equivV (m.point l).1 = (m'.point l).1) (q : Flag × Bool ⊕ L) :
    φ.equivV (m.specialPoint q).1 = (m'.specialPoint (Sum.map φ.equivE id q)).1 := by
  rcases q with p | l
  · rw [Sum.map_inl, Marking.fst_specialPoint_inl, Marking.fst_specialPoint_inl, φ.map_src]
  · rw [Sum.map_inr, id_eq, Marking.specialPoint_inr, Marking.specialPoint_inr, hL]

end NodeMap

end TauCeti.NodalGluing

end
