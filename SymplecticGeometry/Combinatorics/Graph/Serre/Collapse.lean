/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.Between
public import TauCeti.Combinatorics.Graph.Serre.Collapse
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.Logic.Equiv.Basic

/-!
# Crossings in a collapse of a Serre graph

Let `S` be a reversal-closed set of darts of a Serre graph `Γ`. A path of `Γ` gives a path of the
collapse `Γ.collapse S hS` between the images of its ends, by dropping its darts in `S`; and a path
of the collapse lifts to a path of `Γ` between any two vertices over its ends, by inserting paths of
darts in `S` between its darts.

The first construction (`TauCeti.SerreGraph.exists_collapse_path_forall_mem_darts`) adapts the
proof of Tau Ceti's `TauCeti.SerreGraph.nonempty_collapse_path`, keeping track of the darts it
uses. The second (`TauCeti.SerreGraph.exists_path_forall_mem_darts_of_collapse`) adapts the lift
of paths in the proof of Tau Ceti's `TauCeti.SerreGraph.IsAcyclic.collapse`, which is the private
lemma `exists_isReduced_path_of_collapse` of Tau Ceti's file.

If every collapsed dart with source in a vertex set `R` has its target in `R`, the collapse never
merges a vertex of `R` with one outside `R` (`TauCeti.SerreGraph.collapseVertex_preimage_image`),
by Tau Ceti's `TauCeti.SerreGraph.Path.mem_iff_mem_of_forall_mem_darts`.

In a forest, a dart is crossed between two joined vertices exactly when every path between them
passes through it (`TauCeti.SerreGraph.IsAcyclic.crosses_iff_forall_mem_darts`), and the collapse
is again a forest (Tau Ceti's `TauCeti.SerreGraph.IsAcyclic.collapse`). Carrying paths back and
forth through these two constructions shows that collapsing darts of a forest does not change
which of the other darts are crossed between two vertices
(`TauCeti.SerreGraph.IsAcyclic.crosses_collapse_iff`). In a tree, two vertices have the same
image in the collapse exactly when every dart crossed between them is collapsed
(`TauCeti.SerreGraph.IsTree.collapseVertex_eq_iff_forall_crosses`). A class lies between the
classes of two vertices exactly when one of its vertices lies between them
(`TauCeti.SerreGraph.IsAcyclic.isBetween_collapse_iff`): the path between the classes leaves each
class before the last by a dart crossed between the two vertices, and the preimage of the convex
set of classes between them is convex (Tau Ceti's
`TauCeti.SerreGraph.IsAcyclic.isConvex_collapseVertex_preimage`). Counting the crossed darts with
Tau Ceti's `TauCeti.SerreGraph.IsAcyclic.natCard_crosses` gives the distance between two classes
(`TauCeti.SerreGraph.IsAcyclic.dist_collapse`).

An isomorphism `φ : Γ.Iso Δ` that maps the collapsed darts `S` of `Γ` exactly onto the collapsed
darts `T` of `Δ` induces an isomorphism of the collapses (`TauCeti.SerreGraph.Iso.collapse`). This
is Tau Ceti's `TauCeti.SerreGraph.Aut.collapse` for two graphs, and its proof follows that one,
with the descent `TauCeti.SerreGraph.collapseLift` in both directions in place of
`Quotient.congr`. Likewise `TauCeti.SerreGraph.Iso.collapse_refl` and
`TauCeti.SerreGraph.Iso.collapse_trans` adapt Tau Ceti's `TauCeti.SerreGraph.Aut.collapse_one`
and `TauCeti.SerreGraph.Aut.collapse_mul` to two graphs, with the same proofs.

## Main definitions

* `TauCeti.SerreGraph.Iso.collapse`: the isomorphism of collapses induced by an isomorphism of
  Serre graphs that maps the collapsed darts onto the collapsed darts.

## Main results

* `TauCeti.SerreGraph.collapseVertex_preimage_image`: a vertex set that the collapsed darts keep is
  a union of fibres of the collapse.
* `TauCeti.SerreGraph.exists_collapse_path_forall_mem_darts`: a path of `Γ` gives a path of the
  collapse through some of its darts.
* `TauCeti.SerreGraph.exists_path_forall_mem_darts_of_collapse`: a path of the collapse lifts to a
  path of `Γ` whose darts are collapsed or darts of the given path.
* `TauCeti.SerreGraph.IsAcyclic.crosses_collapse_iff`: in a forest, a dart that is not collapsed is
  crossed between the images of two vertices in the collapse exactly when it is crossed between
  the two vertices.
* `TauCeti.SerreGraph.IsTree.collapseVertex_eq_iff_forall_crosses`: in a tree, the vertices with
  the same image in the collapse.
* `TauCeti.SerreGraph.IsAcyclic.isBetween_collapse_iff`: in a forest, the image of a vertex lies
  between the images of two vertices exactly when a vertex over it lies between them.
* `TauCeti.SerreGraph.IsAcyclic.dist_collapse`: in a forest, the distance between the images of
  two vertices is the number of darts crossed between them that are not collapsed.

## References

* J.-P. Serre, *Trees*, Chapter I, §2.
* V. Guirardel and G. Levitt, *JSJ decompositions of groups*, Astérisque 395 (2017), §1.4.1, for
  collapse maps.
-/

public section

namespace TauCeti.SerreGraph

variable {Γ : SerreGraph} {S : Set Γ.E} (hS : ∀ e ∈ S, Γ.rev e ∈ S)

/-- A path of `Γ` gives a path of the collapse between the images of its ends, all of whose darts
are darts of the given path. -/
theorem exists_collapse_path_forall_mem_darts {a b : Γ.V} (p : Γ.Path a b) :
    ∃ P : (Γ.collapse S hS).Path (Γ.collapseVertex S hS a) (Γ.collapseVertex S hS b),
      ∀ e ∈ Path.darts _ P, e.val ∈ Path.darts Γ p := by
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | @cons b c p e ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨e, rfl, rfl⟩ := e
    by_cases he : e ∈ S
    · exact ⟨P.cast rfl (collapseVertex_src_eq_tgt hS he), fun f hf ↦ by
        rw [Path.darts_cast] at hf
        simpa using .inl (hP f hf)⟩
    · refine ⟨P.cons ⟨⟨e, he⟩, collapse_src .., collapse_tgt ..⟩, fun f hf ↦ ?_⟩
      rw [Path.darts_cons, List.mem_append, List.mem_singleton] at hf
      rcases hf with hf | rfl
      · simpa using .inl (hP f hf)
      · simp

/-- A path of the collapse lifts to a path of `Γ` between any two vertices over its ends, each of
whose darts is collapsed or is a dart of the given path. -/
theorem exists_path_forall_mem_darts_of_collapse {a b : Γ.V}
    (P : (Γ.collapse S hS).Path (Γ.collapseVertex S hS a) (Γ.collapseVertex S hS b)) :
    ∃ p : Γ.Path a b, ∀ e ∈ Path.darts Γ p, e ∈ S ∨ ∃ f ∈ Path.darts _ P, f.val = e := by
  suffices h : ∀ {y} (P : (Γ.collapse S hS).Path (Γ.collapseVertex S hS a) y) (b : Γ.V),
      Γ.collapseVertex S hS b = y →
        ∃ p : Γ.Path a b, ∀ e ∈ Path.darts Γ p, e ∈ S ∨ ∃ f ∈ Path.darts _ P, f.val = e from
    h P b rfl
  intro y P
  induction P with
  | nil =>
    intro b hb
    obtain ⟨p, hp⟩ := (collapseVertex_eq_iff hS).1 hb.symm
    exact ⟨p, fun e he ↦ .inl (hp e he)⟩
  | @cons y' y P g ih =>
    intro b hb
    obtain ⟨g, hg₁, hg₂⟩ := g
    rw [collapse_src] at hg₁
    rw [collapse_tgt] at hg₂
    obtain ⟨p, hp⟩ := ih (Γ.src g.val) hg₁
    obtain ⟨q, hq⟩ := (collapseVertex_eq_iff hS).1 (hg₂.trans hb.symm)
    refine ⟨(p.cons (Γ.dart g.val)).comp q, fun e he ↦ ?_⟩
    simp only [Path.darts_comp, Path.darts_cons, dart_val, List.mem_append,
      List.mem_singleton] at he
    rcases he with (he | rfl) | he
    · exact (hp e he).imp_right fun ⟨f, hf, hfe⟩ ↦ ⟨f, by simp [hf], hfe⟩
    · exact .inr ⟨g, by simp, rfl⟩
    · exact .inl (hq e he)

variable {hS} in
/-- **A collapse keeps a vertex set that its darts keep.** If every collapsed dart with source in
`R` has its target in `R`, a vertex lies in `R` exactly when its image in the collapse is the image
of a vertex of `R`. -/
theorem collapseVertex_preimage_image {R : Set Γ.V} (hR : ∀ e ∈ S, Γ.src e ∈ R → Γ.tgt e ∈ R) :
    Γ.collapseVertex S hS ⁻¹' (Γ.collapseVertex S hS '' R) = R := by
  refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
  rintro a ⟨b, hb, h⟩
  obtain ⟨p, hp⟩ := (collapseVertex_eq_iff hS).1 h
  exact (Path.mem_iff_mem_of_forall_mem_darts Γ hS hR p hp).1 hb

variable {hS} in
/-- **Collapsing darts of a forest keeps the crossings of the other darts.** In an acyclic graph, a
dart that is not collapsed is crossed from the image of `a` to the image of `b` in the collapse
exactly when it is crossed from `a` to `b`. -/
theorem IsAcyclic.crosses_collapse_iff (h : Γ.IsAcyclic) {a b : Γ.V}
    {e : (Γ.collapse S hS).E} :
    (Γ.collapse S hS).Crosses (Γ.collapseVertex S hS a) (Γ.collapseVertex S hS b) e ↔
      Γ.Crosses a b e.val := by
  have hC := h.collapse S hS
  constructor
  · intro he
    obtain ⟨P⟩ := he.isBetween_src.nonempty_path
    obtain ⟨p, -⟩ := exists_path_forall_mem_darts_of_collapse hS P
    refine (h.crosses_iff_forall_mem_darts ⟨p⟩).2 fun p ↦ ?_
    obtain ⟨Q, hQ⟩ := exists_collapse_path_forall_mem_darts hS p
    exact hQ e ((hC.crosses_iff_forall_mem_darts ⟨Q⟩).1 he Q)
  · intro he
    obtain ⟨p⟩ := he.isBetween_src.nonempty_path
    obtain ⟨P, -⟩ := exists_collapse_path_forall_mem_darts hS p
    refine (hC.crosses_iff_forall_mem_darts ⟨P⟩).2 fun P ↦ ?_
    obtain ⟨q, hq⟩ := exists_path_forall_mem_darts_of_collapse hS P
    rcases hq e.val ((h.crosses_iff_forall_mem_darts ⟨q⟩).1 he q) with h' | ⟨f, hf, hfe⟩
    · exact absurd h' e.property
    · rwa [← Subtype.ext hfe]

variable {hS} in
/-- **Betweenness in the collapse of a forest.** In an acyclic graph, the image of `x` in the
collapse lies between the images of `a` and `b` exactly when some vertex with the same image as
`x` lies between `a` and `b`. -/
theorem IsAcyclic.isBetween_collapse_iff (h : Γ.IsAcyclic) {a x b : Γ.V} :
    (Γ.collapse S hS).IsBetween (Γ.collapseVertex S hS a) (Γ.collapseVertex S hS x)
        (Γ.collapseVertex S hS b) ↔
      ∃ x', Γ.collapseVertex S hS x' = Γ.collapseVertex S hS x ∧ Γ.IsBetween a x' b := by
  constructor
  · intro hx
    rcases eq_or_ne (Γ.collapseVertex S hS x) (Γ.collapseVertex S hS b) with hxb | hxb
    · -- A path between the images lifts to a path between `a` and `b`.
      obtain ⟨p, -⟩ := exists_path_forall_mem_darts_of_collapse hS hx.nonempty_path.some
      exact ⟨b, hxb.symm, isBetween_right ⟨p⟩⟩
    -- The dart of the collapse out of the class of `x` toward `b` is crossed from `a` to `b`.
    obtain ⟨e, he, hs⟩ := exists_crosses_of_isBetween hx hxb
    exact ⟨Γ.src e.val, (collapse_src _ S hS e).symm.trans hs,
      (h.crosses_collapse_iff.1 he).isBetween_src⟩
  · rintro ⟨x', hx', hx⟩
    -- The preimage of the convex set of vertices between the images of `a` and `b` is convex.
    rw [← hx']
    obtain ⟨p⟩ := hx.nonempty_path
    exact (h.collapse S hS).isBetween_of_isConvex_preimage
      (fun _ hC ↦ h.isConvex_collapseVertex_preimage hS hC) (nonempty_collapse_path S hS p) hx

variable {hS} in
/-- **The fibres of the collapse of a tree.** In a tree, two vertices have the same image in the
collapse exactly when every dart crossed between them is collapsed. -/
theorem IsTree.collapseVertex_eq_iff_forall_crosses (h : Γ.IsTree) {a b : Γ.V} :
    Γ.collapseVertex S hS a = Γ.collapseVertex S hS b ↔ ∀ e, Γ.Crosses a b e → e ∈ S := by
  obtain ⟨p⟩ := h.nonempty_path a b
  have hred := Path.isReduced_reduce _ p
  simp only [h.isAcyclic.crosses_iff_mem_darts hred]
  exact ⟨fun h' _ he ↦ h.isAcyclic.mem_of_collapseVertex_eq _ h' hred he,
    fun h' ↦ (collapseVertex_eq_iff hS).2 ⟨_, h'⟩⟩

variable {hS} in
/-- **Distances in the collapse of a forest.** In an acyclic graph, the distance in the collapse
between the images of `a` and `b` is the number of darts crossed from `a` to `b` that are not
collapsed. -/
theorem IsAcyclic.dist_collapse (h : Γ.IsAcyclic) (a b : Γ.V) :
    (Γ.collapse S hS).dist (Γ.collapseVertex S hS a) (Γ.collapseVertex S hS b) =
      {e | Γ.Crosses a b e ∧ e ∉ S}.ncard := by
  rw [← (h.collapse S hS).natCard_crosses, ← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun e := ⟨e.val.val, h.crosses_collapse_iff.1 e.property, e.val.property⟩
      invFun e := ⟨⟨e.val, e.property.2⟩, h.crosses_collapse_iff.2 e.property.1⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-! ### Isomorphisms of collapses -/

namespace Iso

variable {Δ : SerreGraph} {T : Set Δ.E} (hT : ∀ e ∈ T, Δ.rev e ∈ T)

/-- **The isomorphism of collapses induced by an isomorphism of Serre graphs.** An isomorphism
`φ : Γ.Iso Δ` that maps the darts of `S` exactly onto the darts of `T` induces an isomorphism of
the collapses, which sends the class of a vertex `a` to the class of `φ.equivV a` and acts on the
remaining darts as `φ.equivE`. -/
def collapse (φ : Γ.Iso Δ) (hφ : ∀ e, φ.equivE e ∈ T ↔ e ∈ S) :
    (Γ.collapse S hS).Iso (Δ.collapse T hT) where
  equivV :=
    { toFun := collapseLift hS (fun a ↦ Δ.collapseVertex T hT (φ.equivV a)) fun e he ↦ by
        rw [← φ.map_src, ← φ.map_tgt]
        exact collapseVertex_src_eq_tgt hT ((hφ e).2 he)
      invFun := collapseLift hT (fun b ↦ Γ.collapseVertex S hS (φ.equivV.symm b)) fun e he ↦ by
        rw [← φ.src_equivE_symm, ← φ.tgt_equivE_symm]
        exact collapseVertex_src_eq_tgt hS ((hφ _).1 (by rwa [Equiv.apply_symm_apply]))
      left_inv x := by
        obtain ⟨a, rfl⟩ := Γ.collapseVertex_surjective S hS x
        simp only [collapseLift_collapseVertex, Equiv.symm_apply_apply]
      right_inv y := by
        obtain ⟨b, rfl⟩ := Δ.collapseVertex_surjective T hT y
        simp only [collapseLift_collapseVertex, Equiv.apply_symm_apply] }
  equivE := φ.equivE.subtypeEquiv fun e ↦ not_congr (hφ e).symm
  map_src e := by
    simp only [collapse_src, Equiv.coe_fn_mk, collapseLift_collapseVertex]
    exact congrArg (Δ.collapseVertex T hT) (φ.map_src e.val)
  map_rev e := Subtype.ext (φ.map_rev e.val)

/-- The induced isomorphism of collapses sends the class of `a` to the class of `φ.equivV a`. -/
@[simp]
theorem collapse_equivV_collapseVertex (φ : Γ.Iso Δ) (hφ : ∀ e, φ.equivE e ∈ T ↔ e ∈ S)
    (a : Γ.V) :
    (φ.collapse hS hT hφ).equivV (Γ.collapseVertex S hS a) = Δ.collapseVertex T hT (φ.equivV a) :=
  collapseLift_collapseVertex hS _ _ a

/-- The inverse of the induced isomorphism of collapses sends the class of `b` to the class of
`φ.equivV.symm b`. -/
@[simp]
theorem collapse_equivV_symm_collapseVertex (φ : Γ.Iso Δ) (hφ : ∀ e, φ.equivE e ∈ T ↔ e ∈ S)
    (b : Δ.V) :
    (φ.collapse hS hT hφ).equivV.symm (Δ.collapseVertex T hT b) =
      Γ.collapseVertex S hS (φ.equivV.symm b) :=
  (Equiv.symm_apply_comm_of_apply_comm _ _ (by simp) b).symm

/-- The induced isomorphism of collapses acts on the remaining darts as `φ.equivE`. -/
@[simp]
theorem collapse_equivE_val (φ : Γ.Iso Δ) (hφ : ∀ e, φ.equivE e ∈ T ↔ e ∈ S)
    (e : (Γ.collapse S hS).E) : ((φ.collapse hS hT hφ).equivE e).val = φ.equivE e.val :=
  (rfl)

/-- The inverse of the induced isomorphism of collapses is induced by the inverse isomorphism. -/
theorem collapse_symm (φ : Γ.Iso Δ) (hφ : ∀ e, φ.equivE e ∈ T ↔ e ∈ S) :
    (φ.collapse hS hT hφ).symm =
      φ.symm.collapse hT hS fun e ↦ by rw [← hφ, symm_equivE, Equiv.apply_symm_apply] := by
  refine Iso.ext (fun x ↦ ?_) fun e ↦ ?_
  · obtain ⟨b, rfl⟩ := Δ.collapseVertex_surjective T hT x
    rw [symm_equivV, collapse_equivV_symm_collapseVertex, collapse_equivV_collapseVertex,
      symm_equivV]
  · rw [symm_equivE, Equiv.symm_apply_eq]
    exact Subtype.ext (by
      rw [collapse_equivE_val, collapse_equivE_val, symm_equivE, Equiv.apply_symm_apply])

/-- The identity isomorphism induces the identity isomorphism of the collapse. -/
@[simp]
theorem collapse_refl (h : ∀ e, (Iso.refl Γ).equivE e ∈ S ↔ e ∈ S) :
    (Iso.refl Γ).collapse hS hS h = Iso.refl _ := by
  refine Iso.ext (fun x ↦ ?_) fun e ↦ Subtype.ext ?_
  · obtain ⟨a, rfl⟩ := Γ.collapseVertex_surjective S hS x
    rw [collapse_equivV_collapseVertex, refl_equivV, refl_equivV, Equiv.refl_apply,
      Equiv.refl_apply]
  · rw [collapse_equivE_val, refl_equivE, refl_equivE, Equiv.refl_apply, Equiv.refl_apply]

/-- The isomorphism of collapses induced by a composite is the composite of the induced
isomorphisms. -/
theorem collapse_trans {Θ : SerreGraph} {U : Set Θ.E} (hU : ∀ e ∈ U, Θ.rev e ∈ U) (φ : Γ.Iso Δ)
    (ψ : Δ.Iso Θ) (hφ : ∀ e, φ.equivE e ∈ T ↔ e ∈ S) (hψ : ∀ e, ψ.equivE e ∈ U ↔ e ∈ T)
    (h : ∀ e, (φ.trans ψ).equivE e ∈ U ↔ e ∈ S) :
    (φ.trans ψ).collapse hS hU h = (φ.collapse hS hT hφ).trans (ψ.collapse hT hU hψ) := by
  refine Iso.ext (fun x ↦ ?_) fun e ↦ Subtype.ext ?_
  · obtain ⟨a, rfl⟩ := Γ.collapseVertex_surjective S hS x
    rw [trans_equivV, Equiv.trans_apply, collapse_equivV_collapseVertex,
      collapse_equivV_collapseVertex, collapse_equivV_collapseVertex, trans_equivV,
      Equiv.trans_apply]
  · rw [trans_equivE, Equiv.trans_apply, collapse_equivE_val, collapse_equivE_val,
      collapse_equivE_val, trans_equivE, Equiv.trans_apply]

end Iso

end TauCeti.SerreGraph

end
