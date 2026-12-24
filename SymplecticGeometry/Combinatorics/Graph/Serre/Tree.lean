/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.Between
public import TauCeti.Combinatorics.Graph.Serre.Tree
import TauCeti.Combinatorics.Graph.Serre.Cycle.FiniteBasis

/-!
# Finite trees by counting edges

A connected Serre graph with finitely many darts is a tree exactly when it has one geometric edge
fewer than vertices (`TauCeti.SerreGraph.Connected.isTree_iff_card_geomEdge_add_one`). One
direction is Tau Ceti's `TauCeti.SerreGraph.IsTree.card_geomEdge_add_one`. For the other, Tau
Ceti's count of the darts of an orientation outside a spanning tree,
`TauCeti.SerreGraph.SpanningTree.card_diff_add_card`, shows that a spanning tree has no chord: it
contains every dart, and the graph is acyclic since the spanning tree is.

In a finite tree, the darts that issue from the vertices outside a nonempty convex set `C` number
at most twice those vertices (`TauCeti.SerreGraph.IsTree.card_src_notMem_le`). Fix a vertex `c` of
`C`. Each vertex other than `c` has exactly one dart that leads one step closer to `c`
(`TauCeti.SerreGraph.IsTree.exists_dist_tgt_add_one_eq`). A dart issuing outside `C` is either the
dart of its source that leads closer to `c`, or the reverse of the dart of its target that does;
in the second case its target lies outside `C` too, since `C` is convex.

## Main results

* `TauCeti.SerreGraph.Connected.isTree_of_card_geomEdge_add_one`,
  `TauCeti.SerreGraph.Connected.isTree_iff_card_geomEdge_add_one`: a connected graph with finitely
  many darts is a tree exactly when it has one geometric edge fewer than vertices.
* `TauCeti.SerreGraph.IsTree.card_src_notMem_le`: in a finite tree, the darts that issue from the
  vertices outside a nonempty convex set number at most twice those vertices.

## References

* [R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer
  (2017)][Diestel2017], §1.5, Corollary 1.5.3.
-/

public section

namespace TauCeti.SerreGraph

variable {Γ : SerreGraph}

/-- **A connected graph with one geometric edge fewer than vertices is a tree**, when it has
finitely many darts. -/
theorem Connected.isTree_of_card_geomEdge_add_one [Finite Γ.E] (h : Γ.Connected)
    (hcard : Nat.card Γ.GeomEdge + 1 = Nat.card Γ.V) : Γ.IsTree := by
  obtain ⟨O, hO⟩ := Γ.exists_isOrientation
  obtain ⟨T⟩ := Γ.exists_spanningTree h
  have hc := T.card_diff_add_card hO
  rw [← Nat.card_congr (Equiv.ofBijective _ hO.bijective_toGeomEdge)] at hcard
  -- The spanning tree has no chord, so it contains every dart.
  have hchord : IsEmpty ↥(O \ T.darts) :=
    (Nat.card_eq_zero.1 (by omega)).resolve_right (not_infinite_iff_finite.2 (Set.toFinite _))
  have hall : ∀ e, e ∈ T.darts := fun e ↦ by
    have hO_sub : ∀ e ∈ O, e ∈ T.darts := fun e he ↦ by
      by_contra hT
      exact hchord.false ⟨e, he, hT⟩
    rcases hO.mem_or_rev_mem e with he | he
    · exact hO_sub e he
    · simpa using T.rev_mem _ (hO_sub _ he)
  refine (isTree_iff Γ).2 ⟨h, (isAcyclic_iff Γ).2 fun u p hp ↦ ?_⟩
  exact (Γ.isAcyclic_restrict_iff T.darts T.rev_mem).1 T.isTree.isAcyclic u p hp
    fun e _ ↦ hall e

/-- **A connected graph is a tree exactly when it has one geometric edge fewer than vertices**,
when it has finitely many vertices and darts. -/
theorem Connected.isTree_iff_card_geomEdge_add_one [Finite Γ.V] [Finite Γ.E] (h : Γ.Connected) :
    Γ.IsTree ↔ Nat.card Γ.GeomEdge + 1 = Nat.card Γ.V :=
  ⟨IsTree.card_geomEdge_add_one, h.isTree_of_card_geomEdge_add_one⟩

/-- In a tree, every vertex `v` other than `c` has a dart that leads one step closer to `c`, and
every other dart issuing from `v` leads one step farther from `c`. -/
theorem IsTree.exists_dist_tgt_add_one_eq (h : Γ.IsTree) {c v : Γ.V} (hv : v ≠ c) :
    ∃ g, Γ.src g = v ∧ Γ.dist c (Γ.tgt g) + 1 = Γ.dist c v ∧
      ∀ e, Γ.src e = v → e ≠ g → Γ.dist c (Γ.tgt e) = Γ.dist c v + 1 := by
  obtain ⟨q, hq, -⟩ := h.existsUnique_isReduced c v
  cases q with
  | nil => exact absurd rfl hv
  | cons q g =>
    refine ⟨Γ.rev g.val, by simp [g.property.2], ?_,
      fun e hes her ↦ h.isAcyclic.dist_tgt_eq_succ hq hes her⟩
    have h1 := h.isAcyclic.dist_eq_length hq
    have h2 := dist_le_length q
    have h3 := dist_triangle (h.nonempty_path c (Γ.src g.val)) (h.nonempty_path _ (Γ.tgt g.val))
    have h4 := dist_src_tgt_le_one g.val
    rw [Quiver.Path.length_cons] at h1
    rw [tgt_rev, g.property.1]
    rw [g.property.1, g.property.2] at h3 h4
    omega

/-- **Darts issuing outside a convex set of a finite tree.** In a tree with finitely many
vertices, the darts that issue from the vertices outside a nonempty convex set `C` number at most
twice those vertices. -/
theorem IsTree.card_src_notMem_le [Finite Γ.V] (h : Γ.IsTree) {C : Set Γ.V} (hC : Γ.IsConvex C)
    (hC₀ : C.Nonempty) : Nat.card {e // Γ.src e ∉ C} ≤ 2 * Nat.card {v // v ∉ C} := by
  obtain ⟨c, hc⟩ := hC₀
  have hne {v : Γ.V} (hv : v ∉ C) : v ≠ c := fun h ↦ hv (h ▸ hc)
  -- A dart issuing outside `C` that does not lead closer to `c` leads farther, and its target
  -- lies outside `C`.
  have hfar {e : Γ.E} (he : Γ.src e ∉ C)
      (hd : Γ.dist c (Γ.tgt e) + 1 ≠ Γ.dist c (Γ.src e)) :
      Γ.dist c (Γ.tgt e) = Γ.dist c (Γ.src e) + 1 ∧ Γ.tgt e ∉ C := by
    obtain ⟨g, hg, hgd, hother⟩ := h.exists_dist_tgt_add_one_eq (hne he)
    have hd' := hother e rfl fun heg ↦ hd (by rw [heg, ← hg] at *; exact hgd)
    refine ⟨hd', fun ht ↦ he (hC.mem_of_isBetween hc ht (isBetween_iff.2 ⟨h.nonempty_path _ _,
      h.nonempty_path _ _, ?_⟩))⟩
    have h3 := dist_triangle (h.nonempty_path c (Γ.src e)) (h.nonempty_path _ (Γ.tgt e))
    have h4 := dist_src_tgt_le_one e
    omega
  -- Two darts issuing from the same vertex outside `C` that both lead closer to `c` are equal.
  have huniq {e e' : Γ.E} (he : Γ.src e ∉ C) (hs : Γ.src e' = Γ.src e)
      (hd : Γ.dist c (Γ.tgt e) + 1 = Γ.dist c (Γ.src e))
      (hd' : Γ.dist c (Γ.tgt e') + 1 = Γ.dist c (Γ.src e')) : e' = e := by
    obtain ⟨g, -, -, hother⟩ := h.exists_dist_tgt_add_one_eq (hne he)
    have h1 : e = g := by
      by_contra heg
      have := hother e rfl heg
      omega
    by_contra heg
    have := hother e' hs (h1 ▸ heg)
    rw [hs] at hd'
    omega
  classical
  let F : {e // Γ.src e ∉ C} → {v // v ∉ C} × Bool := fun e ↦
    if hd : Γ.dist c (Γ.tgt e.val) + 1 = Γ.dist c (Γ.src e.val) then (⟨_, e.property⟩, true)
    else (⟨_, (hfar e.property hd).2⟩, false)
  have hF : Function.Injective F := by
    rintro ⟨e, he⟩ ⟨e', he'⟩ hee
    simp only [F] at hee
    split_ifs at hee with hd hd' hd' <;>
      simp only [Prod.mk.injEq, Subtype.mk.injEq, reduceCtorEq, and_false, and_true] at hee
    · exact Subtype.ext (huniq (e := e') (e' := e) he' hee hd' hd)
    · -- The reversed darts issue from the common target and both lead closer to `c`.
      have h1 := hfar he hd
      have h2 := hfar he' hd'
      refine Subtype.ext (Γ.rev_injective (huniq (e := Γ.rev e) (e' := Γ.rev e')
        (by rw [src_rev]; exact h1.2) (by rw [src_rev, src_rev, hee])
        (by rw [tgt_rev, src_rev]; omega) (by rw [tgt_rev, src_rev]; omega))).symm
  have := Nat.card_le_card_of_injective F hF
  rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm] at this

end TauCeti.SerreGraph

end
