/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.Subdivide
public import TauCeti.Combinatorics.Graph.Serre.Tree
import SymplecticGeometry.Combinatorics.Graph.Serre.Path
import TauCeti.Combinatorics.Graph.Serre.Collapse

/-!
# Subdivisions of forests and trees

Subdividing an edge of a Serre graph `Γ` (Tau Ceti's `TauCeti.SerreGraph.subdivide`) gives an
acyclic graph exactly when `Γ` is acyclic, and a tree exactly when `Γ` is a tree. No finiteness is
assumed.

If the subdivision is acyclic, so is its collapse along one of the two halves of the subdivided
edge (Tau Ceti's `TauCeti.SerreGraph.IsAcyclic.collapse`), and `Γ` maps to that collapse by a
morphism that is injective on darts, so `Γ` is acyclic (`TauCeti.SerreGraph.IsAcyclic.comap`).
Conversely, if `Γ` is acyclic, every dart `x` of the subdivision separates its ends: collapsing
the half of the subdivided edge that does not contain `x` maps the subdivision onto `Γ`, sending
`x` and its reverse, and no other dart, to a dart of `Γ` and its reverse, so
`TauCeti.SerreGraph.Path.mem_or_rev_mem_darts_of_filterMap` applies.

## Main results

* `TauCeti.SerreGraph.isAcyclic_subdivide_iff`: a subdivision is acyclic exactly when the graph is.
* `TauCeti.SerreGraph.isTree_subdivide_iff`: a subdivision is a tree exactly when the graph is.
* `TauCeti.SerreGraph.IsTree.subdivide`: subdividing an edge of a tree gives a tree.

## References

* J.-P. Serre, *Trees*, Chapter I, §2, for graphs, trees and their edges.
* J. Gallier, D. Xu, *A Guide to the Classification Theorem for Compact Surfaces*, Springer, 2013,
  Chapter 6, Definition 6.3, operation (P1), for subdividing an edge.
-/

public section

namespace TauCeti.SerreGraph

variable {Γ : SerreGraph} [DecidableEq Γ.E] (a : Γ.E)

/-! ### From the graph to its subdivision -/

/-- The projection of the subdivision onto `Γ` that collapses the half of the subdivided edge at
the source of `a` (for `c = false`) or at its target (for `c = true`): a collapsed dart goes to
`none`, and any other dart to the dart of `Γ` on which it lies. -/
private def subdivideProj (c : Bool) (y : (Γ.subdivide a).E) : Option Γ.E :=
  if y = .inl (cond c (Γ.rev a) a) ∨ y = .inr c then none else some (Γ.subdivideOrigin a y)

/-- The new vertex goes to the end of `a` onto which the half is collapsed. -/
private def subdivideProjV (c : Bool) (v : (Γ.subdivide a).V) : Γ.V :=
  v.getD (cond c (Γ.tgt a) (Γ.src a))

/-- The target of the initial half of a dart: the new vertex for `a` and its reverse, and the
target of the dart otherwise. -/
private theorem subdivide_tgt_inl (e : Γ.E) :
    (Γ.subdivide a).tgt (.inl e) = if e = a ∨ e = Γ.rev a then none else some (Γ.tgt e) := by
  split_ifs with h
  · exact subdivide_tgt_inl_of_eq_or_eq a h
  · rw [not_or] at h
    exact subdivide_tgt_inl_of_ne h.1 h.2

private theorem subdivideProj_spec (c : Bool) (y : (Γ.subdivide a).E) (e : Γ.E)
    (h : subdivideProj a c y = some e) :
    Γ.src e = subdivideProjV a c ((Γ.subdivide a).src y) ∧
      Γ.tgt e = subdivideProjV a c ((Γ.subdivide a).tgt y) := by
  simp only [subdivideProj] at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  obtain f | b | b := y <;> cases c <;>
    simp only [subdivide_tgt_inl, subdivideProjV, subdivideOrigin_inl, subdivideOrigin_inr,
      subdivide_tgt_inr_true, subdivide_tgt_inr_false,
      Option.getD_some, Bool.cond_true, Bool.cond_false] at hc ⊢ <;>
    (try split_ifs) <;> simp_all

private theorem subdivideProj_none (c : Bool) (y : (Γ.subdivide a).E)
    (h : subdivideProj a c y = none) :
    subdivideProjV a c ((Γ.subdivide a).src y) = subdivideProjV a c ((Γ.subdivide a).tgt y) := by
  obtain f | b | b := y <;> cases c <;>
    simp only [subdivideProj, ite_eq_left_iff, reduceCtorEq, imp_false, not_not] at h <;>
    rcases h with h | h <;> simp_all [subdivideProjV]

private theorem subdivideProj_injective (c : Bool) {y z : (Γ.subdivide a).E} {e : Γ.E}
    (hy : subdivideProj a c y = some e) (hz : subdivideProj a c z = some e) : y = z := by
  obtain f | b | b := y <;> obtain f' | b' | b' := z <;> cases c <;>
    simp only [subdivideProj, Option.ite_none_left_eq_some, not_or, Option.some.injEq] at hy hz <;>
    simp_all

private theorem subdivideProj_subdivideRev (c : Bool) (y : (Γ.subdivide a).E) :
    subdivideProj a c (Γ.subdivideRev a y) = (subdivideProj a c y).map Γ.rev := by
  have hne : ∀ e, e ≠ Γ.rev e := fun e h => Γ.rev_ne e h.symm
  obtain f | b | b := y
  · by_cases hf : f = a
    · subst hf
      cases c <;> simp [subdivideProj, hne]
    · by_cases hf' : f = Γ.rev a
      · subst hf'
        cases c <;> simp [subdivideProj, Γ.rev_ne]
      · have : Γ.rev f ≠ Γ.rev a := Γ.rev_injective.ne hf
        have : Γ.rev f ≠ a := fun h => hf' (by rw [← h, Γ.rev_rev])
        cases c <;> simp_all [subdivideProj, subdivideRev_inl_of_ne hf hf']
  all_goals cases c <;> simp [subdivideProj, Γ.rev_ne, hne]

/-- Subdividing an edge of an acyclic graph gives an acyclic graph. -/
theorem IsAcyclic.subdivide (h : Γ.IsAcyclic) : (Γ.subdivide a).IsAcyclic := by
  refine ((Γ.subdivide a).isAcyclic_iff_forall_mem_or_rev_mem_darts).2 fun x q => ?_
  -- Collapse the half of the subdivided edge that does not contain `x`.
  obtain ⟨c, hx⟩ : ∃ c, subdivideProj a c x = some (Γ.subdivideOrigin a x) := by
    obtain f | b | b := x
    · by_cases hf : f = a
      · exact ⟨true, by simp [subdivideProj, hf, (Γ.rev_ne a).symm]⟩
      · exact ⟨false, by simp [subdivideProj, hf]⟩
    · exact ⟨true, by simp [subdivideProj]⟩
    · exact ⟨false, by simp [subdivideProj]⟩
  refine Path.mem_or_rev_mem_darts_of_filterMap (subdivideProjV a c) (subdivideProj a c)
    (subdivideProj_spec a c) (subdivideProj_none a c) h hx
    (fun y hy => subdivideProj_injective a c hy hx) (fun y hy => ?_) q
  refine subdivideProj_injective a c hy ?_
  rw [subdivide_rev, subdivideProj_subdivideRev, hx, Option.map_some]

/-! ### From the subdivision to the graph -/

/-- The half of the subdivided edge at the source of `a`, a reversal-closed set of darts. -/
private def subdivideHalf : Set (Γ.subdivide a).E := {.inl a, .inr false}

private theorem subdivideHalf_rev :
    ∀ y ∈ subdivideHalf a, (Γ.subdivide a).rev y ∈ subdivideHalf a := by
  rintro y (rfl | rfl) <;> simp [subdivideHalf]

/-- The dart of the subdivision, outside the collapsed half, that keeps the name of a dart of `Γ`:
the half of the subdivided edge at the target of `a` for `a`, and the initial half otherwise. -/
private def subdivideCollapseDart (e : Γ.E) :
    ((Γ.subdivide a).collapse (subdivideHalf a) (subdivideHalf_rev a)).E :=
  ⟨if e = a then .inr true else .inl e, by split_ifs with h <;> simp [subdivideHalf, h]⟩

/-- The morphism from `Γ` to the collapse of its subdivision along the half of the subdivided edge
at the source of `a`. -/
private def subdivideCollapseHom :
    Γ.Hom ((Γ.subdivide a).collapse (subdivideHalf a) (subdivideHalf_rev a)) where
  mapV v := collapseVertex _ _ _ (some v)
  mapE := subdivideCollapseDart a
  map_src e := by
    rw [collapse_src]
    unfold subdivideCollapseDart
    split_ifs with h
    · subst h
      exact (collapseVertex_src_eq_tgt (subdivideHalf_rev e) (Or.inr rfl)).trans (by simp)
    · rfl
  map_rev e := by
    refine Subtype.ext ?_
    rw [collapse_rev_val, subdivide_rev]
    unfold subdivideCollapseDart
    by_cases h : e = a
    · simp [h, Γ.rev_ne]
    · by_cases h' : e = Γ.rev a
      · simp [h', Γ.rev_ne]
      · have : Γ.rev e ≠ a := fun hr => h' (by rw [← hr, Γ.rev_rev])
        simp [h, this, subdivideRev_inl_of_ne h h']

private theorem subdivideCollapseDart_injective :
    Function.Injective (subdivideCollapseDart a) := fun e f hef => by
  have := congrArg Subtype.val hef
  unfold subdivideCollapseDart at this
  by_cases he : e = a <;> by_cases hf : f = a <;> simp_all

/-- If the subdivision of an edge of a graph is acyclic, so is the graph. -/
private theorem isAcyclic_of_isAcyclic_subdivide (h : (Γ.subdivide a).IsAcyclic) :
    Γ.IsAcyclic :=
  IsAcyclic.comap (subdivideCollapseHom a)
    (fun _ _ _ hef => subdivideCollapseDart_injective a hef) (h.collapse _ _)

/-! ### Forests and trees -/

/-- A graph is acyclic exactly when the graph obtained by subdividing one of its edges is. -/
@[simp] theorem isAcyclic_subdivide_iff : (Γ.subdivide a).IsAcyclic ↔ Γ.IsAcyclic :=
  ⟨isAcyclic_of_isAcyclic_subdivide a, fun h => h.subdivide a⟩

/-- A graph is a tree exactly when the graph obtained by subdividing one of its edges is. -/
@[simp] theorem isTree_subdivide_iff : (Γ.subdivide a).IsTree ↔ Γ.IsTree := by
  rw [isTree_iff, isTree_iff, connected_subdivide_iff, isAcyclic_subdivide_iff]

/-- **Subdividing an edge of a tree gives a tree.** -/
theorem IsTree.subdivide (h : Γ.IsTree) : (Γ.subdivide a).IsTree :=
  (isTree_subdivide_iff a).2 h

end TauCeti.SerreGraph

end
