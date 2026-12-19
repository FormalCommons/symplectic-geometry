/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.Tree

/-!
# Paths under maps that collapse some darts

A map from a Serre graph `Γ` to a Serre graph `Δ` that sends each vertex to a vertex, and each dart
either to a dart with the image ends or, when its two ends have the same image, to nothing, sends a
path of `Γ` to a path of `Δ`: the path of the darts that are not collapsed, in their order
(`TauCeti.SerreGraph.Path.exists_darts_eq_filterMap`). So a dart of `Γ` that is the only dart sent
to a dart `e'` of an acyclic graph `Δ`, and whose reverse is the only dart sent to the reverse of
`e'`, separates its ends: every path between them passes through it or its reverse
(`TauCeti.SerreGraph.Path.mem_or_rev_mem_darts_of_filterMap`), as `e'` does in `Δ`. The map need
not commute with reversal. A morphism of Serre graphs gives such a map that collapses no dart;
collapsing edges (Tau Ceti's `TauCeti.SerreGraph.collapse`) and retracting a graph onto a part of
it that the rest meets in one vertex give maps of this kind that collapse some darts.

## Main results

* `TauCeti.SerreGraph.Path.exists_darts_eq_filterMap`: the image of a path under a map that may
  collapse darts.
* `TauCeti.SerreGraph.Path.mem_or_rev_mem_darts_of_filterMap`: a dart that is the only preimage of
  a dart of an acyclic graph lies, or its reverse lies, on every path from its target to its
  source.
-/

public section

namespace TauCeti.SerreGraph

variable {Γ Δ : SerreGraph}

/-- **Paths under a map that collapses some darts.** Let `r` send the vertices of `Γ` to those of
`Δ`, and `g` send each dart of `Γ` either to a dart of `Δ` from the image of its source to the image
of its target, or to `none` when its source and target have the same image. Then every path of `Γ`
from `a` to `b` has an image path of `Δ` from `r a` to `r b`, whose darts are the images of the
darts that `g` does not send to `none`. -/
theorem Path.exists_darts_eq_filterMap (r : Γ.V → Δ.V) (g : Γ.E → Option Δ.E)
    (hg : ∀ e e', g e = some e' → Δ.src e' = r (Γ.src e) ∧ Δ.tgt e' = r (Γ.tgt e))
    (hr : ∀ e, g e = none → r (Γ.src e) = r (Γ.tgt e)) {a b : Γ.V} (p : Γ.Path a b) :
    ∃ q : Δ.Path (r a) (r b), Path.darts Δ q = (Path.darts Γ p).filterMap g := by
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | cons p e ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨e, rfl, rfl⟩ := e
    cases h : g e with
    | none => exact ⟨q.cast rfl (hr e h), by simp [hq, h]⟩
    | some e' => exact ⟨q.cons ⟨e', (hg e e' h).1, (hg e e' h).2⟩, by simp [hq, h]⟩

/-- **Darts that map to a dart of a forest separate their ends.** Under a map as in
`TauCeti.SerreGraph.Path.exists_darts_eq_filterMap` into an acyclic graph `Δ`, let `e` be the only
dart of `Γ` sent to the dart `e'`, and `Γ.rev e` the only one sent to `Δ.rev e'`. Then every path of
`Γ` from the target of `e` to its source passes through `e` or `Γ.rev e`. -/
theorem Path.mem_or_rev_mem_darts_of_filterMap (r : Γ.V → Δ.V) (g : Γ.E → Option Δ.E)
    (hg : ∀ e e', g e = some e' → Δ.src e' = r (Γ.src e) ∧ Δ.tgt e' = r (Γ.tgt e))
    (hr : ∀ e, g e = none → r (Γ.src e) = r (Γ.tgt e)) (hΔ : Δ.IsAcyclic) {e : Γ.E} {e' : Δ.E}
    (he : g e = some e') (huniq : ∀ x, g x = some e' → x = e)
    (huniq_rev : ∀ x, g x = some (Δ.rev e') → x = Γ.rev e) (p : Γ.Path (Γ.tgt e) (Γ.src e)) :
    e ∈ Path.darts Γ p ∨ Γ.rev e ∈ Path.darts Γ p := by
  obtain ⟨q, hq⟩ := Path.exists_darts_eq_filterMap r g hg hr p
  -- In `Δ`, the image path runs from the target of `e'` to its source, so it passes through `e'`
  -- or its reverse, and these are the images of `e` and of its reverse only.
  have h := (isAcyclic_iff_forall_mem_or_rev_mem_darts Δ).1 hΔ e'
    (q.cast (hg e e' he).2.symm (hg e e' he).1.symm)
  rw [Path.darts_cast, hq, List.mem_filterMap, List.mem_filterMap] at h
  rcases h with ⟨x, hx, hgx⟩ | ⟨x, hx, hgx⟩
  · exact .inl (huniq x hgx ▸ hx)
  · exact .inr (huniq_rev x hgx ▸ hx)

end TauCeti.SerreGraph

end
