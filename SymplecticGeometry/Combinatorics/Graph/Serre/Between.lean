/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.Between
public import TauCeti.Combinatorics.Graph.Serre.Iso

/-!
# Isomorphisms of Serre graphs preserve distance and betweenness

An isomorphism `φ : Γ.Iso Δ` of Serre graphs carries paths to paths of the same length, and its
inverse does too. So two vertices are joined by a path exactly when their images are, the distance
between the images is the distance between the vertices, and `φ` preserves the relations
`TauCeti.SerreGraph.IsBetween` and `TauCeti.SerreGraph.Crosses`. In an acyclic graph, each dart
is crossed from its source to its target.

The equality of distances generalizes Tau Ceti's `TauCeti.SerreGraph.Aut.dist_smul` from
automorphisms to isomorphisms between two graphs, with the same proof.

## Main results

* `TauCeti.SerreGraph.Iso.dist_equivV`: an isomorphism preserves distances.
* `TauCeti.SerreGraph.Iso.isBetween_equivV_iff`: an isomorphism preserves betweenness.
* `TauCeti.SerreGraph.Iso.crosses_equivV_iff`: an isomorphism preserves crossings of darts.
* `TauCeti.SerreGraph.IsAcyclic.crosses_src_tgt`: a dart of an acyclic graph is crossed from its
  source to its target.

## References

* J.-P. Serre, *Trees*, Chapter I, §2.
-/

public section

namespace TauCeti.SerreGraph.Iso

variable {Γ : SerreGraph} {Δ : SerreGraph} (φ : Γ.Iso Δ)

/-- Two vertices are joined by a path exactly when their images under an isomorphism are. -/
theorem nonempty_path_equivV_iff {a b : Γ.V} :
    Nonempty (Δ.Path (φ.equivV a) (φ.equivV b)) ↔ Nonempty (Γ.Path a b) := by
  refine ⟨fun ⟨p⟩ ↦ ?_, fun ⟨p⟩ ↦ ?_⟩
  · simpa using Nonempty.intro (φ.symm.toHom.toPrefunctor.mapPath p)
  · simpa using Nonempty.intro (φ.toHom.toPrefunctor.mapPath p)

/-- **An isomorphism preserves distances.** -/
@[simp]
theorem dist_equivV (a b : Γ.V) : Δ.dist (φ.equivV a) (φ.equivV b) = Γ.dist a b := by
  rcases isEmpty_or_nonempty (Γ.Path a b) with hab | hab
  · rw [dist_of_isEmpty hab, dist_of_isEmpty]
    exact not_nonempty_iff.1 fun h ↦ hab.false ((φ.nonempty_path_equivV_iff.1 h).some)
  refine le_antisymm (by simpa using φ.toHom.dist_le hab) ?_
  simpa using φ.symm.toHom.dist_le (φ.nonempty_path_equivV_iff.2 hab)

/-- **An isomorphism preserves betweenness.** -/
@[simp]
theorem isBetween_equivV_iff {a x b : Γ.V} :
    Δ.IsBetween (φ.equivV a) (φ.equivV x) (φ.equivV b) ↔ Γ.IsBetween a x b := by
  simp only [isBetween_iff, nonempty_path_equivV_iff, dist_equivV]

/-- **An isomorphism preserves crossings.** The image of a dart `e` is crossed from `φ a` to `φ b`
exactly when `e` is crossed from `a` to `b`. -/
@[simp]
theorem crosses_equivV_iff {a b : Γ.V} {e : Γ.E} :
    Δ.Crosses (φ.equivV a) (φ.equivV b) (φ.equivE e) ↔ Γ.Crosses a b e := by
  simp only [crosses_iff, map_src, map_tgt, isBetween_equivV_iff, dist_equivV]

end TauCeti.SerreGraph.Iso

namespace TauCeti.SerreGraph

/-- **A dart of an acyclic graph is crossed from its source to its target.** -/
theorem IsAcyclic.crosses_src_tgt {Γ : SerreGraph} (h : Γ.IsAcyclic) (e : Γ.E) :
    Γ.Crosses (Γ.src e) (Γ.tgt e) e := by
  refine Path.crosses_of_length_eq_dist (p := (Γ.dart e).toPath) ?_ (by simp)
  refine le_antisymm ?_ (Γ.dist_src_tgt_le_one e)
  rw [Quiver.Path.length_toPath, Nat.one_le_iff_ne_zero, Ne,
    dist_eq_zero_iff ⟨(Γ.dart e).toPath⟩]
  exact h.src_ne_tgt e

end TauCeti.SerreGraph

end
