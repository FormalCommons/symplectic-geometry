/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Clutching
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
public import TauCeti.Combinatorics.Graph.Serre.Between
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.Combinatorics.Graph.Serre.Path
import TauCeti.Combinatorics.Graph.Serre.Reduction

/-!
# The Serre graph of an external clutching

Tau Ceti's external clutching `TauCeti.NodalGluing.FlagPairData.clutch d₁ d₂ m₁ m₂` glues the mark
`none` of `d₁` to the mark `none` of `d₂`. Its Serre graph has the components of both curves, the
branches of both curves, and the two branches `(none, false)` and `(none, true)` of the new node,
from the component of the first glued mark to that of the second and back. The Serre graphs of the
two curves map into it (`TauCeti.NodalGluing.serreGraphInlClutch`,
`TauCeti.NodalGluing.serreGraphInrClutch`).

When the Serre graphs of the two curves are connected, so is the Serre graph of the clutching
(`TauCeti.NodalGluing.connected_serreGraph_clutch`), since each component is joined to the first
glued mark by an image path, followed for a component of the second curve by the new node. When
they are acyclic, so is the Serre graph of the clutching
(`TauCeti.NodalGluing.isAcyclic_serreGraph_clutch`), with no finiteness assumption: by Tau Ceti's
`TauCeti.SerreGraph.isAcyclic_iff_forall_mem_or_rev_mem_darts` it is enough that every path from
the target of a dart to its source passes through that dart or its reverse. For a branch of the
first curve, retracting the clutching onto the first curve, which sends the second curve and the
new node to the first glued mark, turns such a path into one of the first curve, which passes
through the branch since that curve is acyclic
(`TauCeti.SerreGraph.Path.mem_or_rev_mem_darts_of_filterMap`); the second curve is alike, and
for the new node the clutching is sent onto the segment, each curve to one end. So the clutching
of two trees is a tree (`TauCeti.NodalGluing.isTree_serreGraph_clutch`).

The paths in the clutching are then read off from those of the two curves: between two
components of the first curve, the path in the clutching is the image of the path in the first
curve, and from a component `u` of the first curve to a component `w` of the second, it is the
image of the path from `u` to the first glued mark, then the new node, then the image of the path
from the second glued mark to `w`. So the branches crossed in the clutching are those crossed in
the two curves (`TauCeti.NodalGluing.crosses_serreGraph_clutch_inl_inl_iff`,
`TauCeti.NodalGluing.crosses_serreGraph_clutch_inl_inr_iff` and their mirror images).
These paths are reduced, so their lengths are the distances in the clutching. Between two
components of the first curve the distance and the components in between are those of the first
curve (`TauCeti.NodalGluing.dist_serreGraph_clutch_inl_inl`,
`TauCeti.NodalGluing.isBetween_serreGraph_clutch_inl_inl_iff`, from
`TauCeti.SerreGraph.Hom.dist_mapV` and `TauCeti.SerreGraph.Hom.isBetween_mapV_iff`). From `u` to
`w`, the distance is the distance from `u` to the first glued mark, plus one for the new node, plus
the distance from the second glued mark to `w`
(`TauCeti.NodalGluing.dist_serreGraph_clutch_inl_inr`).
As any two components of the clutching of two trees are joined, betweenness is then an equation of
distances, and the components between `u` and `w` are those between `u` and the first glued mark
and those between the second glued mark and `w`
(`TauCeti.NodalGluing.isBetween_serreGraph_clutch_inl_inr_iff`).

## Main definitions

* `TauCeti.NodalGluing.serreGraphInlClutch`, `TauCeti.NodalGluing.serreGraphInrClutch`: the maps
  of the Serre graphs of the two curves into that of their external clutching.

## Main results

* `TauCeti.NodalGluing.connected_serreGraph_clutch`,
  `TauCeti.NodalGluing.isAcyclic_serreGraph_clutch`, `TauCeti.NodalGluing.isTree_serreGraph_clutch`:
  the external clutching of two connected curves, forests or trees of components is one too.
* `TauCeti.NodalGluing.crosses_serreGraph_clutch_inl_inl_iff`,
  `TauCeti.NodalGluing.crosses_serreGraph_clutch_inr_inr_iff`: between components of one curve,
  the clutching crosses the branches that the curve crosses.
* `TauCeti.NodalGluing.crosses_serreGraph_clutch_inl_inr_iff`,
  `TauCeti.NodalGluing.crosses_serreGraph_clutch_inr_inl_iff`: between components of the two
  curves, the clutching crosses the branches towards the glued mark, the new node, and the branches
  from the other glued mark.
* `TauCeti.NodalGluing.dist_serreGraph_clutch_inl_inl`,
  `TauCeti.NodalGluing.dist_serreGraph_clutch_inr_inr`,
  `TauCeti.NodalGluing.isBetween_serreGraph_clutch_inl_inl_iff`,
  `TauCeti.NodalGluing.isBetween_serreGraph_clutch_inr_inr_iff`: between components of one curve,
  the clutching has the distances and the betweenness of the curve.
* `TauCeti.NodalGluing.isBetween_serreGraph_clutch_inl_inl_inl_iff`,
  `TauCeti.NodalGluing.isBetween_serreGraph_clutch_inr_inr_inr_iff`: so a component of one curve
  lies between two joined components of that curve in the clutching exactly when it does in the
  curve.
* `TauCeti.NodalGluing.dist_serreGraph_clutch_inl_inr`,
  `TauCeti.NodalGluing.dist_serreGraph_clutch_inr_inl`,
  `TauCeti.NodalGluing.isBetween_serreGraph_clutch_inl_inr_iff`,
  `TauCeti.NodalGluing.isBetween_serreGraph_clutch_inr_inl_iff`: between components of the two
  curves, the distance is the distance to the glued mark, plus one, plus the distance from the
  other glued mark, and the components between them are those on either side of the new node.
* `TauCeti.NodalGluing.isBetween_serreGraph_clutch_inl_inl_inr_iff`,
  `TauCeti.NodalGluing.isBetween_serreGraph_clutch_inl_inr_inr_iff`,
  `TauCeti.NodalGluing.isBetween_serreGraph_clutch_inr_inr_inl_iff`,
  `TauCeti.NodalGluing.isBetween_serreGraph_clutch_inr_inl_inl_iff`: so a component of one curve
  lies between a component of the same curve and one of the other exactly when, in that curve, it
  lies between the former and the glued mark of that curve.

## References

* [F. F. Knudsen, *The projectivity of the moduli space of stable curves, II: The stacks
  `M_{g,n}`*, Math. Scand. 52 (1983), 161–199][Knudsen1983], for the clutching morphisms.
-/

public section

open Set

namespace TauCeti.NodalGluing

variable {ι₁ ι₂ Flag₁ Flag₂ L₁ L₂ : Type*} {X : ι₁ ⊕ ι₂ → Type*}
  {d₁ : FlagPairData ι₁ Flag₁ fun i ↦ X (.inl i)} {d₂ : FlagPairData ι₂ Flag₂ fun i ↦ X (.inr i)}
  (m₁ : Marking d₁ (Option L₁)) (m₂ : Marking d₂ (Option L₂))

/-! ### The new node and the two curves in the Serre graph -/

/-- The first point of the new node of an external clutching is the mark `none` of the first
curve. -/
theorem flagPoint_clutch_none_false :
    flagPoint (d₁.clutch d₂ m₁ m₂) (none, false) =
      Sigma.map Sum.inl (fun _ ↦ id) (m₁.point none) := by
  rw [flagPoint_false, fstPoint_selfClutch_none, Marking.point_sumClutch_inr_zero]

/-- The second point of the new node of an external clutching is the mark `none` of the second
curve. -/
theorem flagPoint_clutch_none_true :
    flagPoint (d₁.clutch d₂ m₁ m₂) (none, true) =
      Sigma.map Sum.inr (fun _ ↦ id) (m₂.point none) := by
  rw [flagPoint_true, sndPoint_selfClutch_none, Marking.point_sumClutch_inr_one]

/-- A branch of the first curve starts, in the Serre graph of an external clutching, on the image
of its component. -/
theorem serreGraph_src_clutch_some_inl (p : Flag₁ × Bool) :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).src (some (.inl p.1), p.2) =
      .inl ((serreGraph d₁).src p) := by
  rw [serreGraph_src, flagPoint_clutch_some_inl]
  -- The two sides agree once `Sigma.map` is unfolded.
  rfl

/-- A branch of the second curve starts, in the Serre graph of an external clutching, on the image
of its component. -/
theorem serreGraph_src_clutch_some_inr (p : Flag₂ × Bool) :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).src (some (.inr p.1), p.2) =
      .inr ((serreGraph d₂).src p) := by
  rw [serreGraph_src, flagPoint_clutch_some_inr]
  -- The two sides agree once `Sigma.map` is unfolded.
  rfl

variable (d₂) in
/-- **The first curve in the Serre graph of an external clutching**: its component `i` is the
component `.inl i`, and its branch `(f, b)` is the branch `(some (.inl f), b)`. -/
def serreGraphInlClutch : (serreGraph d₁).Hom (serreGraph (d₁.clutch d₂ m₁ m₂)) where
  mapV := Sum.inl
  mapE p := (some (.inl p.1), p.2)
  map_src := serreGraph_src_clutch_some_inl m₁ m₂
  map_rev _ := rfl

variable (d₁) in
/-- **The second curve in the Serre graph of an external clutching**: its component `i` is the
component `.inr i`, and its branch `(f, b)` is the branch `(some (.inr f), b)`. -/
def serreGraphInrClutch : (serreGraph d₂).Hom (serreGraph (d₁.clutch d₂ m₁ m₂)) where
  mapV := Sum.inr
  mapE p := (some (.inr p.1), p.2)
  map_src := serreGraph_src_clutch_some_inr m₁ m₂
  map_rev _ := rfl

/-- The component `i` of the first curve is the component `.inl i`. -/
@[simp]
theorem serreGraphInlClutch_mapV (i : ι₁) : (serreGraphInlClutch d₂ m₁ m₂).mapV i = .inl i :=
  (rfl)

/-- The branch `(f, b)` of the first curve is the branch `(some (.inl f), b)`. -/
@[simp]
theorem serreGraphInlClutch_mapE (p : Flag₁ × Bool) :
    (serreGraphInlClutch d₂ m₁ m₂).mapE p = (some (.inl p.1), p.2) :=
  (rfl)

/-- The component `i` of the second curve is the component `.inr i`. -/
@[simp]
theorem serreGraphInrClutch_mapV (i : ι₂) : (serreGraphInrClutch d₁ m₁ m₂).mapV i = .inr i :=
  (rfl)

/-- The branch `(f, b)` of the second curve is the branch `(some (.inr f), b)`. -/
@[simp]
theorem serreGraphInrClutch_mapE (p : Flag₂ × Bool) :
    (serreGraphInrClutch d₁ m₁ m₂).mapE p = (some (.inr p.1), p.2) :=
  (rfl)

/-- The map of the Serre graph of the first curve is injective on branches. -/
theorem serreGraphInlClutch_mapE_injective :
    Function.Injective (serreGraphInlClutch d₂ m₁ m₂).mapE := fun (f, b) (f', b') h ↦ by
  cases h
  rfl

/-- The map of the Serre graph of the second curve is injective on branches. -/
theorem serreGraphInrClutch_mapE_injective :
    Function.Injective (serreGraphInrClutch d₁ m₁ m₂).mapE := fun (f, b) (f', b') h ↦ by
  cases h
  rfl

/-- A branch of the first curve ends, in the Serre graph of an external clutching, on the image of
its target. -/
theorem serreGraph_tgt_clutch_some_inl (p : Flag₁ × Bool) :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).tgt (some (.inl p.1), p.2) =
      .inl ((serreGraph d₁).tgt p) :=
  SerreGraph.Hom.map_tgt _ (serreGraphInlClutch d₂ m₁ m₂) p

/-- A branch of the second curve ends, in the Serre graph of an external clutching, on the image of
its target. -/
theorem serreGraph_tgt_clutch_some_inr (p : Flag₂ × Bool) :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).tgt (some (.inr p.1), p.2) =
      .inr ((serreGraph d₂).tgt p) :=
  SerreGraph.Hom.map_tgt _ (serreGraphInrClutch d₁ m₁ m₂) p

/-! ### The tree of an external clutching -/

/-- The first branch of the new node of an external clutching starts on the component of the first
glued mark. -/
theorem serreGraph_src_clutch_none_false :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).src (none, false) = .inl (m₁.point none).1 := by
  rw [serreGraph_src_false, FlagPairData.fst_clutch_none]

/-- The second branch of the new node of an external clutching starts on the component of the
second glued mark. -/
theorem serreGraph_src_clutch_none_true :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).src (none, true) = .inr (m₂.point none).1 := by
  rw [serreGraph_src_true, FlagPairData.snd_clutch_none]

/-- The first branch of the new node of an external clutching ends on the component of the second
glued mark. -/
theorem serreGraph_tgt_clutch_none_false :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).tgt (none, false) = .inr (m₂.point none).1 := by
  rw [serreGraph_tgt_false, FlagPairData.snd_clutch_none]

/-- The second branch of the new node of an external clutching ends on the component of the first
glued mark. -/
theorem serreGraph_tgt_clutch_none_true :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).tgt (none, true) = .inl (m₁.point none).1 := by
  rw [serreGraph_tgt_true, FlagPairData.fst_clutch_none]

variable {m₁ m₂} in
/-- The first branch of the new node, from the first glued mark to the second. -/
private def newDart :
    Quiver.Hom (V := (serreGraph (d₁.clutch d₂ m₁ m₂)).V)
      ((serreGraphInlClutch d₂ m₁ m₂).toPrefunctor.obj (m₁.point none).1)
      ((serreGraphInrClutch d₁ m₁ m₂).toPrefunctor.obj (m₂.point none).1) :=
  ⟨(none, false), serreGraph_src_clutch_none_false m₁ m₂, serreGraph_tgt_clutch_none_false m₁ m₂⟩

/-- **The external clutching of two connected curves is connected.** If the Serre graphs of `d₁`
and `d₂` are connected, so is the Serre graph of their external clutching. -/
theorem connected_serreGraph_clutch (h₁ : (serreGraph d₁).Connected)
    (h₂ : (serreGraph d₂).Connected) : (serreGraph (d₁.clutch d₂ m₁ m₂)).Connected := by
  -- Every component is joined to the first glued mark: by an image path for a component of the
  -- first curve, and by the new node followed by an image path for one of the second.
  refine (serreGraph _).connected_iff.2 ⟨⟨.inl (m₁.point none).1⟩,
    (serreGraph _).preconnected_of_forall_nonempty_path (.inl (m₁.point none).1) ?_⟩
  rintro (i | j)
  · exact ⟨(serreGraphInlClutch d₂ m₁ m₂).toPrefunctor.mapPath
      ((serreGraph d₁).preconnected_iff.1 ((serreGraph d₁).connected_iff.1 h₁).2 _ i).some⟩
  · exact ⟨newDart.toPath.comp ((serreGraphInrClutch d₁ m₁ m₂).toPrefunctor.mapPath
      ((serreGraph d₂).preconnected_iff.1 ((serreGraph d₂).connected_iff.1 h₂).2 _ j).some)⟩

/-- A branch of the first curve separates its ends in the Serre graph of an external clutching
when the Serre graph of the first curve is acyclic: every path from its target to its source passes
through it or its reverse. -/
private theorem mem_or_rev_mem_darts_serreGraph_clutch_some_inl (h₁ : (serreGraph d₁).IsAcyclic)
    (e : Flag₁ × Bool) (p : (serreGraph (d₁.clutch d₂ m₁ m₂)).Path
      ((serreGraph _).tgt (some (.inl e.1), e.2)) ((serreGraph _).src (some (.inl e.1), e.2))) :
    (some (.inl e.1), e.2) ∈ p.darts ∨ (serreGraph _).rev (some (.inl e.1), e.2) ∈ p.darts := by
  -- Retract the clutching onto the first curve: the second curve and the new node go to the first
  -- glued mark.
  refine SerreGraph.Path.mem_or_rev_mem_darts_of_filterMap (Sum.elim id fun _ ↦ (m₁.point none).1)
    (fun x : Option (Flag₁ ⊕ Flag₂) × Bool ↦
      x.1.elim none (Sum.elim (fun f ↦ some (f, x.2)) fun _ ↦ none)) ?_ ?_ h₁ rfl ?_ ?_ p
  · rintro ⟨(_ | f | f), c⟩ e' h <;> cases h
    rw [serreGraph_src_clutch_some_inl m₁ m₂ (f, c), serreGraph_tgt_clutch_some_inl m₁ m₂ (f, c)]
    exact ⟨rfl, rfl⟩
  · rintro ⟨(_ | f | f), c⟩ h
    · cases c
      · rw [serreGraph_src_clutch_none_false, serreGraph_tgt_clutch_none_false]
        rfl
      · rw [serreGraph_src_clutch_none_true, serreGraph_tgt_clutch_none_true]
        rfl
    · cases h
    · rw [serreGraph_src_clutch_some_inr m₁ m₂ (f, c), serreGraph_tgt_clutch_some_inr m₁ m₂ (f, c)]
      rfl
  all_goals rintro ⟨(_ | _ | _), c⟩ h <;> cases h
  all_goals rfl

/-- A branch of the second curve separates its ends in the Serre graph of an external clutching
when the Serre graph of the second curve is acyclic: every path from its target to its source
passes through it or its reverse. -/
private theorem mem_or_rev_mem_darts_serreGraph_clutch_some_inr (h₂ : (serreGraph d₂).IsAcyclic)
    (e : Flag₂ × Bool) (p : (serreGraph (d₁.clutch d₂ m₁ m₂)).Path
      ((serreGraph _).tgt (some (.inr e.1), e.2)) ((serreGraph _).src (some (.inr e.1), e.2))) :
    (some (.inr e.1), e.2) ∈ p.darts ∨ (serreGraph _).rev (some (.inr e.1), e.2) ∈ p.darts := by
  -- Retract the clutching onto the second curve: the first curve and the new node go to the second
  -- glued mark.
  refine SerreGraph.Path.mem_or_rev_mem_darts_of_filterMap (Sum.elim (fun _ ↦ (m₂.point none).1) id)
    (fun x : Option (Flag₁ ⊕ Flag₂) × Bool ↦
      x.1.elim none (Sum.elim (fun _ ↦ none) fun f ↦ some (f, x.2))) ?_ ?_ h₂ rfl ?_ ?_ p
  · rintro ⟨(_ | f | f), c⟩ e' h <;> cases h
    rw [serreGraph_src_clutch_some_inr m₁ m₂ (f, c), serreGraph_tgt_clutch_some_inr m₁ m₂ (f, c)]
    exact ⟨rfl, rfl⟩
  · rintro ⟨(_ | f | f), c⟩ h
    · cases c
      · rw [serreGraph_src_clutch_none_false, serreGraph_tgt_clutch_none_false]
        rfl
      · rw [serreGraph_src_clutch_none_true, serreGraph_tgt_clutch_none_true]
        rfl
    · rw [serreGraph_src_clutch_some_inl m₁ m₂ (f, c), serreGraph_tgt_clutch_some_inl m₁ m₂ (f, c)]
      rfl
    · cases h
  all_goals rintro ⟨(_ | _ | _), c⟩ h <;> cases h
  all_goals rfl

/-- A branch of the new node separates its ends in the Serre graph of an external clutching: every
path from its target to its source passes through it or its reverse. -/
private theorem mem_or_rev_mem_darts_serreGraph_clutch_none (b : Bool)
    (p : (serreGraph (d₁.clutch d₂ m₁ m₂)).Path ((serreGraph _).tgt (none, b))
      ((serreGraph _).src (none, b))) :
    (none, b) ∈ p.darts ∨ (serreGraph _).rev (none, b) ∈ p.darts := by
  -- Send the first curve to one end of the segment and the second curve to the other.
  refine SerreGraph.Path.mem_or_rev_mem_darts_of_filterMap (Δ := SerreGraph.segment)
    Sum.isRight (fun x : Option (Flag₁ ⊕ Flag₂) × Bool ↦ x.1.elim (some x.2) fun _ ↦ none)
    ?_ ?_ SerreGraph.segment_isTree.isAcyclic rfl ?_ ?_ p
  · rintro ⟨(_ | _ | _), (_ | _)⟩ e' h <;> cases h
    · rw [serreGraph_src_clutch_none_false, serreGraph_tgt_clutch_none_false]
      exact ⟨rfl, rfl⟩
    · rw [serreGraph_src_clutch_none_true, serreGraph_tgt_clutch_none_true]
      exact ⟨rfl, rfl⟩
  · rintro ⟨(_ | f | f), c⟩ h
    · cases h
    · rw [serreGraph_src_clutch_some_inl m₁ m₂ (f, c), serreGraph_tgt_clutch_some_inl m₁ m₂ (f, c)]
      rfl
    · rw [serreGraph_src_clutch_some_inr m₁ m₂ (f, c), serreGraph_tgt_clutch_some_inr m₁ m₂ (f, c)]
      rfl
  all_goals rintro ⟨(_ | _ | _), c⟩ h <;> cases h
  all_goals rfl

/-- **The external clutching of two forests is a forest.** If the Serre graphs of `d₁` and `d₂` are
acyclic, so is the Serre graph of their external clutching. -/
theorem isAcyclic_serreGraph_clutch (h₁ : (serreGraph d₁).IsAcyclic)
    (h₂ : (serreGraph d₂).IsAcyclic) : (serreGraph (d₁.clutch d₂ m₁ m₂)).IsAcyclic := by
  -- Every dart separates its ends.
  refine (SerreGraph.isAcyclic_iff_forall_mem_or_rev_mem_darts _).2 ?_
  rintro ⟨(_ | f | f), b⟩ p
  · exact mem_or_rev_mem_darts_serreGraph_clutch_none m₁ m₂ b p
  · exact mem_or_rev_mem_darts_serreGraph_clutch_some_inl m₁ m₂ h₁ (f, b) p
  · exact mem_or_rev_mem_darts_serreGraph_clutch_some_inr m₁ m₂ h₂ (f, b) p


/-- **The external clutching of two trees of components is a tree.** If the Serre graphs of `d₁`
and `d₂` are trees, then so is the Serre graph of their external clutching. -/
theorem isTree_serreGraph_clutch (h₁ : (serreGraph d₁).IsTree) (h₂ : (serreGraph d₂).IsTree) :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).IsTree :=
  (SerreGraph.isTree_iff _).2 ⟨connected_serreGraph_clutch m₁ m₂ h₁.connected h₂.connected,
    isAcyclic_serreGraph_clutch m₁ m₂ h₁.isAcyclic h₂.isAcyclic⟩

/-! ### Paths, crossings, distances and betweenness in an external clutching -/

section Crosses

variable {m₁ m₂}

/-- Between components `u` and `w` of the first curve that are joined by a path, the clutching
crosses the image of a branch exactly when the first curve crosses it. Here the Serre graphs of
both curves are acyclic. -/
theorem crosses_serreGraph_clutch_inl_inl_iff (h₁ : (serreGraph d₁).IsAcyclic)
    (h₂ : (serreGraph d₂).IsAcyclic) {u w : ι₁} (huw : Nonempty ((serreGraph d₁).Path u w))
    {e : Flag₁ × Bool} :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).Crosses (.inl u) (.inl w) (some (.inl e.1), e.2) ↔
      (serreGraph d₁).Crosses u w e := by
  simpa only [serreGraphInlClutch_mapV, serreGraphInlClutch_mapE] using
    (serreGraphInlClutch d₂ m₁ m₂).crosses_mapV_iff (serreGraphInlClutch_mapE_injective m₁ m₂)
      (isAcyclic_serreGraph_clutch m₁ m₂ h₁ h₂) huw (e := e)

/-- Between components `u` and `w` of the second curve that are joined by a path, the clutching
crosses the image of a branch exactly when the second curve crosses it. Here the Serre graphs of
both curves are acyclic. -/
theorem crosses_serreGraph_clutch_inr_inr_iff (h₁ : (serreGraph d₁).IsAcyclic)
    (h₂ : (serreGraph d₂).IsAcyclic) {u w : ι₂} (huw : Nonempty ((serreGraph d₂).Path u w))
    {e : Flag₂ × Bool} :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).Crosses (.inr u) (.inr w) (some (.inr e.1), e.2) ↔
      (serreGraph d₂).Crosses u w e := by
  simpa only [serreGraphInrClutch_mapV, serreGraphInrClutch_mapE] using
    (serreGraphInrClutch d₁ m₁ m₂).crosses_mapV_iff (serreGraphInrClutch_mapE_injective m₁ m₂)
      (isAcyclic_serreGraph_clutch m₁ m₂ h₁ h₂) huw (e := e)

/-- A list of darts of the clutching made of images of branches of the first curve, the new
branch `n`, and images of branches of the second curve, has no dart followed by its reverse if
neither image list has one. -/
private theorem isChain_append_append {l₁ l₂ : List (Option (Flag₁ ⊕ Flag₂) × Bool)}
    {n : Option (Flag₁ ⊕ Flag₂) × Bool} (hn : n.1 = none)
    (hl₁ : ∀ e ∈ l₁, e.1 ≠ none) (hl₂ : ∀ e ∈ l₂, e.1 ≠ none)
    (c₁ : l₁.IsChain fun e f ↦ f ≠ (e.1, !e.2)) (c₂ : l₂.IsChain fun e f ↦ f ≠ (e.1, !e.2)) :
    (l₁ ++ [n] ++ l₂).IsChain fun e f ↦ f ≠ (e.1, !e.2) := by
  rw [List.isChain_append, List.isChain_append]
  refine ⟨⟨c₁, List.isChain_singleton _, fun e he f hf ↦ ?_⟩, c₂, fun e he f hf ↦ ?_⟩
  · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hf
    subst hf
    exact fun h ↦ hl₁ e (List.mem_of_getLast? he) (by rw [← hn, h])
  · simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.mem_def, Option.some.injEq] at he
    subst he
    exact fun h ↦ hl₂ f (List.mem_of_head? hf) (by rw [h, hn])


/-- A path in the clutching made of the image of a reduced path of the first curve, a dart `n` of
the new node and the image of a reduced path of the second curve is reduced. The vertices are taken
in the Serre graphs, so that the paths are seen to be paths there. -/
private theorem isReduced_serreGraph_clutch_comp {u a₁ : (serreGraph d₁).V}
    {a₂ w : (serreGraph d₂).V}
    (n : Quiver.Hom (V := (serreGraph (d₁.clutch d₂ m₁ m₂)).V)
      ((serreGraphInlClutch d₂ m₁ m₂).toPrefunctor.obj a₁)
      ((serreGraphInrClutch d₁ m₁ m₂).toPrefunctor.obj a₂))
    (hn : n.val.1 = none) {p₁ : (serreGraph d₁).Path u a₁} {p₂ : (serreGraph d₂).Path a₂ w}
    (hp₁ : SerreGraph.Path.IsReduced _ p₁) (hp₂ : SerreGraph.Path.IsReduced _ p₂) :
    SerreGraph.Path.IsReduced _ ((((serreGraphInlClutch d₂ m₁ m₂).toPrefunctor.mapPath p₁).cons
      n).comp ((serreGraphInrClutch d₁ m₁ m₂).toPrefunctor.mapPath p₂)) := by
  have c₁ := (SerreGraph.Path.isReduced_iff_isChain _ _).1
    ((serreGraphInlClutch d₂ m₁ m₂).isReduced_mapPath
      (fun _ _ _ h ↦ serreGraphInlClutch_mapE_injective m₁ m₂ h) _ hp₁)
  have c₂ := (SerreGraph.Path.isReduced_iff_isChain _ _).1
    ((serreGraphInrClutch d₁ m₁ m₂).isReduced_mapPath
      (fun _ _ _ h ↦ serreGraphInrClutch_mapE_injective m₁ m₂ h) _ hp₂)
  rw [SerreGraph.Hom.darts_mapPath] at c₁ c₂
  rw [SerreGraph.Path.isReduced_iff_isChain, SerreGraph.Path.darts_comp,
    SerreGraph.Path.darts_cons, SerreGraph.Hom.darts_mapPath, SerreGraph.Hom.darts_mapPath]
  exact isChain_append_append hn
    (fun _ he ↦ by obtain ⟨a, -, rfl⟩ := List.mem_map.1 he; exact Option.some_ne_none _)
    (fun _ he ↦ by obtain ⟨a, -, rfl⟩ := List.mem_map.1 he; exact Option.some_ne_none _) c₁ c₂

/-- A path in the clutching made of the image of a path of the first curve, a dart `n` of the new
node and the image of a path of the second curve crosses the images of the darts crossed by the
two paths, and `n`. The vertices are taken in the Serre graphs, so that the paths are seen to be
paths there. -/
private theorem crosses_serreGraph_clutch_iff_of_hom (h₁ : (serreGraph d₁).IsTree)
    (h₂ : (serreGraph d₂).IsTree)
    {u a₁ : (serreGraph d₁).V} {a₂ w : (serreGraph d₂).V}
    (n : Quiver.Hom (V := (serreGraph (d₁.clutch d₂ m₁ m₂)).V)
      ((serreGraphInlClutch d₂ m₁ m₂).toPrefunctor.obj a₁)
      ((serreGraphInrClutch d₁ m₁ m₂).toPrefunctor.obj a₂))
    (hn : n.val.1 = none) {e : (serreGraph (d₁.clutch d₂ m₁ m₂)).E} :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).Crosses ((serreGraphInlClutch d₂ m₁ m₂).toPrefunctor.obj u)
        ((serreGraphInrClutch d₁ m₁ m₂).toPrefunctor.obj w) e ↔
      (∃ e₁, (serreGraph d₁).Crosses u a₁ e₁ ∧ (serreGraphInlClutch d₂ m₁ m₂).mapE e₁ = e) ∨
        e = n.val ∨
        ∃ e₂, (serreGraph d₂).Crosses a₂ w e₂ ∧ (serreGraphInrClutch d₁ m₁ m₂).mapE e₂ = e := by
  have h := isAcyclic_serreGraph_clutch m₁ m₂ h₁.isAcyclic h₂.isAcyclic
  have hp₁ := SerreGraph.Path.isReduced_reduce _ (h₁.nonempty_path u a₁).some
  have hp₂ := SerreGraph.Path.isReduced_reduce _ (h₂.nonempty_path a₂ w).some
  rw [h.crosses_iff_mem_darts (isReduced_serreGraph_clutch_comp n hn hp₁ hp₂),
    SerreGraph.Path.darts_comp, SerreGraph.Path.darts_cons,
    SerreGraph.Hom.darts_mapPath, SerreGraph.Hom.darts_mapPath]
  simp only [List.mem_append, List.mem_singleton, List.mem_map,
    ← h₁.isAcyclic.crosses_iff_mem_darts hp₁, ← h₂.isAcyclic.crosses_iff_mem_darts hp₂, or_assoc]

/-- The distance in the clutching from the image of a vertex `u` of the first curve to the image
of a vertex `w` of the second is the distance from `u` to `a₁`, plus one for a dart `n` of the new
node from `a₁` to `a₂`, plus the distance from `a₂` to `w`. -/
private theorem dist_serreGraph_clutch_of_hom (h₁ : (serreGraph d₁).IsTree)
    (h₂ : (serreGraph d₂).IsTree)
    {u a₁ : (serreGraph d₁).V} {a₂ w : (serreGraph d₂).V}
    (n : Quiver.Hom (V := (serreGraph (d₁.clutch d₂ m₁ m₂)).V)
      ((serreGraphInlClutch d₂ m₁ m₂).toPrefunctor.obj a₁)
      ((serreGraphInrClutch d₁ m₁ m₂).toPrefunctor.obj a₂))
    (hn : n.val.1 = none) :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).dist ((serreGraphInlClutch d₂ m₁ m₂).toPrefunctor.obj u)
        ((serreGraphInrClutch d₁ m₁ m₂).toPrefunctor.obj w) =
      (serreGraph d₁).dist u a₁ + 1 + (serreGraph d₂).dist a₂ w := by
  have hp₁ := SerreGraph.Path.isReduced_reduce _ (h₁.nonempty_path u a₁).some
  have hp₂ := SerreGraph.Path.isReduced_reduce _ (h₂.nonempty_path a₂ w).some
  rw [(isAcyclic_serreGraph_clutch m₁ m₂ h₁.isAcyclic h₂.isAcyclic).dist_eq_length
    (isReduced_serreGraph_clutch_comp n hn hp₁ hp₂), Quiver.Path.length_comp,
    Quiver.Path.length_cons, Prefunctor.length_mapPath, Prefunctor.length_mapPath,
    h₁.isAcyclic.dist_eq_length hp₁, h₂.isAcyclic.dist_eq_length hp₂]

/-- From a component `u` of the first curve to a component `w` of the second, the clutching
crosses the image of a branch of the first curve exactly when the first curve crosses it from `u`
to the first glued mark. -/
theorem crosses_serreGraph_clutch_inl_inr_iff (h₁ : (serreGraph d₁).IsTree)
    (h₂ : (serreGraph d₂).IsTree) {u : ι₁}
    {w : ι₂} {e : Flag₁ × Bool} :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).Crosses (.inl u) (.inr w) (some (.inl e.1), e.2) ↔
      (serreGraph d₁).Crosses u (m₁.point none).1 e := by
  refine (crosses_serreGraph_clutch_iff_of_hom h₁ h₂ (u := u) (w := w) newDart rfl).trans
    ⟨?_, fun he ↦ .inl ⟨e, he, rfl⟩⟩
  rintro (⟨e₁, he₁, hee⟩ | hn | ⟨e₂, -, hee⟩)
  · exact serreGraphInlClutch_mapE_injective m₁ m₂ hee ▸ he₁
  · exact absurd (congrArg Prod.fst hn) (Option.some_ne_none _)
  · cases hee

/-- From a component of the first curve to a component of the second, the clutching crosses the
new node from the first glued mark to the second. -/
theorem crosses_serreGraph_clutch_inl_inr_none (h₁ : (serreGraph d₁).IsTree)
    (h₂ : (serreGraph d₂).IsTree) (u : ι₁)
    (w : ι₂) : (serreGraph (d₁.clutch d₂ m₁ m₂)).Crosses (.inl u) (.inr w) (none, false) :=
  (crosses_serreGraph_clutch_iff_of_hom h₁ h₂ (u := u) (w := w) newDart rfl).2 (.inr (.inl rfl))

/-- From a component `u` of the second curve to a component `w` of the first, the clutching
crosses the image of a branch of the second curve exactly when the second curve crosses it from
`u` to the second glued mark. -/
theorem crosses_serreGraph_clutch_inr_inl_iff (h₁ : (serreGraph d₁).IsTree)
    (h₂ : (serreGraph d₂).IsTree) {u : ι₂}
    {w : ι₁} {e : Flag₂ × Bool} :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).Crosses (.inr u) (.inl w) (some (.inr e.1), e.2) ↔
      (serreGraph d₂).Crosses u (m₂.point none).1 e := by
  refine SerreGraph.crosses_rev.symm.trans <|
    (crosses_serreGraph_clutch_iff_of_hom h₁ h₂ (u := w) (w := u) newDart rfl).trans
    ⟨?_, fun he ↦ .inr (.inr ⟨(e.1, !e.2), SerreGraph.crosses_rev.2 he, rfl⟩)⟩
  rintro (⟨e₁, -, hee⟩ | hn | ⟨e₂, he₂, hee⟩)
  · cases hee
  · exact absurd (congrArg Prod.fst hn) (Option.some_ne_none _)
  · obtain rfl : e₂ = (e.1, !e.2) :=
      serreGraphInrClutch_mapE_injective m₁ m₂ (a₂ := (e.1, !e.2)) hee
    exact SerreGraph.crosses_rev.1 he₂

/-- From a component of the second curve to a component of the first, the clutching crosses the
new node from the second glued mark to the first. -/
theorem crosses_serreGraph_clutch_inr_inl_none (h₁ : (serreGraph d₁).IsTree)
    (h₂ : (serreGraph d₂).IsTree) (u : ι₂)
    (w : ι₁) : (serreGraph (d₁.clutch d₂ m₁ m₂)).Crosses (.inr u) (.inl w) (none, true) :=
  SerreGraph.crosses_rev.2 (crosses_serreGraph_clutch_inl_inr_none h₁ h₂ w u)

/-- Between components `u` and `w` of the first curve that are joined by a path, the distance in
the clutching is the distance in the first curve. Here the Serre graphs of both curves are
acyclic. -/
theorem dist_serreGraph_clutch_inl_inl (h₁ : (serreGraph d₁).IsAcyclic)
    (h₂ : (serreGraph d₂).IsAcyclic) {u w : ι₁} (huw : Nonempty ((serreGraph d₁).Path u w)) :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).dist (.inl u) (.inl w) = (serreGraph d₁).dist u w := by
  simpa only [serreGraphInlClutch_mapV] using
    (serreGraphInlClutch d₂ m₁ m₂).dist_mapV (serreGraphInlClutch_mapE_injective m₁ m₂)
      (isAcyclic_serreGraph_clutch m₁ m₂ h₁ h₂) huw

/-- Between components `u` and `w` of the second curve that are joined by a path, the distance in
the clutching is the distance in the second curve. Here the Serre graphs of both curves are
acyclic. -/
theorem dist_serreGraph_clutch_inr_inr (h₁ : (serreGraph d₁).IsAcyclic)
    (h₂ : (serreGraph d₂).IsAcyclic) {u w : ι₂} (huw : Nonempty ((serreGraph d₂).Path u w)) :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).dist (.inr u) (.inr w) = (serreGraph d₂).dist u w := by
  simpa only [serreGraphInrClutch_mapV] using
    (serreGraphInrClutch d₁ m₁ m₂).dist_mapV (serreGraphInrClutch_mapE_injective m₁ m₂)
      (isAcyclic_serreGraph_clutch m₁ m₂ h₁ h₂) huw

/-- From a component `u` of the first curve to a component `w` of the second, the distance in the
clutching is the distance from `u` to the first glued mark, plus one for the new node, plus the
distance from the second glued mark to `w`. -/
theorem dist_serreGraph_clutch_inl_inr (h₁ : (serreGraph d₁).IsTree)
    (h₂ : (serreGraph d₂).IsTree) (u : ι₁) (w : ι₂) :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).dist (.inl u) (.inr w) =
      (serreGraph d₁).dist u (m₁.point none).1 + 1 + (serreGraph d₂).dist (m₂.point none).1 w := by
  -- `serreGraphInlClutch` and `serreGraphInrClutch` send `y` to `.inl y` and `.inr y` by
  -- definition.
  exact dist_serreGraph_clutch_of_hom h₁ h₂ (u := u) (w := w) newDart rfl

/-- From a component `u` of the second curve to a component `w` of the first, the distance in the
clutching is the distance from `u` to the second glued mark, plus one for the new node, plus the
distance from the first glued mark to `w`. -/
theorem dist_serreGraph_clutch_inr_inl (h₁ : (serreGraph d₁).IsTree)
    (h₂ : (serreGraph d₂).IsTree) (u : ι₂) (w : ι₁) :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).dist (.inr u) (.inl w) =
      (serreGraph d₂).dist u (m₂.point none).1 + 1 + (serreGraph d₁).dist (m₁.point none).1 w := by
  have := dist_serreGraph_clutch_inl_inr (m₁ := m₁) (m₂ := m₂) h₁ h₂ w u
  have := SerreGraph.dist_comm (Γ := serreGraph (d₁.clutch d₂ m₁ m₂)) (.inr u) (.inl w)
  have := SerreGraph.dist_comm (Γ := serreGraph d₁) w (m₁.point none).1
  have := SerreGraph.dist_comm (Γ := serreGraph d₂) (m₂.point none).1 u
  lia

/-- Between components `u` and `w` of the first curve that are joined by a path, the components
between them in the clutching are the images of those between them in the first curve. Here the
Serre graphs of both curves are acyclic. -/
theorem isBetween_serreGraph_clutch_inl_inl_iff (h₁ : (serreGraph d₁).IsAcyclic)
    (h₂ : (serreGraph d₂).IsAcyclic) {u w : ι₁} (huw : Nonempty ((serreGraph d₁).Path u w))
    {x : (serreGraph (d₁.clutch d₂ m₁ m₂)).V} :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).IsBetween (.inl u) x (.inl w) ↔
      ∃ y, (serreGraph d₁).IsBetween u y w ∧ .inl y = x :=
  -- `serreGraphInlClutch` sends `y` to `.inl y` by definition.
  (serreGraphInlClutch d₂ m₁ m₂).isBetween_mapV_iff (serreGraphInlClutch_mapE_injective m₁ m₂)
    (isAcyclic_serreGraph_clutch m₁ m₂ h₁ h₂) huw

/-- Between components `u` and `w` of the second curve that are joined by a path, the components
between them in the clutching are the images of those between them in the second curve. Here the
Serre graphs of both curves are acyclic. -/
theorem isBetween_serreGraph_clutch_inr_inr_iff (h₁ : (serreGraph d₁).IsAcyclic)
    (h₂ : (serreGraph d₂).IsAcyclic) {u w : ι₂} (huw : Nonempty ((serreGraph d₂).Path u w))
    {x : (serreGraph (d₁.clutch d₂ m₁ m₂)).V} :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).IsBetween (.inr u) x (.inr w) ↔
      ∃ y, (serreGraph d₂).IsBetween u y w ∧ .inr y = x :=
  -- `serreGraphInrClutch` sends `y` to `.inr y` by definition.
  (serreGraphInrClutch d₁ m₁ m₂).isBetween_mapV_iff (serreGraphInrClutch_mapE_injective m₁ m₂)
    (isAcyclic_serreGraph_clutch m₁ m₂ h₁ h₂) huw

/-- From a component `u` of the first curve to a component `w` of the second, the components
between them in the clutching are the images of those between `u` and the first glued mark in the
first curve, and the images of those between the second glued mark and `w` in the second. -/
theorem isBetween_serreGraph_clutch_inl_inr_iff (h₁ : (serreGraph d₁).IsTree)
    (h₂ : (serreGraph d₂).IsTree) {u : ι₁} {w : ι₂} {x : (serreGraph (d₁.clutch d₂ m₁ m₂)).V} :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).IsBetween (.inl u) x (.inr w) ↔
      (∃ y, (serreGraph d₁).IsBetween u y (m₁.point none).1 ∧ .inl y = x) ∨
        ∃ y, (serreGraph d₂).IsBetween (m₂.point none).1 y w ∧ .inr y = x := by
  -- Any two components of the clutching, and of each curve, are joined, so betweenness is an
  -- equation of distances, which the distances in the clutching turn into one in a curve.
  have h := isTree_serreGraph_clutch m₁ m₂ h₁ h₂
  have huw := dist_serreGraph_clutch_inl_inr (m₁ := m₁) (m₂ := m₂) h₁ h₂ u w
  rcases x with y | y
  · have hu := dist_serreGraph_clutch_inl_inl (m₁ := m₁) (m₂ := m₂) h₁.isAcyclic h₂.isAcyclic
      (h₁.nonempty_path u y)
    have hw := dist_serreGraph_clutch_inl_inr (m₁ := m₁) (m₂ := m₂) h₁ h₂ y w
    constructor
    · intro hx
      have := hx.dist_add_dist
      exact .inl ⟨y, SerreGraph.isBetween_iff.2
        ⟨h₁.nonempty_path _ _, h₁.nonempty_path _ _, by lia⟩, rfl⟩
    · rintro (⟨y', hx, hy⟩ | ⟨y', -, hy⟩) <;> cases hy
      have := hx.dist_add_dist
      exact SerreGraph.isBetween_iff.2 ⟨h.nonempty_path _ _, h.nonempty_path _ _, by lia⟩
  · have hu := dist_serreGraph_clutch_inl_inr (m₁ := m₁) (m₂ := m₂) h₁ h₂ u y
    have hw := dist_serreGraph_clutch_inr_inr (m₁ := m₁) (m₂ := m₂) h₁.isAcyclic h₂.isAcyclic
      (h₂.nonempty_path y w)
    constructor
    · intro hx
      have := hx.dist_add_dist
      exact .inr ⟨y, SerreGraph.isBetween_iff.2
        ⟨h₂.nonempty_path _ _, h₂.nonempty_path _ _, by lia⟩, rfl⟩
    · rintro (⟨y', -, hy⟩ | ⟨y', hx, hy⟩) <;> cases hy
      have := hx.dist_add_dist
      exact SerreGraph.isBetween_iff.2 ⟨h.nonempty_path _ _, h.nonempty_path _ _, by lia⟩

/-- From a component `u` of the second curve to a component `w` of the first, the components
between them in the clutching are the images of those between `u` and the second glued mark in the
second curve, and the images of those between the first glued mark and `w` in the first. -/
theorem isBetween_serreGraph_clutch_inr_inl_iff (h₁ : (serreGraph d₁).IsTree)
    (h₂ : (serreGraph d₂).IsTree) {u : ι₂} {w : ι₁} {x : (serreGraph (d₁.clutch d₂ m₁ m₂)).V} :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).IsBetween (.inr u) x (.inl w) ↔
      (∃ y, (serreGraph d₂).IsBetween u y (m₂.point none).1 ∧ .inr y = x) ∨
        ∃ y, (serreGraph d₁).IsBetween (m₁.point none).1 y w ∧ .inl y = x :=
  SerreGraph.isBetween_comm.trans <| (isBetween_serreGraph_clutch_inl_inr_iff h₁ h₂).trans <|
    or_comm.trans <| or_congr (exists_congr fun _ ↦ and_congr_left' SerreGraph.isBetween_comm)
      (exists_congr fun _ ↦ and_congr_left' SerreGraph.isBetween_comm)

/-- Between components `u` and `w` of the first curve that are joined by a path, a component `x`
of the first curve lies between them in the clutching exactly when it does in the first curve.
Here the Serre graphs of both curves are acyclic. -/
theorem isBetween_serreGraph_clutch_inl_inl_inl_iff (h₁ : (serreGraph d₁).IsAcyclic)
    (h₂ : (serreGraph d₂).IsAcyclic) {u w : ι₁} (huw : Nonempty ((serreGraph d₁).Path u w))
    {x : ι₁} :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).IsBetween (.inl u) (.inl x) (.inl w) ↔
      (serreGraph d₁).IsBetween u x w :=
  (isBetween_serreGraph_clutch_inl_inl_iff (m₁ := m₁) (m₂ := m₂) h₁ h₂ huw).trans
    ⟨fun ⟨_, hy, hyx⟩ ↦ Sum.inl_injective hyx ▸ hy, fun h ↦ ⟨x, h, rfl⟩⟩

/-- Between components `u` and `w` of the second curve that are joined by a path, a component `x`
of the second curve lies between them in the clutching exactly when it does in the second curve.
Here the Serre graphs of both curves are acyclic. -/
theorem isBetween_serreGraph_clutch_inr_inr_inr_iff (h₁ : (serreGraph d₁).IsAcyclic)
    (h₂ : (serreGraph d₂).IsAcyclic) {u w : ι₂} (huw : Nonempty ((serreGraph d₂).Path u w))
    {x : ι₂} :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).IsBetween (.inr u) (.inr x) (.inr w) ↔
      (serreGraph d₂).IsBetween u x w :=
  (isBetween_serreGraph_clutch_inr_inr_iff (m₁ := m₁) (m₂ := m₂) h₁ h₂ huw).trans
    ⟨fun ⟨_, hy, hyx⟩ ↦ Sum.inr_injective hyx ▸ hy, fun h ↦ ⟨x, h, rfl⟩⟩

/-- A component `x` of the first curve lies between `.inl u` and a component of the second curve
in the clutching exactly when it lies between `u` and the first glued mark in the first curve. -/
theorem isBetween_serreGraph_clutch_inl_inl_inr_iff (h₁ : (serreGraph d₁).IsTree)
    (h₂ : (serreGraph d₂).IsTree) {u x : ι₁} {w : ι₂} :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).IsBetween (.inl u) (.inl x) (.inr w) ↔
      (serreGraph d₁).IsBetween u x (m₁.point none).1 :=
  (isBetween_serreGraph_clutch_inl_inr_iff (m₁ := m₁) (m₂ := m₂) h₁ h₂).trans
    ⟨fun h ↦ h.elim (fun ⟨_, hy, hyx⟩ ↦ Sum.inl_injective hyx ▸ hy)
      (fun ⟨_, _, hyx⟩ ↦ (Sum.inr_ne_inl hyx).elim), fun h ↦ .inl ⟨x, h, rfl⟩⟩

/-- A component `x` of the second curve lies between a component of the first curve and `.inr w`
in the clutching exactly when it lies between the second glued mark and `w` in the second
curve. -/
theorem isBetween_serreGraph_clutch_inl_inr_inr_iff (h₁ : (serreGraph d₁).IsTree)
    (h₂ : (serreGraph d₂).IsTree) {u : ι₁} {x w : ι₂} :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).IsBetween (.inl u) (.inr x) (.inr w) ↔
      (serreGraph d₂).IsBetween (m₂.point none).1 x w :=
  (isBetween_serreGraph_clutch_inl_inr_iff (m₁ := m₁) (m₂ := m₂) h₁ h₂).trans
    ⟨fun h ↦ h.elim (fun ⟨_, _, hyx⟩ ↦ (Sum.inl_ne_inr hyx).elim)
      (fun ⟨_, hy, hyx⟩ ↦ Sum.inr_injective hyx ▸ hy), fun h ↦ .inr ⟨x, h, rfl⟩⟩

/-- A component `x` of the second curve lies between `.inr u` and a component of the first curve
in the clutching exactly when it lies between `u` and the second glued mark in the second
curve. -/
theorem isBetween_serreGraph_clutch_inr_inr_inl_iff (h₁ : (serreGraph d₁).IsTree)
    (h₂ : (serreGraph d₂).IsTree) {u x : ι₂} {w : ι₁} :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).IsBetween (.inr u) (.inr x) (.inl w) ↔
      (serreGraph d₂).IsBetween u x (m₂.point none).1 :=
  (isBetween_serreGraph_clutch_inr_inl_iff (m₁ := m₁) (m₂ := m₂) h₁ h₂).trans
    ⟨fun h ↦ h.elim (fun ⟨_, hy, hyx⟩ ↦ Sum.inr_injective hyx ▸ hy)
      (fun ⟨_, _, hyx⟩ ↦ (Sum.inl_ne_inr hyx).elim), fun h ↦ .inl ⟨x, h, rfl⟩⟩

/-- A component `x` of the first curve lies between a component of the second curve and `.inl w`
in the clutching exactly when it lies between the first glued mark and `w` in the first curve. -/
theorem isBetween_serreGraph_clutch_inr_inl_inl_iff (h₁ : (serreGraph d₁).IsTree)
    (h₂ : (serreGraph d₂).IsTree) {u : ι₂} {x w : ι₁} :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).IsBetween (.inr u) (.inl x) (.inl w) ↔
      (serreGraph d₁).IsBetween (m₁.point none).1 x w :=
  (isBetween_serreGraph_clutch_inr_inl_iff (m₁ := m₁) (m₂ := m₂) h₁ h₂).trans
    ⟨fun h ↦ h.elim (fun ⟨_, _, hyx⟩ ↦ (Sum.inr_ne_inl hyx).elim)
      (fun ⟨_, hy, hyx⟩ ↦ Sum.inl_injective hyx ▸ hy), fun h ↦ .inr ⟨x, h, rfl⟩⟩

end Crosses

end TauCeti.NodalGluing

end
