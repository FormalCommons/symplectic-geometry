/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Restrict
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Contraction
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
public import TauCeti.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.Combinatorics.Graph.Serre.Leaf
import SymplecticGeometry.Data.Sigma.Basic

/-!
# The Serre graph of a curve with a component deleted

Deleting a component `v` from flag-pair data `d` (Tau Ceti's
`TauCeti.NodalGluing.FlagPairData.deleteComponent`) keeps the other components and the nodes
with no branch on `v`: it is the restriction of `d` to the components other than `v`, so its
Serre graph is the subgraph of `serreGraph d` induced on those components
(`TauCeti.NodalGluing.serreGraphRestrictIso`).

When `v` is a tail, it is a leaf of the Serre graph, so the other components form a convex set.
Deleting a tail from a curve whose Serre graph is a tree thus leaves a curve whose Serre graph is a
tree (`TauCeti.NodalGluing.isTree_serreGraph_deleteComponent_of_tail`), and the paths between the
remaining components cross the same branches as before
(`TauCeti.NodalGluing.crosses_serreGraph_deleteComponent_iff_of_tail`). Both are the cases of
the complement of a tail of `TauCeti.NodalGluing.isTree_serreGraph_restrict` and
`TauCeti.NodalGluing.crosses_serreGraph_restrict_iff`.

## Main results

* `TauCeti.NodalGluing.FlagPairData.deleteComponent_eq_restrict`: deleting a component is
  restricting to the others.
* `TauCeti.NodalGluing.crosses_flagPoint_of_tail`: the branch of a tail leads to the component
  that the tail is attached to.
* `TauCeti.NodalGluing.isTree_serreGraph_deleteComponent_of_tail`: deleting a tail of a tree of
  components leaves a tree.
* `TauCeti.NodalGluing.crosses_serreGraph_deleteComponent_iff_of_tail`: deleting a tail does not
  change which branches the paths between the other components cross.

## References

* J.-P. Serre, *Trees*, Chapter I, §2.2, for subtrees.
-/

public section

namespace TauCeti.NodalGluing

open SerreGraph

variable {ι Flag : Type*} {X : ι → Type*} (d : FlagPairData ι Flag X) (v : ι)

/-- Deleting a component is restricting to the others: `d.deleteComponent v = d.restrict {v}ᶜ`.
The types of the two sides agree only up to unfolding membership in `{v}ᶜ`: the equality transports
results on `d.restrict {v}ᶜ` by `▸`, but after `rw` or `simp` with it the `restrict` lemmas do not
apply. -/
theorem FlagPairData.deleteComponent_eq_restrict : d.deleteComponent v = d.restrict {v}ᶜ :=
  FlagPairData.ext fun p ↦ Sigma.map_val_injective
    ((sigmaMap_flagPoint_deleteComponent p).trans
      (sigmaMap_flagPoint_restrict (d := d) (S := {v}ᶜ) p).symm)

variable {d v} {p₀ : Flag × Bool}

/-- The components other than a tail form a convex set of the Serre graph. -/
theorem isConvex_compl_singleton_of_tail (htail : ∀ p, (flagPoint d p).1 = v ↔ p = p₀) :
    (serreGraph d).IsConvex {v}ᶜ :=
  isConvex_compl_singleton_of_subsingleton fun p hp q hq ↦
    ((htail p).1 hp).trans ((htail q).1 hq).symm

/-- The branch `p₀` of a tail `v` goes from `v` to the component that the tail is attached to,
the component of the other point of its node. -/
theorem crosses_flagPoint_of_tail (htail : ∀ p, (flagPoint d p).1 = v ↔ p = p₀) :
    (serreGraph d).Crosses v (flagPoint d (p₀.1, !p₀.2)).1 p₀ := by
  have hp₀ : (flagPoint d p₀).1 = v := (htail p₀).2 rfl
  have h := SerreGraph.crosses_src_tgt (Γ := serreGraph d) (e := p₀)
    (by rw [serreGraph_src, serreGraph_tgt, hp₀]; exact (fst_flagPoint_ne_of_tail htail).symm)
  rwa [serreGraph_src, serreGraph_tgt, hp₀] at h

/-- **Deleting a tail of a tree leaves a tree.** If the Serre graph of `d` is a tree and `v` is a
tail, the Serre graph of `d.deleteComponent v` is a tree. -/
theorem isTree_serreGraph_deleteComponent_of_tail (hT : (serreGraph d).IsTree)
    (htail : ∀ p, (flagPoint d p).1 = v ↔ p = p₀) :
    (serreGraph (d.deleteComponent v)).IsTree :=
  d.deleteComponent_eq_restrict v ▸ isTree_serreGraph_restrict hT
    (isConvex_compl_singleton_of_tail htail) ⟨_, fst_flagPoint_ne_of_tail htail⟩

/-- **Deleting a tail keeps the crossings.** For a tail `v` and components `a`, `b` other than `v`,
a branch of the curve with `v` deleted is crossed from `a` to `b` exactly when the same branch of
`d` is. -/
theorem crosses_serreGraph_deleteComponent_iff_of_tail
    (htail : ∀ p, (flagPoint d p).1 = v ↔ p = p₀) {a b : {i // i ≠ v}}
    {p : {f : Flag // d.fst f ≠ v ∧ d.snd f ≠ v} × Bool} :
    (serreGraph (d.deleteComponent v)).Crosses a b p ↔
      (serreGraph d).Crosses a.val b.val (p.1.val, p.2) :=
  d.deleteComponent_eq_restrict v ▸ crosses_serreGraph_restrict_iff
    (isConvex_compl_singleton_of_tail htail)

end TauCeti.NodalGluing

end
