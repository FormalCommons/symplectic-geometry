/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree.PointToward
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.Combinatorics.Graph.Serre.Leaf

/-!
# Projections of the marks onto the components of a stable tree

On a stable tree of spheres `C : TreeCurve L`, every component carries at least three special
points. This file shows that the marks see all of them:

* beyond each branch of the tree lie the marks of at least two labels
  (`TreeCurve.exists_ne_crosses`), because a component beyond the branch that is farthest from
  its source has only one branch, and so carries two marks;
* hence every special point of a component `v`, a mark on `v` or the flag point of a branch out of
  `v`, is the projection onto `v` of some mark (`TreeCurve.exists_pointToward_eq`);
* so every component is seen by three labels, whose marks project onto it to pairwise distinct
  points (`TreeCurve.exists_embedding_injective_pointToward`), and for any point of the sphere
  two marks project onto a given component at distinct points other than it
  (`TreeCurve.exists_pointToward_ne_ne`).

The proof of `TreeCurve.exists_ne_crosses` adapts that of Tau Ceti's
`TauCeti.NodalGluing.Marking.exists_ne_apply_eq_of_isTree` to the set of components beyond a
branch: a farthest component of the set has one branch
(`TauCeti.SerreGraph.IsTree.exists_crosses_and_degree_eq_one`), so stability puts two marks on it.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.exists_ne_crosses`: beyond each branch of a stable
  tree lie two marks.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_pointToward_eq`: every special point of a
  component of a stable tree is the projection of a mark.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_embedding_injective_pointToward`: every
  component of a stable tree is seen by three labels.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_pointToward_ne_ne`: on a component of a
  stable tree, two marks project to distinct points other than a given point.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_crosses_pointToward_ne`: beyond each branch
  of a stable tree, two marks project onto its target at distinct points.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_crosses_crosses_rev_pointToward_ne`: on each
  side of a branch of a stable tree, two marks, such that two on one side and one on the other
  project onto an end of the branch at distinct points.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

open Function Set TauCeti NodalGluing

namespace SymplecticGeometry.StableCurve.TreeCurve

universe u

variable {L : Type u} {C : TreeCurve L}

/-- **Two marks lie beyond each branch of a stable tree.** For every branch `e` of a stable tree
of spheres, the path in the tree from the source of `e` to the components of the marks of two
distinct labels crosses `e`: a component beyond `e` farthest from the source of `e` meets no other
branch, so it carries at least two marks. -/
theorem exists_ne_crosses [Fintype L] (hC : C.IsStable) (e : (serreGraph C.data).E) :
    ∃ i j, i ≠ j ∧ (serreGraph C.data).Crosses ((serreGraph C.data).src e)
      (C.marking.point i).1 e ∧
      (serreGraph C.data).Crosses ((serreGraph C.data).src e) (C.marking.point j).1 e := by
  obtain ⟨w, hw, hdeg⟩ := C.isTree.exists_crosses_and_degree_eq_one e
  -- `w` has one branch, so it carries at least two marks.
  have hmarks : 1 < {l | (C.marking.point l).1 = w}.encard := by
    by_contra hle
    have h := ((C.isStable_iff_forall_two_lt_encard.1 hC w).trans_le
      (C.marking.encard_specialPoints_le_degree_add w)).trans_le
      (add_le_add hdeg.le (not_lt.1 hle))
    exact absurd h (by decide)
  obtain ⟨i, j, hi, hj, hij⟩ := Set.one_lt_encard_iff.1 hmarks
  rw [Set.mem_ofPred] at hi hj
  exact ⟨i, j, hij, hi ▸ hw, hj ▸ hw⟩

/-- **Every special point of a component of a stable tree is a projection.** On a stable tree of
spheres, each special point of a component `v`, a mark on `v` or the flag point of a branch out of
`v`, is the projection onto `v` of the mark of some label. -/
theorem exists_pointToward_eq [Fintype L] (hC : C.IsStable) {v : C.V} {x : OnePoint ℂ}
    (hx : x ∈ C.marking.specialPoints v) : ∃ i, C.pointToward v i = x := by
  rcases exists_flagPointToward_eq_or_exists_pointToward_eq hx with ⟨w, hwv, rfl⟩ | h
  · obtain ⟨i, -, -, hi, -⟩ := exists_ne_crosses hC (C.dartToward hwv.symm)
    rw [src_dartToward] at hi
    exact ⟨i, by rw [pointToward_eq_flagPoint (src_dartToward _) hi, flagPoint_dartToward]⟩
  · exact h


/-- **Every component of a stable tree is seen by three labels.** For each component `v` of a
stable tree of spheres there are three distinct labels whose marks project onto `v` to pairwise
distinct points. -/
theorem exists_embedding_injective_pointToward [Fintype L] (hC : C.IsStable) (v : C.V) :
    ∃ q : Fin 3 ↪ L, Injective fun k ↦ C.pointToward v (q k) := by
  obtain ⟨p, hp, hpinj⟩ := (Set.le_encard_iff_exists_fin_injective _ 3).1
    (Order.add_one_le_of_lt (C.isStable_iff_forall_two_lt_encard.1 hC v))
  choose q hq using fun k ↦ exists_pointToward_eq hC (hp k)
  have hinj : Injective fun k ↦ C.pointToward v (q k) := by simpa only [hq] using hpinj
  exact ⟨⟨q, hinj.of_comp⟩, hinj⟩

/-- **Two marks away from a point of a component.** On a component `u` of a stable tree and for
any point `x` of the sphere, there are two labels whose marks project onto `u` at distinct points,
neither of which is `x`. -/
theorem exists_pointToward_ne_ne [Fintype L] (hC : C.IsStable) (u : C.V) (x : OnePoint ℂ) :
    ∃ i j : L, C.pointToward u i ≠ C.pointToward u j ∧ C.pointToward u i ≠ x ∧
      C.pointToward u j ≠ x := by
  set s := C.marking.specialPoints u
  have h3 : 2 < s.encard := C.isStable_iff_forall_two_lt_encard.1 hC u
  have h2 : 1 < (s \ {x}).encard := by
    have := h3.trans_le (Set.encard_le_encard_sdiff_add_encard s {x})
    rw [Set.encard_singleton, ← one_add_one_eq_two] at this
    exact (ENat.add_lt_add_iff_right ENat.one_ne_top).1 this
  obtain ⟨y, z, hy, hz, hyz⟩ := Set.one_lt_encard_iff.1 h2
  obtain ⟨i, hi⟩ := exists_pointToward_eq hC hy.1
  obtain ⟨j, hj⟩ := exists_pointToward_eq hC hz.1
  exact ⟨i, j, hi ▸ hj ▸ hyz, hi ▸ hy.2, hj ▸ hz.2⟩

/-- **Two marks beyond a branch with distinct projections.** For every branch `e` of a stable
tree, there are two labels whose marks lie beyond `e`, seen from its source, and project onto
the target of `e` at distinct points. -/
theorem exists_crosses_pointToward_ne [Fintype L] (hC : C.IsStable)
    (e : (serreGraph C.data).E) :
    ∃ i j : L, C.pointToward ((serreGraph C.data).tgt e) i ≠
        C.pointToward ((serreGraph C.data).tgt e) j ∧
      (serreGraph C.data).Crosses ((serreGraph C.data).src e) (C.marking.point i).1 e ∧
      (serreGraph C.data).Crosses ((serreGraph C.data).src e) (C.marking.point j).1 e := by
  obtain ⟨i, j, hij, hi, hj⟩ := exists_pointToward_ne_ne hC ((serreGraph C.data).tgt e)
    (flagPoint C.data ((serreGraph C.data).rev e)).2
  -- A mark that does not project to the flag point of the reverse of `e` lies beyond `e`.
  have key (k : L) (hk : C.pointToward ((serreGraph C.data).tgt e) k ≠
      (flagPoint C.data ((serreGraph C.data).rev e)).2) :
      (serreGraph C.data).Crosses ((serreGraph C.data).src e) (C.marking.point k).1 e :=
    (C.isTree.crosses_src_or_crosses_tgt e _).resolve_right fun h ↦
      hk ((pointToward_eq_flagPoint_iff (SerreGraph.src_rev _ e)).2 (SerreGraph.crosses_rev.2 h))
  exact ⟨i, j, hij, key i hi, key j hj⟩

/-- **Two marks on each side of a branch, with distinct projections.** For every branch `e` of a
stable tree, there are labels `i`, `j` whose marks lie beyond `e`, seen from its source, and
labels `k`, `l` whose marks lie beyond the reverse of `e`, seen from its target, such that `i`,
`j`, `k` project onto the target of `e` at pairwise distinct points and `k`, `l`, `i` project
onto the source of `e` at pairwise distinct points. -/
theorem exists_crosses_crosses_rev_pointToward_ne [Fintype L] (hC : C.IsStable)
    (e : (serreGraph C.data).E) :
    ∃ i j k l : L,
      (serreGraph C.data).Crosses ((serreGraph C.data).src e) (C.marking.point i).1 e ∧
      (serreGraph C.data).Crosses ((serreGraph C.data).src e) (C.marking.point j).1 e ∧
      (serreGraph C.data).Crosses ((serreGraph C.data).tgt e) (C.marking.point k).1
        ((serreGraph C.data).rev e) ∧
      (serreGraph C.data).Crosses ((serreGraph C.data).tgt e) (C.marking.point l).1
        ((serreGraph C.data).rev e) ∧
      C.pointToward ((serreGraph C.data).tgt e) i ≠ C.pointToward ((serreGraph C.data).tgt e) j ∧
      C.pointToward ((serreGraph C.data).tgt e) i ≠ C.pointToward ((serreGraph C.data).tgt e) k ∧
      C.pointToward ((serreGraph C.data).tgt e) j ≠ C.pointToward ((serreGraph C.data).tgt e) k ∧
      C.pointToward ((serreGraph C.data).src e) k ≠ C.pointToward ((serreGraph C.data).src e) l ∧
      C.pointToward ((serreGraph C.data).src e) k ≠ C.pointToward ((serreGraph C.data).src e) i ∧
      C.pointToward ((serreGraph C.data).src e) l ≠
        C.pointToward ((serreGraph C.data).src e) i := by
  obtain ⟨i, j, hij, hci, hcj⟩ := exists_crosses_pointToward_ne hC e
  obtain ⟨k, l, hkl, hck, hcl⟩ := exists_crosses_pointToward_ne hC ((serreGraph C.data).rev e)
  -- On the target of `e`, the marks beyond its reverse project to the flag point of the reverse
  -- and those beyond `e` do not; on its source, the same with `e` and its reverse swapped.
  have hk := pointToward_tgt_ne_flagPoint_rev hck
  have hl := pointToward_tgt_ne_flagPoint_rev hcl
  rw [SerreGraph.src_rev] at hck hcl
  rw [SerreGraph.tgt_rev] at hkl hk hl
  rw [SerreGraph.rev_rev] at hk hl
  have pk := pointToward_eq_flagPoint (SerreGraph.src_rev _ e) hck
  have pi := pointToward_eq_flagPoint rfl hci
  have hi := pointToward_tgt_ne_flagPoint_rev hci
  have hj := pointToward_tgt_ne_flagPoint_rev hcj
  exact ⟨i, j, k, l, hci, hcj, hck, hcl, hij, fun h ↦ hi (h.trans pk),
    fun h ↦ hj (h.trans pk), hkl, fun h ↦ hk (h.trans pi), fun h ↦ hl (h.trans pi)⟩

end SymplecticGeometry.StableCurve.TreeCurve

end
