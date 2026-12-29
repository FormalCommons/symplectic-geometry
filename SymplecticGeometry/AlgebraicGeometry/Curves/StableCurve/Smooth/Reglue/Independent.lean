/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Neck
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Plumbed
import SymplecticGeometry.Analysis.Matrix.FinTwoDisc
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Plumbed points on components that are not neighbours across a glued node

Let `C` be a tree of spheres with matrices `Z e` of Möbius coordinates at the branches `e` of its
nodes, node positions `σ` and gluing parameters `τ`, and write `Ẑ e = Z e * !![1, σ e; 0, 1]`.
Let `T v v'` be the transition matrix of the branch matrices `C.branchMatrix Ẑ τ`, which carries
homogeneous coordinates on `v'` to those on `v`. Assume that discs of radius `1` fit the
coordinates `Ẑ` and the gluing parameters (`TreeCurve.NeckDiscs` with radius `1`).

A point `w` of the plumbed domain of `v` that is at no node that stays lies outside the core of
radius `‖τ e.1‖` at every branch `e` on `v`, whether its node is glued or stays
(`TreeCurve.lt_norm_branchCoord_of_mem_regluePlumbedDomain`): at a node that stays, the core
is the moved flag point alone. So the necks of `Smooth/Plumbing/Smoothing/Neck.lean` apply to
it. Seen from another component `v`, the point `T v v' *ᵥ w'` of such a point `w'` of `v'` lies
in the open disc at the first branch `g` of the path from `v` to `v'`
(`TreeCurve.NeckDiscs.eq_or_norm_lt_transitionMatrix_mulVec_of_mem_regluePlumbedDomain`, from
`TreeCurve.NeckDiscs.eq_or_norm_lt_transitionMatrix_mulVec`), and in the core there unless the
path is `g` alone. If it is `g` alone and the node of `g` stays, the branch matrix of `g` has
rank one with image the moved flag point of `g`, which is the core there. In both cases `w`
lies outside the core at `g`, so `w` and `T v v' *ᵥ w'` are independent
(`TreeCurve.det_transitionMatrix_mulVec_ne_zero_of_mem_regluePlumbedDomain`). In particular this
holds when the path from `v` to `v'` crosses a node that stays
(`TreeCurve.det_transitionMatrix_mulVec_ne_zero_of_crosses`).

The moved flag point `Z e *ᵥ ![σ e, 1]` of a branch `e` on `v` whose node stays is kept apart in
the same way from the point `T v v' *ᵥ w'` when the path from `v` to `v'` does not cross `e`
(`TreeCurve.det_mulVec_transitionMatrix_mulVec_ne_zero_of_not_crosses`). For `v' = v` this is the
condition that `w'` is not at a node that stays. Otherwise the first branch `g` of the path is
neither `e` nor its reverse, so it lies over another node, and the disc at `g` misses the moved
flag point of `e`, while it contains `T v v' *ᵥ w'`.

## Main results

* `TreeCurve.NeckDiscs.eq_or_norm_lt_transitionMatrix_mulVec_of_mem_regluePlumbedDomain`: seen from
  another component, a plumbed point at no node that stays lies in the open unit disc at the first
  branch of the path, and in the core there unless the path is that branch alone.
* `TreeCurve.det_transitionMatrix_mulVec_ne_zero_of_mem_regluePlumbedDomain`:
  points of the plumbed domains of two components, at no node that stays, have independent
  vectors on the first one unless the components are equal or joined by a glued node.
* `SymplecticGeometry.StableCurve.TreeCurve.det_transitionMatrix_mulVec_ne_zero_of_crosses`:
  the same when the path between the components crosses a node that stays.
* `TreeCurve.det_mulVec_transitionMatrix_mulVec_ne_zero_of_not_crosses`: a plumbed point at no
  node that stays is not carried onto the moved flag point of a branch on the first component
  whose node stays, when the path between the components does not cross that branch.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open Matrix TauCeti NodalGluing
open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {K M : Type*} {C : TreeCurve (K ⊕ M)}
  {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {σ : (serreGraph C.data).E → ℂ}
  {τ : C.Flag → ℂ}

/-- **Neck discs of radius `1` place plumbed points.** Let discs of radius `1` fit the coordinates
`Z e * !![1, σ e; 0, 1]` and the gluing parameters `τ`, and let `w'` be a point of the plumbed
domain of `v'` that is at no node that stays. Then for every component `m`, either `v' = m`, or
the transition matrix of the branch matrices carries `w'` from `v'` to `m` into the open unit
disc of the coordinate at the branch `g` out of `m` that the path from `m` to `v'` crosses, and
into the closed disc of radius `‖τ g.1‖` there unless `v'` is the target of `g`. -/
theorem NeckDiscs.eq_or_norm_lt_transitionMatrix_mulVec_of_mem_regluePlumbedDomain
    {y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ}
    (h : C.NeckDiscs (fun e ↦ Z e * !![1, σ e; 0, 1]) y τ fun _ ↦ 1) (m : C.V) {v' : C.V}
    {w' : Fin 2 → ℂ} (hw' : w' ∈ C.regluePlumbedDomain Z σ τ v')
    (hn' : ¬ C.IsAtStayingNode Z σ τ v' w') :
    v' = m ∨ ∃ g, (serreGraph C.data).src g = m ∧ (serreGraph C.data).Crosses m v' g ∧
      ‖C.branchCoord Z σ g
          (C.transitionMatrix (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ) m v' *ᵥ w') 0‖ <
        ‖C.branchCoord Z σ g
          (C.transitionMatrix (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ) m v' *ᵥ w') 1‖ ∧
      (v' ≠ (serreGraph C.data).tgt g →
        ‖C.branchCoord Z σ g
            (C.transitionMatrix (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ) m v' *ᵥ w')
            0‖ ≤
          ‖τ g.1‖ * ‖C.branchCoord Z σ g
            (C.transitionMatrix (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ) m v' *ᵥ w')
            1‖) := by
  -- At the reverse of a branch that ends on `v'`, the point `w'` lies outside the core.
  have hP := h.eq_or_norm_lt_transitionMatrix_mulVec (m := m) (u := v') (P := w')
    fun g _ hg ↦ by
      have h := C.lt_norm_branchCoord_of_mem_regluePlumbedDomain hw' hn'
        ((serreGraph_src _).symm.trans ((SerreGraph.src_rev _ g).trans hg))
      rw [branchCoord_def, serreGraph_rev_fst] at h
      rwa [one_mul]
  simpa only [branchCoord_def, one_mul] using hP

/-- **Plumbed points on components that are not neighbours across a glued node are carried to
independent vectors.** Let discs of radius `1` fit the coordinates `Z e * !![1, σ e; 0, 1]` and
the gluing parameters `τ`. Let `v ≠ v'` be components that are not the two ends of a branch whose
node is glued, and let `w` and `w'` be points of the plumbed domains of `v` and of `v'` that are
at no node that stays. Then the transition matrix of the branch matrices carries `w'` to a vector
on `v` independent of `w`. -/
theorem det_transitionMatrix_mulVec_ne_zero_of_mem_regluePlumbedDomain
    {y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ}
    (h : C.NeckDiscs (fun e ↦ Z e * !![1, σ e; 0, 1]) y τ fun _ ↦ 1) {v v' : C.V}
    (hvv' : v ≠ v')
    (hτ : ∀ g, (serreGraph C.data).src g = v → (serreGraph C.data).tgt g = v' → τ g.1 = 0)
    {w w' : Fin 2 → ℂ} (hw : w ∈ C.regluePlumbedDomain Z σ τ v)
    (hw' : w' ∈ C.regluePlumbedDomain Z σ τ v') (hn : ¬ C.IsAtStayingNode Z σ τ v w)
    (hn' : ¬ C.IsAtStayingNode Z σ τ v' w') :
    (Matrix.of ![C.transitionMatrix (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ) v v' *ᵥ w',
      w]).det ≠ 0 := by
  -- Seen from `v`, the point `w'` lands in the open disc at the first branch `g` of the path.
  rcases h.eq_or_norm_lt_transitionMatrix_mulVec_of_mem_regluePlumbedDomain v hw' hn' with
    hvv | ⟨g, hg, -, hlt, hle⟩
  · exact absurd hvv.symm hvv'
  -- It lies in the core at `g`: by the necks if the path is longer than `g`, and because the
  -- branch matrix of `g` has rank one if the path is `g` alone, whose node then stays.
  have hcore : ‖C.branchCoord Z σ g
      (C.transitionMatrix (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ) v v' *ᵥ w') 0‖ ≤
      ‖τ g.1‖ * ‖C.branchCoord Z σ g
        (C.transitionMatrix (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ) v v' *ᵥ w') 1‖ := by
    by_cases hg' : v' = (serreGraph C.data).tgt g
    · have hτg := hτ g hg hg'.symm
      subst hg hg'
      have hb := C.adjugate_mulVec_branchMatrix_mulVec (fun e ↦ Z e * !![1, σ e; 0, 1]) τ g w'
      rw [branchCoord_def, C.transitionMatrix_src_tgt, hb]
      simp [hτg]
    · exact hle hg'
  have hout := C.lt_norm_branchCoord_of_mem_regluePlumbedDomain hw hn (e := g)
    ((serreGraph_src g).symm.trans hg)
  rw [branchCoord_def] at hcore hout hlt
  rw [Matrix.det_of_swap, neg_ne_zero]
  refine Matrix.det_ne_zero_of_norm_mulVec_lt_of_le (c := ‖τ g.1‖) (d := 1) (by rwa [one_mul])
    (by rwa [one_mul]) fun h₁ ↦ ?_
  rw [h₁, norm_zero] at hlt
  exact (norm_nonneg _).not_gt hlt

/-- **Across a node that stays, plumbed points are carried to independent vectors.** Let discs
of radius `1` fit the coordinates `Z e * !![1, σ e; 0, 1]` and the gluing parameters `τ`, and let
the path in the tree from `v` to `v'` cross a branch `f` whose node stays. For points `w` and `w'`
of the plumbed domains of `v` and of `v'` that are at no node that stays, the transition matrix of
the branch matrices carries `w'` to a vector on `v` independent of `w`. -/
theorem det_transitionMatrix_mulVec_ne_zero_of_crosses
    {y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ}
    (h : C.NeckDiscs (fun e ↦ Z e * !![1, σ e; 0, 1]) y τ fun _ ↦ 1) {v v' : C.V}
    {f : (serreGraph C.data).E} (hf : (serreGraph C.data).Crosses v v' f) (hτ : τ f.1 = 0)
    {w w' : Fin 2 → ℂ} (hw : w ∈ C.regluePlumbedDomain Z σ τ v)
    (hw' : w' ∈ C.regluePlumbedDomain Z σ τ v') (hn : ¬ C.IsAtStayingNode Z σ τ v w)
    (hn' : ¬ C.IsAtStayingNode Z σ τ v' w') :
    (Matrix.of ![C.transitionMatrix (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ) v v' *ᵥ w',
      w]).det ≠ 0 := by
  refine det_transitionMatrix_mulVec_ne_zero_of_mem_regluePlumbedDomain h ?_ ?_ hw hw' hn hn'
  · rintro rfl
    exact SerreGraph.not_crosses_self _ _ hf
  · rintro g rfl rfl
    rwa [(C.isTree.isAcyclic.crosses_src_tgt_iff g).1 hf] at hτ

/-- **Plumbed points are not carried onto the moved flag point of a staying branch they do not
cross.** Let discs of radius `1` fit the coordinates `Z e * !![1, σ e; 0, 1]`, the vectors `y` of
the special points and the gluing parameters `τ`, and let `y` give the flag point of a branch `e`
whose node stays its moved position `Z e *ᵥ ![σ e, 1]`. Let `u` be the source of `e`, and let the
path in the tree from `u` to `v'` not cross `e` (`v' = u` is allowed). For a point `w'` of the
plumbed domain of `v'` that is at no node that stays, the transition matrix of the branch matrices
carries `w'` to a vector on `u` independent of `Z e *ᵥ ![σ e, 1]`. -/
theorem det_mulVec_transitionMatrix_mulVec_ne_zero_of_not_crosses
    {y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ}
    (h : C.NeckDiscs (fun e ↦ Z e * !![1, σ e; 0, 1]) y τ fun _ ↦ 1)
    {e : (serreGraph C.data).E} (hy : y (.inl e) = Z e *ᵥ ![σ e, 1]) (hτ : τ e.1 = 0)
    {u v' : C.V} (hu : (serreGraph C.data).src e = u)
    (he : ¬ (serreGraph C.data).Crosses u v' e) {w' : Fin 2 → ℂ}
    (hw' : w' ∈ C.regluePlumbedDomain Z σ τ v') (hn' : ¬ C.IsAtStayingNode Z σ τ v' w') :
    (Matrix.of ![Z e *ᵥ ![σ e, 1],
      C.transitionMatrix (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ) u v' *ᵥ w']).det ≠
        0 := by
  -- Seen from `u`, the point `w'` stays on `u` or lands in the open disc at the first branch `g`
  -- of the path.
  rcases h.eq_or_norm_lt_transitionMatrix_mulVec_of_mem_regluePlumbedDomain u hw' hn' with
    rfl | ⟨g, hg, hcr, hlt, -⟩
  · -- On `u` itself, `w'` is not at the node of `e`, which stays.
    rw [C.transitionMatrix_self, Matrix.one_mulVec]
    exact C.not_isAtStayingNode_iff.1 hn' e ((serreGraph_src e).symm.trans hu) hτ
  -- The branch `g` lies over another node than `e`, since `u` lies between the target of `e`
  -- and `v'`.
  have hue : (serreGraph C.data).Crosses u ((serreGraph C.data).tgt e) e :=
    hu ▸ (C.isTree.isAcyclic.crosses_src_tgt_iff e).2 rfl
  have hge : g.1 ≠ e.1 := (fst_ne_fst_of_isBetween C.isTree.isAcyclic
    ((C.isTree.isAcyclic.isBetween_iff_not_crosses hu hue (C.isTree.nonempty_path u v')).2 he)
    hu hue hg hcr).symm
  -- So the moved flag point of `e` lies outside the closed disc at `g`.
  have hout := h.lt_norm g (.inl e)
    (by rw [Marking.fst_specialPoint_inl, Marking.fst_specialPoint_inl, hg, hu])
    fun h' ↦ hge (by rw [Sum.inl_injective h'])
  rw [hy] at hout
  rw [branchCoord_def] at hlt
  exact (Matrix.det_ne_zero_of_norm_mulVec_lt hout (by rwa [one_mul])).1

end TreeCurve

end SymplecticGeometry.StableCurve

end
