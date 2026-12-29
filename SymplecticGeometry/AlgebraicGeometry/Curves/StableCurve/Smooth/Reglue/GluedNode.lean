/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.SplitNode
import SymplecticGeometry.Combinatorics.Graph.Serre.Between

/-!
# The extra point at a glued node

Let `C` be a tree of spheres with matrices `Z e` of Möbius coordinates at the branches `e` of its
nodes, node positions `σ` and gluing parameters `τ`, and write `Ẑ e = Z e * !![1, σ e; 0, 1]` for
the moved coordinate matrices. Let `e` be a branch from the component `v` to the component `v'`
whose node is glued (`τ e.1 ≠ 0`), with `Z e` and `Z e.rev` invertible. Two homogeneous
coordinates `w` on `v` and `w'` on `v'` are related by the plumbing at the node of `e` when
`a = adjugate (Ẑ e) *ᵥ w` and `a' = adjugate (Ẑ e.rev) *ᵥ w'` have `a 1 ≠ 0`, `a' 1 ≠ 0` and
`(a 0 / a 1) * (a' 0 / a' 1) = τ e.1`. Then the cross ratios of the regluing with an extra point,
computed with the new mark at `w` on `v` and at `w'` on `v'`, are the same
(`TreeCurve.reglueMoveCrossRatios_eq_of_branch`).

This is the case `m = C.reglueMarks y x` of
`TreeCurve.branchCrossRatios_markAt_eq_of_branch` in `Smooth/Plumbing/SplitNode.lean`, which
holds for any tree of spheres and any coordinates `m` of the old marks.

Along a path of glued nodes the extra point moves by the transition matrix. With finitely many
marks, let every `Z e` be invertible and every branch on the path in the tree from `v` to `v'`
have a glued node. Then the cross ratios of the regluing with the new mark at `w'` on `v'` are
those with the new mark on `v` at the image of `w'` under the transition matrix from `v` to `v'`
of the moved branch matrices
(`TreeCurve.reglueMoveCrossRatios_eq_transitionMatrix_mulVec`). The proof goes along the path
(`TauCeti.SerreGraph.crosses_induction`), splitting off its first branch
(`TreeCurve.transitionMatrix_eq_mul_of_crosses`) and crossing it at a point of its target that
is not special (`TreeCurve.branchCrossRatios_markAt_eq_branchMatrix_mulVec`).

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.reglueMoveCrossRatios_eq_of_branch`: points related
  by the plumbing at a glued node give the same cross ratios of the regluing with an extra point.
* `SymplecticGeometry.StableCurve.TreeCurve.reglueMoveCrossRatios_eq_transitionMatrix_mulVec`:
  along glued nodes, the extra point moves by the transition matrix.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open Matrix TauCeti NodalGluing
open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {K M : Type*} (C : TreeCurve (K ⊕ M))

/-- **Points related at a glued node give the same cross ratios of the regluing with an extra
point.** Let the branch `e` join the component `v` to the component `v'`, with `τ e.1 ≠ 0` and
`Z e`, `Z e.rev` invertible, and write `Ẑ e = Z e * !![1, σ e; 0, 1]`. Let
`a = adjugate (Ẑ e) *ᵥ w` and `a' = adjugate (Ẑ e.rev) *ᵥ w'` have `a 1 ≠ 0`, `a' 1 ≠ 0` and
`(a 0 / a 1) * (a' 0 / a' 1) = τ e.1`, so that the points `w` of `v` and `w'` of `v'` are
identified by the plumbing at the node of `e`. Then for points `z` of `v` and `z'` of `v'` that
are not special, the cross ratios of the regluing with the new mark at `w` on `v` and at `w'` on
`v'` agree. -/
theorem reglueMoveCrossRatios_eq_of_branch {e : (serreGraph C.data).E} {v v' : C.V}
    (hv : (serreGraph C.data).src e = v) (hv' : (serreGraph C.data).tgt e = v')
    {z z' : OnePoint ℂ} (hz : z ∉ C.marking.specialPoints v)
    (hz' : z' ∉ C.marking.specialPoints v') (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) {w w' : Fin 2 → ℂ} (hτ : τ e.1 ≠ 0)
    (hZ : (Z e).det ≠ 0) (hZ' : (Z ((serreGraph C.data).rev e)).det ≠ 0)
    (h1 : (adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 1 ≠ 0)
    (h1' : (adjugate (Z ((serreGraph C.data).rev e) *
      !![1, σ ((serreGraph C.data).rev e); 0, 1]) *ᵥ w') 1 ≠ 0)
    (h : (adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 0 /
        (adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 1 *
      ((adjugate (Z ((serreGraph C.data).rev e) *
          !![1, σ ((serreGraph C.data).rev e); 0, 1]) *ᵥ w') 0 /
        (adjugate (Z ((serreGraph C.data).rev e) *
          !![1, σ ((serreGraph C.data).rev e); 0, 1]) *ᵥ w') 1) = τ e.1) :
    C.reglueMoveCrossRatios hz y Z σ τ x w = C.reglueMoveCrossRatios hz' y Z σ τ x w' := by
  rw [reglueMoveCrossRatios_def, reglueMoveCrossRatios_def]
  exact branchCrossRatios_markAt_eq_of_branch hv hv' hz hz' Z σ τ hτ hZ hZ' h1 h1' h
      (C.reglueMarks y x)

/-- **Moving the extra point along glued nodes by the transition matrix.** Let there be finitely
many marks, let every `Z e` be invertible, and let every branch `e` on the path in the tree from
the component `v` to the component `v'` have a glued node, `τ e.1 ≠ 0`. Write `T` for
the transition matrix from `v` to `v'` of the moved branch matrices, for
`Ẑ e = Z e * !![1, σ e; 0, 1]`. Then for points `z` of `v` and `z'` of `v'` that are not special,
and any `w'`, the cross ratios of the regluing with the new mark at `w'` on `v'` are those with
the new mark at `T *ᵥ w'` on `v`. -/
theorem reglueMoveCrossRatios_eq_transitionMatrix_mulVec [Finite K] [Finite M] {v v' : C.V}
    {z z' : OnePoint ℂ} (hz : z ∉ C.marking.specialPoints v)
    (hz' : z' ∉ C.marking.specialPoints v')
    (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) (hZ : ∀ e, (Z e).det ≠ 0)
    (hτ : ∀ e, (serreGraph C.data).Crosses v v' e → τ e.1 ≠ 0) (w' : Fin 2 → ℂ) :
    C.reglueMoveCrossRatios hz' y Z σ τ x w' = C.reglueMoveCrossRatios hz y Z σ τ x
      (C.transitionMatrix (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ) v v' *ᵥ w') := by
  set B := C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ
  refine SerreGraph.crosses_induction (motive := fun u ↦ ∀ {z : OnePoint ℂ}
      (hz : z ∉ C.marking.specialPoints u), C.reglueMoveCrossRatios hz' y Z σ τ x w' =
        C.reglueMoveCrossRatios hz y Z σ τ x (C.transitionMatrix B u v' *ᵥ w'))
    (C.isTree.nonempty_path v v') (fun hz ↦ ?_) (fun e he ih z hz ↦ ?_) hz
  · rw [transitionMatrix_self, one_mulVec]
    exact C.reglueMoveCrossRatios_congr hz' hz y Z σ τ x w'
  · -- Cross `e` at a point `z₁` of its target that is not special.
    obtain ⟨z₁, hz₁⟩ :=
      (C.marking.finite_specialPoints ((serreGraph C.data).tgt e)).infinite_compl.nonempty
    rw [ih hz₁, C.transitionMatrix_eq_mul_of_crosses B he.crosses_src, ← mulVec_mulVec,
      reglueMoveCrossRatios_def, reglueMoveCrossRatios_def]
    exact branchCrossRatios_markAt_eq_branchMatrix_mulVec rfl rfl hz hz₁ Z σ τ (hτ e he) (hZ e)
      (hZ _) _ _

end TreeCurve

end SymplecticGeometry.StableCurve

end
