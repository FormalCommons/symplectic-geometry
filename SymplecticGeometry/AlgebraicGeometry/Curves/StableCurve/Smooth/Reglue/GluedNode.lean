/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.SplitNode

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

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.reglueMoveCrossRatios_eq_of_branch`: points related
  by the plumbing at a glued node give the same cross ratios of the regluing with an extra point.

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

end TreeCurve

end SymplecticGeometry.StableCurve

end
