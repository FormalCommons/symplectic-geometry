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

The branch matrix of `e` sends `w'` to a nonzero multiple of `w`
(`TreeCurve.exists_branchMatrix_mulVec_eq_smul`), and its product with the branch matrix of
`e.rev` is a nonzero scalar (`TreeCurve.branchMatrix_mul_branchMatrix_rev`). At each quadruple
`q`, the components on which the two cross ratios are computed are equal, or they are `v` and
`v'` (`TreeCurve.plumbComponent_markAt_eq_or`). On a common component, the vectors of the marks for
the two places of the new mark agree up to nonzero scalars
(`TreeCurve.exists_smul_markVector_markAt_eq`); on `v` and `v'`, the branch matrix of `e` carries
the vectors on `v'` to nonzero multiples of those on `v`
(`TreeCurve.exists_mulVec_markVector_markAt_eq_smul`). The cross ratio of four vectors changes
neither under nonzero scalars nor under an invertible matrix
(`TreeCurve.projDiv_crossRatioNum_eq_of_smul_mulVec_markVector_eq`).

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
  have hdet (f : (serreGraph C.data).E) (hf : (Z f).det ≠ 0) :
      (Z f * !![1, σ f; 0, 1]).det ≠ 0 := by
    simpa [det_mul, det_fin_two_of] using hf
  obtain ⟨c, hc, hcw⟩ := C.exists_branchMatrix_mulVec_eq_smul (fun e ↦ Z e * !![1, σ e; 0, 1])
    hτ (hdet e hZ) h1 h1' h
  have hk := mul_ne_zero hτ (mul_ne_zero (hdet e hZ) (hdet _ hZ'))
  have hM := C.branchMatrix_mul_branchMatrix_rev (fun e ↦ Z e * !![1, σ e; 0, 1]) τ e
  funext q
  simp only [reglueMoveCrossRatios_def, branchCrossRatios_def, branchMatrix_withMarking]
  rcases plumbComponent_markAt_eq_or hv hv' hz hz' q with hq | ⟨hq, hq'⟩
  · rw [hq]
    choose d hd hdv using C.exists_smul_markVector_markAt_eq hv hv' hz hz' hc hk hcw hM
      (C.reglueMarks y x) ((C.markAt v' z' hz').plumbComponent q)
    exact projDiv_crossRatioNum_eq_of_smul_mulVec_markVector_eq 1 (by simp) (fun i ↦ d (q i))
      (fun i ↦ hd _) fun i ↦ by rw [one_mulVec, hdv]
  · rw [hq, hq']
    choose d hd hdv using C.exists_mulVec_markVector_markAt_eq_smul hv hv' hz hz' hc hk hcw hM
      (C.reglueMarks y x)
    refine (projDiv_crossRatioNum_eq_of_smul_mulVec_markVector_eq
      (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ e)
      (C.det_branchMatrix_ne_zero (Z := fun e ↦ Z e * !![1, σ e; 0, 1]) hτ (hdet e hZ)
        (hdet _ hZ')) (fun i ↦ (d (q i))⁻¹) (fun i ↦ inv_ne_zero (hd _)) fun i ↦ ?_).symm
    rw [hdv, smul_smul, inv_mul_cancel₀ (hd _), one_smul]

end TreeCurve

end SymplecticGeometry.StableCurve

end
