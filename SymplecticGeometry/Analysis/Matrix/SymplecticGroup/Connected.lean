/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.SymplecticGroup
import SymplecticGeometry.Analysis.CStarAlgebra.Matrix
import SymplecticGeometry.Analysis.Matrix.L2OpNorm
import SymplecticGeometry.LinearAlgebra.Symplectic.Standard.Matrix
import TauCeti.Geometry.Symplectic.QuasiPeriodicFrame
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Smooth paths in the real symplectic group

Any two real symplectic matrices are joined by a smooth path of symplectic matrices
(`Matrix.exists_contDiff_path_symplecticGroup`). Tau Ceti's
`Matrix.isPathConnected_symplecticGroup` gives a continuous path; this file makes it smooth.

The matrix `A⁻¹ B` is symplectic, so the continuous linear map `Matrix.toEuclideanCLM (A⁻¹ B)`
preserves the standard form `stdForm`
(`SymplecticGeometry.mem_symplecticGroup_iff_forall_stdForm_toEuclideanCLM`). Tau Ceti's
`TauCeti.SymplecticForm.exists_contDiff_symplectic_path` joins `1` to this map by a smooth path
`S` of maps preserving `stdForm`, and the path of matrices is
`t ↦ A * Matrix.toEuclideanCLM.symm (S t)`.

Smoothness is stated for the entrywise norm `Matrix.Norms.Elementwise`, and for the ℓ² operator
norm `Matrix.Norms.L2Operator` in `Matrix.exists_contDiff_path_symplecticGroup_l2Op`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Section 2.2.
-/

public section

open scoped ContDiff

open SymplecticGeometry

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Elementwise in
/-- **Smooth paths in the real symplectic group.** Any two real symplectic matrices `A` and `B`
are joined by a smooth path `γ : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ` of symplectic matrices with
`γ 0 = A` and `γ 1 = B`, smooth for the entrywise norm `Matrix.Norms.Elementwise`. -/
theorem exists_contDiff_path_symplecticGroup {A B : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hA : A ∈ symplecticGroup n ℝ) (hB : B ∈ symplecticGroup n ℝ) :
    ∃ γ : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ, ContDiff ℝ ∞ γ ∧
      (∀ t, γ t ∈ symplecticGroup n ℝ) ∧ γ 0 = A ∧ γ 1 = B := by
  set e := toEuclideanCLMContinuousLinearEquiv (n := n ⊕ n) (𝕜 := ℝ)
  have hC : A⁻¹ * B ∈ symplecticGroup n ℝ :=
    Submonoid.mul_mem _ (SymplecticGroup.nonsing_inv_mem_iff.2 hA) hB
  obtain ⟨S, hS, hSω, hS0, hS1⟩ := (stdForm n).exists_contDiff_symplectic_path (e (A⁻¹ * B))
    (by simpa only [e, coe_toEuclideanCLMContinuousLinearEquiv] using
      mem_symplecticGroup_iff_forall_stdForm_toEuclideanCLM.1 hC)
  -- Left multiplication by `A` is taken in the normed algebra of continuous linear maps, where
  -- `ContDiff.mul` applies; the entrywise norm on matrices is not an algebra norm.
  have hγ (t : ℝ) : e.symm (e A * S t) = A * e.symm (S t) := by
    simp only [e, coe_toEuclideanCLMContinuousLinearEquiv_symm,
      coe_toEuclideanCLMContinuousLinearEquiv, map_mul, StarAlgEquiv.symm_apply_apply]
  refine ⟨fun t ↦ e.symm (e A * S t), e.symm.contDiff.comp (contDiff_const.mul hS),
    fun t ↦ ?_, ?_, ?_⟩ <;> simp only [hγ]
  · refine Submonoid.mul_mem _ hA (mem_symplecticGroup_iff_forall_stdForm_toEuclideanCLM.2
      fun v w ↦ ?_)
    rw [← coe_toEuclideanCLMContinuousLinearEquiv, ContinuousLinearEquiv.apply_symm_apply, hSω]
  · rw [hS0 0 le_rfl, coe_toEuclideanCLMContinuousLinearEquiv_symm, map_one, mul_one]
  · rw [hS1 1 le_rfl, ContinuousLinearEquiv.symm_apply_apply, ← mul_assoc,
      mul_nonsing_inv A (SymplecticGroup.symplectic_det hA), one_mul]

open scoped Matrix.Norms.L2Operator in
/-- Any two real symplectic matrices `A` and `B` are joined by a path
`γ : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ` of symplectic matrices with `γ 0 = A` and `γ 1 = B`, smooth
for the ℓ² operator norm `Matrix.Norms.L2Operator`. -/
theorem exists_contDiff_path_symplecticGroup_l2Op {A B : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hA : A ∈ symplecticGroup n ℝ) (hB : B ∈ symplecticGroup n ℝ) :
    ∃ γ : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ, ContDiff ℝ ∞ γ ∧
      (∀ t, γ t ∈ symplecticGroup n ℝ) ∧ γ 0 = A ∧ γ 1 = B := by
  obtain ⟨γ, hγ, h⟩ := exists_contDiff_path_symplecticGroup hA hB
  exact ⟨γ, contDiff_l2Op_iff_contDiff_elementwise.2 hγ, h⟩

end Matrix

end
