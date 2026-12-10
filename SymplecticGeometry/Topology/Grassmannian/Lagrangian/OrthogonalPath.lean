/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Connected.PathConnected
public import SymplecticGeometry.LinearAlgebra.Symplectic.Lagrangian.Action
public import SymplecticGeometry.Topology.Grassmannian.Lagrangian.Basic
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Unitary
import SymplecticGeometry.Analysis.Matrix.EuclideanLin
import SymplecticGeometry.Analysis.Matrix.UnitaryGroup.Subspace
import SymplecticGeometry.LinearAlgebra.Matrix.OrthogonalGroup.Unitary
import SymplecticGeometry.LinearAlgebra.Symplectic.Lagrangian.Transverse
import SymplecticGeometry.LinearAlgebra.Symplectic.Standard.Matrix
import SymplecticGeometry.Topology.Algebra.Matrix.UnitaryGroup
import SymplecticGeometry.Topology.Grassmannian.Lagrangian.Quotient
import TauCeti.LinearAlgebra.Matrix.Realify
import TauCeti.Topology.Algebra.OrthogonalGroup

/-!
# Moving the real part of a Lagrangian to a coordinate subspace

Write `ℒ ι` for the Lagrangian Grassmannian of the standard model `(StdSpace ι, ω₀)` and
`ℝⁿ = {y = 0}` for its horizontal Lagrangian. A real orthogonal matrix `A`, acting on `ℒ ι`
through `U(n)`, fixes `ℝⁿ` and acts on it by `x ↦ A x`. This file uses such matrices to move
the intersection `Λ ∩ ℝⁿ` of a Lagrangian `Λ` to the span of some coordinate vectors, without
changing the dimension of the intersection along the way.

## Main results

* `SymplecticGeometry.LagrangianGrassmannian.orthogonalComplexMatrix_smul_horizontal`: a real
  orthogonal matrix fixes `ℝⁿ`.
* `SymplecticGeometry.LagrangianGrassmannian.coe_orthogonalComplexMatrix_smul_inf_horizontal`:
  `(A • Λ) ∩ ℝⁿ` is the image of `Λ ∩ ℝⁿ` under the block matrix `diag(A, A)`.
* `SymplecticGeometry.LagrangianGrassmannian.exists_joinedIn_inf_horizontal_eq_span`: if
  `Λ ∩ ℝⁿ` has dimension `#s` for a finite set `s` of indices, then `Λ` is joined, by a path of
  Lagrangians that all meet `ℝⁿ` in dimension `#s`, to a Lagrangian meeting `ℝⁿ` in the span of
  the coordinate vectors `e_i`, `i ∈ s`.

The path is `t ↦ A t • Λ` for a path `A t` of orthogonal matrices from `1` to a special
orthogonal matrix sending `Λ ∩ ℝⁿ` onto the span of the `e_i`; it exists by Tau Ceti's
`TauCeti.Matrix.joined_orthogonalGroup_iff_det_eq`. This is a step of the proof that the strata
of the Lagrangian Grassmannian are connected, [RobbinSalamon1993], Theorem 4.2 and
Corollary 4.4.

## References

* [J. Robbin, D. Salamon, *The Maslov index for paths*][RobbinSalamon1993], §4.
-/

public section

namespace SymplecticGeometry

open Matrix TauCeti StdSpace Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "ℒ" ι => LagrangianGrassmannian (stdForm ι)

namespace LagrangianGrassmannian

/-- A real orthogonal matrix, acting through `U(n)`, fixes the horizontal Lagrangian. -/
@[simp]
theorem orthogonalComplexMatrix_smul_horizontal (A : orthogonalGroup ι ℝ) :
    orthogonalComplexMatrix A • horizontal ι = horizontal ι := by
  have h := UnitaryGroup.orthogonalComplexMatrix_mem_realSubgroup A
  rwa [← stabilizer_horizontal, MulAction.mem_stabilizer_iff] at h

/-- The intersection of `A • Λ` with the horizontal Lagrangian, for a real orthogonal matrix `A`,
is the image of `Λ ∩ {y = 0}` under the block matrix `diag(A, A)`. -/
theorem coe_orthogonalComplexMatrix_smul_inf_horizontal (A : orthogonalGroup ι ℝ) (Λ : ℒ ι) :
    ((orthogonalComplexMatrix A • Λ : ℒ ι) : Submodule ℝ (StdSpace ι)) ⊓ horizontal ι =
      ((Λ : Submodule ℝ (StdSpace ι)) ⊓ horizontal ι).map
        (toEuclideanLin (fromBlocks (A : Matrix ι ι ℝ) 0 0 A)) := by
  conv_lhs => rw [← orthogonalComplexMatrix_smul_horizontal A]
  rw [unitary_smul_def, unitary_smul_def, coe_smul_eq_map_toEuclideanCLE,
    coe_smul_eq_map_toEuclideanCLE, ← Submodule.map_inf _ (LinearEquiv.injective _),
    toLinearMap_toLinearEquiv_toEuclideanCLE, GLSymplectic.coe_ofUnitary,
    coe_orthogonalComplexMatrix, ← Complex.coe_algebraMap, realify_map_ofReal]

/-! ### The embedding `x ↦ (x, 0)` -/

/-- The embedding `x ↦ (x, 0)` of `EuclideanSpace ℝ ι` onto the horizontal Lagrangian: `ofX`
read on Euclidean space. -/
private noncomputable def inX : EuclideanSpace ℝ ι →ₗ[ℝ] StdSpace ι :=
  ofX ι ∘ₗ (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap

omit [Fintype ι] [DecidableEq ι] in
private theorem inX_apply (v : EuclideanSpace ℝ ι) : inX v = ofX ι v.ofLp :=
  (rfl)

omit [DecidableEq ι] in
/-- `Λ ∩ {y = 0}` is the image under `inX` of the vectors `v` with `(v, 0) ∈ Λ`. -/
private theorem map_comap_inX (Λ : ℒ ι) :
    ((Λ : Submodule ℝ (StdSpace ι)).comap inX).map inX =
      (Λ : Submodule ℝ (StdSpace ι)) ⊓ horizontal ι := by
  ext z
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.mem_inf]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨hv, mem_horizontal_iff.2 (by rw [inX_apply, y_ofX])⟩
  · rintro ⟨hz, hy⟩
    have hz' : inX (WithLp.toLp 2 z.x) = z := StdSpace.ext (by simp [inX_apply])
      (by rw [inX_apply, y_ofX, mem_horizontal_iff.1 hy])
    exact ⟨_, hz'.symm ▸ hz, hz'⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem injective_inX : Function.Injective (inX (ι := ι)) := fun _ _ h ↦
  WithLp.ofLp_injective 2 (injective_ofX h)

/-- On `{y = 0}`, the block matrix `diag(A, A)` acts as `A` on the `x`-coordinates. -/
private theorem toEuclideanLin_fromBlocks_comp_inX (A : Matrix ι ι ℝ) :
    toEuclideanLin (fromBlocks A 0 0 A) ∘ₗ inX = inX ∘ₗ toEuclideanLin A := by
  ext1 v
  refine StdSpace.ext ?_ ?_
  · simp only [LinearMap.comp_apply, x_toEuclideanLin_fromBlocks, inX_apply, x_ofX, y_ofX,
      mulVec_zero, add_zero]
    simp [toLpLin_apply]
  · simp only [LinearMap.comp_apply, y_toEuclideanLin_fromBlocks, inX_apply, x_ofX, y_ofX,
      mulVec_zero, zero_mulVec, add_zero]

omit [Fintype ι] in
private theorem inX_single (i : ι) :
    inX (EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.single (Sum.inl i) 1 := by
  refine StdSpace.ext ?_ ?_ <;> funext j <;>
    simp [inX_apply, x_apply, y_apply, Pi.single_apply]

/-! ### The path -/

/-- **An orthogonal path to a coordinate position.** If a Lagrangian `Λ` meets the horizontal
Lagrangian `ℝⁿ = {y = 0}` in dimension `#s`, for a finite set `s` of indices, then `Λ` is joined,
inside the set of Lagrangians that meet `ℝⁿ` in dimension `#s`, to a Lagrangian `Λ'` with
`Λ' ∩ ℝⁿ` the span of the coordinate vectors `∂/∂xᵢ`, `i ∈ s`. The path is `t ↦ A t • Λ` for a
path of real orthogonal matrices `A t`. -/
theorem exists_joinedIn_inf_horizontal_eq_span (Λ : ℒ ι) {s : Finset ι}
    (hs : finrank ℝ ↥((Λ : Submodule ℝ (StdSpace ι)) ⊓ horizontal ι) = s.card) :
    ∃ Λ' : ℒ ι,
      JoinedIn {Λ' : ℒ ι | finrank ℝ ↥((Λ' : Submodule ℝ (StdSpace ι)) ⊓ horizontal ι) = s.card}
        Λ Λ' ∧
      (Λ' : Submodule ℝ (StdSpace ι)) ⊓ horizontal ι =
        Submodule.span ℝ ((fun i ↦ EuclideanSpace.single (Sum.inl i) (1 : ℝ)) '' (s : Set ι)) := by
  set P := (Λ : Submodule ℝ (StdSpace ι)).comap inX
  have hP : finrank ℝ P = s.card := by
    rw [← hs, ← map_comap_inX]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ injective_inX P))
  obtain ⟨A, hA1, hAP⟩ := exists_det_eq_one_map_toEuclideanLin_eq_span_single s hP
  obtain ⟨γ⟩ := TauCeti.Matrix.joined_orthogonalGroup_iff_det_eq.2
    (show ((1 : orthogonalGroup ι ℝ) : Matrix ι ι ℝ).det = (A : Matrix ι ι ℝ).det by simp [hA1])
  refine ⟨orthogonalComplexMatrix A • Λ,
    ⟨⟨⟨fun t ↦ orthogonalComplexMatrix (γ t) • Λ,
      (continuous_orthogonalComplexMatrix.comp γ.continuous).smul continuous_const⟩,
      by simp, by simp⟩, fun t ↦ ?_⟩, ?_⟩
  · simp only [Path.coe_mk_mk, Set.mem_ofPred_eq]
    rw [← orthogonalComplexMatrix_smul_horizontal (γ t), finrank_unitary_smul_inf_smul, hs]
  · rw [coe_orthogonalComplexMatrix_smul_inf_horizontal, ← map_comap_inX, ← Submodule.map_comp,
      toEuclideanLin_fromBlocks_comp_inX, Submodule.map_comp, hAP, Submodule.map_span,
      ← Set.image_comp]
    simp only [Function.comp_def, inX_single]

end LagrangianGrassmannian

end SymplecticGeometry

end
