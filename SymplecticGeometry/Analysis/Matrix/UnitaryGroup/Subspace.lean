/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.EuclideanLin
import SymplecticGeometry.Analysis.Matrix.EuclideanLin
import TauCeti.Topology.Grassmannian.StarProjection.Action
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Unitary and orthogonal matrices moving one subspace onto another

The unitary group `U(n)` acts transitively on the subspaces of `EuclideanSpace 𝕜 ι` of a given
dimension. This is Tau Ceti's `Euclidean.grassmannian.exists_unitary_smul_eq`, read through
the subspaces of the projections and the identification
`Matrix.UnitaryGroup.toLinearIsometryEquiv` of unitary matrices with linear isometries.

Over `ℝ`, a subspace of dimension `#s` is even moved onto the coordinate subspace spanned by the
`e_i`, `i ∈ s`, by a special orthogonal matrix, since a coordinate reflection fixes that
coordinate subspace.

## Main results

* `Matrix.map_toEuclideanLin_eq_of_le`: an invertible matrix that maps a subspace into one of
  the same dimension maps it onto it.
* `Matrix.UnitaryGroup.exists_map_toEuclideanLin_eq_of_finrank_eq`: two subspaces of the same
  dimension are related by a unitary matrix.
* `Matrix.exists_det_eq_one_map_toEuclideanLin_eq_span_single`: a real subspace of dimension `#s`
  is sent onto the span of the coordinate vectors `e_i`, `i ∈ s`, by an orthogonal matrix of
  determinant one.
-/

public section

open Module

namespace Matrix

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- An invertible matrix maps a subspace onto a subspace of the same dimension as soon as it maps
it into that subspace. -/
theorem map_toEuclideanLin_eq_of_le {A : Matrix ι ι 𝕜} (hA : A.det ≠ 0)
    {P Q : Submodule 𝕜 (EuclideanSpace 𝕜 ι)} (h : finrank 𝕜 P = finrank 𝕜 Q)
    (hle : P.map (toEuclideanLin A) ≤ Q) :
    P.map (toEuclideanLin A) = Q :=
  Submodule.eq_of_le_of_finrank_eq hle <| by
    rw [← toLinearMap_toLinearEquiv_toEuclideanCLE A hA, LinearEquiv.finrank_map_eq, h]

namespace UnitaryGroup

/-- **`U(n)` is transitive on subspaces of a given dimension.** Two subspaces of
`EuclideanSpace 𝕜 ι` of the same dimension are related by a unitary matrix. -/
theorem exists_map_toEuclideanLin_eq_of_finrank_eq {P Q : Submodule 𝕜 (EuclideanSpace 𝕜 ι)}
    (h : finrank 𝕜 P = finrank 𝕜 Q) :
    ∃ A : unitaryGroup ι 𝕜, P.map (toEuclideanLin (A : Matrix ι ι 𝕜)) = Q := by
  obtain ⟨u, hu⟩ := Euclidean.grassmannian.exists_unitary_smul_eq
    (⟨P.starProjection, Euclidean.grassmannian.starProjection_mem rfl⟩ :
      Euclidean.grassmannian 𝕜 (EuclideanSpace 𝕜 ι) (finrank 𝕜 P))
    ⟨Q.starProjection, Euclidean.grassmannian.starProjection_mem h.symm⟩
  obtain ⟨A, hA⟩ := toLinearIsometryEquiv.surjective (Unitary.linearIsometryEquiv u)
  have hPQ := congrArg (fun R : Euclidean.grassmannian 𝕜 (EuclideanSpace 𝕜 ι) (finrank 𝕜 P) ↦
    (R : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι).range) hu
  simp only [Euclidean.grassmannian.range_coe_smul, Submodule.range_starProjection] at hPQ
  refine ⟨A, Eq.trans (congrArg P.map (LinearMap.ext fun v ↦ ?_)) hPQ⟩
  rw [← coe_toEuclideanCLM_eq_toEuclideanLin, ← coe_toLinearIsometryEquiv, hA]
  exact DFunLike.congr_fun (Unitary.coe_linearIsometryEquiv_apply u) v

end UnitaryGroup

/-- A subspace of `EuclideanSpace ℝ ι` of dimension `#s` is sent onto the span of the coordinate
vectors `e_i`, `i ∈ s`, by an orthogonal matrix of determinant one. -/
theorem exists_det_eq_one_map_toEuclideanLin_eq_span_single (s : Finset ι)
    {P : Submodule ℝ (EuclideanSpace ℝ ι)} (hP : finrank ℝ P = s.card) :
    ∃ A : orthogonalGroup ι ℝ, (A : Matrix ι ι ℝ).det = 1 ∧
      P.map (toEuclideanLin (A : Matrix ι ι ℝ)) =
        Submodule.span ℝ ((fun i ↦ EuclideanSpace.single i (1 : ℝ)) '' (s : Set ι)) := by
  set E := Submodule.span ℝ ((fun i ↦ EuclideanSpace.single i (1 : ℝ)) '' (s : Set ι)) with hEdef
  have hE : finrank ℝ E = s.card := by
    have h : LinearIndependent ℝ
        fun i : (s : Set ι) ↦ EuclideanSpace.single (i : ι) (1 : ℝ) := by
      simpa [Function.comp_def] using
        (EuclideanSpace.basisFun ι ℝ).toBasis.linearIndependent.comp _ Subtype.val_injective
    rw [hEdef, Set.image_eq_range, finrank_span_eq_card h]
    simp
  obtain ⟨A₀, hA₀E⟩ := UnitaryGroup.exists_map_toEuclideanLin_eq_of_finrank_eq (hP.trans hE.symm)
  rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup A₀.property with h | h
  · exact ⟨A₀, h, hA₀E⟩
  -- If `det A₀ = -1`, then `ι` is nonempty, and a coordinate reflection `R` fixes `E`.
  obtain ⟨i⟩ : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    norm_num [det_isEmpty] at h
  set R := TauCeti.orthogonalDiagonalReflection ℝ i with hR
  have hdet : ((R * A₀ : orthogonalGroup ι ℝ) : Matrix ι ι ℝ).det = 1 := by
    rw [Submonoid.coe_mul, det_mul, hR, TauCeti.det_orthogonalDiagonalReflection, h]
    norm_num
  refine ⟨R * A₀, hdet, ?_⟩
  rw [Submonoid.coe_mul, toLpLin_mul_same, Submodule.map_comp, hA₀E]
  refine map_toEuclideanLin_eq_of_le
    (by rw [hR, TauCeti.det_orthogonalDiagonalReflection]; norm_num) rfl ?_
  rw [Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  have hRj : toEuclideanLin (R : Matrix ι ι ℝ) (EuclideanSpace.single j 1) =
      Function.update (1 : ι → ℝ) i (-1) j • EuclideanSpace.single j 1 := by
    ext k
    simp [R, toLpLin_apply]
  rw [hRj]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)

end Matrix

end
