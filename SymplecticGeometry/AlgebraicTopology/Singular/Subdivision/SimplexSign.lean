/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Subdivision.Basic
public import SymplecticGeometry.LinearAlgebra.AffineSpace.SimplexSign
import Mathlib.LinearAlgebra.Matrix.Block
import SymplecticGeometry.LinearAlgebra.AffineSpace.Basis
import SymplecticGeometry.LinearAlgebra.AffineSpace.Independent

/-!
# The orientation of the simplices of the barycentric subdivision of the standard simplex

Tau Ceti's barycentric subdivision of singular chains (`TauCeti.singularSubdivisionX`) sends the
identity simplex of the standard `n`-simplex to the sum, over the permutations `π` of
`Fin (n + 1)`, of `sign π` times the affine simplex `TauCeti.BarycentricSubdivision.vertex π`,
whose `k`-th vertex is the barycenter of the face spanned by `π k, …, π n`. This file shows that
`sign π` is the orientation of that simplex against the standard one: reading the points of the
standard simplex as their weight vectors in `Fin (n + 1) → ℝ`, the vertices `vertex π k` are
affinely independent, span the same affine subspace as the standard basis vectors
`Pi.single i 1`, and the sign `SymplecticGeometry.simplexSign` comparing the two ordered simplices
is `sign π`.

The proof computes the matrix of barycentric coordinates of the vertices `vertex π k` with respect
to the standard basis vectors: it is the matrix of entries `[k ≤ j] / (n + 1 - k)`, which is upper
triangular with positive diagonal, with its columns permuted by `π`.

## Main results

* `TauCeti.BarycentricSubdivision.weights_vertex_apply`: the weights of `vertex π k`.
* `TauCeti.BarycentricSubdivision.sign_mul_det_toMatrix_weights_vertex_pos`: the determinant of
  the barycentric coordinates of the vertices of the simplex of `π`, with respect to the standard
  basis vectors, has the sign of `π`.
* `TauCeti.BarycentricSubdivision.affineIndependent_weights_vertex`: the vertices of the simplex of
  `π` are affinely independent.
* `TauCeti.BarycentricSubdivision.affineSpan_range_weights_vertex`: they span the same affine
  subspace as the standard basis vectors.
* `TauCeti.BarycentricSubdivision.simplexSign_single_weights_vertex`,
  `TauCeti.BarycentricSubdivision.simplexSign_weights_vertex_single`: the sign comparing the
  simplex of `π` with the standard simplex, in either order, is `sign π`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), §2.1, the barycentric
  subdivision in the proof of Proposition 2.21.
-/

public section

open Set Equiv SymplecticGeometry

namespace TauCeti.BarycentricSubdivision

variable {n : ℕ}

/-- The weight of the vertex `vertex π k`, the barycenter of the face spanned by `π k, …, π n`, at
the vertex `π j` of the standard simplex: `1 / (n + 1 - k)` if `k ≤ j`, and `0` otherwise. -/
theorem weights_vertex_apply (π : Perm (Fin (n + 1))) (k j : Fin (n + 1)) :
    (vertex π k).weights (π j) = if k ≤ j then ((n + 1 - k : ℕ) : ℝ)⁻¹ else 0 := by
  rw [vertex_def, Convexity.StdSimplex.weights_subBarycenter]
  simp [Finsupp.single_apply]

/-- Let `b` be an affine basis, made of the standard basis vectors `Pi.single i 1`, of an affine
subspace `S` of `Fin (n + 1) → ℝ` that contains the vertices of the simplex of `π`. Then the matrix
of barycentric coordinates of these vertices with respect to `b` has a determinant of the sign of
`π`: its product with `sign π` is positive. -/
theorem sign_mul_det_toMatrix_weights_vertex_pos {S : AffineSubspace ℝ (Fin (n + 1) → ℝ)}
    [Nonempty S] (b : AffineBasis (Fin (n + 1)) ℝ S)
    (hb : ∀ i, (b i : Fin (n + 1) → ℝ) = Pi.single i 1) (π : Perm (Fin (n + 1)))
    (hp : ∀ k, ⇑(vertex π k).weights ∈ S) :
    0 < (Perm.sign π : ℝ) * (b.toMatrix fun k => (⟨_, hp k⟩ : S)).det := by
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun k j => if k ≤ j then ((n + 1 - k : ℕ) : ℝ)⁻¹ else 0
  have hM : (b.toMatrix fun k => (⟨_, hp k⟩ : S)) = A.submatrix id π.symm := by
    ext k i
    rw [AffineBasis.toMatrix_apply, b.coord_apply_of_coe_eq_single hb]
    simp only [Matrix.submatrix_apply, id, A, Matrix.of_apply]
    rw [← weights_vertex_apply π k (π.symm i), Equiv.apply_symm_apply]
  have hU : A.IsUpperTriangular := fun k j (h : j < k) => by simp [A, h.not_ge]
  have hA : 0 < A.det := by
    rw [Matrix.det_of_isUpperTriangular hU]
    refine Finset.prod_pos fun k _ => ?_
    simp only [A, Matrix.of_apply, le_refl, ite_true]
    exact inv_pos.2 (Nat.cast_pos.2 (by omega))
  rw [hM, Matrix.det_permute', Perm.sign_symm, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, Int.cast_one, one_mul]
  exact hA

/-- The vertices of the simplex of the barycentric subdivision of the standard simplex indexed by
a permutation `π`, read as weight vectors in `Fin (n + 1) → ℝ`, are affinely independent. -/
theorem affineIndependent_weights_vertex (π : Perm (Fin (n + 1))) :
    AffineIndependent ℝ fun k => ⇑(vertex π k).weights := by
  have hq := (Pi.linearIndependent_single_one (Fin (n + 1)) ℝ).affineIndependent
  let b := hq.affineBasisOf _ (fun i => subset_affineSpan ℝ _ (mem_range_self i)) rfl
  have hp k := mem_affineSpan_range_single_one (vertex π k).total_of_fintype
  have h := sign_mul_det_toMatrix_weights_vertex_pos b (fun i => by simp [b]) π hp
  have hU : IsUnit (b.toMatrix fun k => (⟨_, hp k⟩ : _)) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (IsUnit.mk0 _ fun h' => by simp [h'] at h)
  exact ((b.isUnit_toMatrix_iff _).1 hU).1.map' _ (AffineSubspace.subtype_injective _)

/-- The vertices of the simplex of the barycentric subdivision of the standard simplex indexed by
a permutation `π`, read as weight vectors in `Fin (n + 1) → ℝ`, span the same affine subspace as
the standard basis vectors `Pi.single i 1`. -/
theorem affineSpan_range_weights_vertex (π : Perm (Fin (n + 1))) :
    affineSpan ℝ (range fun k => ⇑(vertex π k).weights) =
      affineSpan ℝ (range fun i : Fin (n + 1) => (Pi.single i 1 : Fin (n + 1) → ℝ)) := by
  have hq := (Pi.linearIndependent_single_one (Fin (n + 1)) ℝ).affineIndependent
  refine (affineIndependent_weights_vertex π).affineSpan_eq_of_le_of_card_eq_finrank_add_one
    (affineSpan_le.2 ?_) ?_
  · rintro _ ⟨k, rfl⟩
    exact mem_affineSpan_range_single_one (vertex π k).total_of_fintype
  · rw [direction_affineSpan, hq.finrank_vectorSpan (Fintype.card_fin _), Fintype.card_fin]

/-- The sign comparing the standard simplex, with vertices the standard basis vectors
`Pi.single i 1` of `Fin (n + 1) → ℝ`, with the simplex of its barycentric subdivision indexed by a
permutation `π`, whose `k`-th vertex is the barycenter of the face spanned by `π k, …, π n`, is
the sign of `π`. -/
theorem simplexSign_single_weights_vertex (π : Perm (Fin (n + 1))) :
    simplexSign ℝ (fun i => (Pi.single i 1 : Fin (n + 1) → ℝ))
      (fun k => ⇑(vertex π k).weights) = Perm.sign π := by
  have hq := (Pi.linearIndependent_single_one (Fin (n + 1)) ℝ).affineIndependent
  let b := hq.affineBasisOf _ (fun i => subset_affineSpan ℝ _ (mem_range_self i)) rfl
  have hp k := mem_affineSpan_range_single_one (vertex π k).total_of_fintype
  have h := sign_mul_det_toMatrix_weights_vertex_pos b (fun i => by simp [b]) π hp
  rw [simplexSign_eq_of_affineBasis b (fun i => by simp [b]) hp]
  rcases Int.units_eq_one_or (Perm.sign π) with hs | hs <;> rw [hs] at h ⊢
  · simp_all
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      neg_pos] at h
    simp [h.not_gt]

/-- The sign comparing the simplex of the barycentric subdivision of the standard simplex indexed
by a permutation `π` with the standard simplex, with vertices the standard basis vectors
`Pi.single i 1` of `Fin (n + 1) → ℝ`, is the sign of `π`. -/
theorem simplexSign_weights_vertex_single (π : Perm (Fin (n + 1))) :
    simplexSign ℝ (fun k => ⇑(vertex π k).weights)
      (fun i => (Pi.single i 1 : Fin (n + 1) → ℝ)) = Perm.sign π := by
  rw [simplexSign_comm (Pi.linearIndependent_single_one (Fin (n + 1)) ℝ).affineIndependent
    (affineIndependent_weights_vertex π) (affineSpan_range_weights_vertex π).symm,
    simplexSign_single_weights_vertex]

end TauCeti.BarycentricSubdivision

end
