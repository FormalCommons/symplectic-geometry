/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Model
public import SymplecticGeometry.LinearAlgebra.Symplectic.Standard.Matrix
public import SymplecticGeometry.LinearAlgebra.Symplectic.LiouvilleBlockForm
import SymplecticGeometry.Analysis.ODE.LyapunovBilinForm
import SymplecticGeometry.Analysis.ODE.SpectralSubspace
import SymplecticGeometry.LinearAlgebra.Symplectic.Darboux

/-!
# Linear Liouville fields on the handle model

This file compares the model of the standard Weinstein handle, `ℂᵏ × ℂᵐ` with the constant form
`Im ⟪·, ·⟫_ℂ ⊕ Im ⟪·, ·⟫_ℂ` (`Handle/Model.lean`), with the standard model
`StdSpace (Fin k ⊕ Fin m)` of linear symplectic geometry, on which linear Liouville fields have
the matrix block form of `LinearAlgebra/Symplectic/LiouvilleBlockForm.lean`. The comparison is
the symplectomorphism `StdSpace.complexProdEquiv (Fin k) (Fin m)`
(`SymplecticGeometry.isSymplectomorphism_complexProdEquiv`).

## Main results

* `SymplecticGeometry.complexProdEquiv_modelHandleField`: `complexProdEquiv (Fin k) (Fin m)`
  carries the handle field `modelHandleField k m` to the map of the block matrix
  `symplecticSum (fromBlocks (-1) 0 0 (1 - (-1)ᵀ)) ((1 / 2) • 1)`, the block form with `C = -1`
  and `B = 0`; `SymplecticGeometry.conj_complexProdEquiv_modelHandleField` states this as a
  conjugation.
* `SymplecticGeometry.hyperbolicLiouvilleFields k m`: the continuous real-linear maps of
  `ℂᵏ × ℂᵐ` whose linear map lies in `TauCeti.SymplecticForm.hyperbolicLiouvilleEnds k` of the
  constant form (`SymplecticGeometry.mem_hyperbolicLiouvilleFields_iff`). By
  `SymplecticGeometry.mem_hyperbolicLiouvilleFields_iff_finrank_stableSubspace` these are the `A`
  with `A - ½ • 1` in the symplectic Lie algebra of the constant form, no eigenvalue on the
  imaginary axis, and a stable subspace (`ContinuousLinearMap.stableSubspace`) of dimension `k`:
  the stable subspace has the dimension of the spectral subspace for real part `< 0`
  (`ContinuousLinearMap.finrank_stableSubspace_eq_finrank_spectralSubspace`).
* `SymplecticGeometry.mem_hyperbolicLiouvilleFields_iff_mem_hyperbolicLiouvilleMatrices`: through
  `complexProdEquiv (Fin k) (Fin m)` these are the matrices of
  `SymplecticGeometry.hyperbolicLiouvilleMatrices k m`, since conjugation by a linear
  symplectomorphism maps the set of one form onto that of the other
  (`TauCeti.SymplecticForm.IsSymplectomorphism.conj_mem_hyperbolicLiouvilleEnds_iff`).
* `SymplecticGeometry.modelHandleField_mem_hyperbolicLiouvilleFields` and
  `SymplecticGeometry.isPathConnected_hyperbolicLiouvilleFields`: the set contains the handle
  field and is path-connected, as the image of the path-connected set of matrices
  (`SymplecticGeometry.isPathConnected_hyperbolicLiouvilleMatrices`).

For any linear symplectic form `σ` on a finite-dimensional real normed space `E`:

* `TauCeti.SymplecticForm.coe_mem_hyperbolicLiouvilleEnds_iff`: a continuous linear map lies in
  `σ.hyperbolicLiouvilleEnds k` if and only if `σ (A u) v + σ u (A v) = σ u v`, it has no
  eigenvalue on the imaginary axis, and its stable subspace has dimension `k`;
  `TauCeti.SymplecticForm.coe_mem_hyperbolicLiouvilleEnds_of_le_apply`: a Lyapunov form
  (`c * ‖v‖ ^ 2 ≤ B v (A v)`) gives the condition on eigenvalues.
* `TauCeti.SymplecticForm.joinedIn_hyperbolicLiouvilleEnds`: any two such maps are joined by a
  path of such maps. A linear Darboux basis
  (`SymplecticGeometry.exists_isSymplectomorphism_stdForm`) followed by
  `StdSpace.complexProdEquiv` gives a linear symplectomorphism from the handle model to `(E, σ)`,
  and conjugation by it carries `hyperbolicLiouvilleFields k m` onto this set.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 12.12 and §12.3.
-/

public section

namespace SymplecticGeometry

open Matrix TauCeti StdSpace

variable {k m : ℕ}

/-- `complexProdEquiv (Fin k) (Fin m)` carries the handle field
`(x + i y, w) ↦ (-x + 2 i y, w / 2)` to the map of the block matrix
`symplecticSum (fromBlocks (-1) 0 0 (1 - (-1)ᵀ)) ((1 / 2) • 1)` on `StdSpace (Fin k ⊕ Fin m)`. -/
theorem complexProdEquiv_modelHandleField
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    complexProdEquiv (Fin k) (Fin m) (modelHandleField k m p) =
      toEuclideanLin (symplecticSum (fromBlocks (-1) 0 0 (1 - (-1)ᵀ)) ((1 / 2 : ℝ) • 1))
        (complexProdEquiv (Fin k) (Fin m) p) := by
  refine (sumEquiv (Fin k) (Fin m)).injective ?_
  rw [sumEquiv_toEuclideanLin_symplecticSum, sumEquiv_complexProdEquiv,
    sumEquiv_complexProdEquiv]
  refine Prod.ext (StdSpace.ext ?_ ?_) (StdSpace.ext ?_ ?_)
  · ext j
    simp only [x_toEuclideanLin_fromBlocks, x_complexToRealEuclideanIsometry,
      y_complexToRealEuclideanIsometry]
    simp [Matrix.neg_mulVec]
  · ext j
    simp only [y_toEuclideanLin_fromBlocks, x_complexToRealEuclideanIsometry,
      y_complexToRealEuclideanIsometry, im_modelHandleField_apply_fst_apply, zero_mulVec,
      transpose_neg, transpose_one, sub_neg_eq_add, add_mulVec, one_mulVec, Pi.add_apply,
      Pi.zero_apply, zero_add]
    ring
  · ext j; simp
  · ext j; simp

/-- **The handle field in block form**: conjugated by `complexProdEquiv (Fin k) (Fin m)`, the
handle field is the map of `symplecticSum (fromBlocks (-1) 0 0 (1 - (-1)ᵀ)) ((1 / 2) • 1)`, the
block form `C ⊕ (1 - Cᵀ) ⊕ (½ • 1 + B)` with `C = -1` and `B = 0`. -/
theorem conj_complexProdEquiv_modelHandleField :
    (complexProdEquiv (Fin k) (Fin m)).toLinearEquiv.conj (modelHandleField k m).toLinearMap =
      toEuclideanLin (symplecticSum (fromBlocks (-1) 0 0 (1 - (-1)ᵀ)) ((1 / 2 : ℝ) • 1)) := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨p, rfl⟩ := (complexProdEquiv (Fin k) (Fin m)).surjective z
  simp [LinearEquiv.conj_apply, complexProdEquiv_modelHandleField]

/-- The hyperbolic linear Liouville fields of index `k` on the handle model `ℂᵏ × ℂᵐ`: the
continuous real-linear maps whose underlying linear map lies in the set
`hyperbolicLiouvilleEnds k` of the constant form `Im ⟪·, ·⟫_ℂ ⊕ Im ⟪·, ·⟫_ℂ`. By
`mem_hyperbolicLiouvilleFields_iff_finrank_stableSubspace`, these are the `A` with `A - ½ • 1` in
the symplectic Lie algebra of that form, with no eigenvalue on the imaginary axis (no `v, w`, not
both zero, with `A v = -b • w` and `A w = b • v`), and with a stable subspace of dimension `k`. -/
def hyperbolicLiouvilleFields (k m : ℕ) :
    Set ((EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) →L[ℝ]
      EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :=
  {A | (A : _ →ₗ[ℝ] _) ∈
    ((imInnerSymplecticForm (EuclideanSpace ℂ (Fin k))).prod
      (imInnerSymplecticForm (EuclideanSpace ℂ (Fin m)))).hyperbolicLiouvilleEnds k}

/-- A continuous linear map lies in `hyperbolicLiouvilleFields k m` if and only if its
underlying linear map lies in `hyperbolicLiouvilleEnds k` of the constant form. -/
theorem mem_hyperbolicLiouvilleFields_iff
    {A : (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) →L[ℝ]
      EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} :
    A ∈ hyperbolicLiouvilleFields k m ↔
      (A : _ →ₗ[ℝ] _) ∈ ((imInnerSymplecticForm (EuclideanSpace ℂ (Fin k))).prod
        (imInnerSymplecticForm (EuclideanSpace ℂ (Fin m)))).hyperbolicLiouvilleEnds k :=
  Iff.rfl

/-- Membership in `hyperbolicLiouvilleFields k m`, unfolded, with the stable subspace
(`ContinuousLinearMap.stableSubspace`) in place of the spectral subspace for real part `< 0`. -/
theorem mem_hyperbolicLiouvilleFields_iff_finrank_stableSubspace
    {A : (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) →L[ℝ]
      EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} :
    A ∈ hyperbolicLiouvilleFields k m ↔
      (A : _ →ₗ[ℝ] _) - (1 / 2 : ℝ) • 1 ∈ skewAdjointLieSubalgebra
        ((imInnerSymplecticForm (EuclideanSpace ℂ (Fin k))).prod
          (imInnerSymplecticForm (EuclideanSpace ℂ (Fin m)))).toBilinForm ∧
      (∀ (b : ℝ) (v w : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)),
        A v = -b • w → A w = b • v → v = 0 ∧ w = 0) ∧
      Module.finrank ℝ A.stableSubspace = k := by
  rw [mem_hyperbolicLiouvilleFields_iff,
    SymplecticForm.mem_hyperbolicLiouvilleEnds_iff]
  refine and_congr_right' (and_congr_right fun hhyp => ?_)
  rw [ContinuousLinearMap.finrank_stableSubspace_eq_finrank_spectralSubspace hhyp]

/-- Read in the standard model through `complexProdEquiv (Fin k) (Fin m)`, the hyperbolic linear
Liouville fields of index `k` on `ℂᵏ × ℂᵐ` are the matrices of `hyperbolicLiouvilleMatrices k m`:
`A` lies in `hyperbolicLiouvilleFields k m` if and only if the matrix of
`complexProdEquiv ∘ A ∘ complexProdEquiv⁻¹` lies in `hyperbolicLiouvilleMatrices k m`. -/
theorem mem_hyperbolicLiouvilleFields_iff_mem_hyperbolicLiouvilleMatrices
    {A : (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) →L[ℝ]
      EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} :
    A ∈ hyperbolicLiouvilleFields k m ↔
      toEuclideanLin.symm ((complexProdEquiv (Fin k) (Fin m)).toLinearEquiv.conj A) ∈
        hyperbolicLiouvilleMatrices k m := by
  rw [mem_hyperbolicLiouvilleMatrices_iff, LinearEquiv.apply_symm_apply,
    (isSymplectomorphism_complexProdEquiv (Fin k) (Fin m)).conj_mem_hyperbolicLiouvilleEnds_iff,
    mem_hyperbolicLiouvilleFields_iff]

/-- The standard Weinstein handle field `modelHandleField k m` is a hyperbolic linear Liouville
field of index `k`. -/
theorem modelHandleField_mem_hyperbolicLiouvilleFields :
    modelHandleField k m ∈ hyperbolicLiouvilleFields k m := by
  rw [mem_hyperbolicLiouvilleFields_iff_mem_hyperbolicLiouvilleMatrices,
    conj_complexProdEquiv_modelHandleField, LinearEquiv.symm_apply_apply]
  exact symplecticSum_neg_one_mem_hyperbolicLiouvilleMatrices

variable (k m) in
/-- **The hyperbolic linear Liouville fields of index `k` on the handle model form a
path-connected set**: any two continuous real-linear maps of `ℂᵏ × ℂᵐ` with `A - ½ • 1` in the
symplectic Lie algebra of `Im ⟪·, ·⟫_ℂ ⊕ Im ⟪·, ·⟫_ℂ`, no eigenvalue on the imaginary axis, and
a stable subspace of dimension `k` are joined by a path of such maps. The set contains
`modelHandleField k m` (`modelHandleField_mem_hyperbolicLiouvilleFields`). -/
theorem isPathConnected_hyperbolicLiouvilleFields :
    IsPathConnected (hyperbolicLiouvilleFields k m) := by
  set Φ := (complexProdEquiv (Fin k) (Fin m)).toLinearEquiv
  -- The matrices act on `ℂᵏ × ℂᵐ` through `Φ`; this is a linear map of finite-dimensional spaces.
  let L : Matrix ((Fin k ⊕ Fin m) ⊕ (Fin k ⊕ Fin m)) ((Fin k ⊕ Fin m) ⊕ (Fin k ⊕ Fin m)) ℝ →ₗ[ℝ]
      ((EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) →L[ℝ]
        EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :=
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ Φ.symm.conj.toLinearMap ∘ₗ
      toEuclideanLin.toLinearMap
  have hL (M) : Φ.conj (L M : _ →ₗ[ℝ] _) = toEuclideanLin M := by
    ext z <;> simp [L]
  have himage : L '' hyperbolicLiouvilleMatrices k m = hyperbolicLiouvilleFields k m := by
    refine Set.Subset.antisymm ?_ fun A hA => ⟨_,
      mem_hyperbolicLiouvilleFields_iff_mem_hyperbolicLiouvilleMatrices.1 hA, ?_⟩
    · rintro _ ⟨M, hM, rfl⟩
      rwa [mem_hyperbolicLiouvilleFields_iff_mem_hyperbolicLiouvilleMatrices, hL,
        LinearEquiv.symm_apply_apply]
    · ext p <;> simp [L, Φ]
  rw [← himage]
  exact (isPathConnected_hyperbolicLiouvilleMatrices k m).image L.continuous_of_finiteDimensional

end SymplecticGeometry

namespace TauCeti.SymplecticForm

open SymplecticGeometry StdSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {σ : SymplecticForm E} {k : ℕ}

/-- A continuous linear map `A` of a finite-dimensional real normed space is a hyperbolic linear
Liouville field of index `k` of `σ` if and only if `σ (A u) v + σ u (A v) = σ u v` for all `u`,
`v`, no `v, w`, not both zero, have `A v = -b • w` and `A w = b • v`, and the stable subspace
of `A` (`ContinuousLinearMap.stableSubspace`) has dimension `k`. -/
theorem coe_mem_hyperbolicLiouvilleEnds_iff {A : E →L[ℝ] E} :
    (A : E →ₗ[ℝ] E) ∈ σ.hyperbolicLiouvilleEnds k ↔
      (∀ u v, σ (A u) v + σ u (A v) = σ u v) ∧
      (∀ (b : ℝ) (v w : E), A v = -b • w → A w = b • v → v = 0 ∧ w = 0) ∧
      Module.finrank ℝ A.stableSubspace = k := by
  rw [mem_hyperbolicLiouvilleEnds_iff, sub_half_smul_one_mem_skewAdjointLieSubalgebra_iff]
  simp only [ContinuousLinearMap.coe_coe]
  refine and_congr_right' (and_congr_right fun hhyp => ?_)
  rw [ContinuousLinearMap.finrank_stableSubspace_eq_finrank_spectralSubspace hhyp]

/-- **A Lyapunov form makes a linear Liouville field hyperbolic.** If
`σ (A u) v + σ u (A v) = σ u v` for all `u`, `v`, a symmetric bilinear form `B` and `c > 0`
satisfy `c * ‖v‖ ^ 2 ≤ B v (A v)` for all `v`, and the stable subspace of `A` has dimension `k`,
then `A` is a hyperbolic linear Liouville field of index `k` of `σ`. -/
theorem coe_mem_hyperbolicLiouvilleEnds_of_le_apply {A : E →L[ℝ] E}
    (hA : ∀ u v, σ (A u) v + σ u (A v) = σ u v) {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ∀ u v, B u v = B v u) {c : ℝ} (hc : 0 < c) (hcB : ∀ v, c * ‖v‖ ^ 2 ≤ B v (A v))
    (hk : Module.finrank ℝ A.stableSubspace = k) :
    (A : E →ₗ[ℝ] E) ∈ σ.hyperbolicLiouvilleEnds k :=
  coe_mem_hyperbolicLiouvilleEnds_iff.2 ⟨hA, fun _ _ _ hv hw =>
    ContinuousLinearMap.eq_zero_of_apply_eq_neg_smul_of_apply_eq_smul_of_le_apply hB hc hcB hv hw,
    hk⟩

/-- **Joining hyperbolic linear Liouville fields.** On a finite-dimensional real normed space with
a linear symplectic form `σ`, any two continuous linear maps that are hyperbolic linear Liouville
fields of index `k` of `σ` are joined by a path of such maps. -/
theorem joinedIn_hyperbolicLiouvilleEnds {A A' : E →L[ℝ] E}
    (hA : (A : E →ₗ[ℝ] E) ∈ σ.hyperbolicLiouvilleEnds k)
    (hA' : (A' : E →ₗ[ℝ] E) ∈ σ.hyperbolicLiouvilleEnds k) :
    JoinedIn {B : E →L[ℝ] E | (B : E →ₗ[ℝ] E) ∈ σ.hyperbolicLiouvilleEnds k} A A' := by
  -- A linear symplectomorphism `Ψ` from the handle model `ℂᵏ × ℂᵐ` onto `(E, σ)`.
  obtain ⟨n, hn, -⟩ := exists_isSymplectomorphism_stdForm_fin σ
  have hkn : k ≤ n := by
    have := two_mul_le_finrank_of_mem_hyperbolicLiouvilleEnds hA
    omega
  obtain ⟨e, he⟩ := exists_isSymplectomorphism_stdForm (ι := Fin k ⊕ Fin (n - k)) σ
    (by rw [hn, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' hkn])
  let Ψ := (complexProdEquiv (Fin k) (Fin (n - k))).trans e.toContinuousLinearEquiv
  have hΨ : _ := (isSymplectomorphism_complexProdEquiv (Fin k) (Fin (n - k))).trans he
  -- Conjugation by `Ψ` is a continuous map of the spaces of operators, which carries the
  -- hyperbolic linear Liouville fields of the model onto those of `σ`.
  let L := Ψ.arrowCongr Ψ
  have hL (B) : ((L B : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      ((complexProdEquiv (Fin k) (Fin (n - k))).toLinearEquiv.trans e).conj B := by
    ext; simp [L, Ψ, LinearEquiv.conj_apply]
  have hmem (B) : L B ∈ {B : E →L[ℝ] E | (B : E →ₗ[ℝ] E) ∈ σ.hyperbolicLiouvilleEnds k} ↔
      B ∈ hyperbolicLiouvilleFields k (n - k) := by
    rw [Set.mem_ofPred_eq, hL, hΨ.conj_mem_hyperbolicLiouvilleEnds_iff,
      mem_hyperbolicLiouvilleFields_iff]
  have h := (isPathConnected_hyperbolicLiouvilleFields k (n - k)).joinedIn _
    ((hmem (L.symm A)).1 (by rwa [L.apply_symm_apply])) _
    ((hmem (L.symm A')).1 (by rwa [L.apply_symm_apply]))
  have h' := (h.map L.continuous.continuousOn).mono (by rintro _ ⟨B, hB, rfl⟩; exact (hmem B).2 hB)
  rwa [L.apply_symm_apply, L.apply_symm_apply] at h'

end TauCeti.SymplecticForm

end
