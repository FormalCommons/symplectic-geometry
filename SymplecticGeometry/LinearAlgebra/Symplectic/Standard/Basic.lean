/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Darboux.EuclideanBasis
public import TauCeti.Geometry.Symplectic.Duality
public import SymplecticGeometry.Analysis.Complex.Euclidean.Space
import TauCeti.Geometry.Symplectic.AlmostComplex.Topology
import SymplecticGeometry.LinearAlgebra.Symplectic.InnerProductSpace
import SymplecticGeometry.LinearAlgebra.Symplectic.Prod

/-!
# The standard model `(ℝ²ⁿ, ω₀, J₀)`

This file sets up the model space of linear symplectic geometry and its two standard
structures.

* `SymplecticGeometry.StdSpace ι` is `EuclideanSpace ℝ (ι ⊕ ι)`, with coordinates
  `z.x = z ∘ Sum.inl` and `z.y = z ∘ Sum.inr`, so `z = (x, y)`. Its norm is the Euclidean norm
  of all `2n` coordinates, and Mathlib's `Matrix.J ι ℝ` and `Matrix.symplecticGroup ι ℝ` act on
  it through `Matrix.toEuclideanLin` without reindexing.
* `SymplecticGeometry.stdForm ι` is `ω₀ = ∑ᵢ dxᵢ ∧ dyᵢ`, defined by transporting Tau Ceti's
  `TauCeti.stdComplexPiSymplecticForm ι` along `TauCeti.complexToRealEuclidean ι`, which sends
  `u : ι → ℂ` to its real parts (`x`) and imaginary parts (`y`), so that
  `complexToRealEuclidean ι` is a symplectomorphism onto `(StdSpace ι, ω₀)`
  (`isSymplectomorphism_complexToRealEuclidean`).
* `SymplecticGeometry.stdComplexStructure ι` is `J₀`, the transport of multiplication by `I`,
  so that `x (J₀ z) = -y z` and `y (J₀ z) = x z`; it is the map of `Matrix.J ι ℝ`.
  `SymplecticGeometry.stdComplexStructureCLM ι` is `J₀` as a continuous linear map.
* The isometry `TauCeti.complexToRealEuclideanIsometry ι` (of
  `SymplecticGeometry.Analysis.Complex.Euclidean.Space`) identifies `EuclideanSpace ℂ ι`
  with `StdSpace ι` by real and imaginary parts (`x_complexToRealEuclideanIsometry`,
  `y_complexToRealEuclideanIsometry`), so that subspaces of `ℂⁿ` can be compared with
  subspaces of the model; it carries multiplication by `I` to `J₀`
  (`stdComplexStructure_complexToRealEuclideanIsometry`), as `complexToRealEuclidean ι` does
  (`stdComplexStructure_complexToRealEuclidean`), and `ω₀` to `Im ⟪·, ·⟫`
  (`stdForm_apply_eq_im_inner`, `isSymplectomorphism_complexToRealEuclideanIsometry`).
* `SymplecticGeometry.StdSpace.swap ι` is the coordinate swap `(x, y) ↦ (y, x)`, which reverses
  the sign of `ω₀` (`stdForm_swap`).
* `SymplecticGeometry.StdSpace.finSumIsometry n` relabels the coordinates of `StdSpace (Fin n)`
  along `finSumFinEquiv`, a linear isometry onto `EuclideanSpace ℝ (Fin (n + n))`.
* `SymplecticGeometry.StdSpace.equivComplex ι`, for a one-element `ι`, identifies the standard
  plane with `ℂ` by `(x, y) ↦ x + i y`, a linear isometry; read on `ℂ`,
  `ω₀(v, w) = ⟪i v, w⟫` (`stdForm_apply_eq_inner_equivComplex`), and it carries `ω₀` to Tau
  Ceti's `TauCeti.stdComplexSymplecticForm` (`isSymplectomorphism_equivComplex`); it carries
  `J₀` to multiplication by `i` (`equivComplex_stdComplexStructure`,
  `isComplexLinearMap_equivComplex`).

The main facts fixing the conventions are `stdForm_apply`
(`ω₀(z, w) = ∑ᵢ (xᵢ(z) yᵢ(w) - yᵢ(z) xᵢ(w))`), `stdComplexStructure_eq_toEuclideanLin_J`,
`stdForm_apply_eq_inner` (`ω₀(z, w) = ⟪J₀ z, w⟫`), `stdForm_toBilinForm`
(`ω₀ = -Matrix.toBilin' (Matrix.J ι ℝ)` in coordinates), and `stdForm_compatible`, with the
Cauchy–Schwarz inequality `abs_stdForm_apply_le` (`|ω₀(z, w)| ≤ ‖z‖ ‖w‖`), by which the map
`stdFormCompRightL ι`, `A ↦ ω₀(·, A ·)` from endomorphisms to bilinear forms, does not increase
norms (`norm_stdFormCompRightL_apply_le`). Since `ω₀(u, ·) = ⟪J₀ u, ·⟫`, the inverse of `ω₀` as a
map to the dual is `φ ↦ -J₀ φ'`, `φ'` the vector dual to `φ` for the inner product
(`stdForm_flatEquiv_symm_apply`), and it preserves norms (`norm_stdForm_flatEquiv_symm_apply`).
For `A` with `A² = -1`, the form `stdFormCompRightL ι A` is then invertible as a map to the dual
(`isInvertible_stdFormCompRightL_apply`), with inverse `φ ↦ -ω₀♭⁻¹ (φ ∘ A)`, the image of
`A` under the continuous linear map `stdFormCompRightInverseL ι`
(`inverse_stdFormCompRightL_apply`), which does not increase norms
(`norm_stdFormCompRightInverseL_apply_le`). The rotation
`stdRotation ι t`, `z ↦ cos t • z + sin t • J₀ z`, is a linear isometry, since `J₀` is orthogonal
(`inner_stdComplexStructure_stdComplexStructure`); through `complexToRealEuclidean ι` it is
multiplication by `exp (t I)` (`complexToRealEuclidean_exp_mul_I_smul`). By `stdRotation_apply`
it agrees with Tau Ceti's rotation `(stdComplexStructure ι).rotation (cos t, sin t)`, so Tau Ceti's
`TauCeti.SymplecticForm.apply_rotation_rotation_self`, applied to
`stdForm_apply_stdComplexStructure`, shows that it preserves `ω₀`.
Finally, `isSymplectomorphism_sumEquivProd` and `stdComplexStructure_transport_sumEquivProd`
compare the model with Tau Ceti's product model `TauCeti.stdSymplecticForm` and
`TauCeti.AlmostComplexStructure.product` on `EuclideanSpace ℝ ι × EuclideanSpace ℝ ι`
(complex linearity: `isComplexLinearMap_sumEquivProd`); the two blocks of `sumEquivProd z` are
the `x`- and `y`-coordinates of `z` (`StdSpace.sumEquivProd_apply_fst`,
`StdSpace.sumEquivProd_apply_snd`), and their squared norms add up to `‖z‖²`
(`EuclideanSpace.norm_sq_sumEquivProd`). Also,
`isSymplectomorphism_piLpCongrLeft_sumCongr` says that relabelling the coordinate pairs along
`σ : ι ≃ κ` is symplectic, with its coordinates given by `x_piLpCongrLeft_sumCongr` and
`y_piLpCongrLeft_sumCongr`, and that it commutes with `J₀`
(`stdComplexStructure_piLpCongrLeft_sumCongr`, `isComplexLinearMap_piLpCongrLeft_sumCongr`).
Composing the two, `SymplecticGeometry.stdDarbouxBasisOf τ`, for `τ : Fin m ≃ ι`, carries Tau
Ceti's `TauCeti.stdDarbouxBasis m` to `StdSpace ι`: a Darboux basis of `ω₀`
(`isDarbouxBasis_stdDarbouxBasisOf`) whose vector `(k, 0)` is the unit vector of `x_{τ k}` and
`(k, 1)` that of `y_{τ k}` (`stdDarbouxBasisOf_zero`, `stdDarbouxBasisOf_one`), with coordinates
`stdDarbouxBasisOf_repr_zero` and `stdDarbouxBasisOf_repr_one`.
The splitting `SymplecticGeometry.StdSpace.sumEquiv ι κ` of
`StdSpace (ι ⊕ κ)` into `StdSpace ι × StdSpace κ` carries `ω₀` to the direct sum of the two
standard forms (`isSymplectomorphism_sumEquiv`). With `complexToRealEuclideanIsometry` on each
factor, it gives `StdSpace.complexProdEquiv ι κ` from `ℂ^ι × ℂ^κ`, a symplectomorphism from
`Im ⟪·, ·⟫ ⊕ Im ⟪·, ·⟫` to `ω₀` (`isSymplectomorphism_complexProdEquiv`), with coordinates
`x_complexProdEquiv` and `y_complexProdEquiv`. Through `sumEquiv`, `StdSpace.stdInl k m` includes
`StdSpace (Fin k)` in `StdSpace (Fin (k + m))` as the first `k` coordinate pairs, preserving
`ω₀` (`stdForm_stdInl`), with range `range_stdInl`; and `StdSpace.ofX ι` includes `ι → ℝ` as
the `x`-coordinates, onto the isotropic subspace `{y = 0}` (`range_ofX`, `range_ofX_eq_ker_y`,
`stdForm_ofX`), sending `eᵢ` to `∂/∂xᵢ` (`ofX_single`).
Composed, `stdInl k m ∘ ofX (Fin k)` is onto the isotropic subspace
`{y = 0, and xⱼ = 0 for j ≥ k}` (`range_stdInl_ofX`).
Likewise `StdSpace.stdInr k m` includes `StdSpace (Fin m)` as the last `m` pairs, `ω₀`-orthogonal
to the first `k` (`stdForm_stdInl_add_stdInr`). Together with `ofX`, they parametrize the
coisotropic subspace `{yⱼ = 0 for j < k}` (`range_stdInl_ofX_add_stdInr`), whose `ω₀`-orthogonal
is the span of the first `k` vectors `∂/∂xⱼ`
(`forall_stdForm_eq_zero_iff_y_eq_zero_and_x_eq_zero`).

The sign conventions are those of McDuff–Salamon, Section 2.1.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017]
-/

public section

namespace SymplecticGeometry

open TauCeti

/-- The standard model `ℝ²ⁿ = ℝⁿ ⊕ ℝⁿ` of linear symplectic geometry, as the Euclidean space
on `ι ⊕ ι`: the coordinates at `Sum.inl i` are the `xᵢ`, those at `Sum.inr i` the `yᵢ`. -/
abbrev StdSpace (ι : Type*) := EuclideanSpace ℝ (ι ⊕ ι)

variable {ι : Type*}

namespace StdSpace

variable (ι) in
/-- The identification of `StdSpace ι` with pairs `(x, y)` of real coordinate vectors. -/
noncomputable def equivProd : StdSpace ι ≃ₗ[ℝ] (ι → ℝ) × (ι → ℝ) :=
  (EuclideanSpace.equiv (ι ⊕ ι) ℝ).toLinearEquiv.trans
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ ι ι fun _ ↦ ℝ).toLinearEquiv

variable (ι) in
theorem equivProd_def :
    equivProd ι = (EuclideanSpace.equiv (ι ⊕ ι) ℝ).toLinearEquiv.trans
      (ContinuousLinearEquiv.sumPiEquivProdPi ℝ ι ι fun _ ↦ ℝ).toLinearEquiv :=
  (rfl)

/-- The `x`-coordinates `(z (Sum.inl i))ᵢ` of a point of the standard model. -/
noncomputable def x : StdSpace ι →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.fst ℝ _ _ ∘ₗ (equivProd ι).toLinearMap

theorem x_def : x = LinearMap.fst ℝ (ι → ℝ) (ι → ℝ) ∘ₗ (equivProd ι).toLinearMap := (rfl)

/-- The `y`-coordinates `(z (Sum.inr i))ᵢ` of a point of the standard model. -/
noncomputable def y : StdSpace ι →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.snd ℝ _ _ ∘ₗ (equivProd ι).toLinearMap

theorem y_def : y = LinearMap.snd ℝ (ι → ℝ) (ι → ℝ) ∘ₗ (equivProd ι).toLinearMap := (rfl)

@[simp]
theorem x_apply (z : StdSpace ι) (i : ι) : z.x i = z (Sum.inl i) := (rfl)

@[simp]
theorem y_apply (z : StdSpace ι) (i : ι) : z.y i = z (Sum.inr i) := (rfl)

/-- A point of the standard model is determined by its `x`- and `y`-coordinates. -/
@[ext]
theorem ext {z w : StdSpace ι} (hx : z.x = w.x) (hy : z.y = w.y) : z = w := by
  ext (i | i)
  · exact congr_fun hx i
  · exact congr_fun hy i

@[simp]
theorem equivProd_apply (z : StdSpace ι) : equivProd ι z = (z.x, z.y) := (rfl)

@[simp]
theorem x_equivProd_symm (a b : ι → ℝ) : ((equivProd ι).symm (a, b)).x = a := (rfl)

@[simp]
theorem y_equivProd_symm (a b : ι → ℝ) : ((equivProd ι).symm (a, b)).y = b := (rfl)

@[simp]
theorem equivProd_symm_apply_inl (a b : ι → ℝ) (i : ι) :
    (equivProd ι).symm (a, b) (Sum.inl i) = a i := (rfl)

@[simp]
theorem equivProd_symm_apply_inr (a b : ι → ℝ) (i : ι) :
    (equivProd ι).symm (a, b) (Sum.inr i) = b i := (rfl)

variable (ι) in
/-- The coordinate swap `(x, y) ↦ (y, x)` of `StdSpace ι`. -/
noncomputable def swap : StdSpace ι ≃ₗ[ℝ] StdSpace ι :=
  (equivProd ι).trans ((LinearEquiv.prodComm ℝ (ι → ℝ) (ι → ℝ)).trans (equivProd ι).symm)

variable (ι) in
theorem swap_def :
    swap ι =
      (equivProd ι).trans ((LinearEquiv.prodComm ℝ (ι → ℝ) (ι → ℝ)).trans (equivProd ι).symm) :=
  (rfl)

@[simp]
theorem x_swap (z : StdSpace ι) : (swap ι z).x = z.y := (rfl)

@[simp]
theorem y_swap (z : StdSpace ι) : (swap ι z).y = z.x := (rfl)

/-- The `xᵢ`-coordinate of `swap ι z` is the `yᵢ`-coordinate of `z`. -/
@[simp]
theorem swap_apply_inl (z : StdSpace ι) (i : ι) : swap ι z (Sum.inl i) = z (Sum.inr i) := (rfl)

/-- The `yᵢ`-coordinate of `swap ι z` is the `xᵢ`-coordinate of `z`. -/
@[simp]
theorem swap_apply_inr (z : StdSpace ι) (i : ι) : swap ι z (Sum.inr i) = z (Sum.inl i) := (rfl)

@[simp]
theorem swap_swap (z : StdSpace ι) : swap ι (swap ι z) = z :=
  StdSpace.ext (by simp) (by simp)

@[simp]
theorem symm_swap : (swap ι).symm = swap ι :=
  LinearEquiv.ext fun z ↦ (swap ι).symm_apply_eq.2 (swap_swap z).symm

/-- The coordinate swap sends the vertical subspace `{x = 0}` to the horizontal one `{y = 0}`. -/
@[simp]
theorem map_swap_ker_x :
    (LinearMap.ker x).map (swap ι : StdSpace ι →ₗ[ℝ] StdSpace ι) = LinearMap.ker (y (ι := ι)) := by
  ext z
  simp [Submodule.mem_map_equiv]

/-- The coordinate swap sends the horizontal subspace `{y = 0}` to the vertical one `{x = 0}`. -/
@[simp]
theorem map_swap_ker_y :
    (LinearMap.ker y).map (swap ι : StdSpace ι →ₗ[ℝ] StdSpace ι) = LinearMap.ker (x (ι := ι)) := by
  rw [← symm_swap, Submodule.map_symm_eq_iff, map_swap_ker_x]

/-- The `x`-coordinates of `complexToRealEuclidean ι u` are the real parts of `u`. -/
@[simp]
theorem x_complexToRealEuclidean (u : ι → ℂ) :
    x (complexToRealEuclidean ι u) = fun i ↦ (u i).re := by
  ext i
  simp [complexToRealEuclidean_apply]

/-- The `y`-coordinates of `complexToRealEuclidean ι u` are the imaginary parts of `u`. -/
@[simp]
theorem y_complexToRealEuclidean (u : ι → ℂ) :
    y (complexToRealEuclidean ι u) = fun i ↦ (u i).im := by
  ext i
  simp [complexToRealEuclidean_apply]

variable [Fintype ι]

/-- The `x`-coordinates of `complexToRealEuclideanIsometry ι v` are the real parts of `v`. -/
theorem x_complexToRealEuclideanIsometry (v : EuclideanSpace ℂ ι) :
    x (complexToRealEuclideanIsometry ι v) = fun i ↦ (v i).re := by
  simp

/-- The `y`-coordinates of `complexToRealEuclideanIsometry ι v` are the imaginary parts of
`v`. -/
theorem y_complexToRealEuclideanIsometry (v : EuclideanSpace ℂ ι) :
    y (complexToRealEuclideanIsometry ι v) = fun i ↦ (v i).im := by
  simp

/-- The inner product of the standard model in coordinates. -/
theorem inner_eq_sum (z w : StdSpace ι) :
    inner ℝ z w = ∑ i, (z.x i * w.x i + z.y i * w.y i) := by
  simp [PiLp.inner_apply, Fintype.sum_sum_type, Finset.sum_add_distrib, mul_comm]

/-- The squared norm of the standard model in coordinates: `‖z‖² = ∑ᵢ (xᵢ² + yᵢ²)`. -/
theorem norm_sq_eq_sum (z : StdSpace ι) : ‖z‖ ^ 2 = ∑ i, (z.x i ^ 2 + z.y i ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Finset.sum_add_distrib]
  rfl

/-- The squares of the `i`-th coordinates `xᵢ` and `yᵢ` of `z` add up to at most `‖z‖²`. -/
theorem sq_x_add_sq_y_le_norm_sq (z : StdSpace ι) (i : ι) :
    z.x i ^ 2 + z.y i ^ 2 ≤ ‖z‖ ^ 2 := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, x_apply, y_apply]
  gcongr
  · exact Finset.single_le_sum (f := fun j ↦ z (Sum.inl j) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
  · exact Finset.single_le_sum (f := fun j ↦ z (Sum.inr j) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)

variable (n : ℕ) in
/-- The linear isometry of `StdSpace (Fin n)` onto `EuclideanSpace ℝ (Fin (n + n))` that
relabels the coordinates along `finSumFinEquiv`: the `xᵢ` become the first `n` coordinates and
the `yᵢ` the last `n`. -/
noncomputable def finSumIsometry : StdSpace (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + n)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv

theorem finSumIsometry_def (n : ℕ) :
    finSumIsometry n = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv :=
  (rfl)

@[simp]
theorem finSumIsometry_apply {n : ℕ} (z : StdSpace (Fin n)) (k : Fin (n + n)) :
    finSumIsometry n z k = z (finSumFinEquiv.symm k) := by
  simp [finSumIsometry_def, Equiv.piCongrLeft']

@[simp]
theorem finSumIsometry_symm_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin (n + n)))
    (i : Fin n ⊕ Fin n) : (finSumIsometry n).symm v i = v (finSumFinEquiv i) := by
  simp [finSumIsometry_def, Equiv.piCongrLeft']

end StdSpace

open StdSpace

variable [Fintype ι]

/-- The standard model `StdSpace ι` has real dimension `2 * Fintype.card ι`. -/
theorem finrank_stdSpace : Module.finrank ℝ (StdSpace ι) = 2 * Fintype.card ι := by
  rw [finrank_euclideanSpace, Fintype.card_sum, two_mul]

/-- `StdSpace (Fin (n + 1))` has real dimension `2 * n + 1 + 1`. This is the form in which
Mathlib's charts on the unit sphere of `StdSpace (Fin (n + 1))`, modelled on `𝓡 (2 * n + 1)`,
ask for it. -/
scoped instance fact_finrank_stdSpace_fin_succ (n : ℕ) :
    Fact (Module.finrank ℝ (StdSpace (Fin (n + 1))) = 2 * n + 1 + 1) :=
  ⟨by rw [finrank_stdSpace, Fintype.card_fin]; omega⟩

variable (ι) in
/-- The standard symplectic form `ω₀ = ∑ᵢ dxᵢ ∧ dyᵢ` on `StdSpace ι`: the transport of
`TauCeti.stdComplexPiSymplecticForm ι` along `complexToRealEuclidean ι`. -/
noncomputable def stdForm : SymplecticForm (StdSpace ι) :=
  (stdComplexPiSymplecticForm ι).transport (complexToRealEuclidean ι).toLinearEquiv

theorem stdForm_def :
    stdForm ι =
      (stdComplexPiSymplecticForm ι).transport (complexToRealEuclidean ι).toLinearEquiv :=
  (rfl)

/-- `ω₀(z, w) = ∑ᵢ (xᵢ(z) yᵢ(w) - yᵢ(z) xᵢ(w))`. -/
@[simp]
theorem stdForm_apply (z w : StdSpace ι) :
    stdForm ι z w = ∑ i, (z.x i * w.y i - z.y i * w.x i) := by
  simp [stdForm_def, stdComplexSymplecticForm_apply]

/-- `complexToRealEuclidean ι` carries `stdComplexPiSymplecticForm ι` to `ω₀`. -/
theorem stdForm_complexToRealEuclidean (u v : ι → ℂ) :
    stdForm ι (complexToRealEuclidean ι u) (complexToRealEuclidean ι v) =
      stdComplexPiSymplecticForm ι u v :=
  SymplecticForm.transport_apply_apply _ _ u v

/-- Through `complexToRealEuclideanIsometry ι`, the standard symplectic form is the imaginary
part of the Hermitian inner product of `ℂⁿ`: `ω₀(v, w) = Im ⟪v, w⟫`. -/
theorem stdForm_apply_eq_im_inner (v w : EuclideanSpace ℂ ι) :
    stdForm ι (complexToRealEuclideanIsometry ι v) (complexToRealEuclideanIsometry ι w) =
      (inner ℂ v w).im := by
  rw [← imInnerSymplecticForm_apply, imInnerSymplecticForm_euclideanSpace_apply]
  simp

variable (ι) in
/-- `complexToRealEuclideanIsometry ι` is a symplectomorphism from `Im ⟪·, ·⟫` on
`EuclideanSpace ℂ ι` to the standard model `(StdSpace ι, ω₀)`. -/
theorem isSymplectomorphism_complexToRealEuclideanIsometry :
    (imInnerSymplecticForm (EuclideanSpace ℂ ι)).IsSymplectomorphism (stdForm ι)
      (complexToRealEuclideanIsometry ι).toLinearEquiv :=
  SymplecticForm.isSymplectomorphism_iff.2 fun v w ↦ by
    rw [LinearIsometryEquiv.coe_toLinearEquiv, stdForm_apply_eq_im_inner,
      imInnerSymplecticForm_apply]

variable (ι) in
/-- `complexToRealEuclidean ι` is a symplectomorphism from `(ι → ℂ, stdComplexPiSymplecticForm ι)`
to the standard model `(StdSpace ι, ω₀)`. -/
theorem isSymplectomorphism_complexToRealEuclidean :
    (stdComplexPiSymplecticForm ι).IsSymplectomorphism (stdForm ι)
      (complexToRealEuclidean ι).toLinearEquiv :=
  SymplecticForm.isSymplectomorphism_iff.2 stdForm_complexToRealEuclidean

/-- The coordinate swap `(x, y) ↦ (y, x)` reverses the sign of the standard form:
`ω₀(swap z, swap w) = -ω₀(z, w)`. -/
theorem stdForm_swap (z w : StdSpace ι) : stdForm ι (swap ι z) (swap ι w) = -stdForm ι z w := by
  simp [stdForm_apply]

variable (ι) in
/-- The standard complex structure `J₀` on `StdSpace ι`: the transport of multiplication by `I`
on `ι → ℂ` along `complexToRealEuclidean ι`, so `J₀ (x, y) = (-y, x)`. -/
noncomputable def stdComplexStructure : AlmostComplexStructure (StdSpace ι) :=
  (AlmostComplexStructure.ofComplexModule (ι → ℂ)).transport
    (complexToRealEuclidean ι).toLinearEquiv

omit [Fintype ι] in
theorem stdComplexStructure_def :
    stdComplexStructure ι =
      (AlmostComplexStructure.ofComplexModule (ι → ℂ)).transport
        (complexToRealEuclidean ι).toLinearEquiv :=
  (rfl)

omit [Fintype ι] in
/-- `x (J₀ z) = -y z`. -/
@[simp]
theorem stdComplexStructure_x (z : StdSpace ι) : (stdComplexStructure ι z).x = -z.y := by
  ext i
  simp [stdComplexStructure_def, AlmostComplexStructure.ofComplexModule_apply]

omit [Fintype ι] in
/-- `y (J₀ z) = x z`. -/
@[simp]
theorem stdComplexStructure_y (z : StdSpace ι) : (stdComplexStructure ι z).y = z.x := by
  ext i
  simp [stdComplexStructure_def, AlmostComplexStructure.ofComplexModule_apply]

omit [Fintype ι] in
/-- The `xᵢ`-coordinate of `J₀ z` is `-yᵢ(z)`. -/
@[simp]
theorem stdComplexStructure_apply_inl (z : StdSpace ι) (i : ι) :
    stdComplexStructure ι z (Sum.inl i) = -z (Sum.inr i) := by
  rw [← x_apply, stdComplexStructure_x]
  rfl

omit [Fintype ι] in
/-- The `yᵢ`-coordinate of `J₀ z` is `xᵢ(z)`. -/
@[simp]
theorem stdComplexStructure_apply_inr (z : StdSpace ι) (i : ι) :
    stdComplexStructure ι z (Sum.inr i) = z (Sum.inl i) := by
  rw [← y_apply, stdComplexStructure_y]
  rfl

variable (ι) in
/-- The standard complex structure `J₀` of `StdSpace ι` as a continuous real-linear map. -/
noncomputable def stdComplexStructureCLM : StdSpace ι →L[ℝ] StdSpace ι :=
  LinearMap.toContinuousLinearMap (stdComplexStructure ι).toLinearMap

theorem stdComplexStructureCLM_def :
    stdComplexStructureCLM ι =
      LinearMap.toContinuousLinearMap (stdComplexStructure ι).toLinearMap :=
  (rfl)

@[simp]
theorem stdComplexStructureCLM_apply (z : StdSpace ι) :
    stdComplexStructureCLM ι z = stdComplexStructure ι z :=
  (rfl)

/-- The underlying linear map of `stdComplexStructureCLM ι` is `J₀`. -/
@[simp]
theorem coe_stdComplexStructureCLM :
    (stdComplexStructureCLM ι : StdSpace ι →ₗ[ℝ] StdSpace ι) =
      (stdComplexStructure ι).toLinearMap :=
  (rfl)

/-- `J₀ * J₀ = -1`, for `J₀` as a continuous linear map. -/
@[simp]
theorem stdComplexStructureCLM_mul_self :
    stdComplexStructureCLM ι * stdComplexStructureCLM ι = -1 := by
  rw [stdComplexStructureCLM_def]
  exact (stdComplexStructure ι).toContinuousLinearMap_mul_self

/-- `J₀ ∘L J₀ = -1`, for `J₀` as a continuous linear map. -/
@[simp]
theorem stdComplexStructureCLM_comp_self :
    (stdComplexStructureCLM ι).comp (stdComplexStructureCLM ι) = -1 := by
  rw [← ContinuousLinearMap.mul_def, stdComplexStructureCLM_mul_self]

/-- `complexToRealEuclideanIsometry ι` carries multiplication by `I` on `ℂⁿ` to `J₀`. -/
theorem stdComplexStructure_complexToRealEuclideanIsometry (v : EuclideanSpace ℂ ι) :
    stdComplexStructure ι (complexToRealEuclideanIsometry ι v) =
      complexToRealEuclideanIsometry ι (Complex.I • v) :=
  StdSpace.ext (by simp [Pi.neg_def]) (by simp)

omit [Fintype ι] in
/-- `complexToRealEuclidean ι` carries multiplication by `I` on `ι → ℂ` to `J₀`. -/
@[simp]
theorem stdComplexStructure_complexToRealEuclidean (v : ι → ℂ) :
    stdComplexStructure ι (complexToRealEuclidean ι v) =
      complexToRealEuclidean ι (Complex.I • v) := by
  rw [stdComplexStructure_def, AlmostComplexStructure.transport_apply]
  simp [AlmostComplexStructure.ofComplexModule_apply]

omit [Fintype ι] in
/-- `(complexToRealEuclidean ι).symm` carries `J₀` to multiplication by `I` on `ι → ℂ`. -/
@[simp]
theorem complexToRealEuclidean_symm_stdComplexStructure (v : StdSpace ι) :
    (complexToRealEuclidean ι).symm (stdComplexStructure ι v) =
      Complex.I • (complexToRealEuclidean ι).symm v := by
  rw [(complexToRealEuclidean ι).symm_apply_eq, ← stdComplexStructure_complexToRealEuclidean,
    ContinuousLinearEquiv.apply_symm_apply]

omit [Fintype ι] in
/-- The `j`-th complex coordinate `z_j` of `StdSpace ι` is complex linear, from `J₀` to
multiplication by `I` on `ℂ`. -/
theorem isComplexLinear_complexToRealEuclideanCoord (j : ι) :
    IsComplexLinear (stdComplexStructure ι).toLinearMap
      (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap
      (complexToRealEuclideanCoord ι j : StdSpace ι →ₗ[ℝ] ℂ) :=
  isComplexLinear_of_apply fun v ↦ by
    simp [complexToRealEuclideanCoord_apply, AlmostComplexStructure.ofComplexModule_apply]

/-- The standard symplectic form of `ι → ℂ` is the imaginary part of the Hermitian product:
`ω₀(z, w) = Im (star z ⬝ᵥ w)`. -/
theorem _root_.TauCeti.stdComplexPiSymplecticForm_apply_eq_im (z w : ι → ℂ) :
    stdComplexPiSymplecticForm ι z w = (star z ⬝ᵥ w).im := by
  rw [← WithLp.ofLp_toLp 2 z, ← WithLp.ofLp_toLp 2 w,
    ← imInnerSymplecticForm_euclideanSpace_apply, imInnerSymplecticForm_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- `J₀` is the linear map of the matrix `Matrix.J ι ℝ = !![0, -1; 1, 0]`. -/
theorem stdComplexStructure_eq_toEuclideanLin_J [DecidableEq ι] :
    (stdComplexStructure ι).toLinearMap = Matrix.toEuclideanLin (Matrix.J ι ℝ) := by
  refine LinearMap.ext fun z ↦
    StdSpace.ext ((stdComplexStructure_x z).trans ?_) ((stdComplexStructure_y z).trans ?_) <;>
    ext i <;>
    simp [x_apply, y_apply]

/-- The metric `ω₀(·, J₀ ·)` of the standard model is its inner product. -/
theorem stdForm_apply_stdComplexStructure (z w : StdSpace ι) :
    stdForm ι z (stdComplexStructure ι w) = inner ℝ z w := by
  rw [StdSpace.inner_eq_sum, stdForm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [stdComplexStructure_x, stdComplexStructure_y, Pi.neg_apply]
  ring

/-- `ω₀(z, w) = ⟪J₀ z, w⟫`. -/
theorem stdForm_apply_eq_inner (z w : StdSpace ι) :
    stdForm ι z w = inner ℝ (stdComplexStructure ι z) w :=
  (SymplecticForm.inner_apply_left_eq_of_apply_apply_eq_inner
    stdForm_apply_stdComplexStructure z w).symm

/-- `J₀` is orthogonal: `⟪J₀ z, J₀ w⟫ = ⟪z, w⟫`. -/
theorem inner_stdComplexStructure_stdComplexStructure (z w : StdSpace ι) :
    inner ℝ (stdComplexStructure ι z) (stdComplexStructure ι w) = inner ℝ z w := by
  rw [← stdForm_apply_eq_inner, stdForm_apply_stdComplexStructure]

/-- `J₀` is skew-adjoint: `⟪z, J₀ w⟫ = -⟪J₀ z, w⟫`. -/
theorem inner_stdComplexStructure_right (z w : StdSpace ι) :
    inner ℝ z (stdComplexStructure ι w) = -inner ℝ (stdComplexStructure ι z) w := by
  rw [← inner_stdComplexStructure_stdComplexStructure z, AlmostComplexStructure.apply_apply,
    inner_neg_right]

/-- `J₀` preserves norms: `‖J₀ z‖ = ‖z‖`. -/
@[simp]
theorem norm_stdComplexStructure (z : StdSpace ι) : ‖stdComplexStructure ι z‖ = ‖z‖ :=
  AlmostComplexStructure.norm_apply inner_stdComplexStructure_stdComplexStructure z

/-- `ω₀(z, w) = (⟪J₀ z, w⟫ - ⟪z, J₀ w⟫) / 2`: the form of the Euclidean inner product and `J₀`
is `ω₀`. -/
theorem stdForm_apply_eq_inner_sub_inner (z w : StdSpace ι) :
    stdForm ι z w =
      2⁻¹ * (inner ℝ (stdComplexStructure ι z) w - inner ℝ z (stdComplexStructure ι w)) := by
  rw [← stdForm_apply_eq_inner, ← stdForm_apply_stdComplexStructure,
    AlmostComplexStructure.apply_apply]
  simp only [map_neg]
  ring

/-- Read through `complexToRealEuclidean ι`, the inner product of `z` with `I • u` is
`-ω₀(z, u)`, for `ω₀ = stdComplexPiSymplecticForm ι`. -/
theorem inner_complexToRealEuclidean_I_smul (z u : ι → ℂ) :
    inner ℝ (complexToRealEuclidean ι z) (complexToRealEuclidean ι (Complex.I • u)) =
      -stdComplexPiSymplecticForm ι z u := by
  rw [← stdComplexStructure_complexToRealEuclidean, real_inner_comm, ← stdForm_apply_eq_inner,
    ← (stdForm _).neg_eq, stdForm_complexToRealEuclidean]

/-- In coordinates, `ω₀(z, w) = -zᵀ J w` with `J = Matrix.J ι ℝ`. For `ι = Fin n` this says
that Tau Ceti's `TauCeti.stdSymplecticBilinForm ℝ n` is `-ω₀`. -/
theorem stdForm_toBilinForm [DecidableEq ι] :
    (stdForm ι).toBilinForm =
      -(Matrix.toBilin' (Matrix.J ι ℝ)).compl₁₂ (WithLp.linearEquiv 2 ℝ (ι ⊕ ι → ℝ)).toLinearMap
        (WithLp.linearEquiv 2 ℝ (ι ⊕ ι → ℝ)).toLinearMap := by
  ext z w
  simp [Matrix.toBilin'_J_apply, Finset.sum_sub_distrib, x_apply, y_apply]

/-- `J₀` is compatible with `ω₀`. -/
theorem stdForm_compatible : (stdForm ι).Compatible (stdComplexStructure ι) :=
  stdComplexPiSymplecticForm_compatible.transport _

/-- Cauchy–Schwarz for `ω₀`: `|ω₀(z, w)| ≤ ‖z‖ ‖w‖`. -/
theorem abs_stdForm_apply_le (z w : StdSpace ι) : |stdForm ι z w| ≤ ‖z‖ * ‖w‖ :=
  SymplecticForm.abs_apply_le_norm_mul_norm stdForm_apply_stdComplexStructure z w

variable (ι) in
/-- The continuous linear map `A ↦ ω₀(·, A ·)`, from endomorphisms of `StdSpace ι` to
continuous bilinear forms on it. -/
noncomputable def stdFormCompRightL :
    (StdSpace ι →L[ℝ] StdSpace ι) →L[ℝ] StdSpace ι →L[ℝ] StdSpace ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.precompR (StdSpace ι)
    (stdForm ι).toBilinForm.toContinuousBilinearMap).flip

variable (ι) in
theorem stdFormCompRightL_def :
    stdFormCompRightL ι =
      (ContinuousLinearMap.precompR (StdSpace ι)
        (stdForm ι).toBilinForm.toContinuousBilinearMap).flip :=
  (rfl)

/-- `stdFormCompRightL ι A u v = ω₀(u, A v)`. -/
@[simp]
theorem stdFormCompRightL_apply (A : StdSpace ι →L[ℝ] StdSpace ι) (u v : StdSpace ι) :
    stdFormCompRightL ι A u v = stdForm ι u (A v) := by
  simp [stdFormCompRightL_def, LinearMap.toContinuousBilinearMap_apply]

/-- The map `A ↦ ω₀(·, A ·)` does not increase norms: `‖ω₀(·, A ·)‖ ≤ ‖A‖`. -/
theorem norm_stdFormCompRightL_apply_le (A : StdSpace ι →L[ℝ] StdSpace ι) :
    ‖stdFormCompRightL ι A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [stdFormCompRightL_apply, Real.norm_eq_abs]
  calc _ ≤ ‖u‖ * ‖A v‖ := abs_stdForm_apply_le u (A v)
    _ ≤ ‖u‖ * (‖A‖ * ‖v‖) := by gcongr; exact A.le_opNorm v
    _ = ‖A‖ * ‖u‖ * ‖v‖ := by ring

/-- The inverse of `ω₀` as a map to the dual sends `φ` to `-J₀ φ'`, `φ'` the vector that the
inner product makes dual to `φ`. -/
theorem stdForm_flatEquiv_symm_apply (φ : StdSpace ι →L[ℝ] ℝ) :
    (stdForm ι).flatEquiv.symm φ =
      -stdComplexStructure ι ((InnerProductSpace.toDual ℝ (StdSpace ι)).symm φ) :=
  SymplecticForm.flatEquiv_symm_apply_of_apply_eq_inner stdForm_apply_eq_inner φ

/-- The inverse of `ω₀` as a map to the dual preserves norms. -/
@[simp]
theorem norm_stdForm_flatEquiv_symm_apply (φ : StdSpace ι →L[ℝ] ℝ) :
    ‖(stdForm ι).flatEquiv.symm φ‖ = ‖φ‖ :=
  SymplecticForm.norm_flatEquiv_symm_apply_of_apply_eq_inner stdForm_apply_eq_inner φ

variable (ι) in
/-- The continuous linear map that sends an endomorphism `A` of `StdSpace ι` to
`φ ↦ -ω₀♭⁻¹ (φ ∘ A)`, `ω₀♭ : u ↦ ω₀(u, ·)`. When `A² = -1`, `stdFormCompRightInverseL ι A` is the
inverse of the form `ω₀(·, A ·)` as a map to the dual (`inverse_stdFormCompRightL_apply`). -/
noncomputable def stdFormCompRightInverseL :
    (StdSpace ι →L[ℝ] StdSpace ι) →L[ℝ] (StdSpace ι →L[ℝ] ℝ) →L[ℝ] StdSpace ι :=
  ContinuousLinearMap.compL ℝ (StdSpace ι →L[ℝ] ℝ) (StdSpace ι →L[ℝ] ℝ) (StdSpace ι)
      (-((stdForm ι).flatEquiv.symm : (StdSpace ι →L[ℝ] ℝ) →L[ℝ] StdSpace ι)) ∘L
    (ContinuousLinearMap.compL ℝ (StdSpace ι) (StdSpace ι) ℝ).flip

variable (ι) in
theorem stdFormCompRightInverseL_def :
    stdFormCompRightInverseL ι =
      ContinuousLinearMap.compL ℝ (StdSpace ι →L[ℝ] ℝ) (StdSpace ι →L[ℝ] ℝ) (StdSpace ι)
          (-((stdForm ι).flatEquiv.symm : (StdSpace ι →L[ℝ] ℝ) →L[ℝ] StdSpace ι)) ∘L
        (ContinuousLinearMap.compL ℝ (StdSpace ι) (StdSpace ι) ℝ).flip :=
  (rfl)

@[simp]
theorem stdFormCompRightInverseL_apply (A : StdSpace ι →L[ℝ] StdSpace ι)
    (φ : StdSpace ι →L[ℝ] ℝ) :
    stdFormCompRightInverseL ι A φ = -(stdForm ι).flatEquiv.symm (φ ∘L A) := by
  simp [stdFormCompRightInverseL_def]

/-- The map `φ ↦ -ω₀♭⁻¹ (φ ∘ A)` has norm at most `‖A‖`. -/
theorem norm_stdFormCompRightInverseL_apply_le (A : StdSpace ι →L[ℝ] StdSpace ι) :
    ‖stdFormCompRightInverseL ι A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun φ ↦ by
    rw [stdFormCompRightInverseL_apply, norm_neg, norm_stdForm_flatEquiv_symm_apply, mul_comm]
    exact φ.opNorm_comp_le A

/-- The form `ω₀(·, A ·)`, as a map to the dual, is `ω₀♭ : u ↦ ω₀(u, ·)` followed by
`φ ↦ φ ∘ A`. -/
theorem stdFormCompRightL_apply_eq_comp (A : StdSpace ι →L[ℝ] StdSpace ι) :
    stdFormCompRightL ι A =
      (ContinuousLinearMap.compL ℝ (StdSpace ι) (StdSpace ι) ℝ).flip A ∘L
        ((stdForm ι).flatEquiv : StdSpace ι →L[ℝ] StdSpace ι →L[ℝ] ℝ) := by
  ext u v
  simp

/-- For `A` with `A² = -1`, the form `ω₀(·, A ·)` is invertible as a map to the dual. -/
theorem isInvertible_stdFormCompRightL_apply {A : StdSpace ι →L[ℝ] StdSpace ι}
    (hA : ∀ v, A (A v) = -v) :
    (stdFormCompRightL ι A).IsInvertible := by
  rw [stdFormCompRightL_apply_eq_comp, ContinuousLinearMap.isInvertible_comp_equiv]
  exact .of_inverse (g := -(ContinuousLinearMap.compL ℝ (StdSpace ι) (StdSpace ι) ℝ).flip A)
    (by ext φ v; simp [hA]) (by ext φ v; simp [hA])

/-- For `A` with `A² = -1`, the inverse of the form `ω₀(·, A ·)`, as a map to the dual, is
`φ ↦ -ω₀♭⁻¹ (φ ∘ A)`. -/
theorem inverse_stdFormCompRightL_apply {A : StdSpace ι →L[ℝ] StdSpace ι}
    (hA : ∀ v, A (A v) = -v) :
    (stdFormCompRightL ι A).inverse = stdFormCompRightInverseL ι A := by
  rw [stdFormCompRightL_apply_eq_comp, ContinuousLinearMap.inverse_comp_equiv,
    ContinuousLinearMap.inverse_eq
      (g := -(ContinuousLinearMap.compL ℝ (StdSpace ι) (StdSpace ι) ℝ).flip A)
      (by ext φ v; simp [hA]) (by ext φ v; simp [hA])]
  ext φ : 1
  simp

variable (ι) in
/-- The rotation `z ↦ cos t • z + sin t • J₀ z` of `StdSpace ι`, a linear isometry: through
`complexToRealEuclidean ι` it is multiplication by `exp (t I)`
(`complexToRealEuclidean_exp_mul_I_smul`). -/
noncomputable def stdRotation (t : ℝ) : StdSpace ι ≃ₗᵢ[ℝ] StdSpace ι :=
  LinearIsometry.toLinearIsometryEquiv
    { toLinearMap := Real.cos t • LinearMap.id + Real.sin t • (stdComplexStructure ι).toLinearMap
      norm_map' := fun z ↦ by
        have hJ := inner_stdComplexStructure_stdComplexStructure (ι := ι)
        simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real, inner_smul_left,
          inner_smul_right, AlmostComplexStructure.inner_self_apply hJ,
          norm_smul, norm_smul, AlmostComplexStructure.norm_apply hJ, Real.norm_eq_abs,
          Real.norm_eq_abs]
        simp only [mul_zero, mul_pow, sq_abs]
        linear_combination ‖z‖ ^ 2 * Real.cos_sq_add_sin_sq t }
    rfl

theorem stdRotation_apply (t : ℝ) (z : StdSpace ι) :
    stdRotation ι t z = Real.cos t • z + Real.sin t • stdComplexStructure ι z :=
  (rfl)

/-- `complexToRealEuclidean ι` carries multiplication by `exp (t I)` on `ι → ℂ` to the rotation
`stdRotation ι t`. -/
theorem complexToRealEuclidean_exp_mul_I_smul (t : ℝ) (v : ι → ℂ) :
    complexToRealEuclidean ι (Complex.exp (t * Complex.I) • v) =
      stdRotation ι t (complexToRealEuclidean ι v) := by
  rw [stdRotation_apply, stdComplexStructure_complexToRealEuclidean, ← map_smul, ← map_smul,
    ← map_add, Complex.exp_mul_I, add_smul, ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_smul,
    Complex.coe_smul, Complex.coe_smul]

/-! ### Relabelling the coordinate pairs -/

section Reindex

variable {κ : Type*} [Fintype κ]

/-- The reindexing `σ : ι ≃ κ` of the coordinate pairs `(xᵢ, yᵢ)`, which sends the coordinates
of index `i` to those of index `σ i`, is a symplectomorphism from `ω₀` on `StdSpace ι` to `ω₀`
on `StdSpace κ`. -/
theorem isSymplectomorphism_piLpCongrLeft_sumCongr (σ : ι ≃ κ) :
    (stdForm ι).IsSymplectomorphism (stdForm κ)
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (σ.sumCongr σ)).toLinearEquiv := by
  rw [SymplecticForm.isSymplectomorphism_iff]
  intro z w
  simp only [stdForm_apply, x_apply, y_apply, LinearIsometryEquiv.coe_toLinearEquiv,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, Equiv.sumCongr_symm,
    Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
  exact Equiv.sum_comp σ.symm fun i ↦ z (Sum.inl i) * w (Sum.inr i) - z (Sum.inr i) * w (Sum.inl i)

namespace StdSpace

/-- The `x`-coordinates of `z` relabelled along `σ` are those of `z`, read through `σ.symm`. -/
@[simp]
theorem x_piLpCongrLeft_sumCongr (σ : ι ≃ κ) (z : StdSpace ι) :
    x (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (σ.sumCongr σ) z) = z.x ∘ σ.symm := by
  ext i
  simp [LinearIsometryEquiv.piLpCongrLeft_apply]

/-- The `y`-coordinates of `z` relabelled along `σ` are those of `z`, read through `σ.symm`. -/
@[simp]
theorem y_piLpCongrLeft_sumCongr (σ : ι ≃ κ) (z : StdSpace ι) :
    y (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (σ.sumCongr σ) z) = z.y ∘ σ.symm := by
  ext i
  simp [LinearIsometryEquiv.piLpCongrLeft_apply]

end StdSpace

/-- Relabelling the coordinate pairs along `σ : ι ≃ κ` commutes with the standard complex
structures `J₀` on `StdSpace ι` and on `StdSpace κ`. -/
theorem stdComplexStructure_piLpCongrLeft_sumCongr (σ : ι ≃ κ) (z : StdSpace ι) :
    stdComplexStructure κ (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (σ.sumCongr σ) z) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (σ.sumCongr σ) (stdComplexStructure ι z) :=
  StdSpace.ext (by ext; simp) (by simp)

/-- Relabelling the coordinate pairs along `σ : ι ≃ κ` is complex linear from `J₀` on
`StdSpace ι` to `J₀` on `StdSpace κ`. -/
theorem isComplexLinearMap_piLpCongrLeft_sumCongr (σ : ι ≃ κ) :
    IsComplexLinearMap (stdComplexStructure ι) (stdComplexStructure κ)
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (σ.sumCongr σ)).toLinearEquiv.toLinearMap :=
  (isComplexLinearMap_iff_apply _ _ _).2 fun z ↦
    (stdComplexStructure_piLpCongrLeft_sumCongr σ z).symm

end Reindex

/-! ### The direct sum of two models -/

section Sum

variable {κ : Type*} [Fintype κ]

namespace StdSpace

variable (ι κ) in
/-- The splitting `ℝ²⁽ⁿ⁺ᵐ⁾ ≅ ℝ²ⁿ × ℝ²ᵐ` of the standard model on `ι ⊕ κ`: the coordinate pairs
indexed by `ι` go to the first factor and those indexed by `κ` to the second. The coordinates are
regrouped by `Equiv.sumSumSumComm`, as in Tau Ceti's `Matrix.symplecticSum`. -/
noncomputable def sumEquiv : StdSpace (ι ⊕ κ) ≃L[ℝ] StdSpace ι × StdSpace κ :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Equiv.sumSumSumComm ι κ ι κ)).toContinuousLinearEquiv.trans EuclideanSpace.sumEquivProd

variable (ι κ) in
theorem sumEquiv_def :
    sumEquiv ι κ =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (Equiv.sumSumSumComm ι κ ι κ)).toContinuousLinearEquiv.trans EuclideanSpace.sumEquivProd :=
  (rfl)

@[simp]
theorem x_sumEquiv_fst (z : StdSpace (ι ⊕ κ)) : (sumEquiv ι κ z).1.x = fun i ↦ z.x (Sum.inl i) :=
  (rfl)

@[simp]
theorem y_sumEquiv_fst (z : StdSpace (ι ⊕ κ)) : (sumEquiv ι κ z).1.y = fun i ↦ z.y (Sum.inl i) :=
  (rfl)

@[simp]
theorem x_sumEquiv_snd (z : StdSpace (ι ⊕ κ)) : (sumEquiv ι κ z).2.x = fun k ↦ z.x (Sum.inr k) :=
  (rfl)

@[simp]
theorem y_sumEquiv_snd (z : StdSpace (ι ⊕ κ)) : (sumEquiv ι κ z).2.y = fun k ↦ z.y (Sum.inr k) :=
  (rfl)

/-- In coordinates, the first factor of `sumEquiv ι κ z` reads `z` at the indices of
`ι ⊕ ι` sent into `(ι ⊕ κ) ⊕ (ι ⊕ κ)` by `Sum.map Sum.inl Sum.inl`. -/
theorem ofLp_sumEquiv_fst (z : StdSpace (ι ⊕ κ)) :
    (sumEquiv ι κ z).1.ofLp = fun i ↦ z (Sum.map Sum.inl Sum.inl i) := by
  ext (i | i) <;> simp [← x_apply, ← y_apply]

/-- In coordinates, the second factor of `sumEquiv ι κ z` reads `z` at the indices of
`κ ⊕ κ` sent into `(ι ⊕ κ) ⊕ (ι ⊕ κ)` by `Sum.map Sum.inr Sum.inr`. -/
theorem ofLp_sumEquiv_snd (z : StdSpace (ι ⊕ κ)) :
    (sumEquiv ι κ z).2.ofLp = fun k ↦ z (Sum.map Sum.inr Sum.inr k) := by
  ext (k | k) <;> simp [← x_apply, ← y_apply]

@[simp]
theorem x_sumEquiv_symm (p : StdSpace ι × StdSpace κ) :
    ((sumEquiv ι κ).symm p).x = Sum.elim p.1.x p.2.x := by
  obtain ⟨z, rfl⟩ := (sumEquiv ι κ).surjective p
  ext (i | k) <;> simp

@[simp]
theorem y_sumEquiv_symm (p : StdSpace ι × StdSpace κ) :
    ((sumEquiv ι κ).symm p).y = Sum.elim p.1.y p.2.y := by
  obtain ⟨z, rfl⟩ := (sumEquiv ι κ).surjective p
  ext (i | k) <;> simp

end StdSpace

open StdSpace in
/-- The splitting `StdSpace.sumEquiv ι κ` is a symplectomorphism from `ω₀` on `StdSpace (ι ⊕ κ)`
to the direct sum `ω₀ ⊕ ω₀` on `StdSpace ι × StdSpace κ` (Tau Ceti's `SymplecticForm.prod`). -/
theorem isSymplectomorphism_sumEquiv :
    (stdForm (ι ⊕ κ)).IsSymplectomorphism ((stdForm ι).prod (stdForm κ))
      (sumEquiv ι κ).toLinearEquiv := by
  rw [SymplecticForm.isSymplectomorphism_iff]
  intro z w
  simp only [ContinuousLinearEquiv.coe_toLinearEquiv, SymplecticForm.prod_apply, stdForm_apply,
    x_sumEquiv_fst, y_sumEquiv_fst, x_sumEquiv_snd, y_sumEquiv_snd]
  rw [Fintype.sum_sum_type]

namespace StdSpace

variable (ι κ) in
/-- The identification of `ℂ^ι × ℂ^κ` with the standard model `StdSpace (ι ⊕ κ)`:
`complexToRealEuclideanIsometry` on each factor, joined by `StdSpace.sumEquiv`. So `(u, v)` goes
to the point with `x`-coordinates `(Re u, Re v)` and `y`-coordinates `(Im u, Im v)`. -/
noncomputable def complexProdEquiv :
    (EuclideanSpace ℂ ι × EuclideanSpace ℂ κ) ≃L[ℝ] StdSpace (ι ⊕ κ) :=
  ((complexToRealEuclideanIsometry ι).toContinuousLinearEquiv.prodCongr
    (complexToRealEuclideanIsometry κ).toContinuousLinearEquiv).trans (sumEquiv ι κ).symm

variable (ι κ) in
theorem complexProdEquiv_def :
    complexProdEquiv ι κ =
      ((complexToRealEuclideanIsometry ι).toContinuousLinearEquiv.prodCongr
        (complexToRealEuclideanIsometry κ).toContinuousLinearEquiv).trans (sumEquiv ι κ).symm :=
  (rfl)

/-- Split by `StdSpace.sumEquiv`, `complexProdEquiv ι κ` is `complexToRealEuclideanIsometry` on
each factor. -/
@[simp]
theorem sumEquiv_complexProdEquiv (p : EuclideanSpace ℂ ι × EuclideanSpace ℂ κ) :
    sumEquiv ι κ (complexProdEquiv ι κ p) =
      (complexToRealEuclideanIsometry ι p.1, complexToRealEuclideanIsometry κ p.2) := by
  simp [complexProdEquiv_def]

/-- The `x`-coordinates of `complexProdEquiv ι κ (u, v)` are `(Re u, Re v)`. -/
@[simp]
theorem x_complexProdEquiv (p : EuclideanSpace ℂ ι × EuclideanSpace ℂ κ) :
    (complexProdEquiv ι κ p).x = Sum.elim (fun i ↦ (p.1 i).re) fun k ↦ (p.2 k).re := by
  simp [complexProdEquiv_def]

/-- The `y`-coordinates of `complexProdEquiv ι κ (u, v)` are `(Im u, Im v)`. -/
@[simp]
theorem y_complexProdEquiv (p : EuclideanSpace ℂ ι × EuclideanSpace ℂ κ) :
    (complexProdEquiv ι κ p).y = Sum.elim (fun i ↦ (p.1 i).im) fun k ↦ (p.2 k).im := by
  simp [complexProdEquiv_def]

end StdSpace

open StdSpace in
variable (ι κ) in
/-- `StdSpace.complexProdEquiv ι κ` is a linear symplectomorphism from the direct sum
`Im ⟪·, ·⟫_ℂ ⊕ Im ⟪·, ·⟫_ℂ` on `ℂ^ι × ℂ^κ` to the standard form `ω₀` on `StdSpace (ι ⊕ κ)`. -/
theorem isSymplectomorphism_complexProdEquiv :
    ((imInnerSymplecticForm (EuclideanSpace ℂ ι)).prod
        (imInnerSymplecticForm (EuclideanSpace ℂ κ))).IsSymplectomorphism
      (stdForm (ι ⊕ κ)) (complexProdEquiv ι κ).toLinearEquiv := by
  have h : (complexProdEquiv ι κ).toLinearEquiv =
      ((complexToRealEuclideanIsometry ι).toLinearEquiv.prodCongr
        (complexToRealEuclideanIsometry κ).toLinearEquiv).trans
        (sumEquiv ι κ).toLinearEquiv.symm := by
    ext p : 1
    simp [complexProdEquiv_def]
  rw [h]
  exact ((isSymplectomorphism_complexToRealEuclideanIsometry ι).prodCongr
    (isSymplectomorphism_complexToRealEuclideanIsometry κ)).trans isSymplectomorphism_sumEquiv.symm

end Sum

/-! ### A smaller model inside a larger one -/

section Inclusion

namespace StdSpace

variable (k m : ℕ) in
/-- `StdSpace (Fin k)` inside `StdSpace (Fin (k + m))`: a point goes to the point whose first `k`
coordinate pairs are its own and whose last `m` pairs are `0`. It is the inclusion of the first
factor of `StdSpace (Fin k) × StdSpace (Fin m)`, read through `sumEquiv` and the relabelling
along `finSumFinEquiv`. -/
noncomputable def stdInl : StdSpace (Fin k) →L[ℝ] StdSpace (Fin (k + m)) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finSumFinEquiv.sumCongr finSumFinEquiv)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((sumEquiv (Fin k) (Fin m)).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _))

variable (k m : ℕ) in
theorem stdInl_def :
    stdInl k m =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSumFinEquiv.sumCongr finSumFinEquiv)
          ).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((sumEquiv (Fin k) (Fin m)).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inl ℝ _ _)) :=
  (rfl)

theorem x_stdInl {k m : ℕ} (z : StdSpace (Fin k)) :
    (stdInl k m z).x = Sum.elim z.x 0 ∘ finSumFinEquiv.symm := by
  simp [stdInl_def]

theorem y_stdInl {k m : ℕ} (z : StdSpace (Fin k)) :
    (stdInl k m z).y = Sum.elim z.y 0 ∘ finSumFinEquiv.symm := by
  simp [stdInl_def]

@[simp]
theorem stdInl_apply_inl_castAdd {k m : ℕ} (z : StdSpace (Fin k)) (i : Fin k) :
    stdInl k m z (Sum.inl (Fin.castAdd m i)) = z (Sum.inl i) := by
  simpa using congr_fun (x_stdInl (m := m) z) (Fin.castAdd m i)

@[simp]
theorem stdInl_apply_inr_castAdd {k m : ℕ} (z : StdSpace (Fin k)) (i : Fin k) :
    stdInl k m z (Sum.inr (Fin.castAdd m i)) = z (Sum.inr i) := by
  simpa using congr_fun (y_stdInl (m := m) z) (Fin.castAdd m i)

@[simp]
theorem stdInl_apply_inl_natAdd {k m : ℕ} (z : StdSpace (Fin k)) (i : Fin m) :
    stdInl k m z (Sum.inl (Fin.natAdd k i)) = 0 := by
  simpa using congr_fun (x_stdInl (m := m) z) (Fin.natAdd k i)

@[simp]
theorem stdInl_apply_inr_natAdd {k m : ℕ} (z : StdSpace (Fin k)) (i : Fin m) :
    stdInl k m z (Sum.inr (Fin.natAdd k i)) = 0 := by
  simpa using congr_fun (y_stdInl (m := m) z) (Fin.natAdd k i)

theorem injective_stdInl {k m : ℕ} : Function.Injective (stdInl k m) := by
  rw [stdInl_def, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
  exact (LinearIsometryEquiv.injective _).comp
    ((ContinuousLinearEquiv.injective _).comp (Prod.mk_left_injective 0))

/-- The range of `stdInl k m` is the set of points whose coordinate pairs of index at least `k`
vanish. -/
theorem range_stdInl {k m : ℕ} :
    Set.range (stdInl k m) = {z | ∀ j : Fin (k + m), k ≤ (j : ℕ) → z.x j = 0 ∧ z.y j = 0} := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩ j hj
    obtain ⟨i, rfl⟩ : ∃ i : Fin m, Fin.natAdd k i = j :=
      ⟨⟨j - k, by omega⟩, Fin.ext (by simp; omega)⟩
    simp [x_apply, y_apply]
  · intro hz
    refine ⟨(equivProd (Fin k)).symm
      (fun i ↦ z.x (Fin.castAdd m i), fun i ↦ z.y (Fin.castAdd m i)), ?_⟩
    refine ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;>
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simp [x_apply]
    · simpa [x_apply] using (hz (Fin.natAdd k i) (by simp)).1.symm
    · simp [y_apply]
    · simpa [y_apply] using (hz (Fin.natAdd k i) (by simp)).2.symm

variable (k m : ℕ) in
/-- `StdSpace (Fin m)` inside `StdSpace (Fin (k + m))`: a point goes to the point whose last `m`
coordinate pairs are its own and whose first `k` pairs are `0`. It is the inclusion of the second
factor of `StdSpace (Fin k) × StdSpace (Fin m)`, read through `sumEquiv` and the relabelling
along `finSumFinEquiv`, as `stdInl k m` is that of the first. -/
noncomputable def stdInr : StdSpace (Fin m) →L[ℝ] StdSpace (Fin (k + m)) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finSumFinEquiv.sumCongr finSumFinEquiv)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((sumEquiv (Fin k) (Fin m)).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _))

variable (k m : ℕ) in
theorem stdInr_def :
    stdInr k m =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSumFinEquiv.sumCongr finSumFinEquiv)
          ).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((sumEquiv (Fin k) (Fin m)).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℝ _ _)) :=
  (rfl)

theorem x_stdInr {k m : ℕ} (z : StdSpace (Fin m)) :
    (stdInr k m z).x = Sum.elim (0 : Fin k → ℝ) z.x ∘ finSumFinEquiv.symm := by
  simp [stdInr_def]

theorem y_stdInr {k m : ℕ} (z : StdSpace (Fin m)) :
    (stdInr k m z).y = Sum.elim (0 : Fin k → ℝ) z.y ∘ finSumFinEquiv.symm := by
  simp [stdInr_def]

@[simp]
theorem stdInr_apply_inl_castAdd {k m : ℕ} (z : StdSpace (Fin m)) (i : Fin k) :
    stdInr k m z (Sum.inl (Fin.castAdd m i)) = 0 := by
  simpa using congr_fun (x_stdInr (k := k) z) (Fin.castAdd m i)

@[simp]
theorem stdInr_apply_inr_castAdd {k m : ℕ} (z : StdSpace (Fin m)) (i : Fin k) :
    stdInr k m z (Sum.inr (Fin.castAdd m i)) = 0 := by
  simpa using congr_fun (y_stdInr (k := k) z) (Fin.castAdd m i)

@[simp]
theorem stdInr_apply_inl_natAdd {k m : ℕ} (z : StdSpace (Fin m)) (i : Fin m) :
    stdInr k m z (Sum.inl (Fin.natAdd k i)) = z (Sum.inl i) := by
  simpa using congr_fun (x_stdInr (k := k) z) (Fin.natAdd k i)

@[simp]
theorem stdInr_apply_inr_natAdd {k m : ℕ} (z : StdSpace (Fin m)) (i : Fin m) :
    stdInr k m z (Sum.inr (Fin.natAdd k i)) = z (Sum.inr i) := by
  simpa using congr_fun (y_stdInr (k := k) z) (Fin.natAdd k i)

theorem injective_stdInr {k m : ℕ} : Function.Injective (stdInr k m) := by
  rw [stdInr_def, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
  exact (LinearIsometryEquiv.injective _).comp
    ((ContinuousLinearEquiv.injective _).comp (Prod.mk_right_injective 0))

omit [Fintype ι] in
variable (ι) in
/-- The inclusion of `ι → ℝ` into `StdSpace ι` as the `x`-coordinates, the `y`-coordinates being
`0`. -/
noncomputable def ofX : (ι → ℝ) →ₗ[ℝ] StdSpace ι :=
  (equivProd ι).symm.toLinearMap ∘ₗ LinearMap.inl ℝ _ _

omit [Fintype ι] in
variable (ι) in
theorem ofX_def : ofX ι = (equivProd ι).symm.toLinearMap ∘ₗ LinearMap.inl ℝ _ _ := (rfl)

omit [Fintype ι] in
@[simp]
theorem x_ofX (a : ι → ℝ) : (ofX ι a).x = a := (rfl)

omit [Fintype ι] in
@[simp]
theorem y_ofX (a : ι → ℝ) : (ofX ι a).y = 0 := (rfl)

omit [Fintype ι] in
@[simp]
theorem ofX_apply_inl (a : ι → ℝ) (i : ι) : ofX ι a (Sum.inl i) = a i := (rfl)

omit [Fintype ι] in
@[simp]
theorem ofX_apply_inr (a : ι → ℝ) (i : ι) : ofX ι a (Sum.inr i) = 0 := (rfl)

omit [Fintype ι] in
theorem injective_ofX : Function.Injective (ofX ι) := fun a b h ↦ by
  simpa using congrArg x h

omit [Fintype ι] in
/-- The range of `ofX ι` is the subspace `{y = 0}`. -/
theorem range_ofX : Set.range (ofX ι) = {z | z.y = 0} := by
  ext z
  refine ⟨fun ⟨a, ha⟩ ↦ ha ▸ y_ofX a, fun hz ↦ ⟨z.x, ext (x_ofX _) ((y_ofX _).trans ?_)⟩⟩
  exact (Set.mem_ofPred_eq.mp hz).symm

omit [Fintype ι] in
/-- The range of `ofX ι`, as a subspace, is the kernel `{y = 0}` of the `y`-coordinates. -/
theorem range_ofX_eq_ker_y : LinearMap.range (ofX ι) = LinearMap.ker (y (ι := ι)) :=
  SetLike.coe_injective <| by
    rw [LinearMap.coe_range, range_ofX]
    ext z
    simp

omit [Fintype ι] in
/-- `ofX ι` sends the coordinate vector `r eᵢ` of `ι → ℝ` to the coordinate vector `r ∂/∂xᵢ`. -/
@[simp]
theorem ofX_single [DecidableEq ι] (i : ι) (r : ℝ) :
    ofX ι (Pi.single i r) = EuclideanSpace.single (Sum.inl i) r := by
  refine ext ?_ ?_ <;> funext j <;> simp [x_apply, y_apply, Pi.single_apply]

/-- The points `(a, 0)`, with `a : Fin k → ℝ` in the first `k` coordinates `x`, form the subspace
`{y = 0, and xⱼ = 0 for j ≥ k}`. -/
theorem range_stdInl_ofX {k m : ℕ} :
    Set.range (stdInl k m ∘ ofX (Fin k)) =
      {z | z.y = 0 ∧ ∀ j : Fin (k + m), k ≤ (j : ℕ) → z.x j = 0} := by
  rw [Set.range_comp, range_ofX]
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨?_, fun j hj ↦ ((range_stdInl (m := m)).subset ⟨w, rfl⟩ j hj).1⟩
    rw [y_stdInl, show w.y = 0 from hw]
    funext j; simp
  · rintro ⟨hy, hx⟩
    obtain ⟨w, rfl⟩ : z ∈ Set.range (stdInl k m) := by
      rw [range_stdInl]; exact fun j hj ↦ ⟨hx j hj, congr_fun hy j⟩
    refine ⟨w, funext fun i ↦ ?_, rfl⟩
    simpa using congr_fun hy (Fin.castAdd m i)

/-- `(a, w) ↦ (a, 0) + w`, putting `a : Fin k → ℝ` into the first `k` coordinates `x` and
`w : StdSpace (Fin m)` into the last `m` coordinate pairs, is injective. -/
theorem injective_stdInl_ofX_add_stdInr {k m : ℕ} :
    Function.Injective fun p : (Fin k → ℝ) × StdSpace (Fin m) ↦
      stdInl k m (ofX (Fin k) p.1) + stdInr k m p.2 := by
  rintro ⟨a, w⟩ ⟨a', w'⟩ h
  have hc (j : Fin (k + m) ⊕ Fin (k + m)) := congr_fun (congrArg WithLp.ofLp h) j
  refine Prod.ext (funext fun i ↦ ?_) (ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
  · simpa using hc (Sum.inl (Fin.castAdd m i))
  · simpa using hc (Sum.inl (Fin.natAdd k i))
  · simpa using hc (Sum.inr (Fin.natAdd k i))

/-- The points `(a, 0) + w`, with `a : Fin k → ℝ` in the first `k` coordinates `x` and
`w : StdSpace (Fin m)` in the last `m` coordinate pairs, form the subspace `{yⱼ = 0 for j < k}`. -/
theorem range_stdInl_ofX_add_stdInr {k m : ℕ} :
    Set.range (fun p : (Fin k → ℝ) × StdSpace (Fin m) ↦
      stdInl k m (ofX (Fin k) p.1) + stdInr k m p.2) =
      {z | ∀ j : Fin (k + m), (j : ℕ) < k → z.y j = 0} := by
  ext z
  constructor
  · rintro ⟨⟨a, w⟩, rfl⟩ j hj
    obtain ⟨i, rfl⟩ : ∃ i : Fin k, Fin.castAdd m i = j := ⟨⟨j, hj⟩, rfl⟩
    simp
  · intro hz
    refine ⟨(fun i ↦ z.x (Fin.castAdd m i),
      (equivProd (Fin m)).symm (fun i ↦ z.x (Fin.natAdd k i), fun i ↦ z.y (Fin.natAdd k i))), ?_⟩
    refine ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;>
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simp
    · simp
    · simpa [y_apply] using (hz (Fin.castAdd m i) (by simp)).symm
    · simp

end StdSpace

open StdSpace

/-- The first `k` and the last `m` coordinate pairs of `StdSpace (Fin (k + m))` are
`ω₀`-orthogonal, and `ω₀` restricts to the standard form on each:
`ω₀(z + w, z' + w') = ω₀(z, z') + ω₀(w, w')` along `stdInl k m` and `stdInr k m`. -/
theorem stdForm_stdInl_add_stdInr {k m : ℕ} (z z' : StdSpace (Fin k)) (w w' : StdSpace (Fin m)) :
    stdForm (Fin (k + m)) (stdInl k m z + stdInr k m w) (stdInl k m z' + stdInr k m w') =
      stdForm (Fin k) z z' + stdForm (Fin m) w w' := by
  have h (v : StdSpace (Fin k)) (u : StdSpace (Fin m)) : stdInl k m v + stdInr k m u =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (finSumFinEquiv.sumCongr finSumFinEquiv)).toLinearEquiv
        ((sumEquiv (Fin k) (Fin m)).toLinearEquiv.symm (v, u)) := by
    rw [show (v, u) = (v, 0) + (0, u) by simp, map_add, map_add]
    simp [stdInl_def, stdInr_def]
  rw [h, h, (isSymplectomorphism_piLpCongrLeft_sumCongr _).apply,
    isSymplectomorphism_sumEquiv.symm.apply]
  simp

/-- `stdInl k m` pulls the standard form of `StdSpace (Fin (k + m))` back to that of
`StdSpace (Fin k)`. -/
theorem stdForm_stdInl {k m : ℕ} (z w : StdSpace (Fin k)) :
    stdForm (Fin (k + m)) (stdInl k m z) (stdInl k m w) = stdForm (Fin k) z w := by
  simpa using stdForm_stdInl_add_stdInr (m := m) z w 0 0

/-- `stdInr k m` pulls the standard form of `StdSpace (Fin (k + m))` back to that of
`StdSpace (Fin m)`. -/
theorem stdForm_stdInr {k m : ℕ} (w w' : StdSpace (Fin m)) :
    stdForm (Fin (k + m)) (stdInr k m w) (stdInr k m w') = stdForm (Fin m) w w' := by
  simpa using stdForm_stdInl_add_stdInr (k := k) 0 0 w w'

/-- The `ω₀`-orthogonal of the coisotropic subspace `{yⱼ = 0 for j < k}` of `StdSpace (Fin n)` is
the span of the first `k` vectors `∂/∂xⱼ`: a point `v` is `ω₀`-orthogonal to every point of that
subspace exactly when `y = 0` and `xⱼ = 0` for all `j ≥ k`. -/
theorem forall_stdForm_eq_zero_iff_y_eq_zero_and_x_eq_zero {n : ℕ} (k : ℕ) (v : StdSpace (Fin n)) :
    (∀ z : StdSpace (Fin n), (∀ j : Fin n, (j : ℕ) < k → z.y j = 0) → stdForm (Fin n) z v = 0) ↔
      v.y = 0 ∧ ∀ j : Fin n, k ≤ (j : ℕ) → v.x j = 0 := by
  constructor
  · intro h
    refine ⟨funext fun j ↦ ?_, fun j hj ↦ ?_⟩
    · have := h ((equivProd (Fin n)).symm (Pi.single j 1, 0)) fun i _ ↦ by simp
      simpa [Pi.single_apply] using this
    · have := h ((equivProd (Fin n)).symm (0, Pi.single j 1)) fun i hi ↦ by
        simp [Fin.ext_iff, show (i : ℕ) ≠ j by omega]
      simpa [Pi.single_apply] using this
  · rintro ⟨hy, hx⟩ z hz
    rw [stdForm_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [show v.y i = 0 from congr_fun hy i, mul_zero, zero_sub, neg_eq_zero]
    rcases lt_or_ge (i : ℕ) k with hi | hi
    · rw [hz i hi, zero_mul]
    · rw [hx i hi, mul_zero]

/-- The subspace `{y = 0}`, the range of `StdSpace.ofX`, is isotropic for `stdForm`. -/
theorem stdForm_ofX (a b : ι → ℝ) : stdForm ι (ofX ι a) (ofX ι b) = 0 := by
  rw [stdForm_apply]
  simp [-x_apply, -y_apply]

end Inclusion

/-! ### Comparison with the product model -/

/-- `EuclideanSpace.sumEquivProd` is a symplectomorphism from `(StdSpace ι, ω₀)` to Tau Ceti's
product model `TauCeti.stdSymplecticForm` on `EuclideanSpace ℝ ι × EuclideanSpace ℝ ι`. -/
theorem isSymplectomorphism_sumEquivProd :
    (stdForm ι).IsSymplectomorphism stdSymplecticForm
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι)).toLinearEquiv := by
  rw [SymplecticForm.isSymplectomorphism_iff]
  intro z w
  simp [PiLp.inner_apply, ← Finset.sum_sub_distrib, mul_comm]

namespace StdSpace

/-- The first block of `EuclideanSpace.sumEquivProd z` is the `x`-coordinates of `z`. -/
theorem sumEquivProd_apply_fst (z : StdSpace ι) (i : ι) :
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) z).1 i = z.x i := (rfl)

/-- The second block of `EuclideanSpace.sumEquivProd z` is the `y`-coordinates of `z`. -/
theorem sumEquivProd_apply_snd (z : StdSpace ι) (i : ι) :
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) z).2 i = z.y i := (rfl)

end StdSpace

/-- `EuclideanSpace.sumEquivProd` carries `J₀` to Tau Ceti's product complex structure
`(x, y) ↦ (-y, x)`. -/
theorem stdComplexStructure_transport_sumEquivProd :
    (stdComplexStructure ι).transport
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι)).toLinearEquiv =
      AlmostComplexStructure.product (EuclideanSpace ℝ ι) := by
  apply AlmostComplexStructure.toLinearMap_injective
  refine LinearMap.ext fun p ↦ Prod.ext ?_ ?_ <;> ext i <;> simp

/-- `EuclideanSpace.sumEquivProd` is complex linear from `J₀` to Tau Ceti's product complex
structure `(x, y) ↦ (-y, x)`. -/
theorem isComplexLinearMap_sumEquivProd :
    IsComplexLinearMap (stdComplexStructure ι) (AlmostComplexStructure.product (EuclideanSpace ℝ ι))
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι)).toLinearEquiv.toLinearMap := by
  rw [← stdComplexStructure_transport_sumEquivProd]
  exact AlmostComplexStructure.isComplexLinearMap_transport _ _

/-! ### The standard Darboux basis -/

section DarbouxBasis

open Module

/-- The standard Darboux basis of `StdSpace ι`, after a labelling `τ : Fin m ≃ ι` of the
coordinate pairs: Tau Ceti's `stdDarbouxBasis m`, carried to `StdSpace ι` along
`EuclideanSpace.sumEquivProd` and the relabelling `τ`. It sends `(k, 0)` to the unit vector of
`x_{τ k}` and `(k, 1)` to that of `y_{τ k}`. -/
noncomputable def stdDarbouxBasisOf {m : ℕ} (τ : Fin m ≃ ι) :
    Basis (Fin m × Fin 2) ℝ (StdSpace ι) :=
  (stdDarbouxBasis m).map
    ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin m) (κ := Fin m)).toLinearEquiv.symm.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (τ.sumCongr τ)).toLinearEquiv)

theorem stdDarbouxBasisOf_def {m : ℕ} (τ : Fin m ≃ ι) :
    stdDarbouxBasisOf τ = (stdDarbouxBasis m).map
      ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin m) (κ := Fin m)).toLinearEquiv.symm.trans
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (τ.sumCongr τ)).toLinearEquiv) :=
  (rfl)

/-- The basis vector of index `(k, 0)` in `stdDarbouxBasisOf τ` is the unit vector of
`x_{τ k}`. -/
@[simp]
theorem stdDarbouxBasisOf_zero [DecidableEq ι] {m : ℕ} (τ : Fin m ≃ ι) (k : Fin m) :
    stdDarbouxBasisOf τ (k, 0) = EuclideanSpace.single (Sum.inl (τ k)) (1 : ℝ) := by
  ext j <;> simp [stdDarbouxBasisOf_def, Basis.map_apply, Equiv.eq_symm_apply, eq_comm]

/-- The basis vector of index `(k, 1)` in `stdDarbouxBasisOf τ` is the unit vector of
`y_{τ k}`. -/
@[simp]
theorem stdDarbouxBasisOf_one [DecidableEq ι] {m : ℕ} (τ : Fin m ≃ ι) (k : Fin m) :
    stdDarbouxBasisOf τ (k, 1) = EuclideanSpace.single (Sum.inr (τ k)) (1 : ℝ) := by
  ext j <;> simp [stdDarbouxBasisOf_def, Basis.map_apply, Equiv.eq_symm_apply, eq_comm]

/-- The coordinate of index `(k, 0)` in `stdDarbouxBasisOf τ` is `x_{τ k}`. -/
@[simp]
theorem stdDarbouxBasisOf_repr_zero {m : ℕ} (τ : Fin m ≃ ι) (z : StdSpace ι) (k : Fin m) :
    (stdDarbouxBasisOf τ).repr z (k, 0) = z.x (τ k) := by
  simp [stdDarbouxBasisOf_def, Basis.map_repr]

/-- The coordinate of index `(k, 1)` in `stdDarbouxBasisOf τ` is `y_{τ k}`. -/
@[simp]
theorem stdDarbouxBasisOf_repr_one {m : ℕ} (τ : Fin m ≃ ι) (z : StdSpace ι) (k : Fin m) :
    (stdDarbouxBasisOf τ).repr z (k, 1) = z.y (τ k) := by
  simp [stdDarbouxBasisOf_def, Basis.map_repr]

/-- The relabelled standard Darboux basis is the coordinate basis of `StdSpace ι`, reindexed
along the bijection `Fin m × Fin 2 ≃ ι ⊕ ι` that sends `(k, 0)` to `Sum.inl (τ k)` and `(k, 1)`
to `Sum.inr (τ k)`. -/
theorem stdDarbouxBasisOf_eq_reindex {m : ℕ} (τ : Fin m ≃ ι) :
    stdDarbouxBasisOf τ = (EuclideanSpace.basisFun (ι ⊕ ι) ℝ).toBasis.reindex
      ((SymplecticForm.darbouxIndexEquiv (Fin m)).trans
        ((Equiv.sumComm _ _).trans (τ.sumCongr τ))).symm := by
  classical
  exact Basis.eq_of_apply_eq fun ⟨k, i⟩ ↦ by fin_cases i <;> simp

/-- The relabelled standard Darboux basis is orthonormal. -/
theorem orthonormal_stdDarbouxBasisOf {m : ℕ} (τ : Fin m ≃ ι) :
    Orthonormal ℝ (stdDarbouxBasisOf τ) := by
  rw [stdDarbouxBasisOf_eq_reindex, ← OrthonormalBasis.reindex_toBasis,
    OrthonormalBasis.coe_toBasis]
  exact OrthonormalBasis.orthonormal _

/-- The relabelled standard Darboux basis is a Darboux basis of `ω₀`. -/
theorem isDarbouxBasis_stdDarbouxBasisOf {m : ℕ} (τ : Fin m ≃ ι) :
    (stdForm ι).IsDarbouxBasis (stdDarbouxBasisOf τ) :=
  (isDarbouxBasis_stdDarbouxBasis m).map
    (isSymplectomorphism_sumEquivProd.symm.trans (isSymplectomorphism_piLpCongrLeft_sumCongr τ))

end DarbouxBasis

/-! ### The standard plane as `ℂ` -/

section Plane

variable [Unique ι]

namespace StdSpace

variable (ι) in
/-- For a one-element index type `ι`, the identification `(x, y) ↦ x + i y` of the standard
plane `StdSpace ι` with `ℂ`, a linear isometry. -/
noncomputable def equivComplex : StdSpace ι ≃ₗᵢ[ℝ] ℂ :=
  ((complexToRealEuclidean ι).symm.trans
      (ContinuousLinearEquiv.funUnique ι ℝ ℂ)).toLinearEquiv.isometryOfInner fun v w ↦ by
    obtain ⟨v, rfl⟩ := (complexToRealEuclidean ι).surjective v
    obtain ⟨w, rfl⟩ := (complexToRealEuclidean ι).surjective w
    simp [Complex.inner, dotProduct]
    ring

/-- `equivComplex ι z` is the one coordinate of `(complexToRealEuclidean ι).symm z`. -/
theorem equivComplex_apply (z : StdSpace ι) :
    equivComplex ι z = (complexToRealEuclidean ι).symm z default :=
  (rfl)

@[simp]
theorem equivComplex_complexToRealEuclidean (u : ι → ℂ) :
    equivComplex ι (complexToRealEuclidean ι u) = u default := by
  simp [equivComplex_apply]

/-- The inverse of `equivComplex ι` sends `z` to the point with coordinates `(re z, im z)`. -/
@[simp]
theorem equivComplex_symm_apply (z : ℂ) :
    (equivComplex ι).symm z = complexToRealEuclidean ι fun _ ↦ z :=
  (equivComplex ι).symm_apply_eq.2 (by simp)

/-- The inverse of `equivComplex ι` sends `1` to the first basis vector `(1, 0)`. -/
theorem equivComplex_symm_one [DecidableEq ι] :
    (equivComplex ι).symm 1 = EuclideanSpace.single (Sum.inl default) 1 := by
  ext k <;> simp [x_apply, y_apply, complexToRealEuclidean_apply, Subsingleton.elim k default]

/-- The real part of `equivComplex ι z` is the `x`-coordinate of `z`. -/
@[simp]
theorem re_equivComplex (z : StdSpace ι) : (equivComplex ι z).re = z.x default := by
  obtain ⟨u, rfl⟩ := (complexToRealEuclidean ι).surjective z
  simp

/-- The imaginary part of `equivComplex ι z` is the `y`-coordinate of `z`. -/
@[simp]
theorem im_equivComplex (z : StdSpace ι) : (equivComplex ι z).im = z.y default := by
  obtain ⟨u, rfl⟩ := (complexToRealEuclidean ι).surjective z
  simp

end StdSpace

open StdSpace in
/-- Read on `ℂ` through `(x, y) ↦ x + i y`, the standard form of the plane is
`ω₀(v, w) = ⟪i v, w⟫`. -/
theorem stdForm_apply_eq_inner_equivComplex (v w : StdSpace ι) :
    stdForm ι v w = inner ℝ (Complex.I * equivComplex ι v) (equivComplex ι w) := by
  obtain ⟨v, rfl⟩ := (complexToRealEuclidean ι).surjective v
  obtain ⟨w, rfl⟩ := (complexToRealEuclidean ι).surjective w
  rw [stdForm_apply_eq_inner, stdComplexStructure_complexToRealEuclidean,
    inner_complexToRealEuclidean]
  simp [Complex.inner, dotProduct, mul_comm]

open StdSpace in
/-- `equivComplex ι` carries the standard form of the plane to Tau Ceti's standard form on `ℂ`:
`stdComplexSymplecticForm (equivComplex ι v) (equivComplex ι w) = ω₀(v, w)`. -/
theorem stdComplexSymplecticForm_equivComplex (v w : StdSpace ι) :
    stdComplexSymplecticForm (equivComplex ι v) (equivComplex ι w) = stdForm ι v w := by
  simp

open StdSpace in
/-- `equivComplex ι` is a symplectomorphism from the standard plane `(StdSpace ι, ω₀)` to `ℂ`
with Tau Ceti's standard form `stdComplexSymplecticForm`. -/
theorem isSymplectomorphism_equivComplex :
    SymplecticForm.IsSymplectomorphism (stdForm ι) stdComplexSymplecticForm
      (equivComplex ι).toLinearEquiv :=
  SymplecticForm.isSymplectomorphism_iff.2 stdComplexSymplecticForm_equivComplex

open StdSpace in
/-- `equivComplex ι` carries `J₀` to multiplication by `i`:
`equivComplex ι (J₀ z) = i * equivComplex ι z`. -/
@[simp]
theorem equivComplex_stdComplexStructure (z : StdSpace ι) :
    equivComplex ι (stdComplexStructure ι z) = Complex.I * equivComplex ι z :=
  Complex.ext (by simp) (by simp)

open StdSpace in
/-- `equivComplex ι` is complex linear from `J₀` on the standard plane to multiplication by `i`
on `ℂ`. -/
theorem isComplexLinearMap_equivComplex :
    IsComplexLinearMap (stdComplexStructure ι) (AlmostComplexStructure.ofComplexModule ℂ)
      (equivComplex ι).toLinearEquiv.toLinearMap :=
  (isComplexLinearMap_iff_apply _ _ _).2 fun z ↦ by
    simp [AlmostComplexStructure.ofComplexModule_apply]

end Plane

end SymplecticGeometry

end
