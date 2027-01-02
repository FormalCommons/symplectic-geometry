/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Module.FiniteDimension
import SymplecticGeometry.Analysis.Calculus.FDeriv.ContinuousLinearMap
import SymplecticGeometry.Analysis.Calculus.FDeriv.Prod.Norm
import SymplecticGeometry.Analysis.Normed.Lp.PiLp
import SymplecticGeometry.LinearAlgebra.Dual.Finrank
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
import TauCeti.Analysis.Normed.Lp.PiLp.Holder
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.ProjKerAlong
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Euclidean space: matrices, reindexing and the standard basis

A square matrix `M` indexed by `m` acts on `EuclideanSpace 𝕜 m` by `Matrix.toEuclideanLin`.
This file shows that moving the coordinates along `e : m ≃ n`, by Mathlib's
`LinearIsometryEquiv.piLpCongrLeft`, turns this action into that of `Matrix.reindex e e M`.
It writes Cauchy–Schwarz for the Hermitian product `star z ⬝ᵥ v` on `ι → 𝕜` with sums of
squares, and computes the Hermitian square `star z ⬝ᵥ z` as the squared Euclidean
norm. It also places
the standard basis vectors of `EuclideanSpace 𝕜 ι` on the unit sphere, finds the two points of
the sphere of radius `r` about the origin of `ℝ¹`, and shows
that splitting `EuclideanSpace 𝕜 (ι ⊕ κ)` into two blocks by `EuclideanSpace.sumEquivProd`
preserves the squared norm, so that each block has norm at most that of the point, and gives
the coordinates of the inverse map. Tau Ceti's
`EuclideanSpace.sumEquivProd_apply_fst` and `EuclideanSpace.sumEquivProd_apply_snd` give those
of the two blocks. Since a coordinate projection has operator norm at most one
(`PiLp.norm_proj_le`), the derivative of a coordinate of a map into `EuclideanSpace 𝕜 ι` is
bounded by that of the map, and conversely the derivative of the map is bounded by the sum of
those of its coordinates. The affine function `y ↦ c + ∑ₖ aₖ y_{e k}` has derivative
`∑ₖ aₖ • proj (e k)`. A map into the linear operators on `EuclideanSpace 𝕜 ι` is
differentiable exactly when its columns `y ↦ T y eₖ` are, and the norm of its derivative is at
most the sum of those of its columns. Currying the coordinates identifies
`EuclideanSpace 𝕜 (κ × ι)` isometrically with the `L²` product over `κ` of copies of
`EuclideanSpace 𝕜 ι`; its coordinate `i`, the row `j ↦ w (i, j)` of a point `w`, is a
continuous linear map, `EuclideanSpace.row`, of norm at most one. The vector of values of a
linear functional
at the standard basis vectors has the operator norm of the functional, by the Fréchet–Riesz
theorem. A nonzero vector, divided by a coordinate of largest norm, has all coordinates of norm
at most one. The first `m` coordinates of a point vanish exactly when its coordinates of index
below `m` do, and taking them commutes with scalar multiplication. Last, a vector is nonzero
exactly when one of its coordinates in an orthonormal basis is nonzero. A nonzero continuous
linear functional on a space of dimension `n + 1` is the first coordinate of some continuous linear
isomorphism of the space with `EuclideanSpace 𝕜 (Fin (n + 1))`. A space of dimension `n` has
the dimension of `EuclideanSpace 𝕜 (Fin n)`, lifted to any universe.

## Main results

* `Matrix.piLpCongrLeft_toEuclideanLin_apply`: `e (M z) = (reindex e e M) (e z)`.
* `Matrix.norm_star_dotProduct_sq_le`: Cauchy–Schwarz for the Hermitian product,
  `‖star z ⬝ᵥ v‖² ≤ (∑ᵢ ‖zᵢ‖²) (∑ᵢ ‖vᵢ‖²)`, from Tau Ceti's Hölder inequality
  `PiLp.norm_sum_mul_le` at `p = q = 2`, which itself bounds the bilinear form `u ⬝ᵥ v`.
* `EuclideanSpace.norm_sum_smul_le`: the same bound with vector coefficients,
  `‖∑ᵢ wᵢ • aᵢ‖ ≤ ‖w‖ ‖(aᵢ)ᵢ‖` for `a : ι → F`, with the `L²` norm on the right.
* `Matrix.star_dotProduct_self`: `star z ⬝ᵥ z = ∑ᵢ ‖zᵢ‖²` for `z : ι → 𝕜`, Tau Ceti's
  `EuclideanSpace.star_dotProduct_self_eq_norm_sq` written for plain coordinate vectors.
* `Matrix.re_star_dotProduct_self`: `Re (star z ⬝ᵥ z) = ∑ᵢ ‖zᵢ‖²` for `z : ι → ℂ`.
* `EuclideanSpace.sum_mul_conj_self_eq_norm_sq`: `∑ᵢ zᵢ * conj zᵢ = ‖z‖²` in `ℂ`, Tau Ceti's
  `EuclideanSpace.sum_conj_mul_self` with the factors swapped.
* `EuclideanSpace.single_one_mem_sphere`: each standard basis vector has norm one.
* `EuclideanSpace.mem_sphere_zero_fin_one`: a point of `ℝ¹` has norm `r ≥ 0` exactly when its
  coordinate is `-r` or `r`.
* `EuclideanSpace.norm_sq_sumEquivProd`: the squared norms of the two blocks of
  `sumEquivProd x` add up to `‖x‖²`.
* `EuclideanSpace.norm_sumEquivProd_fst_le`, `EuclideanSpace.norm_sumEquivProd_snd_le`: each
  block of `sumEquivProd x` has norm at most `‖x‖`.
* `EuclideanSpace.sumEquivProd_symm_apply_inl`, `EuclideanSpace.sumEquivProd_symm_apply_inr`:
  the coordinates of `sumEquivProd.symm p`. `simp` proves them by unfolding `sumEquivProd`, so
  they are stated for rewriting and are not `@[simp]`.
* `EuclideanSpace.norm_fderiv_apply_le`: `‖D(f · i)(x)‖ ≤ ‖Df(x)‖` for `f` differentiable at `x`,
  by Mathlib's `ContinuousLinearMap.fderiv_comp_left`.
* `EuclideanSpace.norm_fderiv_le_sum_norm_fderiv_apply`: `‖Df(x)‖ ≤ ∑ᵢ ‖D(f · i)(x)‖`, by Tau
  Ceti's `PiLp.norm_le_sum_norm` and `DifferentiableAt.fderiv_piLp_apply`.
* `EuclideanSpace.hasFDerivAt_const_add_sum_mul`, `EuclideanSpace.fderiv_const_add_sum_mul`: the
  affine function `y ↦ c + ∑ₖ aₖ y_{e k}` has derivative `∑ₖ aₖ • proj (e k)` everywhere.
* `EuclideanSpace.prodEquivPiLp`: currying, a linear isometric equivalence from
  `EuclideanSpace 𝕜 (κ × ι)` to `PiLp 2 (fun _ : κ ↦ EuclideanSpace 𝕜 ι)`, Mathlib's
  `LinearIsometryEquiv.piLpCurry` reindexed along `Equiv.sigmaEquivProd`.
* `EuclideanSpace.row`: the row `w ↦ (w (i, j))ⱼ`, a continuous linear map from
  `EuclideanSpace 𝕜 (κ × ι)` to `EuclideanSpace 𝕜 ι`, the coordinate `i` after
  `prodEquivPiLp`.
* `EuclideanSpace.norm_row_apply_le`, `EuclideanSpace.norm_row_le`: `‖row 𝕜 i w‖ ≤ ‖w‖`, and
  `row 𝕜 i` has operator norm at most one.
* `EuclideanSpace.norm_toLp_apply_single`: `‖(W eᵢ)ᵢ‖ = ‖W‖` for a continuous linear functional
  `W`, by Mathlib's `InnerProductSpace.toDual`.
* `EuclideanSpace.exists_eq_smul_of_forall_norm_apply_le`,
  `EuclideanSpace.exists_forall_norm_apply_le_and_eq_smul`: a nonzero vector `v` with a
  coordinate `k` of largest norm is `v k • u` with `u k = 1` and `‖u j‖ ≤ 1` for every `j`, one
  chart of the nonzero vectors for each `k`; such a `k` exists, and `‖v‖ ≤ √(card ι) * ‖v k‖`, by
  the library's `PiLp.norm_le_sqrt_card_mul_of_norm_apply_le`.
* `EuclideanSpace.take_eq_zero_iff`, `EuclideanSpace.take_zero`, `EuclideanSpace.take_smul`:
  Tau Ceti's `EuclideanSpace.take hm x` vanishes exactly when `x j = 0` for every `j < m`,
  `take hm 0 = 0`, and `take hm (c • x) = c • take hm x`.
* `OrthonormalBasis.toFinset_setOfPred_repr_ne_zero_nonempty_iff`: some coordinate of `x` in an
  orthonormal basis is nonzero iff `x ≠ 0`.
* `ContinuousLinearMap.opNorm_le_sum_norm_apply_single`: a semilinear map on `EuclideanSpace 𝕜 ι`,
  along an isometric ring homomorphism `𝕜 →+* 𝕜₂` such as the conjugation of `ℂ`, has operator
  norm at most the sum of the norms of its values on the coordinate vectors. The proof is that of
  Tau Ceti's `ContinuousLinearMap.opNorm_le_sum_norm_apply_orthonormalBasis`, for semilinear
  maps and the standard basis.
* `ContinuousLinearMap.opNorm_le_card_mul_of_norm_apply_single_le`: if its values on the
  coordinate vectors all have norm at most `c`, its operator norm is at most `card ι * c`.
* `ContinuousLinearMap.opNorm_le_of_norm_apply_single_apply_le`: a linear map between Euclidean
  spaces whose matrix entries have norm at most `c` has operator norm at most
  `card ι * card σ * c`, by `ContinuousLinearMap.opNorm_le_card_mul_of_norm_apply_single_le`
  and the library's `PiLp.norm_le_card_mul_of_norm_apply_le`.
* `ContinuousLinearMap.exists_continuousLinearEquiv_euclideanSpace_apply_zero`: for a nonzero
  `f : StrongDual 𝕜 E` with `finrank 𝕜 E = n + 1`, some
  `L : E ≃L[𝕜] EuclideanSpace 𝕜 (Fin (n + 1))` has `L x 0 = f x` for every `x`, built with
  Mathlib's `ContinuousLinearEquiv.equivOfRightInverse` and Tau Ceti's
  `EuclideanSpace.consEquivL`.
* `EuclideanSpace.clm_eq_sum_smulRightL_apply_single`: a linear map `L` on
  `EuclideanSpace 𝕜 ι` is the sum of the rank-one maps `v ↦ v k • L eₖ`, by Tau Ceti's
  `Module.Basis.sum_coord_smulRight` for the standard basis.
* `EuclideanSpace.differentiableAt_clm_iff`, `EuclideanSpace.contDiffAt_clm_iff`: a map `T`
  into the `𝕜`-linear operators on `EuclideanSpace 𝕜 ι` is differentiable, or `C^n`, over
  `𝕜'` at `x` if and only if its columns `y ↦ T y eₖ` are.
* `EuclideanSpace.norm_fderiv_clm_le_sum_norm_fderiv_apply_single`: `‖DT(x)‖` is at most the
  sum over `k` of the norms of the derivatives of the columns, by the library's
  `DifferentiableAt.fderiv_clm_apply_const_apply`.
* `EuclideanSpace.norm_clm_prod_le`: a linear map into pairs of a vector and an endomorphism of
  `EuclideanSpace 𝕜 σ` whose coordinates and matrix entries are at most `c` on unit vectors has
  operator norm at most `(card σ + card σ * card σ) * c`, by
  `ContinuousLinearMap.opNorm_le_of_norm_apply_single_apply_le` and the library's
  `PiLp.norm_le_card_mul_of_norm_apply_le`.
* `EuclideanSpace.norm_fderiv_clm_prod_apply_le`: for `T` into the operators from
  `EuclideanSpace 𝕜 ι` to pairs of a vector and an endomorphism of `EuclideanSpace 𝕜 σ`, a
  bound on `‖DT(x) v‖` from bounds on the derivatives of the coordinates and the matrix entries
  of its columns, by the two bounds above and the library's
  `norm_fderiv_prodMk_le`.
* `Module.finrank_ulift_euclideanSpace_fin`: the lift of `EuclideanSpace 𝕜 (Fin n)` to any
  universe has dimension `n`.
* `Module.finrank_ulift_euclideanSpace_fin_eq`: `finrank 𝕜 E = n` gives
  `finrank 𝕜 (ULift (EuclideanSpace 𝕜 (Fin n))) = finrank 𝕜 E`.
-/

public section

namespace Matrix

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [RCLike 𝕜]

/-- Moving the coordinates along `e : m ≃ n` intertwines the action of `M` on
`EuclideanSpace 𝕜 m` with the action of `M` reindexed along `e` on `EuclideanSpace 𝕜 n`. -/
theorem piLpCongrLeft_toEuclideanLin_apply (e : m ≃ n) (M : Matrix m m 𝕜)
    (z : EuclideanSpace 𝕜 m) :
    LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 e (toEuclideanLin M z) =
      toEuclideanLin (reindex e e M) (LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 e z) := by
  ext k
  simpa [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, Matrix.mulVec,
    dotProduct] using (e.symm.sum_comp _).symm

/-- **Cauchy–Schwarz for the Hermitian product** `star z ⬝ᵥ v` on `ι → 𝕜`:
`‖star z ⬝ᵥ v‖² ≤ (∑ᵢ ‖zᵢ‖²) (∑ᵢ ‖vᵢ‖²)`. -/
theorem norm_star_dotProduct_sq_le {ι : Type*} [Fintype ι] (z v : ι → 𝕜) :
    ‖star z ⬝ᵥ v‖ ^ 2 ≤ (∑ i, ‖z i‖ ^ 2) * ∑ i, ‖v i‖ ^ 2 := by
  rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, ← mul_pow,
    ← PiLp.norm_toLp_star]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (PiLp.norm_sum_mul_le (WithLp.toLp 2 (star z)) (WithLp.toLp 2 v)) 2

/-- The Hermitian square of a vector `z : ι → 𝕜` is its squared Euclidean norm, as an element
of `𝕜`: `star z ⬝ᵥ z = ∑ᵢ ‖zᵢ‖²`. -/
theorem star_dotProduct_self {ι : Type*} [Fintype ι] (z : ι → 𝕜) :
    star z ⬝ᵥ z = ((∑ i, ‖z i‖ ^ 2 : ℝ) : 𝕜) := by
  have h := EuclideanSpace.star_dotProduct_self_eq_norm_sq (WithLp.toLp 2 z)
  rwa [WithLp.ofLp_toLp, EuclideanSpace.norm_sq_eq] at h

/-- The real part of the Hermitian square of a complex vector is its squared Euclidean norm:
`Re (star z ⬝ᵥ z) = ∑ᵢ ‖zᵢ‖²`. -/
theorem re_star_dotProduct_self {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    (star z ⬝ᵥ z).re = ∑ i, ‖z i‖ ^ 2 := by
  rw [star_dotProduct_self, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re]

end Matrix

namespace EuclideanSpace

/-- **Cauchy–Schwarz with vector coefficients.** For `w : EuclideanSpace 𝕜 ι` and vectors
`a : ι → F` in a normed space over `𝕜`, `‖∑ᵢ wᵢ • aᵢ‖ ≤ ‖w‖ ‖(aᵢ)ᵢ‖`, where `(aᵢ)ᵢ` has the
`L²` norm of `PiLp 2`. -/
theorem norm_sum_smul_le {𝕜 ι F : Type*} [RCLike 𝕜] [Fintype ι] [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 F] (w : EuclideanSpace 𝕜 ι) (a : ι → F) :
    ‖∑ i, w i • a i‖ ≤ ‖w‖ * ‖(WithLp.toLp 2 a : PiLp 2 fun _ : ι ↦ F)‖ := by
  rw [EuclideanSpace.norm_eq, PiLp.norm_eq_of_L2]
  refine (norm_sum_le _ _).trans ?_
  simpa only [norm_smul] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ ‖w i‖) fun i ↦ ‖a i‖

open ComplexConjugate in
/-- The sum of `z i * conj (z i)` over the coordinates of `z : EuclideanSpace ℂ ι` is `‖z‖²`,
as a complex number: Tau Ceti's `EuclideanSpace.sum_conj_mul_self` with the factors swapped. -/
theorem sum_mul_conj_self_eq_norm_sq {ι : Type*} [Fintype ι] (z : EuclideanSpace ℂ ι) :
    ∑ i, z i * conj (z i) = (‖z‖ : ℂ) ^ 2 := by
  simpa only [mul_comm, RCLike.ofReal_eq_complex_ofReal] using sum_conj_mul_self z

/-- A standard basis vector of `EuclideanSpace 𝕜 ι` lies on the unit sphere. -/
theorem single_one_mem_sphere {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] (i : ι) :
    EuclideanSpace.single i (1 : 𝕜) ∈ Metric.sphere (0 : EuclideanSpace 𝕜 ι) 1 := by
  simp

/-- A point of `ℝ¹` lies on the sphere of radius `r ≥ 0` about the origin exactly when its
coordinate is `-r` or `r`: Tau Ceti's `EuclideanSpace.mem_sphere_fin_one` for the centre `0`. -/
theorem mem_sphere_zero_fin_one {x : EuclideanSpace ℝ (Fin 1)} {r : ℝ} (hr : 0 ≤ r) :
    x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) r ↔ x 0 = -r ∨ x 0 = r := by
  rw [mem_sphere_fin_one hr, PiLp.zero_apply, zero_sub, zero_add]

/-- The squared norms of the two blocks of `EuclideanSpace.sumEquivProd x` add up to `‖x‖²`. -/
theorem norm_sq_sumEquivProd {𝕜 : Type*} [RCLike 𝕜] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : EuclideanSpace 𝕜 (ι ⊕ κ)) :
    ‖(sumEquivProd x).1‖ ^ 2 + ‖(sumEquivProd x).2‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq x, Fintype.sum_sum_type, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp

/-- The first block of `EuclideanSpace.sumEquivProd x` has norm at most `‖x‖`. -/
theorem norm_sumEquivProd_fst_le {𝕜 : Type*} [RCLike 𝕜] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : EuclideanSpace 𝕜 (ι ⊕ κ)) : ‖(sumEquivProd x).1‖ ≤ ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  nlinarith [norm_sq_sumEquivProd x, sq_nonneg ‖(sumEquivProd x).2‖]

/-- The second block of `EuclideanSpace.sumEquivProd x` has norm at most `‖x‖`. -/
theorem norm_sumEquivProd_snd_le {𝕜 : Type*} [RCLike 𝕜] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : EuclideanSpace 𝕜 (ι ⊕ κ)) : ‖(sumEquivProd x).2‖ ≤ ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  nlinarith [norm_sq_sumEquivProd x, sq_nonneg ‖(sumEquivProd x).1‖]

section sumEquivProd

variable {𝕜 : Type*} [RCLike 𝕜] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The coordinate `Sum.inl i` of the point of `EuclideanSpace 𝕜 (ι ⊕ κ)` that corresponds to
`p` is the coordinate `i` of `p.1`. -/
theorem sumEquivProd_symm_apply_inl (p : EuclideanSpace 𝕜 ι × EuclideanSpace 𝕜 κ) (i : ι) :
    sumEquivProd.symm p (Sum.inl i) = p.1 i := by
  simp

/-- The coordinate `Sum.inr j` of the point of `EuclideanSpace 𝕜 (ι ⊕ κ)` that corresponds to
`p` is the coordinate `j` of `p.2`. -/
theorem sumEquivProd_symm_apply_inr (p : EuclideanSpace 𝕜 ι × EuclideanSpace 𝕜 κ) (j : κ) :
    sumEquivProd.symm p (Sum.inr j) = p.2 j := by
  simp

end sumEquivProd

section proj

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- At a point where a map into `EuclideanSpace 𝕜 ι` is differentiable, the derivative of each
of its coordinates has norm at most that of its derivative. The derivative may be taken over any
normed field `𝕜'` below `𝕜`, such as `ℝ`. -/
theorem norm_fderiv_apply_le {𝕜' E : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜' 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜' E] {f : E → EuclideanSpace 𝕜 ι} {x : E}
    (hf : DifferentiableAt 𝕜' f x) (i : ι) :
    ‖fderiv 𝕜' (fun y ↦ f y i) x‖ ≤ ‖fderiv 𝕜' f x‖ := by
  set P : EuclideanSpace 𝕜 ι →L[𝕜'] 𝕜 := (proj i : StrongDual 𝕜 _).restrictScalars 𝕜'
  have hP : (fun y ↦ f y i) = P ∘ f := by
    funext y
    simp [P]
  rw [hP, P.fderiv_comp_left hf]
  refine (P.opNorm_comp_le _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [ContinuousLinearMap.norm_restrictScalars]
  exact PiLp.norm_proj_le i

/-- The derivative of a map into `EuclideanSpace 𝕜 ι` has norm at most the sum of the norms of
the derivatives of its coordinates. The derivative may be taken over any normed field `𝕜'` below
`𝕜`, such as `ℝ`. -/
theorem norm_fderiv_le_sum_norm_fderiv_apply {𝕜' E : Type*} [NontriviallyNormedField 𝕜']
    [NormedAlgebra 𝕜' 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜' E] {f : E → EuclideanSpace 𝕜 ι}
    {x : E} : ‖fderiv 𝕜' f x‖ ≤ ∑ i, ‖fderiv 𝕜' (fun y ↦ f y i) x‖ := by
  by_cases hf : DifferentiableAt 𝕜' f x
  swap
  · rw [fderiv_zero_of_not_differentiableAt hf, norm_zero]
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  refine (PiLp.norm_le_sum_norm _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← hf.fderiv_piLp_apply]
  exact (fderiv 𝕜' (fun y ↦ f y i) x).le_opNorm v

end proj

section affine

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype κ]

/-- The affine function `y ↦ c + ∑ₖ aₖ y_{e k}` on `EuclideanSpace 𝕜 ι` has derivative
`∑ₖ aₖ • proj (e k)` at every point. -/
theorem hasFDerivAt_const_add_sum_mul (c : 𝕜) (a : κ → 𝕜) (e : κ → ι) (x : EuclideanSpace 𝕜 ι) :
    HasFDerivAt (fun y : EuclideanSpace 𝕜 ι ↦ c + ∑ k, a k * y (e k))
      (∑ k, a k • proj (𝕜 := 𝕜) (e k)) x := by
  have h : (fun y : EuclideanSpace 𝕜 ι ↦ c + ∑ k, a k * y (e k)) =
      fun y ↦ c + (∑ k, a k • proj (𝕜 := 𝕜) (e k) : StrongDual 𝕜 (EuclideanSpace 𝕜 ι)) y := by
    simp
  rw [h]
  exact (ContinuousLinearMap.hasFDerivAt _).const_add c

/-- The derivative of the affine function `y ↦ c + ∑ₖ aₖ y_{e k}` on `EuclideanSpace 𝕜 ι` is
`∑ₖ aₖ • proj (e k)` at every point. -/
theorem fderiv_const_add_sum_mul [Finite ι] (c : 𝕜) (a : κ → 𝕜) (e : κ → ι)
    (x : EuclideanSpace 𝕜 ι) :
    fderiv 𝕜 (fun y : EuclideanSpace 𝕜 ι ↦ c + ∑ k, a k * y (e k)) x =
      ∑ k, a k • proj (𝕜 := 𝕜) (e k) := by
  have := Fintype.ofFinite ι
  exact (hasFDerivAt_const_add_sum_mul c a e x).fderiv

end affine

section row

variable (𝕜 : Type*) {κ ι : Type*} [RCLike 𝕜] [Fintype κ] [Fintype ι]

variable (κ ι) in
/-- Currying the coordinates of `EuclideanSpace 𝕜 (κ × ι)`: the linear isometric equivalence
with `PiLp 2 (fun _ : κ ↦ EuclideanSpace 𝕜 ι)` that sends `w` to `i ↦ (w (i, j))ⱼ`. It is
Mathlib's `LinearIsometryEquiv.piLpCurry` for the `Sigma` index, after reindexing along
`Equiv.sigmaEquivProd`. -/
noncomputable def prodEquivPiLp :
    EuclideanSpace 𝕜 (κ × ι) ≃ₗᵢ[𝕜] PiLp 2 (fun _ : κ ↦ EuclideanSpace 𝕜 ι) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 (Equiv.sigmaEquivProd κ ι).symm).trans
    (LinearIsometryEquiv.piLpCurry 𝕜 2 fun _ _ ↦ 𝕜)

@[simp]
theorem prodEquivPiLp_apply (w : EuclideanSpace 𝕜 (κ × ι)) :
    prodEquivPiLp 𝕜 κ ι w = WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ w (i, j) :=
  (rfl)

@[simp]
theorem prodEquivPiLp_symm_apply (f : PiLp 2 (fun _ : κ ↦ EuclideanSpace 𝕜 ι)) :
    (prodEquivPiLp 𝕜 κ ι).symm f = WithLp.toLp 2 fun p ↦ f p.1 p.2 :=
  (rfl)

/-- The **row** `i` of a point of `EuclideanSpace 𝕜 (κ × ι)`: the continuous linear map
`w ↦ (w (i, j))ⱼ` to `EuclideanSpace 𝕜 ι`, the coordinate `i` of `prodEquivPiLp 𝕜 κ ι w`. -/
noncomputable def row (i : κ) : EuclideanSpace 𝕜 (κ × ι) →L[𝕜] EuclideanSpace 𝕜 ι :=
  PiLp.proj 2 (fun _ : κ ↦ EuclideanSpace 𝕜 ι) i ∘L
    (prodEquivPiLp 𝕜 κ ι).toContinuousLinearEquiv.toContinuousLinearMap

theorem row_def (i : κ) (w : EuclideanSpace 𝕜 (κ × ι)) :
    row 𝕜 i w = prodEquivPiLp 𝕜 κ ι w i :=
  (rfl)

@[simp]
theorem row_apply (i : κ) (w : EuclideanSpace 𝕜 (κ × ι)) (j : ι) : row 𝕜 i w j = w (i, j) := by
  rw [row_def, prodEquivPiLp_apply, PiLp.toLp_apply, PiLp.toLp_apply]

/-- Each row of a point `w` of `EuclideanSpace 𝕜 (κ × ι)` has norm at most that of `w`. -/
theorem norm_row_apply_le (i : κ) (w : EuclideanSpace 𝕜 (κ × ι)) : ‖row 𝕜 i w‖ ≤ ‖w‖ := by
  rw [row_def]
  exact (PiLp.norm_apply_le _ i).trans_eq ((prodEquivPiLp 𝕜 κ ι).norm_map w)

/-- Taking a row of a point of `EuclideanSpace 𝕜 (κ × ι)` has operator norm at most one. -/
theorem norm_row_le (i : κ) : ‖(row 𝕜 i : EuclideanSpace 𝕜 (κ × ι) →L[𝕜] _)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
    simpa using norm_row_apply_le 𝕜 i w

end row

/-- The vector of values of a continuous linear functional `W` on `EuclideanSpace 𝕜 ι` at the
standard basis vectors has the operator norm of `W`. -/
theorem norm_toLp_apply_single {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (W : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜) :
    ‖(WithLp.toLp 2 fun i ↦ W (EuclideanSpace.single i 1) : EuclideanSpace 𝕜 ι)‖ = ‖W‖ := by
  set v := (InnerProductSpace.toDual 𝕜 (EuclideanSpace 𝕜 ι)).symm W
  have hv (i : ι) : W (EuclideanSpace.single i 1) = starRingEnd 𝕜 (v i) := by
    rw [← InnerProductSpace.toDual_symm_apply, EuclideanSpace.inner_single_right, one_mul]
  rw [← (InnerProductSpace.toDual 𝕜 (EuclideanSpace 𝕜 ι)).symm.norm_map W]
  simp only [hv, PiLp.norm_toLp_conj, v]

section largestCoordinate

variable {𝕜 ι : Type*} [RCLike 𝕜]

/-- The chart of the nonzero vectors at the coordinate `k`: if no coordinate of `v ≠ 0` has
larger norm than `v k`, then `v = v k • u` for a `u` with `u k = 1` whose coordinates all have
norm at most one. -/
theorem exists_eq_smul_of_forall_norm_apply_le {v : EuclideanSpace 𝕜 ι} (hv : v ≠ 0) {k : ι}
    (hk : ∀ j, ‖v j‖ ≤ ‖v k‖) :
    ∃ u : EuclideanSpace 𝕜 ι, u k = 1 ∧ (∀ j, ‖u j‖ ≤ 1) ∧ v = v k • u := by
  have hvk : v k ≠ 0 := by
    contrapose hv
    ext j
    simpa [hv] using hk j
  refine ⟨(v k)⁻¹ • v, by simp [hvk], fun j ↦ ?_, by simp [smul_smul, hvk]⟩
  rw [PiLp.smul_apply, smul_eq_mul, norm_mul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.2 hvk)]
  exact hk j

/-- Normalizing a nonzero vector at a coordinate of largest norm: `v ≠ 0` has a coordinate `k`
of largest norm, so that `‖v‖ ≤ √(card ι) * ‖v k‖`, and `v = v k • u` for a `u` with `u k = 1`
whose coordinates all have norm at most one. -/
theorem exists_forall_norm_apply_le_and_eq_smul [Fintype ι] {v : EuclideanSpace 𝕜 ι}
    (hv : v ≠ 0) :
    ∃ k, (∀ j, ‖v j‖ ≤ ‖v k‖) ∧ ‖v‖ ≤ √(Fintype.card ι) * ‖v k‖ ∧
      ∃ u : EuclideanSpace 𝕜 ι, u k = 1 ∧ (∀ j, ‖u j‖ ≤ 1) ∧ v = v k • u := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact absurd (PiLp.ext fun j ↦ isEmptyElim j) hv
  obtain ⟨k, hk⟩ := Finite.exists_max fun j ↦ ‖v j‖
  exact ⟨k, hk, PiLp.norm_le_sqrt_card_mul_of_norm_apply_le hk,
    exists_eq_smul_of_forall_norm_apply_le hv hk⟩

end largestCoordinate

section take

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- The first `m` coordinates of `x` vanish exactly when `x j = 0` for every `j` of index below
`m`. -/
theorem take_eq_zero_iff (hm : m ≤ n) {x : EuclideanSpace 𝕜 (Fin n)} :
    take hm x = 0 ↔ ∀ j : Fin n, j.val < m → x j = 0 := by
  refine ⟨fun h j hj ↦ ?_, fun h ↦ ?_⟩
  · simpa using congrArg (· ⟨j.val, hj⟩) h
  · ext j
    rw [take_apply, PiLp.zero_apply]
    exact h _ j.isLt

@[simp]
theorem take_zero (hm : m ≤ n) : take hm (0 : EuclideanSpace 𝕜 (Fin n)) = 0 :=
  (take_eq_zero_iff hm).2 fun _ _ ↦ PiLp.zero_apply _ _

omit [RCLike 𝕜] in
/-- Taking the first `m` coordinates commutes with scalar multiplication. -/
@[simp]
theorem take_smul {R : Type*} [SMul R 𝕜] (hm : m ≤ n) (c : R)
    (x : EuclideanSpace 𝕜 (Fin n)) :
    take hm (c • x) = c • take hm x := by
  ext j
  simp

end take

end EuclideanSpace

namespace OrthonormalBasis

/-- A vector is nonzero exactly when some coordinate of it in an orthonormal basis is nonzero. -/
theorem toFinset_setOfPred_repr_ne_zero_nonempty_iff {ι 𝕜 E : Type*} [Fintype ι] [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (b : OrthonormalBasis ι 𝕜 E) {x : E}
    [Fintype {i | b.repr x i ≠ 0}] :
    {i | b.repr x i ≠ 0}.toFinset.Nonempty ↔ x ≠ 0 := by
  rw [Set.toFinset_nonempty, ← b.repr.map_ne_zero_iff, Ne, PiLp.ext_iff]
  simp [Set.Nonempty]

end OrthonormalBasis

namespace ContinuousLinearMap

/-- A semilinear map on `EuclideanSpace 𝕜 ι`, along an isometric ring homomorphism
`σ₁₂ : 𝕜 →+* 𝕜₂` (such as the conjugation of `ℂ`), has operator norm at most the sum of the
norms of its values on the coordinate vectors. -/
theorem opNorm_le_sum_norm_apply_single {𝕜 𝕜₂ ι G : Type*} [RCLike 𝕜]
    [NontriviallyNormedField 𝕜₂] [Fintype ι] [DecidableEq ι] [NormedAddCommGroup G]
    [NormedSpace 𝕜₂ G] {σ₁₂ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ₁₂]
    (L : EuclideanSpace 𝕜 ι →SL[σ₁₂] G) :
    ‖L‖ ≤ ∑ i, ‖L (EuclideanSpace.single i 1)‖ := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  have hv : v = ∑ i, v i • EuclideanSpace.single i (1 : 𝕜) := by
    simpa using ((EuclideanSpace.basisFun ι 𝕜).toBasis.sum_repr v).symm
  conv_lhs => rw [hv]
  rw [map_sum, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i _ ↦ ?_
  rw [map_smulₛₗ, norm_smul, RingHomIsometric.norm_map, mul_comm]
  gcongr
  exact PiLp.norm_apply_le v i

/-- A semilinear map on `EuclideanSpace 𝕜 ι`, along an isometric ring homomorphism
`σ₁₂ : 𝕜 →+* 𝕜₂`, whose values on the coordinate vectors all have norm at most `c` has operator
norm at most `card ι * c`. -/
theorem opNorm_le_card_mul_of_norm_apply_single_le {𝕜 𝕜₂ ι G : Type*} [RCLike 𝕜]
    [NontriviallyNormedField 𝕜₂] [Fintype ι] [DecidableEq ι] [NormedAddCommGroup G]
    [NormedSpace 𝕜₂ G] {σ₁₂ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ₁₂]
    (L : EuclideanSpace 𝕜 ι →SL[σ₁₂] G) {c : ℝ}
    (h : ∀ i, ‖L (EuclideanSpace.single i 1)‖ ≤ c) :
    ‖L‖ ≤ Fintype.card ι * c := by
  refine L.opNorm_le_sum_norm_apply_single.trans ?_
  simpa using Finset.sum_le_card_nsmul Finset.univ _ c fun i _ ↦ h i

/-- A linear map between Euclidean spaces whose matrix entries `L eⱼ i` all have norm at most `c`
has operator norm at most `card ι * card σ * c`. -/
theorem opNorm_le_of_norm_apply_single_apply_le {𝕜 ι σ : Type*} [RCLike 𝕜] [Fintype ι]
    [Fintype σ] [DecidableEq σ] (L : EuclideanSpace 𝕜 σ →L[𝕜] EuclideanSpace 𝕜 ι) {c : ℝ}
    (h : ∀ i j, ‖L (EuclideanSpace.single j 1) i‖ ≤ c) :
    ‖L‖ ≤ Fintype.card ι * Fintype.card σ * c :=
  (L.opNorm_le_card_mul_of_norm_apply_single_le fun j ↦
    PiLp.norm_le_card_mul_of_norm_apply_le (h · j)).trans_eq (by ring)

/-- A nonzero continuous linear functional `f` on a normed space of dimension `n + 1` is the first
coordinate of some continuous linear isomorphism of the space with
`EuclideanSpace 𝕜 (Fin (n + 1))`. -/
theorem exists_continuousLinearEquiv_euclideanSpace_apply_zero {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : StrongDual 𝕜 E} {n : ℕ} (hf : f ≠ 0)
    (hn : Module.finrank 𝕜 E = n + 1) :
    ∃ L : E ≃L[𝕜] EuclideanSpace 𝕜 (Fin (n + 1)), ∀ x, L x 0 = f x := by
  have : FiniteDimensional 𝕜 E := Module.finite_of_finrank_eq_succ hn
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hf
  have hk : Module.finrank 𝕜 (LinearMap.ker (f : E →ₗ[𝕜] 𝕜)) =
      Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) := by
    rw [finrank_euclideanSpace_fin]
    exact Module.Dual.finrank_ker_eq_of_ne_zero (fun h => hf (coe_injective h)) hn
  refine ⟨((ContinuousLinearEquiv.equivOfRightInverse f _
    (f.rightInverse_toSpanSingleton_inv_smul hv)).trans
      ((ContinuousLinearEquiv.refl 𝕜 𝕜).prodCongr (ContinuousLinearEquiv.ofFinrankEq hk))).trans
    (EuclideanSpace.consEquivL 𝕜 n), fun x => ?_⟩
  simp

end ContinuousLinearMap

namespace EuclideanSpace

section clm

variable {𝕜' 𝕜 V W ι : Type*} [NontriviallyNormedField 𝕜'] [RCLike 𝕜] [NormedAlgebra 𝕜' 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜' V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  [NormedSpace 𝕜' W] [IsScalarTower 𝕜' 𝕜 W] [DecidableEq ι]
  {T : V → EuclideanSpace 𝕜 ι →L[𝕜] W} {x : V}

/-- A `𝕜`-linear operator `L` on `EuclideanSpace 𝕜 ι` is the sum over `k` of the rank-one
operators `v ↦ v k • L eₖ`. -/
theorem clm_eq_sum_smulRightL_apply_single [Fintype ι] (L : EuclideanSpace 𝕜 ι →L[𝕜] W) :
    L = ∑ k, ContinuousLinearMap.smulRightL 𝕜 𝕜 𝕜 _ W (EuclideanSpace.proj k)
      (L (EuclideanSpace.single k 1)) := by
  set b := (EuclideanSpace.basisFun ι 𝕜).toBasis
  have hb (k : ι) : b k = EuclideanSpace.single k 1 := by simp [b]
  have hc (k : ι) : LinearMap.toContinuousLinearMap (b.coord k) = EuclideanSpace.proj k := by
    ext v; simp [b]
  simpa [hb, hc] using (b.sum_coord_smulRight L).symm

/-- A map into the `𝕜`-linear operators on `EuclideanSpace 𝕜 ι` is differentiable over `𝕜'` at
`x` if and only if each of its columns `y ↦ T y eₖ` is. -/
theorem differentiableAt_clm_iff [Finite ι] :
    DifferentiableAt 𝕜' T x ↔
      ∀ k, DifferentiableAt 𝕜' (fun y ↦ T y (EuclideanSpace.single k (1 : 𝕜))) x := by
  have := Fintype.ofFinite ι
  refine ⟨fun hT k ↦ ?_, fun h ↦ ?_⟩
  · exact ((ContinuousLinearMap.apply 𝕜 W (EuclideanSpace.single k (1 : 𝕜))).restrictScalars
      𝕜').differentiableAt.comp x hT
  rw [funext fun y ↦ clm_eq_sum_smulRightL_apply_single (T y)]
  exact DifferentiableAt.fun_sum fun k _ ↦ ((ContinuousLinearMap.smulRightL 𝕜 𝕜 𝕜 _ W
    (EuclideanSpace.proj k)).restrictScalars 𝕜').differentiableAt.comp x (h k)

variable [Fintype ι]

/-- A map into the `𝕜`-linear operators on `EuclideanSpace 𝕜 ι` is `C^n` over `𝕜'` at `x` if and
only if each of its columns `y ↦ T y eₖ` is. -/
theorem contDiffAt_clm_iff {n : WithTop ℕ∞} :
    ContDiffAt 𝕜' n T x ↔
      ∀ k, ContDiffAt 𝕜' n (fun y ↦ T y (EuclideanSpace.single k (1 : 𝕜))) x := by
  refine ⟨fun hT k ↦ ?_, fun h ↦ ?_⟩
  · exact ((ContinuousLinearMap.apply 𝕜 W (EuclideanSpace.single k (1 : 𝕜))).restrictScalars
      𝕜').contDiff.contDiffAt.comp x hT
  rw [funext fun y ↦ clm_eq_sum_smulRightL_apply_single (T y)]
  exact ContDiffAt.sum fun k _ ↦ ((ContinuousLinearMap.smulRightL 𝕜 𝕜 𝕜 _ W
    (EuclideanSpace.proj k)).restrictScalars 𝕜').contDiff.contDiffAt.comp x (h k)

/-- The derivative over `𝕜'` of a map `T` into the `𝕜`-linear operators on `EuclideanSpace 𝕜 ι`
has norm at most the sum of the norms of the derivatives of its columns `y ↦ T y eₖ`. -/
theorem norm_fderiv_clm_le_sum_norm_fderiv_apply_single :
    ‖fderiv 𝕜' T x‖ ≤ ∑ k, ‖fderiv 𝕜' (fun y ↦ T y (EuclideanSpace.single k (1 : 𝕜))) x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  by_cases hT : DifferentiableAt 𝕜' T x
  swap
  · rw [fderiv_zero_of_not_differentiableAt hT, _root_.zero_apply, norm_zero]
    positivity
  refine ((fderiv 𝕜' T x v).opNorm_le_sum_norm_apply_single).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← hT.fderiv_clm_apply_const_apply]
  exact ContinuousLinearMap.le_opNorm _ v

end clm

section clmProd

/-- A linear map `T` from a normed space to pairs of a vector and an endomorphism of
`EuclideanSpace 𝕜 σ`, whose coordinates `(T w).1 i` and matrix entries `(T w).2 eⱼ i` have norm
at most `c` for every unit vector `w`, has operator norm at most
`(card σ + card σ * card σ) * c`. -/
theorem norm_clm_prod_le {𝕜 E σ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [Fintype σ] [DecidableEq σ]
    {T : E →L[𝕜] EuclideanSpace 𝕜 σ × (EuclideanSpace 𝕜 σ →L[𝕜] EuclideanSpace 𝕜 σ)}
    {c : ℝ} (hc : 0 ≤ c) (h₁ : ∀ w, ‖w‖ = 1 → ∀ i, ‖(T w).1 i‖ ≤ c)
    (h₂ : ∀ w, ‖w‖ = 1 → ∀ i j, ‖(T w).2 (EuclideanSpace.single j 1) i‖ ≤ c) :
    ‖T‖ ≤ (Fintype.card σ + Fintype.card σ * Fintype.card σ) * c := by
  have hn : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  refine T.opNorm_le_of_unit_norm (by positivity) fun w hw ↦ norm_prod_le_iff.2 ⟨?_, ?_⟩
  · refine (PiLp.norm_le_card_mul_of_norm_apply_le (h₁ w hw)).trans ?_
    nlinarith [mul_nonneg (mul_nonneg hn hn) hc]
  · refine ((T w).2.opNorm_le_of_norm_apply_single_apply_le (h₂ w hw)).trans ?_
    nlinarith [mul_nonneg hn hc]

variable {𝕜' 𝕜 V ι σ : Type*} [NontriviallyNormedField 𝕜'] [RCLike 𝕜] [NormedAlgebra 𝕜' 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜' V] [Fintype ι] [DecidableEq ι] [Fintype σ]
  [DecidableEq σ]
  {T : V → EuclideanSpace 𝕜 ι →L[𝕜]
    EuclideanSpace 𝕜 σ × (EuclideanSpace 𝕜 σ →L[𝕜] EuclideanSpace 𝕜 σ)} {x : V}

/-- Let `T` map into the operators from `EuclideanSpace 𝕜 ι` to pairs of a vector and an
endomorphism of `EuclideanSpace 𝕜 σ`. If, for each basis vector `eₖ`, the derivatives over `𝕜'`
at `x` of the coordinates `y ↦ (T y eₖ).1 i` and of the matrix entries `y ↦ (T y eₖ).2 eⱼ i`
have norm at most `c`, then `‖DT(x) v‖ ≤ card ι * ((card σ + card σ * card σ) * c) * ‖v‖` for
every `v`. The bound is stated on each vector, since instance search finds no norm on the space
in which `DT(x)` lies. -/
theorem norm_fderiv_clm_prod_apply_le {c : ℝ} (hc : 0 ≤ c)
    (h₁ : ∀ k i, ‖fderiv 𝕜' (fun y ↦ (T y (EuclideanSpace.single k 1)).1 i) x‖ ≤ c)
    (h₂ : ∀ k i j, ‖fderiv 𝕜'
      (fun y ↦ (T y (EuclideanSpace.single k 1)).2 (EuclideanSpace.single j 1) i) x‖ ≤ c)
    (v : V) :
    ‖fderiv 𝕜' T x v‖ ≤
      Fintype.card ι * ((Fintype.card σ + Fintype.card σ * Fintype.card σ) * c) * ‖v‖ := by
  have hn : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hT := norm_fderiv_clm_le_sum_norm_fderiv_apply_single (𝕜' := 𝕜') (T := T) (x := x)
  refine ContinuousLinearMap.le_of_opNorm_le _ (hT.trans ?_) v
  refine (Finset.sum_le_card_nsmul _ _ ((Fintype.card σ + Fintype.card σ * Fintype.card σ) * c)
    fun k _ ↦ ?_).trans (by simp)
  refine norm_fderiv_prodMk_le.trans (max_le ?_ ?_)
  · refine norm_fderiv_le_sum_norm_fderiv_apply.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ h₁ k i).trans ?_
    simp only [nsmul_eq_mul, Finset.card_univ]
    nlinarith [mul_nonneg (mul_nonneg hn hn) hc]
  · refine norm_fderiv_clm_le_sum_norm_fderiv_apply_single.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (Fintype.card σ * c) fun j _ ↦ ?_).trans ?_
    · refine norm_fderiv_le_sum_norm_fderiv_apply.trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ h₂ k i j).trans (le_of_eq ?_)
      simp only [nsmul_eq_mul, Finset.card_univ]
    simp only [nsmul_eq_mul, Finset.card_univ]
    nlinarith [mul_nonneg hn hc]

end clmProd

end EuclideanSpace

namespace Module

universe w

/-- The space `𝕜ⁿ`, lifted to any universe, has dimension `n` over `𝕜`. -/
theorem finrank_ulift_euclideanSpace_fin {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} :
    finrank 𝕜 (ULift.{w} (EuclideanSpace 𝕜 (Fin n))) = n := by
  rw [finrank_ulift, finrank_euclideanSpace_fin]

/-- A space `E` of dimension `n` over `𝕜` has the dimension of `𝕜ⁿ`, lifted to any universe. -/
theorem finrank_ulift_euclideanSpace_fin_eq {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [AddCommGroup E] [Module 𝕜 E] {n : ℕ} (hE : finrank 𝕜 E = n) :
    finrank 𝕜 (ULift.{w} (EuclideanSpace 𝕜 (Fin n))) = finrank 𝕜 E :=
  finrank_ulift_euclideanSpace_fin.trans hE.symm

end Module

end
