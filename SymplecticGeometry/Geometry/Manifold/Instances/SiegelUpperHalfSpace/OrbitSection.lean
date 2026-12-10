/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.SiegelUpperHalfSpace
public import TauCeti.Analysis.Complex.SiegelUpperHalfSpace.Homogeneous
public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.Geometry.Manifold.Instances.SymplecticGroup
import SymplecticGeometry.Analysis.Matrix.L2OpNorm
import SymplecticGeometry.Analysis.Matrix.LinftyOpNorm
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# A smooth section of the orbit map of the base point of the Siegel upper half space

The real symplectic group `TauCeti.GLSymplectic (Fin g) ℝ` acts transitively on Tau Ceti's Siegel
upper half space `TauCeti.SiegelUpperHalfSpace g`. This file chooses, smoothly in `Z`, an element
`orbitSection Z` of the group that sends the base point `i𝟙` to `Z`.

Write `Z = X + iY` with `X` and `Y` real symmetric and `Y` positive definite, and let
`C = √Y` be the square root of `Y` (`CFC.sqrt`), which is symmetric and invertible with
`C Cᵀ = Y`. Then `orbitSection Z` is the product of the translation `[[1, X], [0, 1]]` and the
Levi element `diag(C, C⁻ᵀ)`, so that its matrix is `[[C, X C⁻¹], [0, C⁻¹]]`
(`coe_orbitSection`). This is the element of Tau Ceti's proof of
`TauCeti.SiegelUpperHalfSpace.exists_smul_basePoint_eq` for the choice `C = √Y`, and the proof of
`orbitSection_smul_basePoint` follows that proof.

The square root is smooth on the positive definite matrices (Tau Ceti's
`Matrix.contDiffOn_sqrt`, for the ℓ² operator norm; `Matrix.contDiffOn_sqrt_linftyOp` restates it
for the `L∞` operator norm of the charts), and so is matrix inversion, so the matrix of
`orbitSection Z` depends smoothly on `Z`. The group carries Tau Ceti's closed-subgroup charts
(`TauCeti.Lie.symplecticEmbeddedData`), for which its inclusion into `GL (Fin g ⊕ Fin g) ℝ` is a
smooth embedding (`TauCeti.Lie.EmbeddedLieSubgroupData.isSmoothEmbedding_subtypeVal`); with the
real manifold structure of the Siegel upper half space this gives `contMDiff_orbitSection`.

Tau Ceti makes those charts a local instance only. This file does the same, and so does a file
that uses `contMDiff_orbitSection`.

## Main definitions and results

* `TauCeti.SiegelUpperHalfSpace.orbitSection`: the element `[[1, X], [0, 1]] diag(√Y, √Y⁻¹)` of
  the real symplectic group, for `Z = X + iY`.
* `TauCeti.SiegelUpperHalfSpace.coe_orbitSection`: its matrix is `[[√Y, X √Y⁻¹], [0, √Y⁻¹]]`.
* `TauCeti.SiegelUpperHalfSpace.orbitSection_smul_basePoint`: it sends the base point to `Z`.
* `TauCeti.SiegelUpperHalfSpace.contMDiff_orbitSection`: it is smooth.

## References

* G. van der Geer, *Siegel modular forms and their applications*, in *The 1-2-3 of modular
  forms*, Springer (2008), §2.
* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.5
-/

public section

noncomputable section

open Matrix
open scoped Manifold ContDiff ComplexOrder MatrixOrder

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜] {k : ℕ∞ω}

section L2

open scoped Matrix.Norms.L2Operator

open scoped Classical in
/-- The entries of the square root, as functions of the entries of the matrix, are smooth on the
positive definite matrices. The statement involves no norm on matrices. -/
private theorem contDiffOn_sqrt_of_apply (i j : n) :
    ContDiffOn 𝕜 k (fun v : n → n → 𝕜 ↦ CFC.sqrt (of v) i j) {v | (of v).PosDef} := by
  let e : (n → n → 𝕜) ≃L[𝕜] Matrix n n 𝕜 := (ofLinearEquiv 𝕜).toContinuousLinearEquiv
  have h : ContDiffOn 𝕜 k (fun v : n → n → 𝕜 ↦ CFC.sqrt (of v)) {v | (of v).PosDef} :=
    contDiffOn_sqrt.comp e.contDiff.contDiffOn fun _ hv ↦ hv
  exact contDiffOn_l2Op_iff.1 h i j

end L2

open scoped Matrix.Norms.Operator

open scoped Classical in
/-- The square root is `C^k` on the positive definite matrices, for the `L∞` operator norm
`Matrix.Norms.Operator`. This is Tau Ceti's `Matrix.contDiffOn_sqrt`, which is stated for the ℓ²
operator norm. -/
theorem contDiffOn_sqrt_linftyOp :
    ContDiffOn 𝕜 k (CFC.sqrt : Matrix n n 𝕜 → Matrix n n 𝕜) {P | P.PosDef} :=
  contDiffOn_linftyOp_iff.2 fun i j ↦ by
    have h := (contDiffOn_sqrt_of_apply (𝕜 := 𝕜) (k := k) i j).comp
      ((ofContinuousLinearEquiv 𝕜 (m := n) (n := n) (α := 𝕜)).symm.contDiff.contDiffOn
        (s := {P : Matrix n n 𝕜 | P.PosDef})) fun P hP ↦ by
          rwa [Set.mem_ofPred_eq, coe_ofContinuousLinearEquiv_symm, Equiv.apply_symm_apply]
    refine h.congr fun P _ ↦ ?_
    rw [Function.comp_apply, coe_ofContinuousLinearEquiv_symm, Equiv.apply_symm_apply]

end Matrix

namespace TauCeti.SiegelUpperHalfSpace

variable {g : ℕ}

/-- The real part of a point of the Siegel upper half space is symmetric. -/
theorem isSymm_map_re (Z : SiegelUpperHalfSpace g) :
    ((Z : Matrix (Fin g) (Fin g) ℂ).map Complex.re).IsSymm := by
  rw [IsSymm, ← transpose_map, transpose_eq Z.property]

/-- The square root `√Y` of the imaginary part `Y` of a point of the Siegel upper half space, as
an invertible real matrix. -/
def sqrtIm (Z : SiegelUpperHalfSpace g) : GL (Fin g) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero (CFC.sqrt ((Z : Matrix (Fin g) (Fin g) ℂ).map Complex.im))
    (posDef_im Z.property).isUnit_det_sqrt.ne_zero

/-- The matrix of `sqrtIm Z` is the square root of the imaginary part of `Z`. -/
@[simp]
theorem coe_sqrtIm (Z : SiegelUpperHalfSpace g) :
    (sqrtIm Z : Matrix (Fin g) (Fin g) ℝ) =
      CFC.sqrt ((Z : Matrix (Fin g) (Fin g) ℂ).map Complex.im) :=
  GeneralLinearGroup.val_mkOfDetNeZero _ _

/-- The square root of the imaginary part is symmetric. -/
theorem transpose_coe_sqrtIm (Z : SiegelUpperHalfSpace g) :
    (sqrtIm Z : Matrix (Fin g) (Fin g) ℝ)ᵀ = sqrtIm Z := by
  rw [coe_sqrtIm, ← conjTranspose_eq_transpose_of_trivial,
    (LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian.eq]

/-- A smooth section of the orbit map `γ ↦ γ • basePoint` of the real symplectic group: for
`Z = X + iY`, the product of the translation `[[1, X], [0, 1]]` and the Levi element
`diag(√Y, √Y⁻¹)` (`coe_orbitSection`). It sends the base point to `Z`
(`orbitSection_smul_basePoint`) and depends smoothly on `Z` (`contMDiff_orbitSection`). -/
def orbitSection (Z : SiegelUpperHalfSpace g) : GLSymplectic (Fin g) ℝ :=
  GLSymplectic.upperUnipotent _ (isSymm_map_re Z) * GLSymplectic.leviHom (sqrtIm Z)

theorem orbitSection_def (Z : SiegelUpperHalfSpace g) :
    orbitSection Z =
      GLSymplectic.upperUnipotent _ (isSymm_map_re Z) * GLSymplectic.leviHom (sqrtIm Z) :=
  (rfl)

/-- The matrix of `orbitSection Z` is `[[√Y, X √Y⁻¹], [0, √Y⁻¹]]`, for `Z = X + iY`. -/
theorem coe_orbitSection (Z : SiegelUpperHalfSpace g) :
    ((orbitSection Z : GL (Fin g ⊕ Fin g) ℝ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) =
      fromBlocks (CFC.sqrt ((Z : Matrix (Fin g) (Fin g) ℂ).map Complex.im))
        ((Z : Matrix (Fin g) (Fin g) ℂ).map Complex.re *
          (CFC.sqrt ((Z : Matrix (Fin g) (Fin g) ℂ).map Complex.im))⁻¹)
        0 (CFC.sqrt ((Z : Matrix (Fin g) (Fin g) ℂ).map Complex.im))⁻¹ := by
  rw [orbitSection_def, Subgroup.coe_mul, Units.val_mul, GLSymplectic.coe_upperUnipotent,
    GLSymplectic.coe_leviHom, fromBlocks_multiply, coe_units_inv, transpose_nonsing_inv,
    transpose_coe_sqrtIm, coe_sqrtIm]
  simp

/-- `orbitSection Z` sends the base point `i𝟙` to `Z`. -/
@[simp]
theorem orbitSection_smul_basePoint (Z : SiegelUpperHalfSpace g) :
    orbitSection Z • basePoint = Z := by
  have hC : (sqrtIm Z : Matrix (Fin g) (Fin g) ℝ) * (sqrtIm Z : Matrix (Fin g) (Fin g) ℝ)ᵀ =
      (Z : Matrix (Fin g) (Fin g) ℂ).map Complex.im := by
    rw [coe_sqrtIm]
    exact (posDef_im Z.property).posSemidef.sqrt_mul_transpose_sqrt
  -- The Levi element sends `i𝟙` to `C (i𝟙) Cᵀ = iY`.
  have hm : ((GLSymplectic.leviHom (sqrtIm Z) • basePoint : SiegelUpperHalfSpace g) :
      Matrix (Fin g) (Fin g) ℂ) = Complex.I • (Z.val.map Complex.im).map ((↑) : ℝ → ℂ) := by
    rw [← inclusion_smul, coe_leviHom_smul, coe_basePoint, ← hC]
    simp [transpose_map]
  -- The translation then adds `X`.
  refine Subtype.ext ?_
  rw [orbitSection_def, mul_smul, coe_GLSymplectic_smul, hm, GLSymplectic.coe_upperUnipotent,
    siegelAction_translation]
  ext i j
  apply Complex.ext <;> simp

/-! ### Smoothness -/

open scoped Matrix.Norms.Operator TauCeti.SiegelUpperHalfSpace

/-- The matrix `[[√Y, X √Y⁻¹], [0, √Y⁻¹]]` of `orbitSection`, as a function of any complex matrix
`Z = X + iY`, is smooth where `Y` is positive definite. -/
private theorem contDiffOn_orbitSectionMatrix :
    ContDiffOn ℝ ∞ (fun Z : Matrix (Fin g) (Fin g) ℂ ↦
      fromBlocks (CFC.sqrt (Z.map Complex.im)) (Z.map Complex.re * (CFC.sqrt (Z.map Complex.im))⁻¹)
        0 (CFC.sqrt (Z.map Complex.im))⁻¹) {Z | (Z.map Complex.im).PosDef} := by
  let re : Matrix (Fin g) (Fin g) ℂ →L[ℝ] Matrix (Fin g) (Fin g) ℝ :=
    LinearMap.toContinuousLinearMap Complex.reLm.mapMatrix
  let im : Matrix (Fin g) (Fin g) ℂ →L[ℝ] Matrix (Fin g) (Fin g) ℝ :=
    LinearMap.toContinuousLinearMap Complex.imLm.mapMatrix
  have hC : ContDiffOn ℝ ∞ (fun Z : Matrix (Fin g) (Fin g) ℂ ↦ CFC.sqrt (Z.map Complex.im))
      {Z | (Z.map Complex.im).PosDef} :=
    contDiffOn_sqrt_linftyOp.comp im.contDiff.contDiffOn fun _ hZ ↦ hZ
  have hCinv : ContDiffOn ℝ ∞ (fun Z : Matrix (Fin g) (Fin g) ℂ ↦ (CFC.sqrt (Z.map Complex.im))⁻¹)
      {Z | (Z.map Complex.im).PosDef} := by
    intro Z hZ
    have hu : IsUnit (CFC.sqrt (Z.map Complex.im)) :=
      (isUnit_iff_isUnit_det _).2 (PosDef.isUnit_det_sqrt hZ)
    simp_rw [nonsing_inv_eq_ringInverse]
    exact ((contDiffAt_ringInverse ℝ hu.unit).contDiffWithinAt).comp Z (hC Z hZ)
      (Set.mapsTo_univ _ _)
  have hX : ContDiffOn ℝ ∞ (fun Z : Matrix (Fin g) (Fin g) ℂ ↦ Z.map Complex.re)
      {Z | (Z.map Complex.im).PosDef} :=
    re.contDiff.contDiffOn
  have hXC := hX.mul hCinv
  refine contDiffOn_linftyOp_iff.2 ?_
  rintro (i | i) (j | j)
  · simpa using contDiffOn_linftyOp_iff.1 hC i j
  · simpa using contDiffOn_linftyOp_iff.1 hXC i j
  · simpa using contDiffOn_const
  · simpa using contDiffOn_linftyOp_iff.1 hCinv i j

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- The closed-subgroup charts on the real symplectic group, which Tau Ceti makes a local instance
in `TauCeti/Geometry/Manifold/Instances/SymplecticGroup.lean`. -/
local instance : ChartedSpace (Lie.SymplecticGroupModel (Fin g) ℝ) (GLSymplectic (Fin g) ℝ) :=
  (Lie.symplecticEmbeddedData (Fin g) ℝ).chartedSpace

/-- The model space: the complex symmetric matrices. -/
local notation "𝒮" g => selfAdjointMatricesSubmodule (1 : Matrix (Fin g) (Fin g) ℂ)

/-- **The section of the orbit map of the base point is smooth**, for the real manifold structure
of the Siegel upper half space and Tau Ceti's closed-subgroup charts on the real symplectic
group. -/
theorem contMDiff_orbitSection :
    ContMDiff 𝓘(ℝ, 𝒮 g) 𝓘(ℝ, Lie.SymplecticGroupModel (Fin g) ℝ) ∞
      (orbitSection (g := g)) := by
  refine (Lie.symplecticEmbeddedData (Fin g) ℝ).isSmoothEmbedding_subtypeVal.contMDiff_iff_comp.2 ?_
  refine ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val ?_
  intro Z
  rw [← contMDiffWithinAt_univ]
  have h := (contDiffOn_orbitSectionMatrix (g := g) _ (posDef_im Z.property)).comp_contMDiffWithinAt
    (contMDiff_coe (𝕜 := ℝ)).contMDiffAt.contMDiffWithinAt
    (s := Set.univ) fun W _ ↦ posDef_im W.property
  refine h.congr (fun W _ ↦ ?_) ?_
  · simp [coe_orbitSection]
  · simp [coe_orbitSection]

end TauCeti.SiegelUpperHalfSpace

end
