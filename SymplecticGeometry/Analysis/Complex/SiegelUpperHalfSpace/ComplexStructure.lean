/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Complex.SiegelUpperHalfSpace.Homogeneous
public import TauCeti.Analysis.Complex.SiegelUpperHalfSpace.Topology
public import SymplecticGeometry.LinearAlgebra.ComplexStructure.Action
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
public import SymplecticGeometry.LinearAlgebra.Symplectic.Standard.Basic
import SymplecticGeometry.LinearAlgebra.Symplectic.Standard.Matrix
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.Inv
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Levi
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transpose
import SymplecticGeometry.LinearAlgebra.ComplexStructure.Standard
import SymplecticGeometry.LinearAlgebra.Matrix.Block
import SymplecticGeometry.Topology.Instances.Matrix
import Mathlib.RingTheory.PicardGroup
import TauCeti.Topology.Algebra.Module.FiniteDimension
import Mathlib.RingTheory.Valuation.ValuationRing
import SymplecticGeometry.LinearAlgebra.Matrix.OfReal
import Mathlib.Topology.Baire.LocallyCompactRegular
import SymplecticGeometry.Topology.Algebra.SymplecticGroup
import TauCeti.Topology.Algebra.GroupAction.Transitive
import SymplecticGeometry.Analysis.Complex.SiegelUpperHalfSpace.Basic

/-!
# The Siegel upper half space and the compatible complex structures

To a complex matrix `Z = X + iY` this file attaches the real matrix
`J(Z) = !![X Y⁻¹, -Y - X Y⁻¹ X; Y⁻¹, -Y⁻¹ X]`, written in the blocks of `ι ⊕ ι`, as in
`Matrix.J ι ℝ = !![0, -1; 1, 0]`. On a point `Z` of Tau Ceti's Siegel upper half space
`TauCeti.SiegelUpperHalfSpace g`, its map on `StdSpace (Fin g)` is a complex structure compatible
with `ω₀ = stdForm (Fin g)`, and `Z ↦ J(Z)` is the unique bijection from the Siegel upper half
space onto the `ω₀`-compatible complex structures that sends `i𝟙` to `J₀` and intertwines Tau
Ceti's action `Z ↦ (AZ + B)(CZ + D)⁻¹` of `TauCeti.GLSymplectic (Fin g) ℝ` with conjugation
`J ↦ Ψ J Ψ⁻¹`.

## Main definitions

* `SiegelUpperHalfSpace.complexStructureMatrix`: the formula `J(Z)`, for every complex matrix
  `Z`, with `X` and `Y` its real and imaginary parts.
* `SiegelUpperHalfSpace.ofComplexStructureMatrix`: the formula of the inverse,
  `M ↦ M₁₁ M₂₁⁻¹ + i M₂₁⁻¹`, for every real matrix `M` indexed by `ι ⊕ ι`.
* `SiegelUpperHalfSpace.complexStructure`: the complex structure of `J(Z)` on `StdSpace (Fin g)`.
* `SiegelUpperHalfSpace.compatibleEquiv`: the bijection `Z ↦ J(Z)` onto the `ω₀`-compatible
  complex structures, with inverse given by `ofComplexStructureMatrix`.
* `SiegelUpperHalfSpace.complexStructureMatrixDeriv Z`: the derivative `Ẑ ↦ K J(Z) - J(Z) K` of
  `J` at `Z`, described below.
* `SiegelUpperHalfSpace.quotientStabilizerHomeomorph g`: the homeomorphism from the quotient of
  `GLSymplectic (Fin g) ℝ` by the stabilizer of `i𝟙` onto the Siegel upper half space, the coset
  of `Ψ` going to `Ψ • i𝟙`, by Tau Ceti's `TauCeti.quotientStabilizerHomeomorphOfSigmaCompact`.

## Main results

* `SiegelUpperHalfSpace.complexStructureMatrix_smul_basePoint`: `J(Ψ • i𝟙) = Ψ J₀ Ψ⁻¹`, and
  `SiegelUpperHalfSpace.complexStructureMatrix_smul`: `J(Ψ • Z) = Ψ J(Z) Ψ⁻¹`.
* `SiegelUpperHalfSpace.compatible_complexStructure`: `J(Z)` is compatible with `ω₀`.
* `SiegelUpperHalfSpace.complexStructureMatrix_mul_self`: `J(Z)² = -1` whenever `Y` is invertible.
* `SiegelUpperHalfSpace.complexStructure_smul`: the complex structure of `Ψ • Z` is `Ψ` acting on
  that of `Z`, by the action of `GL` on complex structures.
* `SiegelUpperHalfSpace.eq_complexStructure_of_smul`: an equivariant map from the Siegel upper
  half space to the complex structures that sends `i𝟙` to `J₀` is `Z ↦ J(Z)`; and
  `SiegelUpperHalfSpace.eq_compatibleEquiv_iff`: `compatibleEquiv` is the only equivariant
  bijection onto the compatible complex structures sending `i𝟙` to `J₀`.
* `SiegelUpperHalfSpace.contDiffOn_complexStructureMatrix` and
  `SiegelUpperHalfSpace.contDiffOn_ofComplexStructureMatrix`: both formulas are smooth on open
  sets of matrices containing the Siegel upper half space and the compatible complex structures.
* `SiegelUpperHalfSpace.hasFDerivAt_complexStructureMatrix`: the derivative of `J(Z)` at every
  complex matrix with invertible imaginary part; and
  `SiegelUpperHalfSpace.complexStructureMatrixDeriv_I_smul` and
  `SiegelUpperHalfSpace.trace_complexStructureMatrixDeriv_mul_self`: it is complex linear, and
  half the trace of its square is Siegel's metric.
* `SiegelUpperHalfSpace.complexStructure_single_inl`: in genus one, `J(x + iy)` sends `(1, 0)` to
  `(x + i) / y`; and
  `SiegelUpperHalfSpace.stdComplexSymplecticForm_tames_transport_complexStructure`: moved to `ℂ`,
  `J(Z)` is tamed by the standard area form, by Tau Ceti's
  `TauCeti.stdComplexSymplecticForm_tames_iff_im_pos`.
* `SiegelUpperHalfSpace.mulAction_GLSymplectic_and_compatibleEquiv`: the statement of
  McDuff–Salamon's Exercise 2.5.11 and Lemma 2.5.12 as one theorem.

## Implementation notes

McDuff–Salamon prove Lemma 2.5.12 with the transitivity of Exercise 2.5.11, which is Tau Ceti's
`TauCeti.SiegelUpperHalfSpace.exists_smul_basePoint_eq`. The formula for `J(Z)` is checked
directly: for `G` invertible with `G Gᵀ = Y`, the symplectic matrix
`Φ = !![1, X; 0, 1] !![G, 0; 0, G⁻ᵀ] = !![G, X G⁻ᵀ; 0, G⁻ᵀ]` sends `i𝟙` to `Z`, as in the proof of
`exists_smul_basePoint_eq`, and `J(Z) = Φ Φᵀ J₀ = Φ J₀ Φ⁻¹`. Since an element of the stabilizer
of `i𝟙` is a realification (`TauCeti.SiegelUpperHalfSpace.realify_siegelFactor_basePoint`), it
commutes with `J₀` (`Matrix.commute_J_realify`), and this gives `J(Ψ • i𝟙) = Ψ J₀ Ψ⁻¹` for every
symplectic `Ψ`, from which equivariance, compatibility and uniqueness follow. The inverse
is read off the blocks `M₁₁` and `M₂₁` of a compatible structure.

Smoothness is stated in coordinates: `complexStructureMatrix` is smooth on the open set of complex
matrices with invertible imaginary part, which contains the Siegel upper half space, and
`ofComplexStructureMatrix` is smooth on the open set of real matrices with invertible lower left
block, which contains the matrices of the compatible complex structures. Matrices carry the
`L^∞` operator norm (`Matrix.Norms.Operator`); any other norm gives the same smooth maps.

For the derivative, write `P = !![Y, X; 0, 1]`. Then `J(Z) = P J₀ P⁻¹`
(`complexStructureMatrix_eq_mul_J_mul`), so the derivative of `J` at `Z` is the commutator
`Ẑ ↦ K J(Z) - J(Z) K` with `K = Ṗ P⁻¹` and `Ṗ = !![Ẏ, Ẋ; 0, 0]` (`imReBlocks`). Since
`Ṗ(iẐ) = Ṗ(Ẑ) J₀`, this gives `K(iẐ) = K(Ẑ) J(Z)`, and with `J(Z)² = -1` the derivative is complex
linear: `dJ(iẐ) = -J(Z) dJ(Ẑ)`. Its square has half trace `tr((Y⁻¹ Ẋ)² + (Y⁻¹ Ẏ)²)`, Siegel's
metric, by a computation of block traces. Both identities are proved at a general `Z`, without
reduction to `Z = i𝟙`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.5,
  Example 4.3.6 and Exercise 4.3.7.
* C. L. Siegel, *Symplectic geometry*, Amer. J. Math. 65 (1943), 1–86, for the metric on the
  Siegel upper half space.
-/

public section

noncomputable section

open Complex Matrix TauCeti TauCeti.SiegelUpperHalfSpace

namespace SymplecticGeometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace SiegelUpperHalfSpace

/-! ### The matrix `J(Z)` -/

/-- The matrix `J(Z) = !![X Y⁻¹, -Y - X Y⁻¹ X; Y⁻¹, -Y⁻¹ X]` of a complex matrix `Z = X + iY`. -/
def complexStructureMatrix (Z : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks (Z.map Complex.re * (Z.map Complex.im)⁻¹)
    (-Z.map Complex.im - Z.map Complex.re * (Z.map Complex.im)⁻¹ * Z.map Complex.re)
    (Z.map Complex.im)⁻¹ (-((Z.map Complex.im)⁻¹ * Z.map Complex.re))

theorem complexStructureMatrix_def (Z : Matrix ι ι ℂ) :
    complexStructureMatrix Z =
      fromBlocks (Z.map Complex.re * (Z.map Complex.im)⁻¹)
        (-Z.map Complex.im - Z.map Complex.re * (Z.map Complex.im)⁻¹ * Z.map Complex.re)
        (Z.map Complex.im)⁻¹ (-((Z.map Complex.im)⁻¹ * Z.map Complex.re)) :=
  (rfl)

/-- `J(i𝟙) = J₀`. -/
@[simp]
theorem complexStructureMatrix_I_smul_one :
    complexStructureMatrix (Complex.I • 1 : Matrix ι ι ℂ) = J ι ℝ := by
  simp [complexStructureMatrix_def, J]

/-- `J(Z)² = -1` for every complex matrix `Z` with invertible imaginary part. -/
theorem complexStructureMatrix_mul_self {Z : Matrix ι ι ℂ} (hZ : IsUnit (Z.map Complex.im).det) :
    complexStructureMatrix Z * complexStructureMatrix Z = -1 := by
  have h₁ : Z.map Complex.im * (Z.map Complex.im)⁻¹ = 1 := mul_nonsing_inv _ hZ
  have h₂ : (Z.map Complex.im)⁻¹ * Z.map Complex.im = 1 := nonsing_inv_mul _ hZ
  rw [complexStructureMatrix_def, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]
  congr 1 <;> simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc, h₁, h₂,
    ← Matrix.mul_assoc (Z.map Complex.im) (Z.map Complex.im)⁻¹, Matrix.one_mul,
    Matrix.mul_one, neg_neg, neg_zero] <;> abel

/-! ### Equivariance on the Siegel upper half space -/

section Equivariance

variable {g : ℕ}

/-- For `Z = X + iY` in the Siegel upper half space and `G` invertible with `G Gᵀ = Y`, the
product of the translation by `X` and the Levi element of `G`, the symplectic matrix
`!![G, X G⁻ᵀ; 0, G⁻ᵀ]`. -/
private def translationLevi (Z : SiegelUpperHalfSpace g) (G : GL (Fin g) ℝ) :
    GLSymplectic (Fin g) ℝ :=
  GLSymplectic.upperUnipotent ((Z : Matrix (Fin g) (Fin g) ℂ).map Complex.re)
      (by rw [IsSymm, ← transpose_map, transpose_eq Z.property]) *
    GLSymplectic.leviHom G

private theorem coe_translationLevi (Z : SiegelUpperHalfSpace g) (G : GL (Fin g) ℝ) :
    (((translationLevi Z G : GLSymplectic (Fin g) ℝ) : GL (Fin g ⊕ Fin g) ℝ) :
        Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) =
      fromBlocks (G : Matrix (Fin g) (Fin g) ℝ)
        ((Z : Matrix (Fin g) (Fin g) ℂ).map Complex.re * (↑G⁻¹ : Matrix (Fin g) (Fin g) ℝ)ᵀ) 0
        (↑G⁻¹ : Matrix (Fin g) (Fin g) ℝ)ᵀ := by
  simp [translationLevi, fromBlocks_multiply]

/-- The symplectic matrix `translationLevi Z G` sends `i𝟙` to `Z`; this is the computation in the
proof of Tau Ceti's `TauCeti.SiegelUpperHalfSpace.exists_smul_basePoint_eq`. -/
private theorem translationLevi_smul_basePoint (Z : SiegelUpperHalfSpace g) {G : GL (Fin g) ℝ}
    (hG : (G : Matrix (Fin g) (Fin g) ℝ) * (G : Matrix (Fin g) (Fin g) ℝ)ᵀ =
      (Z : Matrix (Fin g) (Fin g) ℂ).map Complex.im) :
    translationLevi Z G • basePoint = Z := by
  have hm : ((GLSymplectic.leviHom G • basePoint : SiegelUpperHalfSpace g) :
      Matrix (Fin g) (Fin g) ℂ) =
        I • ((Z : Matrix (Fin g) (Fin g) ℂ).map Complex.im).map ((↑) : ℝ → ℂ) := by
    rw [← inclusion_smul, coe_leviHom_smul, coe_basePoint, ← hG]
    simp [transpose_map]
  refine Subtype.ext ?_
  rw [translationLevi, mul_smul, coe_GLSymplectic_smul, hm, GLSymplectic.coe_upperUnipotent,
    siegelAction_translation]
  ext i j
  apply Complex.ext <;> simp

/-- For `G` invertible with `G Gᵀ = Y`, and `Φ = !![G, X G⁻ᵀ; 0, G⁻ᵀ]`, `J(Z) = Φ Φᵀ J₀`. -/
private theorem complexStructureMatrix_eq_mul_transpose_mul_J (Z : SiegelUpperHalfSpace g)
    {G : GL (Fin g) ℝ}
    (hG : (G : Matrix (Fin g) (Fin g) ℝ) * (G : Matrix (Fin g) (Fin g) ℝ)ᵀ =
      (Z : Matrix (Fin g) (Fin g) ℂ).map Complex.im) :
    complexStructureMatrix (Z : Matrix (Fin g) (Fin g) ℂ) =
      ((translationLevi Z G : GL (Fin g ⊕ Fin g) ℝ) : Matrix _ _ ℝ) *
        ((translationLevi Z G : GL (Fin g ⊕ Fin g) ℝ) : Matrix _ _ ℝ)ᵀ * J (Fin g) ℝ := by
  rw [coe_translationLevi]
  set k : Matrix (Fin g) (Fin g) ℝ := ↑G
  set h : Matrix (Fin g) (Fin g) ℝ := ↑G⁻¹
  have hYinv : ((Z : Matrix (Fin g) (Fin g) ℂ).map Complex.im)⁻¹ = hᵀ * h := by
    rw [← hG, Matrix.mul_inv_rev, ← transpose_nonsing_inv, ← coe_units_inv]
  have hX : ((Z : Matrix (Fin g) (Fin g) ℂ).map Complex.re)ᵀ = (Z : Matrix (Fin g) (Fin g) ℂ).map
      Complex.re := by
    rw [← transpose_map, transpose_eq Z.property]
  rw [complexStructureMatrix_def, hYinv, ← hG]
  simp only [fromBlocks_transpose, transpose_zero, transpose_transpose, transpose_mul, hX, J,
    fromBlocks_multiply]
  congr 1 <;> simp only [Matrix.mul_assoc, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg,
    Matrix.mul_one, add_zero, zero_add, neg_add_rev]
  simp only [← Matrix.mul_assoc]
  abel

/-- `J(Ψ • i𝟙) = Ψ J₀ Ψ⁻¹` for every symplectic matrix `Ψ`. -/
theorem complexStructureMatrix_smul_basePoint (Ψ : GLSymplectic (Fin g) ℝ) :
    complexStructureMatrix ((Ψ • basePoint : SiegelUpperHalfSpace g) :
        Matrix (Fin g) (Fin g) ℂ) =
      ((Ψ : GL (Fin g ⊕ Fin g) ℝ) : Matrix _ _ ℝ) * J (Fin g) ℝ *
        (((Ψ : GL (Fin g ⊕ Fin g) ℝ)⁻¹ : GL (Fin g ⊕ Fin g) ℝ) : Matrix _ _ ℝ) := by
  set Z := Ψ • (basePoint : SiegelUpperHalfSpace g) with hZ
  obtain ⟨G, hG⟩ := (posDef_im Z.property).exists_generalLinearGroup_mul_transpose_eq
  set Φ := translationLevi Z G
  have hΦ : Φ • basePoint = Z := translationLevi_smul_basePoint Z hG
  set K := Φ⁻¹ * Ψ
  -- `K` fixes `i𝟙`, so it is a realification, which commutes with `J₀`.
  have hK : Commute (J (Fin g) ℝ) ((K : GL (Fin g ⊕ Fin g) ℝ) : Matrix _ _ ℝ) := by
    have hKs : K ∈ MulAction.stabilizer (GLSymplectic (Fin g) ℝ)
        (basePoint : SiegelUpperHalfSpace g) :=
      MulAction.mem_stabilizer_iff.2 (by rw [mul_smul, ← hZ, ← hΦ, inv_smul_smul])
    rw [← realify_siegelFactor_basePoint hKs]
    exact commute_J_realify _
  -- Mathlib's formula `Φ⁻¹ = -J₀ Φᵀ J₀` for the inverse of a symplectic matrix.
  have hΦinv := SymplecticGroup.coe_inv (GLSymplectic.mulEquivSymplecticGroup (Fin g) ℝ Φ)
  rw [← map_inv, GLSymplectic.coe_mulEquivSymplecticGroup,
    GLSymplectic.coe_mulEquivSymplecticGroup] at hΦinv
  have hΨ : ((Ψ : GL (Fin g ⊕ Fin g) ℝ) : Matrix _ _ ℝ) =
      ((Φ : GL (Fin g ⊕ Fin g) ℝ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) *
        ((K : GL (Fin g ⊕ Fin g) ℝ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) := by
    rw [← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel_left]
  have hΨinv : (((Ψ : GL (Fin g ⊕ Fin g) ℝ)⁻¹ : GL (Fin g ⊕ Fin g) ℝ) : Matrix _ _ ℝ) =
      ((K⁻¹ : GLSymplectic (Fin g) ℝ) : GL (Fin g ⊕ Fin g) ℝ).val *
        ((Φ⁻¹ : GLSymplectic (Fin g) ℝ) : GL (Fin g ⊕ Fin g) ℝ).val := by
    rw [← Units.val_mul, ← Subgroup.coe_mul, ← _root_.mul_inv_rev, mul_inv_cancel_left,
      Subgroup.coe_inv]
  have hKK : ((K : GL (Fin g ⊕ Fin g) ℝ) : Matrix _ _ ℝ) *
      ((K⁻¹ : GLSymplectic (Fin g) ℝ) : GL (Fin g ⊕ Fin g) ℝ).val = 1 := by
    rw [← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel, OneMemClass.coe_one, Units.val_one]
  calc complexStructureMatrix (Z : Matrix (Fin g) (Fin g) ℂ)
      = ((Φ : GL (Fin g ⊕ Fin g) ℝ) : Matrix _ _ ℝ) *
          ((Φ : GL (Fin g ⊕ Fin g) ℝ) : Matrix _ _ ℝ)ᵀ * J (Fin g) ℝ :=
        complexStructureMatrix_eq_mul_transpose_mul_J Z hG
    _ = ((Φ : GL (Fin g ⊕ Fin g) ℝ) : Matrix _ _ ℝ) * J (Fin g) ℝ *
          ((Φ⁻¹ : GLSymplectic (Fin g) ℝ) : GL (Fin g ⊕ Fin g) ℝ).val := by
        rw [hΦinv]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (J (Fin g) ℝ) (J (Fin g) ℝ), J_squared, Matrix.neg_mul,
          Matrix.one_mul, Matrix.mul_neg, neg_neg]
    _ = ((Φ : GL (Fin g ⊕ Fin g) ℝ) : Matrix _ _ ℝ) * J (Fin g) ℝ *
          (((K : GL (Fin g ⊕ Fin g) ℝ) : Matrix _ _ ℝ) *
            ((K⁻¹ : GLSymplectic (Fin g) ℝ) : GL (Fin g ⊕ Fin g) ℝ).val) *
          ((Φ⁻¹ : GLSymplectic (Fin g) ℝ) : GL (Fin g ⊕ Fin g) ℝ).val := by
        rw [hKK, Matrix.mul_one]
    _ = ((Ψ : GL (Fin g ⊕ Fin g) ℝ) : Matrix _ _ ℝ) * J (Fin g) ℝ *
          (((Ψ : GL (Fin g ⊕ Fin g) ℝ)⁻¹ : GL (Fin g ⊕ Fin g) ℝ) : Matrix _ _ ℝ) := by
        rw [hΨ, hΨinv]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (J (Fin g) ℝ), hK.eq, Matrix.mul_assoc]

/-- The formula `J(Z)` intertwines the action of the symplectic group on the Siegel upper half
space with conjugation: `J(Ψ • Z) = Ψ J(Z) Ψ⁻¹`. -/
theorem complexStructureMatrix_smul (Ψ : GLSymplectic (Fin g) ℝ) (Z : SiegelUpperHalfSpace g) :
    complexStructureMatrix ((Ψ • Z : SiegelUpperHalfSpace g) : Matrix (Fin g) (Fin g) ℂ) =
      ((Ψ : GL (Fin g ⊕ Fin g) ℝ) : Matrix _ _ ℝ) *
        complexStructureMatrix (Z : Matrix (Fin g) (Fin g) ℂ) *
        (((Ψ : GL (Fin g ⊕ Fin g) ℝ)⁻¹ : GL (Fin g ⊕ Fin g) ℝ) : Matrix _ _ ℝ) := by
  obtain ⟨Φ, rfl⟩ := exists_smul_basePoint_eq Z
  rw [smul_smul, complexStructureMatrix_smul_basePoint, complexStructureMatrix_smul_basePoint,
    Subgroup.coe_mul, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
  simp only [Matrix.mul_assoc]

/-! ### The complex structure `J(Z)` on `StdSpace (Fin g)` -/

/-- The complex structure on `StdSpace (Fin g)` whose matrix is `J(Z)`. -/
def complexStructure (Z : SiegelUpperHalfSpace g) : AlmostComplexStructure (StdSpace (Fin g)) where
  toLinearMap := toEuclideanLin (complexStructureMatrix (Z : Matrix (Fin g) (Fin g) ℂ))
  square_neg := by
    rw [← toLpLin_mul, complexStructureMatrix_mul_self
      (isUnit_iff_ne_zero.2 (det_im_ne_zero Z.property)), map_neg, toLpLin_one]

@[simp]
theorem complexStructure_toLinearMap (Z : SiegelUpperHalfSpace g) :
    (complexStructure Z).toLinearMap =
      toEuclideanLin (complexStructureMatrix (Z : Matrix (Fin g) (Fin g) ℂ)) :=
  (rfl)

/-- The complex structure of `i𝟙` is `J₀`. -/
@[simp]
theorem complexStructure_basePoint :
    complexStructure (basePoint : SiegelUpperHalfSpace g) = stdComplexStructure (Fin g) :=
  AlmostComplexStructure.toLinearMap_injective <| by
    rw [complexStructure_toLinearMap, coe_basePoint, complexStructureMatrix_I_smul_one,
      stdComplexStructure_eq_toEuclideanLin_J]

/-- The complex structure of `Ψ • Z` is `Ψ`, read in `GL`, acting on that of `Z`, that is, its
conjugate `Ψ J(Z) Ψ⁻¹`. -/
theorem complexStructure_smul (Ψ : GLSymplectic (Fin g) ℝ) (Z : SiegelUpperHalfSpace g) :
    complexStructure (Ψ • Z) = (Ψ : GL (Fin g ⊕ Fin g) ℝ) • complexStructure Z := by
  rw [AlmostComplexStructure.generalLinearGroup_smul_def]
  refine AlmostComplexStructure.toLinearMap_injective (LinearMap.ext fun v ↦ ?_)
  simp only [complexStructure_toLinearMap, complexStructureMatrix_smul,
    AlmostComplexStructure.transport_toLinearMap, LinearEquiv.conj_apply, LinearMap.comp_apply,
    toLpLin_mul_same]
  simp

/-- The complex structure `J(Z)` is compatible with `ω₀`. -/
theorem compatible_complexStructure (Z : SiegelUpperHalfSpace g) :
    (stdForm (Fin g)).Compatible (complexStructure Z) := by
  obtain ⟨Φ, rfl⟩ := exists_smul_basePoint_eq Z
  rw [complexStructure_smul, complexStructure_basePoint]
  exact (compatible_generalLinearGroup_smul_iff Φ.property _).2 stdForm_compatible

/-- **Uniqueness.** A map from the Siegel upper half space to the complex structures on
`StdSpace (Fin g)` that sends `i𝟙` to `J₀` and intertwines the action of the symplectic group with
conjugation is `Z ↦ J(Z)`. -/
theorem eq_complexStructure_of_smul
    {F : SiegelUpperHalfSpace g → AlmostComplexStructure (StdSpace (Fin g))}
    (hI : F basePoint = stdComplexStructure (Fin g))
    (hF : ∀ (Ψ : GLSymplectic (Fin g) ℝ) Z, F (Ψ • Z) = (Ψ : GL (Fin g ⊕ Fin g) ℝ) • F Z) :
    F = complexStructure := by
  funext Z
  obtain ⟨Ψ, rfl⟩ := exists_smul_basePoint_eq Z
  rw [hF, complexStructure_smul, hI, complexStructure_basePoint]

end Equivariance

/-! ### The Siegel upper half space as a homogeneous space -/

section Quotient

variable (g : ℕ)

/-- The Siegel upper half space is the homogeneous space `Sp(2g, ℝ)/U(g)`: the coset of a
symplectic matrix `Ψ` modulo the stabilizer of `i𝟙` goes to `Ψ • i𝟙`, and this is a
homeomorphism. -/
noncomputable def quotientStabilizerHomeomorph :
    GLSymplectic (Fin g) ℝ ⧸ MulAction.stabilizer (GLSymplectic (Fin g) ℝ)
        (basePoint : SiegelUpperHalfSpace g) ≃ₜ SiegelUpperHalfSpace g :=
  quotientStabilizerHomeomorphOfSigmaCompact _ basePoint

variable {g}

/-- The coset of `Ψ` goes to `Ψ • i𝟙`. -/
@[simp]
theorem quotientStabilizerHomeomorph_mk (Ψ : GLSymplectic (Fin g) ℝ) :
    quotientStabilizerHomeomorph g (QuotientGroup.mk Ψ) = Ψ • basePoint := by
  rw [quotientStabilizerHomeomorph]
  exact quotientStabilizerHomeomorphOfSigmaCompact_mk _ _ Ψ

/-- The homeomorphism `quotientStabilizerHomeomorph` is the orbit map of `i𝟙` on the quotient,
`MulAction.ofQuotientStabilizer`. -/
theorem coe_quotientStabilizerHomeomorph :
    ⇑(quotientStabilizerHomeomorph g) =
      MulAction.ofQuotientStabilizer (GLSymplectic (Fin g) ℝ)
        (basePoint : SiegelUpperHalfSpace g) :=
  funext fun q ↦ QuotientGroup.induction_on q fun Ψ ↦
    (quotientStabilizerHomeomorph_mk Ψ).trans (MulAction.ofQuotientStabilizer_mk _ _ Ψ).symm

end Quotient

/-! ### The inverse -/

/-- For a real matrix `M = !![M₁₁, M₁₂; M₂₁, M₂₂]`, the complex matrix `M₁₁ M₂₁⁻¹ + i M₂₁⁻¹`. On
the matrices of the compatible complex structures it inverts `complexStructureMatrix`. -/
def ofComplexStructureMatrix (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) : Matrix ι ι ℂ :=
  (M.toBlocks₁₁ * M.toBlocks₂₁⁻¹).map ofReal + Complex.I • M.toBlocks₂₁⁻¹.map ofReal

theorem ofComplexStructureMatrix_def (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    ofComplexStructureMatrix M =
      (M.toBlocks₁₁ * M.toBlocks₂₁⁻¹).map ofReal + Complex.I • M.toBlocks₂₁⁻¹.map ofReal :=
  (rfl)

@[simp]
theorem map_re_ofComplexStructureMatrix (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    (ofComplexStructureMatrix M).map Complex.re = M.toBlocks₁₁ * M.toBlocks₂₁⁻¹ := by
  ext i j
  simp [ofComplexStructureMatrix_def, -Matrix.map_ofReal_mul]

@[simp]
theorem map_im_ofComplexStructureMatrix (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    (ofComplexStructureMatrix M).map Complex.im = M.toBlocks₂₁⁻¹ := by
  ext i j
  simp [ofComplexStructureMatrix_def, -Matrix.map_ofReal_mul]

/-- `ofComplexStructureMatrix` is a left inverse of `complexStructureMatrix` on the Siegel upper
half space. -/
@[simp]
theorem ofComplexStructureMatrix_complexStructureMatrix {g : ℕ} (Z : SiegelUpperHalfSpace g) :
    ofComplexStructureMatrix (complexStructureMatrix (Z : Matrix (Fin g) (Fin g) ℂ)) = Z := by
  have hY : IsUnit ((Z : Matrix (Fin g) (Fin g) ℂ).map Complex.im).det :=
    isUnit_iff_ne_zero.2 (det_im_ne_zero Z.property)
  rw [ofComplexStructureMatrix_def, complexStructureMatrix_def, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₂₁, nonsing_inv_nonsing_inv _ hY, Matrix.mul_assoc,
    nonsing_inv_mul _ hY, Matrix.mul_one]
  exact map_re_add_I_smul_map_im _

/-- `ofComplexStructureMatrix` is a right inverse of `complexStructureMatrix` on the real
matrices `M` with `M² = -1` whose lower left block is invertible. -/
theorem complexStructureMatrix_ofComplexStructureMatrix {M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    (hM : M * M = -1) (hM₂₁ : IsUnit M.toBlocks₂₁.det) :
    complexStructureMatrix (ofComplexStructureMatrix M) = M := by
  have h₁₁ := toBlocks₁₁_mul_toBlocks₁₁_add_of_mul_self_eq_neg_one hM
  have h₂₁ := toBlocks₂₁_mul_toBlocks₁₁_add_of_mul_self_eq_neg_one hM
  set B := M.toBlocks₂₁⁻¹
  have hBC : B * M.toBlocks₂₁ = 1 := nonsing_inv_mul _ hM₂₁
  have hCB : M.toBlocks₂₁ * B = 1 := mul_nonsing_inv _ hM₂₁
  rw [complexStructureMatrix_def, map_re_ofComplexStructureMatrix, map_im_ofComplexStructureMatrix,
    nonsing_inv_nonsing_inv _ hM₂₁]
  conv_rhs => rw [← fromBlocks_toBlocks M]
  congr 1
  · rw [Matrix.mul_assoc, hBC, Matrix.mul_one]
  · calc -B - M.toBlocks₁₁ * B * M.toBlocks₂₁ * (M.toBlocks₁₁ * B)
        = (-1 - M.toBlocks₁₁ * M.toBlocks₁₁) * B := by
          simp only [Matrix.mul_assoc, hBC, Matrix.sub_mul, Matrix.neg_mul, Matrix.one_mul]
      _ = M.toBlocks₁₂ := by
          rw [← h₁₁, add_sub_cancel_left, Matrix.mul_assoc, hCB, Matrix.mul_one]
  · rw [← Matrix.mul_assoc, eq_neg_of_add_eq_zero_left h₂₁, Matrix.neg_mul, neg_neg,
      Matrix.mul_assoc, hCB, Matrix.mul_one]

section Compatible

variable {g : ℕ}

/-- The point `M₁₁ M₂₁⁻¹ + i M₂₁⁻¹` of the Siegel upper half space attached to an
`ω₀`-compatible complex structure with matrix `M`. -/
private def ofCompatible {J : AlmostComplexStructure (StdSpace (Fin g))}
    (hJ : (stdForm (Fin g)).Compatible J) : SiegelUpperHalfSpace g :=
  ⟨ofComplexStructureMatrix (toEuclideanLin.symm J.toLinearMap), by
    rw [mem_siegelUpperHalfSpace_iff, map_im_ofComplexStructureMatrix]
    refine ⟨?_, (posDef_toBlocks₂₁_of_compatible hJ).inv⟩
    rw [ofComplexStructureMatrix_def]
    exact (((isSymm_toBlocks₁₁_mul_inv_toBlocks₂₁_of_compatible hJ).map _).add
      (((isHermitian_iff_isSymm.1 (posDef_toBlocks₂₁_of_compatible hJ).inv.isHermitian).map
        _).smul _)).eq⟩

private theorem coe_ofCompatible {J : AlmostComplexStructure (StdSpace (Fin g))}
    (hJ : (stdForm (Fin g)).Compatible J) :
    (ofCompatible hJ : Matrix (Fin g) (Fin g) ℂ) =
      ofComplexStructureMatrix (toEuclideanLin.symm J.toLinearMap) :=
  (rfl)

/-- **The Siegel upper half space and the compatible complex structures.** `Z ↦ J(Z)` is a
bijection from the Siegel upper half space onto the `ω₀`-compatible complex structures on
`StdSpace (Fin g)`, with inverse `J ↦ M₁₁ M₂₁⁻¹ + i M₂₁⁻¹` for `M` the matrix of `J`. -/
def compatibleEquiv :
    SiegelUpperHalfSpace g ≃
      {J : AlmostComplexStructure (StdSpace (Fin g)) // (stdForm (Fin g)).Compatible J} where
  toFun Z := ⟨complexStructure Z, compatible_complexStructure Z⟩
  invFun J := ofCompatible J.property
  left_inv Z := by
    ext1
    rw [coe_ofCompatible, complexStructure_toLinearMap, LinearEquiv.symm_apply_apply,
      ofComplexStructureMatrix_complexStructureMatrix]
  right_inv J := by
    obtain ⟨J, hJ⟩ := J
    refine Subtype.ext (AlmostComplexStructure.toLinearMap_injective ?_)
    rw [complexStructure_toLinearMap, coe_ofCompatible,
      complexStructureMatrix_ofComplexStructureMatrix J.toEuclideanLin_symm_mul_self
        (isUnit_det_toBlocks₂₁_of_compatible hJ),
      LinearEquiv.apply_symm_apply]

@[simp]
theorem coe_compatibleEquiv_apply (Z : SiegelUpperHalfSpace g) :
    (compatibleEquiv Z : AlmostComplexStructure (StdSpace (Fin g))) = complexStructure Z :=
  (rfl)

@[simp]
theorem coe_compatibleEquiv_symm_apply
    (J : {J : AlmostComplexStructure (StdSpace (Fin g)) // (stdForm (Fin g)).Compatible J}) :
    (compatibleEquiv.symm J : Matrix (Fin g) (Fin g) ℂ) =
      ofComplexStructureMatrix (toEuclideanLin.symm (J : AlmostComplexStructure _).toLinearMap) :=
  (rfl)

/-- `compatibleEquiv` is the only bijection from the Siegel upper half space onto the
`ω₀`-compatible complex structures that sends `i𝟙` to `J₀` and intertwines the action of the
symplectic group with conjugation. In fact neither bijectivity nor compatibility is needed for
uniqueness, see `eq_complexStructure_of_smul`. -/
theorem eq_compatibleEquiv_iff
    (F : SiegelUpperHalfSpace g → {J : AlmostComplexStructure (StdSpace (Fin g)) //
      (stdForm (Fin g)).Compatible J}) :
    (Function.Bijective F ∧
      (F basePoint : AlmostComplexStructure (StdSpace (Fin g))) = stdComplexStructure (Fin g) ∧
      ∀ (Ψ : GLSymplectic (Fin g) ℝ) Z,
        (F (Ψ • Z) : AlmostComplexStructure (StdSpace (Fin g))) =
          (Ψ : GL (Fin g ⊕ Fin g) ℝ) • (F Z : AlmostComplexStructure (StdSpace (Fin g)))) ↔
      F = compatibleEquiv := by
  constructor
  · rintro ⟨-, hI, hF⟩
    funext Z
    exact Subtype.ext (congrFun (eq_complexStructure_of_smul (F := fun Z ↦ (F Z).val) hI hF) Z)
  · rintro rfl
    exact ⟨compatibleEquiv.bijective, complexStructure_basePoint, complexStructure_smul⟩

end Compatible

/-! ### Smoothness in coordinates -/

section Smooth

open scoped Matrix.Norms.Operator ContDiff

/-- The formula `M ↦ M₁₁ M₂₁⁻¹ + i M₂₁⁻¹` of the inverse is smooth on the open set of real
matrices with invertible lower left block, which contains the matrices of the `ω₀`-compatible
complex structures (`isUnit_det_toBlocks₂₁_of_compatible`). -/
theorem contDiffOn_ofComplexStructureMatrix :
    ContDiffOn ℝ ∞ (ofComplexStructureMatrix : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ → Matrix ι ι ℂ)
      {M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ | IsUnit M.toBlocks₂₁.det} := by
  intro M hM
  have hofReal : ContDiff ℝ ∞ fun Y : Matrix ι ι ℝ ↦ Y.map ofReal :=
    (LinearMap.toContinuousLinearMap
      (Complex.ofRealCLM.toLinearMap.mapMatrix : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℂ)).contDiff
  /- The four blocks, as the inverse of `fromBlocksLinearEquiv`. Its smoothness goes through
  `IsBoundedLinearMap`, so that it stays in the operator norm's topology: the coercion lemma of
  `LinearMap.toContinuousLinearMap` would ask for the product topology on matrices instead. -/
  let blocks : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ →ₗ[ℝ]
      (Matrix ι ι ℝ × Matrix ι ι ℝ) × (Matrix ι ι ℝ × Matrix ι ι ℝ) :=
    (fromBlocksLinearEquiv ℝ).symm.toLinearMap
  have hblocks : ContDiff ℝ ∞ blocks :=
    ((IsBoundedLinearMap.isLinearMap_and_continuous_iff_isBoundedLinearMap blocks).1
      ⟨blocks.isLinear, blocks.continuous_of_finiteDimensional⟩).contDiff
  have h₁₁ : ContDiff ℝ ∞ fun N : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ ↦ N.toBlocks₁₁ := by
    simpa only [blocks, LinearEquiv.coe_toLinearMap, fromBlocksLinearEquiv_symm_apply] using
      hblocks.fst.fst
  have h₂₁ : ContDiff ℝ ∞ fun N : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ ↦ N.toBlocks₂₁ := by
    simpa only [blocks, LinearEquiv.coe_toLinearMap, fromBlocksLinearEquiv_symm_apply] using
      hblocks.snd.fst
  have hinv : ContDiffAt ℝ ∞ (fun N : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ ↦ N.toBlocks₂₁⁻¹) M := by
    simpa only [nonsing_inv_eq_ringInverse] using
      h₂₁.contDiffAt.inverse ((isUnit_iff_isUnit_det _).2 hM)
  exact ((hofReal.contDiffAt.comp M (h₁₁.contDiffAt.mul hinv)).add
    ((hofReal.contDiffAt.comp M hinv).const_smul Complex.I)).contDiffWithinAt

section LinftyOp

/- Matrices carry the topology of the operator norm here, so that the linear maps below are
continuous linear maps between normed spaces. -/
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- The formula `J(Z)` is smooth on the open set of complex matrices with invertible imaginary
part, which contains the Siegel upper half space
(`TauCeti.SiegelUpperHalfSpace.det_im_ne_zero`). -/
theorem contDiffOn_complexStructureMatrix :
    ContDiffOn ℝ ∞ (complexStructureMatrix : Matrix ι ι ℂ → Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
      {Z : Matrix ι ι ℂ | IsUnit (Z.map Complex.im).det} := by
  intro Z hZ
  have hre : ContDiff ℝ ∞ fun Z : Matrix ι ι ℂ ↦ Z.map Complex.re :=
    (LinearMap.toContinuousLinearMap
      (Complex.reLm.mapMatrix : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℝ)).contDiff
  have him : ContDiff ℝ ∞ fun Z : Matrix ι ι ℂ ↦ Z.map Complex.im :=
    (LinearMap.toContinuousLinearMap
      (Complex.imLm.mapMatrix : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℝ)).contDiff
  have hinv : ContDiffAt ℝ ∞ (fun W : Matrix ι ι ℂ ↦ (W.map Complex.im)⁻¹) Z := by
    simpa only [nonsing_inv_eq_ringInverse] using
      him.contDiffAt.inverse ((isUnit_iff_isUnit_det _).2 hZ)
  have hXYinv := hre.contDiffAt.mul hinv
  refine ContDiffAt.contDiffWithinAt ?_
  convert (LinearMap.toContinuousLinearMap
    ((fromBlocksLinearEquiv ℝ).toLinearMap :
      _ →ₗ[ℝ] Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).contDiff.contDiffAt.comp Z
    ((hXYinv.prodMk ((him.contDiffAt.neg).sub (hXYinv.mul hre.contDiffAt))).prodMk
      (hinv.prodMk (hinv.mul hre.contDiffAt).neg)) using 1
  funext W
  simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_toLinearMap,
    fromBlocksLinearEquiv_apply, complexStructureMatrix_def]

/-! ### The derivative of `J(Z)` -/

/-- The real linear map `dZ ↦ !![Ẏ, Ẋ; 0, 0]` from complex matrices `dZ = Ẋ + iẎ` to real block
matrices: the derivative of `Z ↦ !![Y, X; 0, 1]`. -/
def imReBlocks : Matrix ι ι ℂ →L[ℝ] Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  LinearMap.toContinuousLinearMap <| (fromBlocksLinearEquiv ℝ).toLinearMap ∘ₗ
    (((Complex.imLm.mapMatrix : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℝ).prod
      Complex.reLm.mapMatrix).prod 0)

/-- The value of `imReBlocks`: `!![Im W, Re W; 0, 0]`. -/
theorem imReBlocks_apply (W : Matrix ι ι ℂ) :
    imReBlocks W = fromBlocks (W.map Complex.im) (W.map Complex.re) 0 0 := by
  simp [imReBlocks]

/-- With `P = !![Y, X; 0, 1]` and `Y` invertible, `J(Z) = P J₀ P⁻¹`. -/
theorem complexStructureMatrix_eq_mul_J_mul {Z : Matrix ι ι ℂ}
    (hZ : IsUnit (Z.map Complex.im).det) :
    complexStructureMatrix Z =
      fromBlocks (Z.map Complex.im) (Z.map Complex.re) 0 1 * J ι ℝ *
        (fromBlocks (Z.map Complex.im) (Z.map Complex.re) 0 1)⁻¹ := by
  rw [inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _ (by simp [isUnit_iff_isUnit_det, hZ.ne_zero]),
    complexStructureMatrix_def, J, fromBlocks_multiply, fromBlocks_multiply]
  simp [Matrix.mul_assoc]
  abel

/-- The derivative of `J` at `Z = X + iY`: `dZ ↦ K J(Z) - J(Z) K` with `K = Ṗ P⁻¹`, where
`P = !![Y, X; 0, 1]` and `Ṗ = !![Ẏ, Ẋ; 0, 0]` (`complexStructureMatrixDeriv_apply`). It is the
derivative when `Y` is invertible (`hasFDerivAt_complexStructureMatrix`). -/
def complexStructureMatrixDeriv (Z : Matrix ι ι ℂ) :
    Matrix ι ι ℂ →L[ℝ] Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  ((ContinuousLinearMap.mul ℝ _).flip (complexStructureMatrix Z) -
      ContinuousLinearMap.mul ℝ _ (complexStructureMatrix Z)) ∘L
    (ContinuousLinearMap.mul ℝ _).flip
      (fromBlocks (Z.map Complex.im) (Z.map Complex.re) 0 1)⁻¹ ∘L
    imReBlocks

/-- The value of `complexStructureMatrixDeriv Z` at `dZ`: the commutator of `K = Ṗ P⁻¹` with
`J(Z)`. -/
theorem complexStructureMatrixDeriv_apply (Z dZ : Matrix ι ι ℂ) :
    complexStructureMatrixDeriv Z dZ =
      imReBlocks dZ * (fromBlocks (Z.map Complex.im) (Z.map Complex.re) 0 1)⁻¹ *
          complexStructureMatrix Z -
        complexStructureMatrix Z *
          (imReBlocks dZ * (fromBlocks (Z.map Complex.im) (Z.map Complex.re) 0 1)⁻¹) :=
  (rfl)

/-- The block formula `J(Z)` has derivative `complexStructureMatrixDeriv Z` at every complex
matrix `Z` with invertible imaginary part. -/
theorem hasFDerivAt_complexStructureMatrix {Z : Matrix ι ι ℂ}
    (hZ : IsUnit (Z.map Complex.im).det) :
    HasFDerivAt complexStructureMatrix (complexStructureMatrixDeriv Z) Z := by
  set P := fromBlocks (Z.map Complex.im) (Z.map Complex.re) 0 (1 : Matrix ι ι ℝ) with hP_def
  have hP : HasFDerivAt (fun W : Matrix ι ι ℂ ↦
      fromBlocks (W.map Complex.im) (W.map Complex.re) 0 (1 : Matrix ι ι ℝ)) imReBlocks Z := by
    have : (fun W : Matrix ι ι ℂ ↦
        fromBlocks (W.map Complex.im) (W.map Complex.re) 0 (1 : Matrix ι ι ℝ)) =
        fun W ↦ imReBlocks W + fromBlocks 0 0 0 1 := by
      funext W; rw [imReBlocks_apply, fromBlocks_add]; simp
    rw [this]
    exact imReBlocks.hasFDerivAt.add_const _
  have hPu : IsUnit P := by simp [hP_def, isUnit_iff_isUnit_det, hZ.ne_zero]
  have hR := (Matrix.hasFDerivAt_inv ((isUnit_iff_isUnit_det P).1 hPu)).comp Z hP
  have h := (hP.mul_const' (J ι ℝ)).mul' hR
  refine (h.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards [Matrix.isOpen_setOfPred_isUnit_det_map_im.mem_nhds hZ] with W hW
    simp only [Pi.mul_apply, Function.comp_apply]
    exact complexStructureMatrix_eq_mul_J_mul hW
  · ext1 dZ
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.mulLeftRight_apply, complexStructureMatrixDeriv_apply,
      Function.comp_apply, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, smul_eq_mul]
    rw [complexStructureMatrix_eq_mul_J_mul hZ, ← hP_def]
    rw [Matrix.mul_assoc _ P⁻¹, ← Matrix.mul_assoc P⁻¹, ← Matrix.mul_assoc P⁻¹,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det P).1 hPu), Matrix.one_mul]
    simp only [Matrix.mul_assoc, Matrix.mul_neg]
    abel

/-- Multiplication by `i` on `Ẑ` is multiplication of `Ṗ` by `J₀` on the right:
`Ṗ(iẐ) = Ṗ(Ẑ) J₀`. -/
theorem imReBlocks_I_smul (dZ : Matrix ι ι ℂ) :
    imReBlocks (Complex.I • dZ) = imReBlocks dZ * J ι ℝ := by
  rw [imReBlocks_apply, imReBlocks_apply, J, fromBlocks_multiply]
  congr 1 <;> ext <;> simp

/-- `Ṗ P⁻¹ J(Z) = Ṗ J₀ P⁻¹`, in the notation of `complexStructureMatrixDeriv`. -/
theorem imReBlocks_mul_inv_mul_complexStructureMatrix {Z : Matrix ι ι ℂ}
    (hZ : IsUnit (Z.map Complex.im).det) (dZ : Matrix ι ι ℂ) :
    imReBlocks dZ * (fromBlocks (Z.map Complex.im) (Z.map Complex.re) 0 1)⁻¹ *
        complexStructureMatrix Z =
      imReBlocks dZ * J ι ℝ * (fromBlocks (Z.map Complex.im) (Z.map Complex.re) 0 1)⁻¹ := by
  have hP : IsUnit (fromBlocks (Z.map Complex.im) (Z.map Complex.re) 0 (1 : Matrix ι ι ℝ)).det := by
    simp [hZ.ne_zero]
  rw [complexStructureMatrix_eq_mul_J_mul hZ, Matrix.mul_assoc (imReBlocks dZ),
    ← Matrix.mul_assoc _ (fromBlocks _ _ _ _ * _), ← Matrix.mul_assoc _ (fromBlocks _ _ _ _),
    nonsing_inv_mul _ hP, Matrix.one_mul, Matrix.mul_assoc]

/-- The derivative of `J` is complex linear for the structure `-J(Z)` on the target:
`dJ(i Ẑ) = -J(Z) dJ(Ẑ)`. -/
theorem complexStructureMatrixDeriv_I_smul {Z : Matrix ι ι ℂ}
    (hZ : IsUnit (Z.map Complex.im).det) (dZ : Matrix ι ι ℂ) :
    complexStructureMatrixDeriv Z (Complex.I • dZ) =
      -(complexStructureMatrix Z * complexStructureMatrixDeriv Z dZ) := by
  have hJ := complexStructureMatrix_mul_self hZ
  have hK := imReBlocks_mul_inv_mul_complexStructureMatrix hZ dZ
  rw [complexStructureMatrixDeriv_apply, complexStructureMatrixDeriv_apply, imReBlocks_I_smul,
    ← hK]
  simp only [Matrix.mul_sub, Matrix.mul_assoc, hJ, ← Matrix.mul_assoc (complexStructureMatrix Z)
    (complexStructureMatrix Z)]
  simp only [← Matrix.mul_assoc, neg_mul, mul_neg, mul_one, one_mul, neg_sub]

/-- Siegel's formula: half the trace of the square of `dJ(Ẑ)` at `Z = X + iY` is
`tr((Y⁻¹ Ẋ)² + (Y⁻¹ Ẏ)²)`. -/
theorem trace_complexStructureMatrixDeriv_mul_self {Z : Matrix ι ι ℂ}
    (hZ : IsUnit (Z.map Complex.im).det) (dZ : Matrix ι ι ℂ) :
    2⁻¹ * trace (complexStructureMatrixDeriv Z dZ * complexStructureMatrixDeriv Z dZ) =
      trace (((Z.map Complex.im)⁻¹ * dZ.map Complex.re) ^ 2 +
        ((Z.map Complex.im)⁻¹ * dZ.map Complex.im) ^ 2) := by
  have hJ := complexStructureMatrix_mul_self hZ
  have hKM := imReBlocks_mul_inv_mul_complexStructureMatrix hZ dZ
  have hQP : (fromBlocks (Z.map Complex.im) (Z.map Complex.re) 0 (1 : Matrix ι ι ℝ))⁻¹ *
      imReBlocks dZ =
      fromBlocks ((Z.map Complex.im)⁻¹ * dZ.map Complex.im)
        ((Z.map Complex.im)⁻¹ * dZ.map Complex.re) 0 0 := by
    rw [inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _ (by simp [isUnit_iff_isUnit_det, hZ.ne_zero]),
      imReBlocks_apply, fromBlocks_multiply]
    simp
  rw [complexStructureMatrixDeriv_apply]
  generalize complexStructureMatrix Z = M at hJ hKM ⊢
  generalize (fromBlocks (Z.map Complex.im) (Z.map Complex.re) 0 (1 : Matrix ι ι ℝ))⁻¹ = Q
    at hQP hKM ⊢
  generalize imReBlocks dZ = P at hQP hKM ⊢
  -- `tr((K M - M K)²) = 2 tr((K M)²) + 2 tr(K²)` for `K = P Q`, since `M² = -1`.
  have h₁ : ∀ K : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ, trace ((K * M - M * K) * (K * M - M * K)) =
      2 * trace (K * M * (K * M)) + 2 * trace (K * K) := by
    intro K
    have e₁ : trace (K * M * (M * K)) = -trace (K * K) := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc K, hJ]; simp
    have e₂ : trace (M * K * (K * M)) = -trace (K * K) := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_assoc K, hJ]; simp
    have e₃ : trace (M * K * (M * K)) = trace (K * M * (K * M)) := by
      rw [Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub, e₁, e₂,
      e₃]
    ring
  -- `tr((A Q)²) = tr((Q A)²)`.
  have h₂ : ∀ A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ, trace (A * Q * (A * Q)) = trace (Q * A * (Q * A)) := by
    intro A
    rw [Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [h₁, hKM, h₂, h₂, ← Matrix.mul_assoc Q P (J ι ℝ), hQP, J]
  simp only [fromBlocks_multiply, trace_fromBlocks]
  simp [sq, trace_add]
  ring

end LinftyOp

/-- **The Siegel upper half space.** The symplectic group acts on the Siegel upper half space by
`Ψ • Z = (AZ + B)(CZ + D)⁻¹`, transitively, and holomorphically near every point of the Siegel
upper half space. The stabilizer of `i𝟙` is the realified unitary group, and the orbit map of `i𝟙`
induces a homeomorphism from the quotient by it. There is exactly one bijection onto the
`ω₀`-compatible complex structures on `StdSpace (Fin n)` that sends `i𝟙` to `J₀` and intertwines
the action with the action of `Ψ` in `GL`, that is, with conjugation `J ↦ Ψ J Ψ⁻¹`; its matrix is
`J(Z) = !![X Y⁻¹, -Y - X Y⁻¹ X; Y⁻¹, -Y⁻¹ X]`, and it is a diffeomorphism in coordinates: `J(Z)`
and the formula of the inverse are smooth on open sets of matrices containing the Siegel upper
half space and the compatible complex structures.

Milestone: *Siegel upper half space*. -/
theorem mulAction_GLSymplectic_and_compatibleEquiv (n : ℕ) :
    MulAction.IsPretransitive (GLSymplectic (Fin n) ℝ) (SiegelUpperHalfSpace n) ∧
    (∀ (Ψ : GLSymplectic (Fin n) ℝ) (Z : SiegelUpperHalfSpace n),
      ((Ψ • Z : SiegelUpperHalfSpace n) : Matrix (Fin n) (Fin n) ℂ) =
        siegelAction ((Ψ : GL (Fin n ⊕ Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) Z) ∧
    (∀ Ψ : GLSymplectic (Fin n) ℝ,
      letI : SeminormedAddCommGroup (Matrix (Fin n) (Fin n) ℂ) := Matrix.seminormedAddCommGroup
      letI : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℂ) := Matrix.normedAddCommGroup
      letI : NormedSpace ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.normedSpace
      AnalyticOnNhd ℂ
        (siegelAction ((Ψ : GL (Fin n ⊕ Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ))
        (SiegelUpperHalfSpace n)) ∧
    (MulAction.stabilizer (GLSymplectic (Fin n) ℝ) (basePoint : SiegelUpperHalfSpace n)).map
        (GLSymplectic (Fin n) ℝ).subtype =
      ((GeneralLinearGroup.realify (Fin n) ℂ).comp Unitary.toUnits).range ∧
    (∃ e : GLSymplectic (Fin n) ℝ ⧸ MulAction.stabilizer (GLSymplectic (Fin n) ℝ)
        (basePoint : SiegelUpperHalfSpace n) ≃ₜ SiegelUpperHalfSpace n,
      ⇑e = MulAction.ofQuotientStabilizer (GLSymplectic (Fin n) ℝ)
        (basePoint : SiegelUpperHalfSpace n)) ∧
    (∀ F : SiegelUpperHalfSpace n → {J : AlmostComplexStructure (StdSpace (Fin n)) //
        (stdForm (Fin n)).Compatible J},
      (Function.Bijective F ∧
        (F basePoint : AlmostComplexStructure (StdSpace (Fin n))) = stdComplexStructure (Fin n) ∧
        ∀ (Ψ : GLSymplectic (Fin n) ℝ) Z,
          (F (Ψ • Z) : AlmostComplexStructure (StdSpace (Fin n))) =
            (Ψ : GL (Fin n ⊕ Fin n) ℝ) • (F Z : AlmostComplexStructure (StdSpace (Fin n)))) ↔
        F = compatibleEquiv) ∧
    (∀ Z : SiegelUpperHalfSpace n,
      toEuclideanLin.symm
          (compatibleEquiv Z : AlmostComplexStructure (StdSpace (Fin n))).toLinearMap =
        complexStructureMatrix (Z : Matrix (Fin n) (Fin n) ℂ)) ∧
    (∀ J : {J : AlmostComplexStructure (StdSpace (Fin n)) // (stdForm (Fin n)).Compatible J},
      (compatibleEquiv.symm J : Matrix (Fin n) (Fin n) ℂ) =
        ofComplexStructureMatrix
          (toEuclideanLin.symm (J : AlmostComplexStructure (StdSpace (Fin n))).toLinearMap)) ∧
    IsOpen {Z : Matrix (Fin n) (Fin n) ℂ | IsUnit (Z.map Complex.im).det} ∧
    (∀ Z : SiegelUpperHalfSpace n, IsUnit ((Z : Matrix (Fin n) (Fin n) ℂ).map Complex.im).det) ∧
    ContDiffOn ℝ ∞ (complexStructureMatrix :
        Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
      {Z : Matrix (Fin n) (Fin n) ℂ | IsUnit (Z.map Complex.im).det} ∧
    IsOpen {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ | IsUnit M.toBlocks₂₁.det} ∧
    (∀ J : {J : AlmostComplexStructure (StdSpace (Fin n)) // (stdForm (Fin n)).Compatible J},
      IsUnit (toEuclideanLin.symm
        (J : AlmostComplexStructure (StdSpace (Fin n))).toLinearMap).toBlocks₂₁.det) ∧
    ContDiffOn ℝ ∞ (ofComplexStructureMatrix :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ → Matrix (Fin n) (Fin n) ℂ)
      {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ | IsUnit M.toBlocks₂₁.det} :=
  ⟨inferInstance,
    coe_GLSymplectic_smul,
    fun Ψ ↦ analyticOnNhd_siegelAction
      ((GLSymplectic.mem_iff'.1 Ψ.property).trans (one_smul ℝ _).symm) one_ne_zero,
    map_subtype_stabilizer_basePoint.trans GeneralLinearGroup.range_realify_comp_toUnits.symm,
    ⟨quotientStabilizerHomeomorph n, coe_quotientStabilizerHomeomorph⟩,
    eq_compatibleEquiv_iff,
    fun _ ↦ LinearEquiv.symm_apply_apply _ _,
    fun _ ↦ rfl,
    isOpen_setOfPred_isUnit_det_map_im,
    fun Z ↦ isUnit_iff_ne_zero.2 (det_im_ne_zero Z.property),
    contDiffOn_complexStructureMatrix,
    isOpen_setOfPred_isUnit_det_toBlocks₂₁,
    fun J ↦ isUnit_det_toBlocks₂₁_of_compatible J.property,
    contDiffOn_ofComplexStructureMatrix⟩

end Smooth

/-! ### Genus one -/

/-- In genus one and for `Z = x + iy`, the complex structure `J(Z)` sends the first basis vector
`(1, 0)` to `(x / y, 1 / y)`, that is, to `(x + i) / y` in the coordinates of
`complexToRealEuclidean`. -/
theorem complexStructure_single_inl (Z : SiegelUpperHalfSpace 1) :
    complexStructure Z (EuclideanSpace.single (Sum.inl 0) 1) =
      complexToRealEuclidean (Fin 1) fun _ ↦
        ((((Z : Matrix (Fin 1) (Fin 1) ℂ) 0 0).re : ℂ) + Complex.I) /
          (((Z : Matrix (Fin 1) (Fin 1) ℂ) 0 0).im : ℂ) := by
  have hy : ((Z : Matrix (Fin 1) (Fin 1) ℂ) 0 0).im ≠ 0 :=
    (mem_siegelUpperHalfSpace_one_iff.1 Z.property).ne'
  have h : ((Z : Matrix (Fin 1) (Fin 1) ℂ) 0 0).im⁻¹ = ((Z : Matrix (Fin 1) (Fin 1) ℂ) 0 0).im *
      (((Z : Matrix (Fin 1) (Fin 1) ℂ) 0 0).im⁻¹ * ((Z : Matrix (Fin 1) (Fin 1) ℂ) 0 0).im⁻¹) := by
    field_simp
  refine StdSpace.ext ?_ ?_ <;> ext i <;>
    simp [Subsingleton.elim i 0, StdSpace.x_apply, StdSpace.y_apply, toLpLin_apply,
      complexStructureMatrix_def, div_eq_mul_inv, h.symm]

/-- In genus one, the complex structure `J(Z)`, moved to `ℂ` along `(x, y) ↦ x + iy`
(`StdSpace.equivComplex`), is tamed by the standard area form of `ℂ`: by Tau Ceti's
`TauCeti.stdComplexSymplecticForm_tames_iff_im_pos`, this says that it sends `1` to `(x + i) / y`,
whose imaginary part `1 / y` is positive. -/
theorem stdComplexSymplecticForm_tames_transport_complexStructure (Z : SiegelUpperHalfSpace 1) :
    stdComplexSymplecticForm.Tames
      ((complexStructure Z).transport (StdSpace.equivComplex (Fin 1)).toLinearEquiv) := by
  have hy : 0 < ((Z : Matrix (Fin 1) (Fin 1) ℂ) 0 0).im :=
    mem_siegelUpperHalfSpace_one_iff.1 Z.property
  rw [stdComplexSymplecticForm_tames_iff_im_pos, AlmostComplexStructure.transport_apply,
    LinearIsometryEquiv.coe_symm_toLinearEquiv, LinearIsometryEquiv.coe_toLinearEquiv,
    StdSpace.equivComplex_symm_one, Fin.default_eq_zero, complexStructure_single_inl]
  simpa [Complex.div_im] using hy

end SiegelUpperHalfSpace

end SymplecticGeometry

end
