/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.LinearAlgebra.Symplectic.ImInnerCorrection
public import SymplecticGeometry.LinearAlgebra.Symplectic.TameUnitaryNormalization
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import TauCeti.Geometry.Symplectic.SymplecticTransport
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The symplectic frame of a complex frame of a tame structure

Fix a tame pair `(ω, J)` on the real module `V`, that is, `ω` is symplectic and tames `J`; let
`F` be a complex inner product space with an orthonormal basis `e` indexed by a finite linearly
ordered type, and let `Φ : F ≃L[ℝ] V` intertwine multiplication by `i` with `J`. This file builds
from these data a real-linear isomorphism `Ψ : F ≃L[ℝ] V` that carries the symplectic form
`Im ⟪·, ·⟫_ℂ` of `F` to `ω`, and that is `Φ` itself when `Φ` already does so.

The construction has two steps.

1. The unitary normalization `Φ' = TauCeti.SymplecticForm.Tames.unitaryNormalization h e Φ`
   (`TameUnitaryNormalization.lean`) carries the inner product of `F` to the Hermitian product
   of `(ω, J)`, whose imaginary part is the `J`-invariant part of `ω`. So the pulled-back form
   `σ v w = ω (Φ' v) (Φ' w)` has `Im ⟪·, ·⟫_ℂ` as its part invariant under multiplication by `i`.
2. The canonical correction `B = SymplecticGeometry.imInnerCorrectionEquiv` of such a form
   (`ImInnerCorrection.lean`) satisfies `σ (B v) (B w) = Im ⟪v, w⟫_ℂ`, and `Ψ = Φ' ∘ B`.

When `Φ` carries `Im ⟪·, ·⟫_ℂ` to `ω`, the form `ω` is `J`-invariant, so `Φ' = Φ`, then
`σ = Im ⟪·, ·⟫_ℂ` and `B = 1`. The isomorphism `Ψ` is a function of `(ω, J, Φ, e)` only: the
proofs that it takes as arguments are propositions.

## Main definitions and results

* `TauCeti.SymplecticForm.Tames.unitaryNormalizationEquiv`: the unitary normalization `Φ'` of
  `Φ` as a real-linear isomorphism.
* `TauCeti.SymplecticForm.Tames.unitaryNormalizationForm`: the form `σ` above, as a continuous
  bilinear form, with `TauCeti.SymplecticForm.Tames.unitaryNormalizationForm_add_I_smul`.
* `TauCeti.SymplecticForm.Tames.symplecticNormalization`: the isomorphism `Ψ = Φ' ∘ B`.
* `TauCeti.SymplecticForm.Tames.apply_symplecticNormalization_apply` and
  `TauCeti.SymplecticForm.Tames.isSymplectomorphism_symplecticNormalization`: `Ψ` carries
  `Im ⟪·, ·⟫_ℂ` to `ω`.
* `TauCeti.SymplecticForm.Tames.symplecticNormalization_eq_self`: `Ψ = Φ` when `Φ` already
  carries `Im ⟪·, ·⟫_ℂ` to `ω`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Section 2.5: forms that tame a complex structure.
-/

public section

open Complex SymplecticGeometry
open scoped InnerProductSpace

namespace TauCeti.SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : SymplecticForm V}
  {J : AlmostComplexStructure V} {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]
  [Fintype ι] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

namespace Tames

/-- The form `σ v w = ω (Φ' v) (Φ' w)` on `F`, where `Φ'` is the unitary normalization of
`Φ₀ : F → V` for the tame pair `(ω, J)` and the orthonormal basis `e`, as a continuous real
bilinear form. -/
noncomputable def unitaryNormalizationForm (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F)
    (Φ₀ : F →ₗ[ℝ] V) : F →L[ℝ] F →L[ℝ] ℝ :=
  haveI : FiniteDimensional ℂ F := .of_basis e.toBasis
  haveI : FiniteDimensional ℝ F := .complexToReal F
  (ω.toBilinForm.compl₁₂ (h.unitaryNormalization e Φ₀)
    (h.unitaryNormalization e Φ₀)).toContinuousBilinearMap

@[simp]
lemma unitaryNormalizationForm_apply (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F)
    (Φ₀ : F →ₗ[ℝ] V) (v w : F) :
    h.unitaryNormalizationForm e Φ₀ v w =
      ω (h.unitaryNormalization e Φ₀ v) (h.unitaryNormalization e Φ₀ w) :=
  (rfl)

/-- The form `unitaryNormalizationForm` vanishes on the diagonal. -/
lemma unitaryNormalizationForm_apply_self (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F)
    (Φ₀ : F →ₗ[ℝ] V) (v : F) : h.unitaryNormalizationForm e Φ₀ v v = 0 := by
  simp

/-- If `Φ₀` is injective and intertwines multiplication by `i` with `J`, the part of the form
`σ = unitaryNormalizationForm` invariant under multiplication by `i` is `Im ⟪·, ·⟫_ℂ`:
`σ v w + σ (i v) (i w) = 2 Im ⟪v, w⟫_ℂ`. -/
theorem unitaryNormalizationForm_add_I_smul (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F)
    {Φ₀ : F →ₗ[ℝ] V} (hinj : Function.Injective Φ₀) (hΦ₀ : ∀ v, Φ₀ (I • v) = J (Φ₀ v))
    (v w : F) :
    h.unitaryNormalizationForm e Φ₀ v w + h.unitaryNormalizationForm e Φ₀ (I • v) (I • w) =
      2 * (⟪v, w⟫_ℂ).im := by
  have hinv := h.invariantPart_apply (h.unitaryNormalization e Φ₀ v)
    (h.unitaryNormalization e Φ₀ w)
  rw [← h.im_hermitianCore_inner, h.inner_unitaryNormalization e hinj hΦ₀] at hinv
  simp only [unitaryNormalizationForm_apply, unitaryNormalization_I_smul, hinv]
  ring

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]

/-- The unitary normalization of a real-linear isomorphism `Φ : F ≃L[ℝ] V` that intertwines
multiplication by `i` with `J`, for the tame pair `(ω, J)` and the orthonormal basis `e`, as a
real-linear isomorphism (`TauCeti.SymplecticForm.Tames.bijective_unitaryNormalization`). -/
noncomputable def unitaryNormalizationEquiv (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F)
    (Φ : F ≃L[ℝ] V) (hΦ : ∀ v, Φ (I • v) = J (Φ v)) : F ≃L[ℝ] V :=
  haveI : FiniteDimensional ℂ F := .of_basis e.toBasis
  haveI : FiniteDimensional ℝ F := .complexToReal F
  (LinearEquiv.ofBijective (h.unitaryNormalization e Φ.toLinearMap)
    (h.bijective_unitaryNormalization e Φ.bijective hΦ)).toContinuousLinearEquiv

@[simp]
lemma unitaryNormalizationEquiv_apply (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F)
    (Φ : F ≃L[ℝ] V) (hΦ : ∀ v, Φ (I • v) = J (Φ v)) (v : F) :
    h.unitaryNormalizationEquiv e Φ hΦ v = h.unitaryNormalization e Φ.toLinearMap v :=
  (rfl)

/-- The **symplectic normalization** `Ψ = Φ' ∘ B` of a real-linear isomorphism `Φ : F ≃L[ℝ] V`
that intertwines multiplication by `i` with `J`, for a tame pair `(ω, J)` and an orthonormal basis
`e` of `F`. Here `Φ'` is the unitary normalization of `Φ` and `B` is the correction
`SymplecticGeometry.imInnerCorrectionEquiv` of the form `σ v w = ω (Φ' v) (Φ' w)`. It carries
`Im ⟪·, ·⟫_ℂ` to `ω` (`TauCeti.SymplecticForm.Tames.apply_symplecticNormalization_apply`) and
is `Φ` when `Φ` already does so
(`TauCeti.SymplecticForm.Tames.symplecticNormalization_eq_self`). -/
noncomputable def symplecticNormalization (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F)
    (Φ : F ≃L[ℝ] V) (hΦ : ∀ v, Φ (I • v) = J (Φ v)) : F ≃L[ℝ] V :=
  haveI : FiniteDimensional ℂ F := .of_basis e.toBasis
  haveI : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  (imInnerCorrectionEquiv (h.unitaryNormalizationForm_add_I_smul e Φ.injective hΦ)
    (h.unitaryNormalizationForm_apply_self e Φ.toLinearMap)).trans
    (h.unitaryNormalizationEquiv e Φ hΦ)

/-- The symplectic normalization is the correction `B` of the form `σ v w = ω (Φ' v) (Φ' w)`
followed by the unitary normalization `Φ'`, as real-linear isomorphisms. -/
lemma symplecticNormalization_def [CompleteSpace F] (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F)
    (Φ : F ≃L[ℝ] V) (hΦ : ∀ v, Φ (I • v) = J (Φ v)) :
    h.symplecticNormalization e Φ hΦ =
      (imInnerCorrectionEquiv (h.unitaryNormalizationForm_add_I_smul e Φ.injective hΦ)
        (h.unitaryNormalizationForm_apply_self e Φ.toLinearMap)).trans
        (h.unitaryNormalizationEquiv e Φ hΦ) :=
  (rfl)

/-- The symplectic normalization is the unitary normalization `Φ'` after the correction `B` of
the form `σ v w = ω (Φ' v) (Φ' w)`. -/
lemma symplecticNormalization_apply [CompleteSpace F] (h : ω.Tames J)
    (e : OrthonormalBasis ι ℂ F) (Φ : F ≃L[ℝ] V) (hΦ : ∀ v, Φ (I • v) = J (Φ v)) (v : F) :
    h.symplecticNormalization e Φ hΦ v =
      h.unitaryNormalization e Φ.toLinearMap
        (imInnerCorrection (h.unitaryNormalizationForm e Φ.toLinearMap)
          (h.unitaryNormalizationForm_add_I_smul e Φ.injective hΦ) v) := by
  rw [symplecticNormalization_def, ContinuousLinearEquiv.trans_apply,
    imInnerCorrectionEquiv_apply, unitaryNormalizationEquiv_apply]

/-- **The symplectic normalization is symplectic**: it carries the symplectic form
`Im ⟪·, ·⟫_ℂ` of `F` to `ω`. -/
theorem apply_symplecticNormalization_apply (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F)
    (Φ : F ≃L[ℝ] V) (hΦ : ∀ v, Φ (I • v) = J (Φ v)) (v w : F) :
    ω (h.symplecticNormalization e Φ hΦ v) (h.symplecticNormalization e Φ hΦ w) =
      (⟪v, w⟫_ℂ).im := by
  have : FiniteDimensional ℂ F := .of_basis e.toBasis
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  rw [symplecticNormalization_apply, symplecticNormalization_apply,
    ← unitaryNormalizationForm_apply]
  exact apply_imInnerCorrection_apply _ (h.unitaryNormalizationForm_apply_self e _) v w

/-- The symplectic normalization is a symplectomorphism from `Im ⟪·, ·⟫_ℂ` to `ω`. -/
theorem isSymplectomorphism_symplecticNormalization (h : ω.Tames J)
    (e : OrthonormalBasis ι ℂ F) (Φ : F ≃L[ℝ] V) (hΦ : ∀ v, Φ (I • v) = J (Φ v)) :
    (imInnerSymplecticForm F).IsSymplectomorphism ω
      (h.symplecticNormalization e Φ hΦ).toLinearEquiv :=
  isSymplectomorphism_iff.2 fun v w ↦ by
    rw [ContinuousLinearEquiv.coe_toLinearEquiv, apply_symplecticNormalization_apply,
      imInnerSymplecticForm_apply]

/-- **The symplectic normalization of a symplectic frame is itself.** If `Φ` intertwines
multiplication by `i` with `J` and carries `Im ⟪·, ·⟫_ℂ` to `ω`, its symplectic normalization is
`Φ`, for every orthonormal basis `e` of `F`. -/
theorem symplecticNormalization_eq_self (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F)
    {Φ : F ≃L[ℝ] V} (hΦ : ∀ v, Φ (I • v) = J (Φ v))
    (hω : ∀ u v, ω (Φ u) (Φ v) = imInnerSymplecticForm F u v) :
    h.symplecticNormalization e Φ hΦ = Φ := by
  have : FiniteDimensional ℂ F := .of_basis e.toBasis
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  -- `ω` is `J`-invariant, since `J` corresponds under `Φ` to `i`, which preserves `Im ⟪·, ·⟫`.
  have hinv : ω.Invariant J := (ω.invariant_iff J).2 fun x y ↦ by
    obtain ⟨u, rfl⟩ := Φ.surjective x
    obtain ⟨v, rfl⟩ := Φ.surjective y
    rw [← hΦ, ← hΦ, hω, hω, imInnerSymplecticForm_apply, imInnerSymplecticForm_apply,
      inner_smul_left, inner_smul_right, conj_I, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  have hΦ' : h.unitaryNormalization e Φ.toLinearMap = Φ.toLinearMap :=
    (Compatible.of_tames hinv h).tames_unitaryNormalization_eq_self e hΦ hω
  have hB : imInnerCorrection (h.unitaryNormalizationForm e Φ.toLinearMap)
      (h.unitaryNormalizationForm_add_I_smul e Φ.injective hΦ) = 1 :=
    imInnerCorrection_eq_one _ fun u v ↦ by
      rw [unitaryNormalizationForm_apply, hΦ']
      exact hω u v
  ext v
  rw [symplecticNormalization_apply, hB, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
    hΦ', LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv]

end Tames

end TauCeti.SymplecticForm

end
