/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.LinearAlgebra.Symplectic.ImInnerCorrection
public import SymplecticGeometry.LinearAlgebra.Symplectic.TameUnitaryNormalization
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import TauCeti.Geometry.Symplectic.SymplecticTransport

/-!
# The symplectic frame of a complex frame of a tame structure

Fix a tame pair `(ω, J)` on the real module `V`, that is, `ω` is symplectic and tames `J`; let
`F` be a complex inner product space with an orthonormal basis `e` indexed by a finite linearly
ordered type, and let `Φ : F ≃L[ℝ] V` intertwine multiplication by `i` with `J`. This file builds
from these data a real-linear isomorphism `Ψ : F ≃L[ℝ] V` that carries the symplectic form
`Im ⟪·, ·⟫_ℂ` of `F` to `ω`, and that is `Φ` itself when `Φ` already does so.

The construction has two steps.

1. The unitary normalization `Φ' = TauCeti.SymplecticForm.Tames.unitaryNormalization h e Φ`
   (`TameUnitaryNormalization.lean`, as an isomorphism
   `TauCeti.SymplecticForm.Tames.unitaryNormalizationEquiv`) carries the inner product of `F` to
   the Hermitian product of `(ω, J)`, whose imaginary part is the `J`-invariant part of `ω`. So
   the pulled-back form `σ v w = ω (Φ' v) (Φ' w)` has `Im ⟪·, ·⟫_ℂ` as its part invariant under
   multiplication by `i`.
2. The canonical correction `B = SymplecticGeometry.imInnerCorrectionEquiv` of such a form
   (`ImInnerCorrection.lean`) satisfies `σ (B v) (B w) = Im ⟪v, w⟫_ℂ`, and `Ψ = Φ' ∘ B`.

When `Φ` carries `Im ⟪·, ·⟫_ℂ` to `ω`, the form `ω` is `J`-invariant
(`TauCeti.SymplecticForm.invariant_of_apply_apply_eq_imInnerSymplecticForm`), so `Φ' = Φ`, then
`σ = Im ⟪·, ·⟫_ℂ` and `B = 1`. The isomorphism `Ψ` is a function of `(ω, J, Φ, e)` only: the
proofs that it takes as arguments are propositions.

## Main definitions and results

* `TauCeti.SymplecticForm.Tames.unitaryNormalizationForm`: the form `σ` above, as a continuous
  bilinear form, with `TauCeti.SymplecticForm.Tames.unitaryNormalizationForm_add_I_smul`.
* `TauCeti.SymplecticForm.Tames.symplecticNormalization`: the isomorphism `Ψ = Φ' ∘ B`.
* `TauCeti.SymplecticForm.Tames.apply_symplecticNormalization_apply` and
  `TauCeti.SymplecticForm.Tames.isSymplectomorphism_symplecticNormalization`: `Ψ` carries
  `Im ⟪·, ·⟫_ℂ` to `ω`.
* `TauCeti.SymplecticForm.Tames.symplecticNormalization_eq_self`: `Ψ = Φ` when `Φ` already
  carries `Im ⟪·, ·⟫_ℂ` to `ω`.
* `TauCeti.SymplecticForm.Tames.unitaryNormalizationForm_transport` and
  `TauCeti.SymplecticForm.Tames.symplecticNormalization_transport`: the construction commutes
  with a real-linear isomorphism `T`, which carries `(ω, J)` to the transported pair
  `(ω.transport T, J.transport T)`; the first lemma takes `T : V ≃ₗ[ℝ] W`, the second a
  continuous `T : V ≃L[ℝ] W`. The form `σ` of `T ∘ Φ` is that of `Φ`, so the correction `B`
  is the same map, and the unitary normalization commutes with `T`
  (`TauCeti.SymplecticForm.Tames.unitaryNormalization_transport`).
* `TauCeti.SymplecticForm.continuousWithinAt_symplecticNormalization`, with its `ContinuousOn`
  and `Continuous` forms: on a finite-dimensional real normed space, `Ψ` depends continuously on
  `(ω, Φ)`. The structure `J` needs no hypothesis: `Φ` determines it, and inverting a
  continuous linear isomorphism is continuous (`contDiffAt_map_inverse`). It combines the
  continuity of the unitary normalization
  (`TauCeti.SymplecticForm.continuousWithinAt_unitaryNormalization`), hence of the form `σ`
  (`TauCeti.SymplecticForm.continuousWithinAt_unitaryNormalizationForm`), with that of the
  correction (`SymplecticGeometry.continuousWithinAt_imInnerCorrection`).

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
  [Fintype ι] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

namespace Tames

/-- The form `σ v w = ω (Φ' v) (Φ' w)` on `F`, where `Φ'` is the unitary normalization of
`Φ₀ : F → V` for the tame pair `(ω, J)` and the orthonormal basis `e`, as a continuous real
bilinear form. -/
noncomputable def unitaryNormalizationForm (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F)
    (Φ₀ : F →ₗ[ℝ] V) : F →L[ℝ] F →L[ℝ] ℝ :=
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

/-- The form `unitaryNormalizationForm` does not change under a real-linear isomorphism
`T : V ≃ₗ[ℝ] W`: the form of `T ∘ Φ₀` for the transported pair `(ω.transport T, J.transport T)`
is the form of `Φ₀` for `(ω, J)`. -/
theorem unitaryNormalizationForm_transport {W : Type*} [AddCommGroup W] [Module ℝ W]
    (h : ω.Tames J) (T : V ≃ₗ[ℝ] W) (e : OrthonormalBasis ι ℂ F) (Φ₀ : F →ₗ[ℝ] V) :
    (h.transport T).unitaryNormalizationForm e ((T : V →ₗ[ℝ] W) ∘ₗ Φ₀) =
      h.unitaryNormalizationForm e Φ₀ := by
  ext v w
  rw [unitaryNormalizationForm_apply, unitaryNormalizationForm_apply,
    h.unitaryNormalization_transport]
  simp

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]

/-- The **symplectic normalization** `Ψ = Φ' ∘ B` of a real-linear isomorphism `Φ : F ≃L[ℝ] V`
that intertwines multiplication by `i` with `J`, for a tame pair `(ω, J)` and an orthonormal basis
`e` of `F`. Here `Φ'` is the unitary normalization of `Φ` and `B` is the correction
`SymplecticGeometry.imInnerCorrectionEquiv` of the form `σ v w = ω (Φ' v) (Φ' w)`. It carries
`Im ⟪·, ·⟫_ℂ` to `ω` (`TauCeti.SymplecticForm.Tames.apply_symplecticNormalization_apply`) and
is `Φ` when `Φ` already does so
(`TauCeti.SymplecticForm.Tames.symplecticNormalization_eq_self`). -/
noncomputable def symplecticNormalization (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F)
    (Φ : F ≃L[ℝ] V) (hΦ : ∀ v, Φ (I • v) = J (Φ v)) : F ≃L[ℝ] V :=
  (imInnerCorrectionEquiv (h.unitaryNormalizationForm_add_I_smul e Φ.injective hΦ)
    (h.unitaryNormalizationForm_apply_self e Φ.toLinearMap)).trans
    (h.unitaryNormalizationEquiv e Φ hΦ)

/-- The symplectic normalization is the correction `B` of the form `σ v w = ω (Φ' v) (Φ' w)`
followed by the unitary normalization `Φ'`, as real-linear isomorphisms. -/
lemma symplecticNormalization_def (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F)
    (Φ : F ≃L[ℝ] V) (hΦ : ∀ v, Φ (I • v) = J (Φ v)) :
    h.symplecticNormalization e Φ hΦ =
      (imInnerCorrectionEquiv (h.unitaryNormalizationForm_add_I_smul e Φ.injective hΦ)
        (h.unitaryNormalizationForm_apply_self e Φ.toLinearMap)).trans
        (h.unitaryNormalizationEquiv e Φ hΦ) :=
  (rfl)

/-- The symplectic normalization is the unitary normalization `Φ'` after the correction `B` of
the form `σ v w = ω (Φ' v) (Φ' w)`. -/
lemma symplecticNormalization_apply (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F)
    (Φ : F ≃L[ℝ] V) (hΦ : ∀ v, Φ (I • v) = J (Φ v)) (v : F) :
    h.symplecticNormalization e Φ hΦ v =
      h.unitaryNormalization e Φ.toLinearMap
        (imInnerCorrection (h.unitaryNormalizationForm e Φ.toLinearMap)
          (h.unitaryNormalizationForm_add_I_smul e Φ.injective hΦ) v) := by
  rw [symplecticNormalization_def, ContinuousLinearEquiv.trans_apply,
    imInnerCorrectionEquiv_apply, unitaryNormalizationEquiv_apply]

/-- **The symplectic normalization is symplectic**: it carries the symplectic form
`Im ⟪·, ·⟫_ℂ` of `F` to `ω`. -/
@[simp]
theorem apply_symplecticNormalization_apply (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F)
    (Φ : F ≃L[ℝ] V) (hΦ : ∀ v, Φ (I • v) = J (Φ v)) (v w : F) :
    ω (h.symplecticNormalization e Φ hΦ v) (h.symplecticNormalization e Φ hΦ w) =
      (⟪v, w⟫_ℂ).im := by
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
  have hΦ' : h.unitaryNormalization e Φ.toLinearMap = Φ.toLinearMap :=
    (Compatible.of_tames (invariant_of_apply_apply_eq_imInnerSymplecticForm
      (Φ₀ := Φ.toLinearMap) Φ.surjective hΦ hω) h).tames_unitaryNormalization_eq_self e hΦ hω
  rw [symplecticNormalization_def, imInnerCorrectionEquiv_eq_refl _ _ fun u v ↦ by
    rw [unitaryNormalizationForm_apply, hΦ']; exact hω u v]
  ext v
  simp [hΦ']

/-- **The symplectic normalization commutes with linear isomorphisms.** For a real-linear
isomorphism `T : V ≃L[ℝ] W`, the symplectic normalization of `Φ` followed by `T`, for the
transported pair `(ω.transport T, J.transport T)`, is the symplectic normalization of `Φ` for
`(ω, J)` followed by `T`. -/
theorem symplecticNormalization_transport {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W]
    (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F) (T : V ≃L[ℝ] W) (Φ : F ≃L[ℝ] V)
    (hΦ : ∀ v, Φ (I • v) = J (Φ v))
    (hΦT : ∀ v, (Φ.trans T) (I • v) = J.transport T.toLinearEquiv ((Φ.trans T) v)) :
    (h.transport T.toLinearEquiv).symplecticNormalization e (Φ.trans T) hΦT =
      (h.symplecticNormalization e Φ hΦ).trans T := by
  have hc : (Φ.trans T).toLinearMap = (T.toLinearEquiv : V →ₗ[ℝ] W) ∘ₗ Φ.toLinearMap := by
    ext v
    simp
  have hσ := h.unitaryNormalizationForm_transport T.toLinearEquiv e Φ.toLinearMap
  have hU := h.unitaryNormalization_transport T.toLinearEquiv e Φ.toLinearMap
  rw [← hc] at hσ hU
  ext v
  rw [ContinuousLinearEquiv.trans_apply, symplecticNormalization_apply,
    symplecticNormalization_apply]
  simp only [hσ, hU, LinearMap.comp_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    LinearEquiv.coe_toLinearMap]

end Tames

end TauCeti.SymplecticForm

/-! ### Continuity in the data -/

section Continuity

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type*} [TopologicalSpace X] {s : Set X} {x₀ : X}
  {ω : X → SymplecticForm V} {J : X → AlmostComplexStructure V}
  {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [Fintype ι]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  (hτ : ∀ x, (ω x).Tames (J x)) (e : OrthonormalBasis ι ℂ F)

/-- **Continuity of the form `Tames.unitaryNormalizationForm` in the data.** If the forms `ω x`,
read as continuous bilinear maps, the endomorphisms `J x` and the maps `Φ₀ x : F →L[ℝ] V` are
continuous within `s` at `x₀`, and `Φ₀ x₀` is injective with `Φ₀ x₀ (i • v) = J x₀ (Φ₀ x₀ v)`,
then the form `σ x v w = ω x (Φ' x v) (Φ' x w)`, where `Φ' x` is the unitary normalization of
`Φ₀ x` for the tame pair `(ω x, J x)`, is continuous within `s` at `x₀`. -/
theorem continuousWithinAt_unitaryNormalizationForm
    (hω : ContinuousWithinAt (fun x ↦ (ω x).toBilinForm.toContinuousBilinearMap) s x₀)
    (hJ : ContinuousWithinAt (fun x ↦ (J x).toLinearMap.toContinuousLinearMap) s x₀)
    {Φ₀ : X → F →L[ℝ] V} (hΦ : ContinuousWithinAt Φ₀ s x₀) (hinj : Function.Injective (Φ₀ x₀))
    (hΦ₀ : ∀ v, Φ₀ x₀ (I • v) = J x₀ (Φ₀ x₀ v)) :
    ContinuousWithinAt (fun x ↦ (hτ x).unitaryNormalizationForm e (Φ₀ x).toLinearMap) s x₀ := by
  have hU (v : F) : ContinuousWithinAt
      (fun x ↦ (hτ x).unitaryNormalization e (Φ₀ x).toLinearMap v) s x₀ :=
    continuousWithinAt_unitaryNormalization_apply hτ hω hJ e
      (fun v ↦ hΦ.clm_apply continuousWithinAt_const) hinj hΦ₀ v
  refine continuousWithinAt_clm_apply.2 fun v ↦ continuousWithinAt_clm_apply.2 fun w ↦ ?_
  simpa only [Tames.unitaryNormalizationForm_apply, LinearMap.toContinuousBilinearMap_apply]
    using (hω.clm_apply (hU v)).clm_apply (hU w)

/-- **Continuity of the symplectic normalization in the data.** Let `Φ x : F ≃L[ℝ] V` intertwine
multiplication by `i` with `J x` for every `x`. If the forms `ω x`, read as continuous bilinear
maps, and the maps `Φ x`, read in `F →L[ℝ] V`, are continuous within `s` at `x₀ ∈ s`, then so is
the symplectic normalization `Tames.symplecticNormalization` of `Φ x` for the tame pair
`(ω x, J x)`, read in `F →L[ℝ] V`. No continuity of `J` is assumed: `J x` is multiplication by `i`
conjugated by `Φ x`, so it is continuous within `s` at `x₀` as `Φ x` and its inverse are. -/
theorem continuousWithinAt_symplecticNormalization
    (hω : ContinuousWithinAt (fun x ↦ (ω x).toBilinForm.toContinuousBilinearMap) s x₀)
    {Φ : X → F ≃L[ℝ] V} (hΦ : ∀ x v, Φ x (I • v) = J x (Φ x v))
    (hΦc : ContinuousWithinAt (fun x ↦ (Φ x : F →L[ℝ] V)) s x₀) (hx₀ : x₀ ∈ s) :
    ContinuousWithinAt
      (fun x ↦ ((hτ x).symplecticNormalization e (Φ x) (hΦ x) : F →L[ℝ] V)) s x₀ := by
  -- `J x = Φ x ∘ (i • ·) ∘ (Φ x)⁻¹`, and inversion is continuous at the invertible map `Φ x₀`.
  have hinv₀ : ContinuousAt ContinuousLinearMap.inverse (Φ x₀ : F →L[ℝ] V) :=
    (contDiffAt_map_inverse (n := 0) (Φ x₀)).continuousAt
  have hinv : ContinuousWithinAt (fun x ↦ ((Φ x).symm : V →L[ℝ] F)) s x₀ :=
    (hinv₀.comp_continuousWithinAt (f := fun x ↦ (Φ x : F →L[ℝ] V)) hΦc).congr
      (fun x _ ↦ (ContinuousLinearMap.inverse_equiv (Φ x)).symm)
      (ContinuousLinearMap.inverse_equiv (Φ x₀)).symm
  have hJ : ContinuousWithinAt (fun x ↦ (J x).toLinearMap.toContinuousLinearMap) s x₀ := by
    refine (hΦc.clm_comp ((continuousWithinAt_const
      (b := I • ContinuousLinearMap.id ℝ F)).clm_comp hinv)).congr (fun x _ ↦ ?_) ?_ <;>
    · ext v
      simp [hΦ]
  have hσ := continuousWithinAt_unitaryNormalizationForm hτ e hω hJ hΦc (Φ x₀).injective (hΦ x₀)
  have hB := continuousWithinAt_imInnerCorrection
    (fun x ↦ (hτ x).unitaryNormalizationForm_add_I_smul e (Φ x).injective (hΦ x)) hx₀ hσ
    (Filter.Eventually.of_forall fun x ↦ (hτ x).unitaryNormalizationForm_apply_self e _)
  have hU := continuousWithinAt_unitaryNormalization hτ hω hJ e hΦc (Φ x₀).injective (hΦ x₀)
  refine (hU.clm_comp hB).congr (fun x _ ↦ ?_) ?_ <;>
  · ext v
    simp [Tames.symplecticNormalization_apply]

/-- **Continuity of the symplectic normalization in the data, on a set.** Let `Φ x : F ≃L[ℝ] V`
intertwine multiplication by `i` with `J x` for every `x`. If the forms `ω x`, read as continuous
bilinear maps, and the maps `Φ x`, read in `F →L[ℝ] V`, are continuous on `s`, then so are the
symplectic normalizations `Tames.symplecticNormalization` of the `Φ x`, read in `F →L[ℝ] V`. -/
theorem continuousOn_symplecticNormalization
    (hω : ContinuousOn (fun x ↦ (ω x).toBilinForm.toContinuousBilinearMap) s)
    {Φ : X → F ≃L[ℝ] V} (hΦ : ∀ x v, Φ x (I • v) = J x (Φ x v))
    (hΦc : ContinuousOn (fun x ↦ (Φ x : F →L[ℝ] V)) s) :
    ContinuousOn (fun x ↦ ((hτ x).symplecticNormalization e (Φ x) (hΦ x) : F →L[ℝ] V)) s :=
  fun x hx ↦ continuousWithinAt_symplecticNormalization hτ e (hω x hx) hΦ (hΦc x hx) hx

/-- **Continuity of the symplectic normalization in the data.** Let `Φ x : F ≃L[ℝ] V` intertwine
multiplication by `i` with `J x` for every `x`. If the forms `ω x`, read as continuous bilinear
maps, and the maps `Φ x`, read in `F →L[ℝ] V`, are continuous, then so are the symplectic
normalizations `Tames.symplecticNormalization` of the `Φ x`, read in `F →L[ℝ] V`. -/
theorem continuous_symplecticNormalization
    (hω : Continuous fun x ↦ (ω x).toBilinForm.toContinuousBilinearMap)
    {Φ : X → F ≃L[ℝ] V} (hΦ : ∀ x v, Φ x (I • v) = J x (Φ x v))
    (hΦc : Continuous fun x ↦ (Φ x : F →L[ℝ] V)) :
    Continuous fun x ↦ ((hτ x).symplecticNormalization e (Φ x) (hΦ x) : F →L[ℝ] V) := by
  rw [← continuousOn_univ] at hω hΦc ⊢
  exact continuousOn_symplecticNormalization hτ e hω hΦ hΦc

end TauCeti.SymplecticForm

end Continuity

end
