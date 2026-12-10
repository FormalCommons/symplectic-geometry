/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.ComplexProjectiveSpace
public import SymplecticGeometry.Geometry.Lie.Subgroup.Unitary.Action
public import SymplecticGeometry.Geometry.Manifold.Projectivization.Action
public import SymplecticGeometry.Geometry.Manifold.Projectivization.FubiniStudy.Basic
import SymplecticGeometry.LinearAlgebra.Projectivization.Action
import TauCeti.Topology.ComplexProjectiveSpace.Projectivization.Unitary

/-!
# The unitary action on `ℙ ℂ (Fin (n + 1) → ℂ)`: generators and moment map

The unitary group `unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)` (`Unitary.instLieGroup`, for
the `ℓ²` operator norm) acts linearly on the projectivization `ℙ ℂ (Fin (n + 1) → ℂ)`. This file
computes the generators of this action in homogeneous coordinates and gives it a group-level
moment map for the library's `SymplecticGeometry.fubiniStudyForm n`.

Tau Ceti gives the group-level moment map of the same group on its sphere-quotient model `CPⁿ`:
`TauCeti.ComplexProjectiveSpace.unitaryGroupMomentMap n` is a coadjoint-equivariant moment map for
`-(2π) τ`, where `τ` is Tau Ceti's Fubini–Study form
(`TauCeti.ComplexProjectiveSpace.isEquivariantMomentMap_unitaryGroupMomentMap`). Write
`D = diffeomorphProjectivization n ω`, which is equivariant
(`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_symm_toGL_smul`), so that
`fubiniStudyForm n = π (D⁻¹)^* τ`. Pulling Tau Ceti's moment map back along `D⁻¹`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback`) and rescaling by `-1/2` shows that `-μ`
is a moment map for `fubiniStudyForm n`, where `μ x = ½ unitaryGroupMomentMap n (D⁻¹ x)`.

## Main results

* `Projectivization.instContMDiffSMulUnitary`: the unitary group acts smoothly on
  `ℙ ℂ (Fin (n + 1) → ℂ)`.
* `Projectivization.fundamentalVectorField_mk_unitary`: the generator of `ξ` at `[y]` for
  the linear action of `unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)` is the image of
  `L ξ *ᵥ y` under the differential of `mkNonzero ℂ n` at `y`, where
  `L = TauCeti.unitaryLieAlgebraEquiv (Fin (n + 1))`.
* `SymplecticGeometry.unitaryProjectivizationMoment n`: the map
  `x ↦ ½ unitaryGroupMomentMap n (D⁻¹ x)`, and its coadjoint equivariance
  `SymplecticGeometry.unitaryProjectivizationMoment_smul`.
* `SymplecticGeometry.unitaryProjectivizationMoment_mk_apply`: in homogeneous coordinates, its
  component along `ξ` at `[v]` is `Im ⟪v, L ξ v⟫ / (2 ‖v‖²)`, from Tau Ceti's
  `TauCeti.ComplexProjectiveSpace.unitaryMomentMap_mk_apply` at the unit vector `v / ‖v‖`.
* `SymplecticGeometry.isEquivariantMomentMap_neg_unitaryProjectivizationMoment`: its negative is
  a group-level moment map for `fubiniStudyForm n`.

## References

* [A. Cannas da Silva, *Lectures on Symplectic Geometry*][CannasdaSilva2001Lectures], Section 27.1
  (the unitary action on complex projective space).
-/

public section

open Matrix Projectivization TauCeti
open scoped ContDiff Manifold LinearAlgebra.Projectivization

/-! ### The group-level moment map of the unitary group -/

open TauCeti.Lie
open scoped Matrix.Norms.L2Operator InnerProductSpace

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField

/-- The Lie algebra of the unitary group `unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)`. -/
local notation "𝔤[" n "]" =>
  GroupLieAlgebra (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
    (unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))

namespace Projectivization

variable {n : ℕ}

/-- The unitary group `unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)` acts smoothly on
`ℙ ℂ (Fin (n + 1) → ℂ)`, as a group acting smoothly and linearly on `ℂⁿ⁺¹`
(`Projectivization.instContMDiffSMul`). Instance search finds this case when asked for it
directly, but not while elaborating the statement of
`SymplecticGeometry.isEquivariantMomentMap_neg_unitaryProjectivizationMoment`, which needs it. -/
instance instContMDiffSMulUnitary :
    ContMDiffSMul (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) 𝓘(ℝ, Fin n → ℂ) ∞
      (unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) (ℙ ℂ (Fin (n + 1) → ℂ)) :=
  instContMDiffSMul

/-- **Generators of the unitary action on `ℙ ℂ (Fin (n + 1) → ℂ)`.** The fundamental vector field
of `ξ` at the line `[y]` is the image of `X *ᵥ y` under the differential of `mkNonzero ℂ n` at `y`,
where `X` is the skew-Hermitian matrix `unitaryLieAlgebraEquiv (Fin (n + 1)) ξ`. -/
theorem fundamentalVectorField_mk_unitary (ξ : 𝔤[n]) {y : Fin (n + 1) → ℂ} (hy : y ≠ 0) :
    fundamentalVectorField 𝓘(ℝ, Fin n → ℂ) ξ (mk ℂ y hy) =
      mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin n → ℂ) (mkNonzero ℂ n) ⟨y, mem_puncturedSpace.2 hy⟩
        ((unitaryLieAlgebraEquiv (Fin (n + 1)) ξ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ y) :=
  (fundamentalVectorField_mk ξ hy ((ContMDiffSMul.contMDiff_smul_const
    (I := Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) (n := ∞) y).mdifferentiableAt
      (by simp))).trans (by rw [fundamentalVectorField_unitary])

end Projectivization

namespace SymplecticGeometry

variable (n : ℕ)

/-- **The moment map of the unitary group on `ℙ ℂ (Fin (n + 1) → ℂ)`.** The line `x` goes to half
of Tau Ceti's group-level moment map `unitaryGroupMomentMap n` at the corresponding point of
`CPⁿ`. Its negative is a group-level moment map for `fubiniStudyForm n`
(`SymplecticGeometry.isEquivariantMomentMap_neg_unitaryProjectivizationMoment`). -/
noncomputable def unitaryProjectivizationMoment (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    Module.Dual ℝ 𝔤[n] :=
  (2⁻¹ : ℝ) • ComplexProjectiveSpace.unitaryGroupMomentMap n
    ((ComplexProjectiveSpace.diffeomorphProjectivization n ω).symm x)

theorem unitaryProjectivizationMoment_def (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    unitaryProjectivizationMoment n x =
      (2⁻¹ : ℝ) • ComplexProjectiveSpace.unitaryGroupMomentMap n
        ((ComplexProjectiveSpace.diffeomorphProjectivization n ω).symm x) :=
  (rfl)
variable {n}

/-- **The unitary moment map in homogeneous coordinates.** For a nonzero vector `v` of `ℂⁿ⁺¹`,
the component along `ξ` of `unitaryProjectivizationMoment n [v]` is `Im ⟪v, X v⟫ / (2 ‖v‖²)`,
for the Hermitian inner product and norm of `EuclideanSpace ℂ (Fin (n + 1))`, where `X` is the
skew-Hermitian matrix `unitaryLieAlgebraEquiv (Fin (n + 1)) ξ`. -/
theorem unitaryProjectivizationMoment_mk_apply (ξ : 𝔤[n]) {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) :
    unitaryProjectivizationMoment n (Projectivization.mk ℂ v hv) ξ =
      (⟪WithLp.toLp 2 v, WithLp.toLp 2
        ((unitaryLieAlgebraEquiv (Fin (n + 1)) ξ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ
          v)⟫_ℂ).im /
        (2 * ‖WithLp.toLp 2 v‖ ^ 2) := by
  have hv' : ‖WithLp.toLp 2 v‖ ≠ 0 := norm_ne_zero_iff.2 ((WithLp.toLp_eq_zero 2).not.2 hv)
  -- Scale `v` to the unit vector `v / ‖v‖` and apply Tau Ceti's formula there.
  rw [unitaryProjectivizationMoment_def, LinearMap.smul_apply,
    ComplexProjectiveSpace.unitaryGroupMomentMap_apply,
    ComplexProjectiveSpace.coe_diffeomorphProjectivization_symm,
    ComplexProjectiveSpace.homeomorphProjectivization_symm_mk_eq_mk_inv_norm_smul,
    ComplexProjectiveSpace.unitaryMomentMap_mk_apply]
  simp only [map_smul, toEuclideanCLM_toLp,
    inner_smul_left, inner_smul_right, smul_eq_mul]
  rw [← Complex.ofReal_inv, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    Complex.im_ofReal_mul]
  field_simp

/-- `unitaryProjectivizationMoment n` is equivariant for the coadjoint representation of the
unitary group `unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)`. -/
theorem unitaryProjectivizationMoment_smul (g : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
    (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    unitaryProjectivizationMoment n (g • x) =
      Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) _ g
        (unitaryProjectivizationMoment n x) := by
  rw [unitaryProjectivizationMoment_def, unitaryProjectivizationMoment_def,
    ComplexProjectiveSpace.coe_diffeomorphProjectivization_symm,
    ← Matrix.UnitaryGroup.toGL_smul_projectivization g x,
    ComplexProjectiveSpace.homeomorphProjectivization_symm_toGL_smul, map_smul]
  exact congrArg _
    (ComplexProjectiveSpace.isEquivariantMomentMap_unitaryGroupMomentMap.apply_smul g _)

variable (n) in
/-- **The unitary group acts on `ℙ ℂ (Fin (n + 1) → ℂ)` with a group-level moment map.** For the
linear action of `unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)` on `ℙ ℂ (Fin (n + 1) → ℂ)` and the
Fubini–Study form `fubiniStudyForm n`, the map `x ↦ -unitaryProjectivizationMoment n x` is a
coadjoint-equivariant moment map: `d⟨-μ, ξ⟩ = ι_{ξ_M} ω_FS`. -/
theorem isEquivariantMomentMap_neg_unitaryProjectivizationMoment :
    (fubiniStudyForm n).IsEquivariantMomentMap fun x ↦ -unitaryProjectivizationMoment n x := by
  -- Tau Ceti's group-level moment map for `-(2π) τ`, pulled back along the equivariant map `D⁻¹`,
  -- is one for `-2 ω_FS`, since `ω_FS = π (D⁻¹)^* τ`; rescale by `-1/2`.
  have h := ((ComplexProjectiveSpace.isEquivariantMomentMap_unitaryGroupMomentMap
    (n := n)).mpullback
      (((ComplexProjectiveSpace.diffeomorphProjectivization n ω).symm.restrictScalars'
        ℝ).contMDiff.of_le le_top) fun g x ↦ by
          rw [Diffeomorph.coe_restrictScalars',
            ComplexProjectiveSpace.coe_diffeomorphProjectivization_symm,
            ← Matrix.UnitaryGroup.toGL_smul_projectivization g x,
            ComplexProjectiveSpace.homeomorphProjectivization_symm_toGL_smul]).smul (-2⁻¹)
  rw [SmoothForm.mpullback_smul, smul_smul,
    show (-2⁻¹ : ℝ) * -(2 * Real.pi) = Real.pi by ring, ← fubiniStudyForm_def] at h
  convert h using 2 with x
  rw [Function.comp_apply, Diffeomorph.coe_restrictScalars', unitaryProjectivizationMoment_def]
  module

end SymplecticGeometry

end
