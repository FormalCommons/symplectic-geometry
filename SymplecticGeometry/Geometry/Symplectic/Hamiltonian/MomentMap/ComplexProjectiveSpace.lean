/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ComplexProjectiveSpace
public import SymplecticGeometry.Geometry.Manifold.Projectivization.Hopf
public import SymplecticGeometry.Geometry.Lie.Subgroup.Unitary.Action
public import SymplecticGeometry.Geometry.Manifold.Diffeomorph.RestrictScalars
public import SymplecticGeometry.Geometry.Manifold.Projectivization.Action
public import SymplecticGeometry.Geometry.Manifold.Projectivization.FubiniStudy.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Projectivization
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.Basic
import SymplecticGeometry.Topology.ComplexProjectiveSpace.Homeomorph
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Hopf
import TauCeti.Geometry.Manifold.Instances.Sphere.SkewHermitian
import TauCeti.Geometry.Manifold.Instances.Unitary.Special
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The unitary action on `ℙ ℂ (Fin (n + 1) → ℂ)`: generators and moment map

Tau Ceti's infinitesimal action `TauCeti.ComplexProjectiveSpace.unitaryAction n` of the unitary
Lie algebra `𝔲(n + 1)` on the sphere-quotient model `CPⁿ` is defined by the Hamiltonian vector
fields of the components of its moment map, and Tau Ceti computes it through the Hopf projection
`mk n` of the unit sphere: `X` generates at `[u]` the image of the tangent vector `X u` under the
differential of `mk n` (`TauCeti.ComplexProjectiveSpace.unitaryAction_apply_mk`).

This file reads those generators on the projectivization `ℙ ℂ (Fin (n + 1) → ℂ)` through
Tau Ceti's biholomorphism `TauCeti.ComplexProjectiveSpace.diffeomorphProjectivization n ω`, whose
differentials are taken for the real models `𝓘(ℝ, Fin n → ℂ)`: there
`X` generates at the line `[y]` through a nonzero vector `y` the image of `X y` under the
differential of the projection `Projectivization.mkNonzero ℂ n` at `y`. Informally this is the
derivative at `t = 0` of `t ↦ [exp(t X) y]`, the generator of the linear action of the unitary
group; the statement itself uses no group action.

The second half of the file uses this to transport Tau Ceti's moment map to a group-level moment
map of the unitary group `unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)`
(`Unitary.instLieGroup`, for the `ℓ²` operator norm), acting linearly on
`ℙ ℂ (Fin (n + 1) → ℂ)`, for the
library's `SymplecticGeometry.fubiniStudyForm n`. Write
`D = diffeomorphProjectivization n ω`, `τ` for Tau Ceti's Fubini–Study form and
`L = TauCeti.unitaryLieAlgebraEquiv (Fin (n + 1))` for the identification of the Lie algebra of the
group with `𝔲(n + 1)`. The fundamental vector field of
`ξ` at `[y]` is the image of `L ξ *ᵥ y` under the differential of `mkNonzero ℂ n`, so `D⁻¹` carries
it to `unitaryAction n (L ξ)`. Tau Ceti's `unitaryMomentMap n` is a moment map for `-(2π) τ`
(`TauCeti.ComplexProjectiveSpace.isMomentMap_unitaryMomentMap`), and
`fubiniStudyForm n = π (D⁻¹)^* τ`; pulling back along `D⁻¹`
(`TauCeti.SmoothTwoForm.IsMomentMap.mpullback`) and rescaling by `-1/2` shows that
`-μ` is a moment map for `fubiniStudyForm n`, where `μ x = ½ (unitaryMomentMap n (D⁻¹ x) ∘ L)`.
Coadjoint equivariance comes from `TauCeti.ComplexProjectiveSpace.unitaryMomentMap_smul`, the
equivariance of `D⁻¹`, and the compatibility of `L` with the coadjoint actions
(`TauCeti.coadjointRepresentation_comp_unitaryLieAlgebraEquiv`).

## Main results

* `TauCeti.ComplexProjectiveSpace.mfderiv_diffeomorphProjectivization_unitaryAction`: the
  real differential of `diffeomorphProjectivization n ω` sends the generator of `X`
  at the preimage of `[y]` to the image of `X y` under the differential of `mkNonzero ℂ n` at `y`.
* `Projectivization.instContMDiffSMulUnitary`: the unitary group acts smoothly on
  `ℙ ℂ (Fin (n + 1) → ℂ)`.
* `Projectivization.fundamentalVectorField_mk_unitary`: the generator of `ξ` at `[y]` for
  the linear action of `unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)` is the image of
  `L ξ *ᵥ y` under the differential of `mkNonzero ℂ n` at `y`.
* `TauCeti.ComplexProjectiveSpace.mfderiv_diffeomorphProjectivization_symm_fundamentalVectorField`:
  the differential of `D⁻¹` sends that generator to `unitaryAction n (L ξ)`.
* `SymplecticGeometry.unitaryProjectivizationMoment n`: the map `x ↦ ½ (unitaryMomentMap n (D⁻¹ x)
  ∘ L)`, and `SymplecticGeometry.unitaryProjectivizationMoment_smul`, its coadjoint equivariance.
* `SymplecticGeometry.unitaryProjectivizationMoment_mk_apply`: in homogeneous coordinates, its
  component along `ξ` at `[v]` is `Im ⟪v, L ξ v⟫ / (2 ‖v‖²)`, from Tau Ceti's
  `TauCeti.ComplexProjectiveSpace.unitaryMomentMap_mk_apply` at the unit vector `v / ‖v‖`.
* `SymplecticGeometry.isEquivariantMomentMap_neg_unitaryProjectivizationMoment`: its negative is
  a group-level moment map for `fubiniStudyForm n`.

The proof of the first result takes `y = u` on the unit sphere, where the diffeomorphism after
`mk n` is `mkNonzero ℂ n` after the inclusion of the sphere, so that the chain rule applies; a
general `y` is a nonzero multiple of a unit vector, along which
`Projectivization.mfderivMk_smul_smul` transports the result.

## References

* [A. Cannas da Silva, *Lectures on Symplectic Geometry*][CannasdaSilva2001Lectures], Section 27.1
  (the unitary action on complex projective space).
-/

public section

open Metric Matrix Projectivization TauCeti
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

/-- A unit vector of `EuclideanSpace ℂ (Fin (n + 1))`, read as a nonzero vector of `ℂⁿ⁺¹`. -/
private def sphereToPunctured (u : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    puncturedSpace (Fin (n + 1) → ℂ) :=
  ⟨WithLp.ofLp (u : EuclideanSpace ℂ (Fin (n + 1))), mem_puncturedSpace.2
    ((WithLp.ofLp_eq_zero _).not.2 (ne_zero_of_mem_sphere one_ne_zero u))⟩

/-- The case of a unit vector: the generator of `X` at `mk n u` is sent to the image of `X u`
under the derivative of the projection `w ↦ [w]` at `u`. -/
private theorem mfderiv_diffeomorphProjectivization_unitaryAction_mk
    (X : unitaryLieAlgebra (Fin (n + 1))) (u : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (diffeomorphProjectivization n ω) (mk n u)
        (unitaryAction n X (mk n u)) =
      mfderivMk (WithLp.ofLp (u : EuclideanSpace ℂ (Fin (n + 1))))
        ((X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ
          WithLp.ofLp (u : EuclideanSpace ℂ (Fin (n + 1)))) := by
  obtain ⟨v, hv⟩ := exists_mvfderiv_coe_sphere_eq_toEuclideanCLM_of_conjTranspose_eq_neg
    (n := 2 * n + 1) (conjTranspose_coe_unitaryLieAlgebra X) u
  have hcomp : diffeomorphProjectivization n ω ∘ mk n = mkNonzero ℂ n ∘ sphereToPunctured :=
    funext fun u ↦ by
      rw [Function.comp_apply, coe_diffeomorphProjectivization,
        homeomorphProjectivization_mk, Function.comp_apply]
      exact (mkNonzero_apply (sphereToPunctured u)).symm
  have hι : MDifferentiableAt (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin (n + 1) → ℂ) sphereToPunctured u := by
    refine ((TauCeti.ContMDiff.subtypeVal_comp_iff _ _).1 ?_ u).mdifferentiableAt
      (n := 1) one_ne_zero
    exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (n + 1) ↦ ℂ) :
      EuclideanSpace ℂ (Fin (n + 1)) →L[ℝ] Fin (n + 1) → ℂ).contMDiff.comp contMDiff_coe_sphere
  -- The real differentiability of the biholomorphism.
  have hD : MDifferentiable 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (diffeomorphProjectivization n ω) := by
    have := ((diffeomorphProjectivization n ω).restrictScalars' ℝ).mdifferentiable (by simp)
    rwa [Diffeomorph.coe_restrictScalars'] at this
  rw [unitaryAction_apply_mk X u hv]
  refine (mfderiv_comp_apply u (hD _)
    ((contMDiff_mk 1 u).mdifferentiableAt one_ne_zero) v).symm.trans ?_
  rw [hcomp]
  refine (mfderiv_comp_apply u
    ((contMDiff_mkNonzero ℂ n 1 _).mdifferentiableAt one_ne_zero) hι v).trans ?_
  refine (mfderiv_mkNonzero_apply _ _).trans (congrArg _ ?_)
  rw [← TauCeti.Manifold.mfderiv_subtype_val_comp_apply, ← mvfderiv_apply_eq_mfderiv_apply]
  -- `Subtype.val ∘ sphereToPunctured` is, by definition, `WithLp.ofLp` after the inclusion of
  -- the sphere.
  refine ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (n + 1) ↦ ℂ).mvfderiv_comp_apply
    ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → EuclideanSpace ℂ (Fin (n + 1))) u
    v).trans ?_
  rw [hv, PiLp.coe_continuousLinearEquiv, ofLp_toEuclideanCLM]

/-- **The generators of the unitary action, read on `ℙ ℂ (Fin (n + 1) → ℂ)`.** For
`X ∈ 𝔲(n + 1)` and a nonzero vector `y` of `ℂⁿ⁺¹`, the differential, for the real models, of
`diffeomorphProjectivization n ω : CPⁿ ≃ ℙ ℂ (Fin (n + 1) → ℂ)` sends the value of the vector
field `unitaryAction n X` at the point corresponding to the line `[y]` to the image of `X y`
under the differential of the projection `mkNonzero ℂ n` at `y`. -/
theorem mfderiv_diffeomorphProjectivization_unitaryAction (X : unitaryLieAlgebra (Fin (n + 1)))
    (y : puncturedSpace (Fin (n + 1) → ℂ)) :
    mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (diffeomorphProjectivization n ω)
        ((diffeomorphProjectivization n ω).symm (mkNonzero ℂ n y))
        (unitaryAction n X ((diffeomorphProjectivization n ω).symm (mkNonzero ℂ n y))) =
      mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin n → ℂ) (mkNonzero ℂ n) y
        ((X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ (y : Fin (n + 1) → ℂ)) := by
  have hy : (y : Fin (n + 1) → ℂ) ≠ 0 := mem_puncturedSpace.1 y.property
  have hy' : WithLp.toLp 2 (y : Fin (n + 1) → ℂ) ≠ 0 := (WithLp.toLp_eq_zero _).not.2 hy
  set r := ‖WithLp.toLp 2 (y : Fin (n + 1) → ℂ)‖
  have hc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hy')
  -- The unit vector `y / ‖y‖` of `EuclideanSpace ℂ (Fin (n + 1))`, as Tau Ceti's
  -- `homeomorphProjectivization_symm_mk_eq_mk_inv_norm_smul` writes it.
  let u : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
    ⟨(r⁻¹ : ℂ) • WithLp.toLp 2 (y : Fin (n + 1) → ℂ),
      mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hy')⟩
  have hu : WithLp.ofLp (u : EuclideanSpace ℂ (Fin (n + 1))) =
      (r⁻¹ : ℂ) • (y : Fin (n + 1) → ℂ) := by
    simp [u]
  have hp : (diffeomorphProjectivization n ω).symm (mkNonzero ℂ n y) = mk n u := by
    rw [coe_diffeomorphProjectivization_symm, mkNonzero_apply,
      homeomorphProjectivization_symm_mk_eq_mk_inv_norm_smul]
  rw [hp, mfderiv_diffeomorphProjectivization_unitaryAction_mk, mfderiv_mkNonzero_apply, hu,
    mulVec_smul, mfderivMk_smul_smul hy (inv_ne_zero hc)]

end TauCeti.ComplexProjectiveSpace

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

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

/-- **The unitary generators on `CPⁿ` and on `ℙ ℂ (Fin (n + 1) → ℂ)` correspond.** The inverse
of `diffeomorphProjectivization n ω`, differentiated for the real models, sends the fundamental
vector field of `ξ` for the linear action on `ℙ ℂ (Fin (n + 1) → ℂ)` to Tau Ceti's generator
`unitaryAction n` of the skew-Hermitian matrix `unitaryLieAlgebraEquiv (Fin (n + 1)) ξ`. -/
theorem mfderiv_diffeomorphProjectivization_symm_fundamentalVectorField (ξ : 𝔤[n])
    (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (diffeomorphProjectivization n ω).symm x
        (fundamentalVectorField 𝓘(ℝ, Fin n → ℂ) ξ x) =
      unitaryAction n (unitaryLieAlgebraEquiv (Fin (n + 1)) ξ)
        ((diffeomorphProjectivization n ω).symm x) := by
  induction x using Projectivization.ind with
  | h y hy =>
    set y' : puncturedSpace (Fin (n + 1) → ℂ) := ⟨y, mem_puncturedSpace.2 hy⟩
    have hx : Projectivization.mk ℂ y hy = mkNonzero ℂ n y' := (mkNonzero_apply y').symm
    rw [fundamentalVectorField_mk_unitary,
      ← mfderiv_diffeomorphProjectivization_unitaryAction,
      hx]
    -- The differential of `D⁻¹` undoes that of `D`.
    set p := (diffeomorphProjectivization n ω).symm (mkNonzero ℂ n y')
    set D := (diffeomorphProjectivization n ω).restrictScalars' ℝ
    have hD := D.mfderiv_symm_apply_mfderiv_apply (by simp) p
      (unitaryAction n (unitaryLieAlgebraEquiv (Fin (n + 1)) ξ) p)
    have hp : D p = mkNonzero ℂ n y' := by simp [D, p]
    rwa [hp, Diffeomorph.restrictScalars'_symm, Diffeomorph.coe_restrictScalars',
      Diffeomorph.coe_restrictScalars'] at hD

end TauCeti.ComplexProjectiveSpace

namespace SymplecticGeometry

variable (n : ℕ)

/-- **The moment map of the unitary group on `ℙ ℂ (Fin (n + 1) → ℂ)`.** The line `x` goes to half
of Tau Ceti's `unitaryMomentMap n` at the corresponding point of `CPⁿ`, read on the Lie algebra of
`unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)` through `unitaryLieAlgebraEquiv`. Its negative is a
group-level moment map for `fubiniStudyForm n`
(`SymplecticGeometry.isEquivariantMomentMap_neg_unitaryProjectivizationMoment`). -/
noncomputable def unitaryProjectivizationMoment (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    Module.Dual ℝ 𝔤[n] :=
  (2⁻¹ : ℝ) • (ComplexProjectiveSpace.unitaryMomentMap n
    ((ComplexProjectiveSpace.diffeomorphProjectivization n ω).symm x)).comp
      (unitaryLieAlgebraEquiv (Fin (n + 1)) : 𝔤[n] ≃ₗ⁅ℝ⁆ unitaryLieAlgebra (Fin (n + 1))
        ).toLinearEquiv.toLinearMap

theorem unitaryProjectivizationMoment_def (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    unitaryProjectivizationMoment n x =
      (2⁻¹ : ℝ) • (ComplexProjectiveSpace.unitaryMomentMap n
        ((ComplexProjectiveSpace.diffeomorphProjectivization n ω).symm x)).comp
          (unitaryLieAlgebraEquiv (Fin (n + 1)) : 𝔤[n] ≃ₗ⁅ℝ⁆ unitaryLieAlgebra (Fin (n + 1))
        ).toLinearEquiv.toLinearMap :=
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
  rw [unitaryProjectivizationMoment_def, LinearMap.smul_apply, LinearMap.comp_apply,
    ComplexProjectiveSpace.coe_diffeomorphProjectivization_symm,
    ComplexProjectiveSpace.homeomorphProjectivization_symm_mk_eq_mk_inv_norm_smul,
    ComplexProjectiveSpace.unitaryMomentMap_mk_apply]
  simp only [LinearEquiv.coe_coe, LieEquiv.coe_toLinearEquiv, map_smul, toEuclideanCLM_toLp,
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
    ComplexProjectiveSpace.homeomorphProjectivization_symm_smul,
    ComplexProjectiveSpace.unitaryMomentMap_smul, map_smul,
    coadjointRepresentation_comp_unitaryLieAlgebraEquiv]

variable (n) in
/-- **The unitary group acts on `ℙ ℂ (Fin (n + 1) → ℂ)` with a group-level moment map.** For the
linear action of `unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)` on `ℙ ℂ (Fin (n + 1) → ℂ)` and the
Fubini–Study form `fubiniStudyForm n`, the map `x ↦ -unitaryProjectivizationMoment n x` is a
coadjoint-equivariant moment map: `d⟨-μ, ξ⟩ = ι_{ξ_M} ω_FS`. -/
theorem isEquivariantMomentMap_neg_unitaryProjectivizationMoment :
    (fubiniStudyForm n).IsEquivariantMomentMap fun x ↦ -unitaryProjectivizationMoment n x where
  toIsMomentMap := by
    -- Tau Ceti's moment map for `-(2π) τ`, read on `𝔤[n]` and pulled back along `D⁻¹`, is a
    -- moment map for `-2 ω_FS`, since `ω_FS = π (D⁻¹)^* τ`; rescale by `-1/2`.
    have h := (((ComplexProjectiveSpace.isMomentMap_unitaryMomentMap (n := n)).comp
      (unitaryLieAlgebraEquiv (Fin (n + 1)) :
        𝔤[n] ≃ₗ⁅ℝ⁆ unitaryLieAlgebra (Fin (n + 1))).toLieHom).mpullback
      (a' := InfinitesimalAction.fundamental
        (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) _ 𝓘(ℝ, Fin n → ℂ) _)
      (((ComplexProjectiveSpace.diffeomorphProjectivization n ω).symm.restrictScalars'
        ℝ).contMDiff.of_le le_top)
      fun ξ x ↦ by
        rw [InfinitesimalAction.fundamental_apply, InfinitesimalAction.comp_apply,
          Diffeomorph.coe_restrictScalars',
        ComplexProjectiveSpace.mfderiv_diffeomorphProjectivization_symm_fundamentalVectorField,
          LieEquiv.coe_toLieHom]).const_smul (-2⁻¹)
    rw [SmoothForm.mpullback_smul, smul_smul,
      show (-2⁻¹ : ℝ) * -(2 * Real.pi) = Real.pi by ring, ← fubiniStudyForm_def] at h
    convert h using 2 with x
    ext ξ
    simp [unitaryProjectivizationMoment_def]
  apply_smul g x := by
    rw [unitaryProjectivizationMoment_smul, map_neg]

end SymplecticGeometry

end
