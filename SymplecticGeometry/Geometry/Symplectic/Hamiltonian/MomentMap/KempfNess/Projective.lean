/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.KempfNess.Function
public import SymplecticGeometry.Geometry.Manifold.Projectivization.Action
public import SymplecticGeometry.Geometry.Manifold.Projectivization.FubiniStudy.Kahler
public import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.ComplexProjectiveSpace
import SymplecticGeometry.Geometry.Lie.Exponential.Units
public import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.HilbertMumford
import SymplecticGeometry.Algebra.Lie.Unitary
import SymplecticGeometry.Analysis.InnerProductSpace.PiL2
import SymplecticGeometry.Analysis.Matrix.HermitianExp
import SymplecticGeometry.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Eigenspace.Anticommute
import SymplecticGeometry.Geometry.Lie.GroupLieAlgebraLieHom
import SymplecticGeometry.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import SymplecticGeometry.Geometry.Manifold.GroupAction.LogNorm
import SymplecticGeometry.Geometry.Manifold.Projectivization.Pseudoholomorphic
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.KempfNess.Stability
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
import TauCeti.Analysis.Matrix.EuclideanLin
import SymplecticGeometry.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Restrict
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CompatibleMetric
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary

/-!
# Complexified linear actions on complex projective space

Let `C : LieComplexification I G IC Gc` be a complexification, and let `G` and `Gc` act
`ℂ`-linearly on `V = ℂⁿ⁺¹`, so that both act on `ℙ ℂ V` by `g • [v] = [g • v]`
(`Projectivization.smul_mk`). This file shows that if the action of `Gc` on `V` is smooth and a
complexified action of that of `G` for multiplication by `i`, then so is the induced action on
`ℂPⁿ = ℙ ℂ V`, for its complex structure `J`. For an action through a representation
`ρ : Gc →* GL(n + 1, ℂ)` and `G` acting through `ρ ∘ C.toHom`, the first condition of a
complexified action on `V` holds by definition, and since the generator `X_Z v` is `dρ₁(Z) v`
(`TauCeti.fundamentalVectorField_eq_mfderiv_apply`), the second is the identity
`dρ₁ (C.cplx Z) = i • dρ₁ Z` on the directions `Z = C.lieMap ξ`. The library's Fubini–Study form
is invariant under the elements that act by unitary matrices, and `J` under every element
(`TauCeti.isPseudoholomorphic_const_smul`, which applies by Tau Ceti's
`Projectivization.instContMDiffConstSMul`).

## Main results

* `SymplecticGeometry.mpullback_smul_fubiniStudyForm`: the pull-back of the Fubini–Study form
  `SymplecticGeometry.fubiniStudyForm n` along `[v] ↦ [g • v]`, for `g` acting on `ℂⁿ⁺¹` by a
  unitary matrix, is the Fubini–Study form. This is
  `SymplecticGeometry.mpullback_unitary_fubiniStudyForm`, since `g • ·` is Tau Ceti's
  `Projectivization.mapDiffeomorph` of that matrix.
* `SymplecticGeometry.isComplexifiedAction_projectivization`: the complexified action. The
  fundamental vector field of `ζ` at `[y]` is the image of `X_ζ y` under the differential of the
  projection `Projectivization.mkNonzero` (`Projectivization.fundamentalVectorField_mk`), and
  that differential carries multiplication by `i` to `J`
  (`Projectivization.mfderiv_mkNonzero_I_smul`), as in the proof of
  `SymplecticGeometry.isComplexifiedAction_circle`.
* `SymplecticGeometry.isComplexifiedAction_of_smul_eq_mulVec`: if `Gc` acts on `ℂⁿ⁺¹` through a
  smooth representation `ρ` with `dρ (C.cplx Z) = i • dρ Z`, and `G` through `ρ ∘ C.toHom`, the
  action of `Gc` on `ℂⁿ⁺¹` is a complexified action for multiplication by `i`. The generator of
  `Z` at `w` is `dρ Z *ᵥ w` (`SymplecticGeometry.fundamentalVectorField_eq_mfderiv_mulVec`, the
  chain rule for the orbit map `g ↦ ρ g *ᵥ w`, as in
  `TauCeti.Lie.fundamentalVectorField_unitarySubgroup`), so the identity on `dρ` gives
  `X_{iZ} = i X_Z`.
* `SymplecticGeometry.projectivizationMoment I φ`: for `G` acting on `ℂⁿ⁺¹` through a
  homomorphism `φ` into the matrix unitary Lie group `unitarySubgroup (GL (Fin (n + 1)) ℂ)`, the
  map `x ↦ μ x ∘ dφ`, where `μ = SymplecticGeometry.unitaryProjectivizationMoment n` is half of
  Tau Ceti's `TauCeti.ComplexProjectiveSpace.unitaryMomentMap` read on `ℙ ℂ (Fin (n + 1) → ℂ)`,
  and `dφ` is the differential of `φ` at the identity. For a representation
  `ρ : Gc →* GL(n + 1, ℂ)` that is unitary on `G`, `φ` is `ρ ∘ C.toHom` with its values
  restricted to the unitary group. In homogeneous coordinates its component along `ξ` at `[v]` is
  `Im ⟪v, dφ ξ v⟫ / (2 ‖v‖²)` (`SymplecticGeometry.projectivizationMoment_mk_apply`).
* `SymplecticGeometry.isEquivariantMomentMap_neg_projectivizationMoment`: if `φ` is
  differentiable at the identity, `x ↦ -projectivizationMoment I φ x` is a coadjoint-equivariant
  moment map for `fubiniStudyForm n`, so `projectivizationMoment I φ` is a moment map with the
  sign convention of the stability theory. It is not derived again: it is the restriction of
  `SymplecticGeometry.isEquivariantMomentMap_neg_unitaryProjectivizationMoment` along `φ`, by
  Tau Ceti's `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.comp_monoidHom`.
* `SymplecticGeometry.coe_apply_expI_smul`: for a smooth representation `ρ : Gc → GL(n + 1, ℂ)`
  that restricts to `φ` on `G` and whose derivative `dρ` at `1` is complex, `ρ (C.expI (t • ξ))`
  is the matrix exponential of `t • (i • X)`, with `X` the skew-Hermitian matrix of `dφ ξ`, as in
  `projectivizationMoment_mk_apply`. The exponential `C.expI` goes to the exponential of
  `GL(n + 1, ℂ)` at `dρ` (`ContMDiffMonoidMorphism.coe_map_mulInvariantExp`), the identity
  `dρ (C.cplx Z) = i • dρ Z` takes out the factor `i`, and `dρ (C.lieMap ξ) = X` by the chain
  rule (`SymplecticGeometry.mfderiv_coe_apply_lieMap`), since `φ` is smooth into the unitary
  group (`SymplecticGeometry.contMDiff_unitarySubgroup_of_coe_eq`, by
  `TauCeti.Lie.contMDiff_unitarySubgroup_iff`), with derivative read as a matrix by
  `TauCeti.Lie.mfderiv_coe_eq_matrixUnitaryLieAlgebraEquiv`.
* `SymplecticGeometry.projectivizationMoment_mk_apply_eq_rayleighQuotient`: the same component is
  `-1/2` times the Rayleigh quotient at `v` of the Hermitian matrix `i • X`.
* `SymplecticGeometry.momentWeight_projectivizationMoment_mk`: if `Gc` acts on `ℂⁿ⁺¹` through
  `ρ`, the moment weight of `[v]` along `ξ` is `-a / 2`, where `a` is the largest eigenvalue of
  `A = i • X` on which `v` has a nonzero coordinate. The curve `C.expI (t • ξ) • v` is
  `exp (t • A) v` by `coe_apply_expI_smul`, the Rayleigh quotient of `A` along it tends to `a`
  (`Matrix.IsHermitian.tendsto_rayleighQuotient_toEuclideanLin_exp_smul_sup'`), and the moment
  weight is a `limUnder`, so `Filter.Tendsto.limUnder_eq` gives it.
* `SymplecticGeometry.tendsto_smul_zero_of_momentWeight_pos`: if the moment weight of `[v]` along
  `ξ` is positive, then `v` lies in the sum of the eigenspaces of `-i • X` for positive
  eigenvalues, and `ρ (C.expI (t • ξ)) v` tends to `0` with antitone norm as `t → ∞`. By the
  previous item every eigenvalue of `A` on which `v` has a nonzero coordinate is negative, and
  `Matrix.IsHermitian.antitone_norm_toEuclideanLin_exp_smul`,
  `Matrix.IsHermitian.tendsto_toEuclideanLin_exp_smul_zero`,
  `Matrix.IsHermitian.mem_iSup_eigenspace`
  and Tau Ceti's `Module.End.genEigenspace_neg` conclude. The sign is always the same: the decay
  is along `ξ` itself.
* `SymplecticGeometry.fundamentalVectorField_eq_mulVec_re_add_I_smul_mulVec_im`: for a
  complexified action of `Gc` on `ℂⁿ⁺¹` extending that of `G` through `φ`, the generator of
  `Z` at `w` is `A w + i B w`, with `A` and `B` the skew-Hermitian matrices of `dφ (C.re Z)`
  and `dφ (C.im Z)`
  (`SymplecticGeometry.IsComplexifiedAction.fundamentalVectorField_eq_re_add_im`).
* `SymplecticGeometry.kempfNessFunction_projectivization_mk`: for the complexified action of
  `Gc` on `ℂⁿ⁺¹` and `φ` differentiable at `1` with `g • v = φ g • v`, the Kempf–Ness function
  of `[v]` for `projectivizationMoment I φ` is `g ↦ (log ‖g⁻¹ • v‖² - log ‖v‖²) / 4`. By
  `SymplecticGeometry.eq_kempfNessFunction_of_mfderiv_eq`, for the metric `σ(·, J ·)` of the
  compatible pair (`SymplecticGeometry.compatible_fubiniStudyForm` and Tau Ceti's
  `TauCeti.SmoothTwoForm.Compatible.inner_eq_eval₂`), it is enough to compare differentials.
  That of the right side is `SymplecticGeometry.mfderiv_log_norm_sq_inv_smul_apply`. In the
  generator `A w + i B w` of `Z`, `re ⟪w, A w⟫ = 0` (Tau Ceti's
  `Matrix.re_inner_toEuclideanCLM_self_eq_zero_of_conjTranspose_eq_neg`), so only `Im ⟪w, B w⟫`
  is left, which `SymplecticGeometry.projectivizationMoment_mk_apply` reads as the moment of
  `[w]` along `C.im Z`.
* `SymplecticGeometry.not_isSemistable_projectivization_mk`: for `G` compact, if `0` lies in the
  closure of the `Gc`-orbit of `v ≠ 0` in `ℂⁿ⁺¹`, then `[v]` is not semistable. By
  `SymplecticGeometry.isSemistable_iff_bddBelow_kempfNessFunction`, for the Fubini–Study form,
  the metric of the compatible pair and an `Ad`-invariant inner product on the Lie algebra of `G`
  (`TauCeti.Lie.exists_isSymm_posDef_isInvariantForm_adjointRepresentation`), it is
  enough that the Kempf–Ness function is unbounded below, and by
  `SymplecticGeometry.kempfNessFunction_projectivization_mk` its value at `g⁻¹` is
  `(log ‖g • v‖² - log ‖v‖²) / 4`, which is as negative as we like for `g • v` near `0`.
* `SymplecticGeometry.exists_mem_nonzeroPeriods_tendsto_smul_zero`: for `G` compact and
  connected and `Gc` acting through `ρ`, if `0` lies in the closure of the `Gc`-orbit of `v ≠ 0`,
  then along some nonzero period `λ` the vectors `ρ (C.expI (t • λ)) v` decrease in norm to `0`.
  By the previous item `[v]` is not semistable, so
  `SymplecticGeometry.exists_momentWeight_pos_of_not_isSemistable` gives a period of positive
  moment weight, and `tendsto_smul_zero_of_momentWeight_pos` concludes. The differentiability
  of `φ` (`SymplecticGeometry.contMDiff_unitarySubgroup_of_coe_eq`) and the action of `G` through
  `φ` follow from the hypotheses on `ρ`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §5.7.
* [V. Georgoulas, J. W. Robbin, D. A. Salamon, *The moment-weight inequality and the
  Hilbert–Mumford criterion*][GeorgoulasRobbinSalamon2021], Lemma 8.4, Theorem 8.5 and
  Theorem 12.4.
* [A. Cannas da Silva, *Lectures on Symplectic Geometry*][CannasdaSilva2001Lectures], Section 27.1
  (the unitary action on complex projective space and its moment map).
-/

public section

open Matrix TauCeti Projectivization SmoothAlmostComplexStructure
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace SymplecticGeometry

variable {n : ℕ}

/-- **Unitary symmetries of the Fubini–Study form.** If `g` acts on `ℂⁿ⁺¹` by the unitary matrix
`U`, the pull-back of the Fubini–Study form along `[v] ↦ [g • v]` is the Fubini–Study form. -/
theorem mpullback_smul_fubiniStudyForm {K : Type*} [Group K]
    [DistribMulAction K (Fin (n + 1) → ℂ)] [SMulCommClass K ℂ (Fin (n + 1) → ℂ)] (g : K)
    (U : unitaryGroup (Fin (n + 1)) ℂ)
    (hU : ∀ v : Fin (n + 1) → ℂ, g • v = (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ v) :
    SmoothForm.mpullback (fun x : ℙ ℂ (Fin (n + 1) → ℂ) ↦ g • x) (contMDiff_const_smul g)
      (fubiniStudyForm n) = fubiniStudyForm n := by
  have h : (fun x : ℙ ℂ (Fin (n + 1) → ℂ) ↦ g • x) =
      ⇑(mapDiffeomorph (UnitaryGroup.toLinearEquiv U) ∞) := by
    funext x
    induction x using ind with
    | h v hv => simp [smul_mk, map_mk, UnitaryGroup.toLinearEquiv, hU]
  simp only [h]
  exact mpullback_unitary_fubiniStudyForm U

section Moment

open TauCeti.Lie
open scoped Matrix.Norms.Operator TauCeti.Lie.MatrixUnitary InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- **The moment map of a unitary representation on `ℂPⁿ`.** For a homomorphism
`φ : G →* U(n + 1)` into the matrix unitary Lie group, the line `x` goes to the moment
`SymplecticGeometry.unitaryProjectivizationMoment n x` of the unitary group, read on the Lie
algebra of `G` through the differential `dφ` of `φ` at the identity. Its negative is a group-level
moment map for `fubiniStudyForm n` when `G` acts on `ℂⁿ⁺¹` through `φ`
(`SymplecticGeometry.isEquivariantMomentMap_neg_projectivizationMoment`). -/
noncomputable def projectivizationMoment (φ : G →* unitarySubgroup (GL (Fin (n + 1)) ℂ))
    (x : ℙ ℂ (Fin (n + 1) → ℂ)) : Module.Dual ℝ (GroupLieAlgebra I G) :=
  (unitaryProjectivizationMoment n x).comp
    (φ.groupLieAlgebraMap I 𝓘(ℝ, 𝔨[Fin (n + 1)])).toLinearMap

theorem projectivizationMoment_def (φ : G →* unitarySubgroup (GL (Fin (n + 1)) ℂ))
    (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    projectivizationMoment I φ x =
      (unitaryProjectivizationMoment n x).comp
        (φ.groupLieAlgebraMap I 𝓘(ℝ, 𝔨[Fin (n + 1)])).toLinearMap :=
  (rfl)

/-- The component of `projectivizationMoment I φ x` along `ξ` is that of the moment of the unitary
group along `dφ ξ`. -/
theorem projectivizationMoment_apply (φ : G →* unitarySubgroup (GL (Fin (n + 1)) ℂ))
    (x : ℙ ℂ (Fin (n + 1) → ℂ)) (ξ : GroupLieAlgebra I G) :
    projectivizationMoment I φ x ξ =
      unitaryProjectivizationMoment n x (φ.groupLieAlgebraMap I 𝓘(ℝ, 𝔨[Fin (n + 1)]) ξ) :=
  (rfl)

/-- **The moment map in homogeneous coordinates.** For a nonzero vector `v` of `ℂⁿ⁺¹`, the
component of `projectivizationMoment I φ [v]` along `ξ` is `Im ⟪v, X v⟫ / (2 ‖v‖²)`, for the
Hermitian inner product and norm of `EuclideanSpace ℂ (Fin (n + 1))`, where `X` is the
skew-Hermitian matrix of `dφ ξ` (through `matrixUnitaryLieAlgebraEquiv`). -/
theorem projectivizationMoment_mk_apply (φ : G →* unitarySubgroup (GL (Fin (n + 1)) ℂ))
    (ξ : GroupLieAlgebra I G) {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) :
    projectivizationMoment I φ (mk ℂ v hv) ξ =
      (⟪WithLp.toLp 2 v, WithLp.toLp 2
        ((matrixUnitaryLieAlgebraEquiv (φ.groupLieAlgebraMap I 𝓘(ℝ, 𝔨[Fin (n + 1)]) ξ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ v)⟫_ℂ).im / (2 * ‖WithLp.toLp 2 v‖ ^ 2) := by
  rw [projectivizationMoment_apply, unitaryProjectivizationMoment_mk_apply]

/-- **The moment map as a Rayleigh quotient.** For a nonzero vector `v` of `ℂⁿ⁺¹`, the component
of `projectivizationMoment I φ [v]` along `ξ` is `-1/2` times the Rayleigh quotient at `v` of
`i • X`, for the Hermitian inner product of `EuclideanSpace ℂ (Fin (n + 1))`, where `X` is the
skew-Hermitian matrix of `dφ ξ` (through `matrixUnitaryLieAlgebraEquiv`). -/
theorem projectivizationMoment_mk_apply_eq_rayleighQuotient
    (φ : G →* unitarySubgroup (GL (Fin (n + 1)) ℂ)) (ξ : GroupLieAlgebra I G)
    {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) :
    projectivizationMoment I φ (mk ℂ v hv) ξ =
      -(1 / 2) * (toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) (Complex.I •
        (matrixUnitaryLieAlgebraEquiv (φ.groupLieAlgebraMap I 𝓘(ℝ, 𝔨[Fin (n + 1)]) ξ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))).rayleighQuotient (WithLp.toLp 2 v) := by
  rw [projectivizationMoment_mk_apply, ContinuousLinearMap.rayleighQuotient,
    ContinuousLinearMap.reApplyInnerSelf_apply, toEuclideanCLM_apply, map_smul,
    LinearMap.smul_apply, toLpLin_toLp, toLin'_apply, inner_smul_left, ← inner_conj_symm]
  simp only [Complex.conj_I, RCLike.re_to_complex, Complex.mul_re, Complex.neg_re,
    Complex.I_re, Complex.neg_im, Complex.I_im, Complex.conj_im]
  ring

variable {I} [CompleteSpace E] [LieGroup I ∞ G]
  [DistribMulAction G (Fin (n + 1) → ℂ)] [SMulCommClass G ℂ (Fin (n + 1) → ℂ)]
  [ContMDiffSMul I 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ G (Fin (n + 1) → ℂ)]

/-- **The moment map of a unitary representation on `ℂPⁿ`.** Let `G` act on `ℂⁿ⁺¹` smoothly
through a homomorphism `φ : G →* U(n + 1)` that is differentiable at the identity. Then
`x ↦ -projectivizationMoment I φ x` is a coadjoint-equivariant moment map for the induced action on
`ℂPⁿ` and the Fubini–Study form `fubiniStudyForm n`. -/
theorem isEquivariantMomentMap_neg_projectivizationMoment
    (φ : G →* unitarySubgroup (GL (Fin (n + 1)) ℂ))
    (hφ : MDifferentiableAt I 𝓘(ℝ, 𝔨[Fin (n + 1)]) (⇑φ) 1)
    (hsmul : ∀ (g : G) (v : Fin (n + 1) → ℂ), g • v = φ g • v) :
    (fubiniStudyForm n).IsEquivariantMomentMap fun x ↦ -projectivizationMoment I φ x := by
  have h := (isEquivariantMomentMap_neg_unitaryProjectivizationMoment n).comp_monoidHom φ hφ
    fun g x ↦ by
      induction x using ind with
      | h v hv => simp only [Subgroup.smul_def, smul_mk, hsmul]
  simpa only [projectivizationMoment_def, LinearMap.neg_comp] using h

end Moment

section Exponential

open TauCeti.Lie
open scoped Matrix.Norms.Operator TauCeti.Lie.MatrixUnitary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EC : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [CompleteSpace EC]
  {HC : Type*} [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC}
  {Gc : Type*} [TopologicalSpace Gc] [ChartedSpace HC Gc] [Group Gc] [LieGroup IC ∞ Gc]
  [T2Space Gc] [BoundarylessManifold IC Gc]

/-- **The restriction of a smooth representation to the compact form is smooth.** Let
`ρ : Gc → GL(n + 1, ℂ)` be a smooth homomorphism whose restriction to `G` along `C.toHom` is
`φ : G →* U(n + 1)`. Then `φ` is smooth into the unitary group. -/
theorem contMDiff_unitarySubgroup_of_coe_eq (C : LieComplexification I G IC Gc)
    (ρ : ContMDiffMonoidMorphism IC 𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ∞ Gc
      (GL (Fin (n + 1)) ℂ))
    (φ : G →* unitarySubgroup (GL (Fin (n + 1)) ℂ))
    (hφ : ∀ g, (φ g : GL (Fin (n + 1)) ℂ) = ρ (C.toHom g)) :
    ContMDiff I 𝓘(ℝ, 𝔨[Fin (n + 1)]) ∞ φ :=
  contMDiff_unitarySubgroup_iff.2 <| (ρ.contMDiff_toFun.comp C.toHom.contMDiff_toFun).congr
    fun g ↦ by simp [hφ]

/-- **The derivative of a representation on the compact directions.** Let
`ρ : Gc → GL(n + 1, ℂ)` be a smooth homomorphism whose restriction to `G` along `C.toHom` is
`φ : G →* U(n + 1)`. For `ξ` in the Lie algebra of `G`, the derivative at `1` of
`g ↦ (ρ g : Matrix _ _ ℂ)` at `C.lieMap ξ` is the skew-Hermitian matrix of `dφ ξ`
(through `matrixUnitaryLieAlgebraEquiv`). -/
theorem mfderiv_coe_apply_lieMap (C : LieComplexification I G IC Gc)
    (ρ : ContMDiffMonoidMorphism IC 𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ∞ Gc
      (GL (Fin (n + 1)) ℂ))
    (φ : G →* unitarySubgroup (GL (Fin (n + 1)) ℂ))
    (hφ : ∀ g, (φ g : GL (Fin (n + 1)) ℂ) = ρ (C.toHom g)) (ξ : GroupLieAlgebra I G) :
    mfderiv IC 𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
        (fun g ↦ (ρ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) 1 (C.lieMap ξ) =
      (matrixUnitaryLieAlgebraEquiv (φ.groupLieAlgebraMap I 𝓘(ℝ, 𝔨[Fin (n + 1)]) ξ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  have hφd : MDifferentiableAt I 𝓘(ℝ, 𝔨[Fin (n + 1)]) φ 1 :=
    (contMDiff_unitarySubgroup_of_coe_eq C ρ φ hφ).mdifferentiableAt (by simp)
  have htoHom : MDifferentiableAt I IC C.toHom 1 :=
    C.toHom.contMDiff_toFun.mdifferentiableAt (by simp)
  have hcomp : (fun g ↦ (ρ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) ∘ C.toHom =
      fun g ↦ ((φ g : GL (Fin (n + 1)) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :=
    funext fun g ↦ by simp [hφ]
  rw [C.lieMap_apply, ← mfderiv_comp_apply_of_eq 1 (ρ.mdifferentiableAt_val (by simp)) htoHom
    (map_one C.toHom) ξ, hcomp, mfderiv_coe_eq_matrixUnitaryLieAlgebraEquiv φ hφd]

variable [FiniteDimensional ℝ E]

/-- **A complexified representation along `C.expI` is a matrix exponential.** Let
`ρ : Gc → GL(n + 1, ℂ)` be a smooth homomorphism whose restriction to `G` along `C.toHom` is
`φ : G →* U(n + 1)`, and whose derivative `dρ` at `1`, the derivative of `g ↦ (ρ g : Matrix _ _ ℂ)`,
is complex: `dρ (C.cplx Z) = i • dρ Z`. Then for `ξ` in the Lie algebra of `G` and `t : ℝ`,
`ρ (C.expI (t • ξ))` is the exponential of `t • (i • X)`, where `X` is the skew-Hermitian matrix of
`dφ ξ` (through `matrixUnitaryLieAlgebraEquiv`); so it is the exponential of `-t` times the
Hermitian matrix `-i • X`. -/
theorem coe_apply_expI_smul (C : LieComplexification I G IC Gc)
    (ρ : ContMDiffMonoidMorphism IC 𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ∞ Gc
      (GL (Fin (n + 1)) ℂ))
    (φ : G →* unitarySubgroup (GL (Fin (n + 1)) ℂ))
    (hφ : ∀ g, (φ g : GL (Fin (n + 1)) ℂ) = ρ (C.toHom g))
    (hρ : ∀ Z : GroupLieAlgebra IC Gc,
      mfderiv IC 𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
          (fun g ↦ (ρ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) 1 (C.cplx Z) =
        Complex.I • (show Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ from
          mfderiv IC 𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
            (fun g ↦ (ρ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) 1 Z))
    (ξ : GroupLieAlgebra I G) (t : ℝ) :
    ((ρ (C.expI (t • ξ)) : GL (Fin (n + 1)) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
      NormedSpace.exp (t • (Complex.I •
        (matrixUnitaryLieAlgebraEquiv (φ.groupLieAlgebraMap I 𝓘(ℝ, 𝔨[Fin (n + 1)]) ξ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))) := by
  have := C.finiteDimensional
  rw [C.expI_smul, ρ.coe_map_mulInvariantExp, map_smul, hρ, mfderiv_coe_apply_lieMap C ρ φ hφ]
  -- The two sides differ only by the `show` of `hρ`, which reads a tangent vector of
  -- `GL (Fin (n + 1)) ℂ` as a matrix.
  rfl

end Exponential

section Weight

open TauCeti.Lie Filter
open scoped Matrix.Norms.Operator TauCeti.Lie.MatrixUnitary InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EC : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [CompleteSpace EC]
  {HC : Type*} [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC}
  {Gc : Type*} [TopologicalSpace Gc] [ChartedSpace HC Gc] [Group Gc] [LieGroup IC ∞ Gc]
  [T2Space Gc] [BoundarylessManifold IC Gc]
  [DistribMulAction Gc (Fin (n + 1) → ℂ)] [SMulCommClass Gc ℂ (Fin (n + 1) → ℂ)]

/-- **The moment weight on `ℂPⁿ`.** In the setting of `coe_apply_expI_smul`, let `Gc` act on
`ℂⁿ⁺¹` through `ρ`, and let `X` be the skew-Hermitian matrix of `dφ ξ`. For a nonzero vector `v`,
the moment weight of `[v]` along `ξ` for `projectivizationMoment I φ` is `-1/2` times the largest
eigenvalue `hA.eigenvalues i` of the Hermitian matrix `i • X` with `v_i ≠ 0`, `v_i` the
coordinates of `v` in the eigenvector basis. -/
theorem momentWeight_projectivizationMoment_mk (C : LieComplexification I G IC Gc)
    (ρ : ContMDiffMonoidMorphism IC 𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ∞ Gc
      (GL (Fin (n + 1)) ℂ))
    (φ : G →* unitarySubgroup (GL (Fin (n + 1)) ℂ))
    (hφ : ∀ g, (φ g : GL (Fin (n + 1)) ℂ) = ρ (C.toHom g))
    (hρ : ∀ Z : GroupLieAlgebra IC Gc,
      mfderiv IC 𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
          (fun g ↦ (ρ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) 1 (C.cplx Z) =
        Complex.I • (show Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ from
          mfderiv IC 𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
            (fun g ↦ (ρ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) 1 Z))
    (hsmul : ∀ (g : Gc) (v : Fin (n + 1) → ℂ),
      g • v = (ρ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ v)
    (ξ : GroupLieAlgebra I G) {v : Fin (n + 1) → ℂ} (hv : v ≠ 0)
    (hA : (Complex.I •
      (matrixUnitaryLieAlgebraEquiv (φ.groupLieAlgebraMap I 𝓘(ℝ, 𝔨[Fin (n + 1)]) ξ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)).IsHermitian)
    (hs : {i | hA.eigenvectorBasis.repr (WithLp.toLp 2 v) i ≠ 0}.toFinset.Nonempty) :
    momentWeight C (projectivizationMoment I φ) (mk ℂ v hv) ξ =
      -(1 / 2) * {i | hA.eigenvectorBasis.repr (WithLp.toLp 2 v) i ≠ 0}.toFinset.sup' hs
        hA.eigenvalues := by
  rw [momentWeight_def]
  refine Tendsto.limUnder_eq <|
    ((hA.tendsto_rayleighQuotient_toEuclideanLin_exp_smul_sup' hs).const_mul (-(1 / 2))).congr
      fun t ↦ ?_
  rw [smul_mk, projectivizationMoment_mk_apply_eq_rayleighQuotient, hsmul,
    coe_apply_expI_smul C ρ φ hφ hρ ξ t, toLpLin_toLp, toLin'_apply]
  -- The sides agree only up to unfolding: the limit of the Rayleigh quotient is stated over a
  -- general `RCLike` field.
  congr 1

/-- **A positive moment weight on `ℂPⁿ`.** In the setting of `coe_apply_expI_smul`, let `Gc`
act on `ℂⁿ⁺¹` through `ρ`, and let `X` be the skew-Hermitian matrix of `dφ ξ`, so that
`ρ (C.expI (t • ξ))` is the exponential of `-t` times the Hermitian matrix `-i • X`. If the
moment weight of `[v]` along `ξ` for `projectivizationMoment I φ` is positive, then `v` lies in
the sum of the eigenspaces of `-i • X` for positive eigenvalues, and `ρ (C.expI (t • ξ)) v`
is antitone in the Hermitian norm and tends to `0` as `t → ∞`. -/
theorem tendsto_smul_zero_of_momentWeight_pos (C : LieComplexification I G IC Gc)
    (ρ : ContMDiffMonoidMorphism IC 𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ∞ Gc
      (GL (Fin (n + 1)) ℂ))
    (φ : G →* unitarySubgroup (GL (Fin (n + 1)) ℂ))
    (hφ : ∀ g, (φ g : GL (Fin (n + 1)) ℂ) = ρ (C.toHom g))
    (hρ : ∀ Z : GroupLieAlgebra IC Gc,
      mfderiv IC 𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
          (fun g ↦ (ρ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) 1 (C.cplx Z) =
        Complex.I • (show Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ from
          mfderiv IC 𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
            (fun g ↦ (ρ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) 1 Z))
    (hsmul : ∀ (g : Gc) (v : Fin (n + 1) → ℂ),
      g • v = (ρ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ v)
    (ξ : GroupLieAlgebra I G) {v : Fin (n + 1) → ℂ} (hv : v ≠ 0)
    (hpos : 0 < momentWeight C (projectivizationMoment I φ) (mk ℂ v hv) ξ) :
    WithLp.toLp 2 v ∈ ⨆ μ ∈ Set.Ioi (0 : ℝ), Module.End.eigenspace (toEuclideanLin (-Complex.I •
        (matrixUnitaryLieAlgebraEquiv (φ.groupLieAlgebraMap I 𝓘(ℝ, 𝔨[Fin (n + 1)]) ξ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))) (μ : ℂ) ∧
      Antitone (fun t : ℝ ↦ ‖WithLp.toLp 2
        ((ρ (C.expI (t • ξ)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ v)‖) ∧
      Tendsto (fun t : ℝ ↦ (ρ (C.expI (t • ξ)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ v)
        atTop (𝓝 0) := by
  set Y := matrixUnitaryLieAlgebraEquiv (φ.groupLieAlgebraMap I 𝓘(ℝ, 𝔨[Fin (n + 1)]) ξ)
  set X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
  have hA : (Complex.I • X).IsHermitian := isHermitian_I_smul_coe_unitaryLieAlgebra Y
  set x := WithLp.toLp 2 v
  have hs : {i | hA.eigenvectorBasis.repr x i ≠ 0}.toFinset.Nonempty :=
    hA.eigenvectorBasis.toFinset_setOf_repr_ne_zero_nonempty_iff.mpr (by simpa [x] using hv)
  rw [momentWeight_projectivizationMoment_mk C ρ φ hφ hρ hsmul ξ hv hA hs] at hpos
  have hlt (i) (hi : hA.eigenvectorBasis.repr x i ≠ 0) : hA.eigenvalues i < 0 :=
    (Finset.le_sup' (s := {i | hA.eigenvectorBasis.repr x i ≠ 0}.toFinset) hA.eigenvalues
      (by simpa using hi)).trans_lt (by linarith)
  have hcurve (t : ℝ) : WithLp.toLp 2
      ((ρ (C.expI (t • ξ)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ v) =
      toEuclideanLin (NormedSpace.exp (t • (Complex.I • X))) x := by
    rw [coe_apply_expI_smul C ρ φ hφ hρ ξ t, toLpLin_toLp, toLin'_apply]
  refine ⟨?_, fun s t hst ↦ ?_, ?_⟩
  · -- The eigenspaces of `-(i • X)` are those of `i • X` at the negated eigenvalues.
    refine IsConcreteLE.le_iff.mp (iSup₂_le fun μ (hμ : μ ∈ Set.Iio 0) ↦ ?_)
      (hA.mem_iSup_eigenspace (S := Set.Iio 0) hlt)
    rw [neg_smul, map_neg]
    refine le_iSup₂_of_le (-μ) (Set.mem_Ioi.mpr (neg_pos.mpr hμ)) ?_
    exact (Module.End.genEigenspace_neg _ _ 1).ge.trans_eq'
      (by simp)
  · dsimp only
    rw [hcurve, hcurve]
    exact hA.antitone_norm_toEuclideanLin_exp_smul (fun i hi ↦ (hlt i hi).le) hst
  · refine Tendsto.congr (fun t ↦ ?_) (((PiLp.continuous_ofLp 2 _).tendsto _).comp
      (hA.tendsto_toEuclideanLin_exp_smul_zero hlt))
    exact congrArg WithLp.ofLp (hcurve t).symm

end Weight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EC : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [CompleteSpace EC]
  {HC : Type*} [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC}
  {Gc : Type*} [TopologicalSpace Gc] [ChartedSpace HC Gc] [Group Gc] [LieGroup IC ∞ Gc]
  [T2Space Gc] [BoundarylessManifold IC Gc]
  [DistribMulAction G (Fin (n + 1) → ℂ)] [SMulCommClass G ℂ (Fin (n + 1) → ℂ)]
  [DistribMulAction Gc (Fin (n + 1) → ℂ)] [SMulCommClass Gc ℂ (Fin (n + 1) → ℂ)]
  [ContMDiffSMul IC 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ Gc (Fin (n + 1) → ℂ)]

/-- **Linear complexified actions on `ℂPⁿ`.** Let `G` and `Gc` act `ℂ`-linearly on `ℂⁿ⁺¹`, the
action of `Gc` smoothly. If the action of `Gc` on `ℂⁿ⁺¹` is a complexified action of that of `G`
for multiplication by `i`, then so is the induced action of `Gc` on `ℂPⁿ`, for the complex
structure of `ℂPⁿ`. -/
theorem isComplexifiedAction_projectivization {C : LieComplexification I G IC Gc}
    (h : IsComplexifiedAction C (ofComplexManifold (Fin (n + 1) → ℂ) (Fin (n + 1) → ℂ))) :
    IsComplexifiedAction C (ofComplexManifold (Fin n → ℂ) (ℙ ℂ (Fin (n + 1) → ℂ))) where
  toHom_smul u x := by
    induction x using ind with
    | h v hv => simp only [smul_mk, h.toHom_smul]
  fundamentalVectorField_cplx ξ x := by
    induction x using ind with
    | h y hy =>
      have hX := fun Z ↦ fundamentalVectorField_mk (I := IC) Z hy
        ((ContMDiffSMul.contMDiff_smul_const (I := IC) (I' := 𝓘(ℝ, Fin (n + 1) → ℂ)) (n := 1)
          (G := Gc) y).mdifferentiableAt one_ne_zero)
      rw [hX, hX, h.fundamentalVectorField_cplx]
      exact (congrArg _ (ofComplexManifold_apply _ _)).trans
        ((mfderiv_mkNonzero_I_smul _ _).trans (by rw [mkNonzero_apply]))

section Representation

open TauCeti.Lie
open scoped Matrix.Norms.Operator TauCeti.Lie.MatrixUnitary

omit [CompleteSpace EC] [LieGroup IC ∞ Gc] [T2Space Gc] [BoundarylessManifold IC Gc]
  [DistribMulAction G (Fin (n + 1) → ℂ)]
  [SMulCommClass G ℂ (Fin (n + 1) → ℂ)] [SMulCommClass Gc ℂ (Fin (n + 1) → ℂ)]
  [ContMDiffSMul IC 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ Gc (Fin (n + 1) → ℂ)] in
/-- **Generators of a matrix representation.** If `Gc` acts on `ℂⁿ⁺¹` through a smooth
homomorphism `ρ : Gc → GL(n + 1, ℂ)`, the fundamental vector field of `Z` takes at `w` the value
`dρ Z *ᵥ w`, where `dρ` is the derivative at `1` of `g ↦ (ρ g : Matrix _ _ ℂ)`. -/
theorem fundamentalVectorField_eq_mfderiv_mulVec
    (ρ : ContMDiffMonoidMorphism IC 𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ∞ Gc
      (GL (Fin (n + 1)) ℂ))
    (hsmul : ∀ (g : Gc) (v : Fin (n + 1) → ℂ),
      g • v = (ρ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ v)
    (Z : GroupLieAlgebra IC Gc) (w : Fin (n + 1) → ℂ) :
    (fundamentalVectorField 𝓘(ℝ, Fin (n + 1) → ℂ) Z w : Fin (n + 1) → ℂ) =
      (show Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ from
        mfderiv IC 𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
          (fun g ↦ (ρ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) 1 Z) *ᵥ w := by
  -- The orbit map of `w` is `g ↦ (ρ g : Matrix _ _ ℂ)` followed by `A ↦ A *ᵥ w`.
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →L[ℝ] Fin (n + 1) → ℂ :=
    LinearMap.toContinuousLinearMap ((Matrix.mulVecBilin ℝ ℝ).flip w)
  have hL : (fun g : Gc ↦ g • w) = L ∘ fun g ↦ (ρ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :=
    funext fun g ↦ by simp [L, hsmul]
  rw [fundamentalVectorField_apply, hL,
    mfderiv_comp 1 L.mdifferentiableAt (ρ.mdifferentiableAt_val (by simp)), L.mfderiv_eq]
  -- Both sides apply `A ↦ A *ᵥ w` to `dρ Z`; the tangent spaces are those of the model spaces.
  rfl

omit [SMulCommClass G ℂ (Fin (n + 1) → ℂ)]
  [SMulCommClass Gc ℂ (Fin (n + 1) → ℂ)]
  [ContMDiffSMul IC 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ Gc (Fin (n + 1) → ℂ)] in
/-- **A matrix representation with complex derivative is a complexified action.** Let `Gc` act
on `ℂⁿ⁺¹` through a smooth homomorphism `ρ : Gc → GL(n + 1, ℂ)` whose derivative `dρ` at `1`, the
derivative of `g ↦ (ρ g : Matrix _ _ ℂ)`, is complex: `dρ (C.cplx Z) = i • dρ Z`. If `G` acts
through `ρ ∘ C.toHom`, then the action of `Gc` on `ℂⁿ⁺¹` is a complexified action of that of `G`
for multiplication by `i`. -/
theorem isComplexifiedAction_of_smul_eq_mulVec {C : LieComplexification I G IC Gc}
    (ρ : ContMDiffMonoidMorphism IC 𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ∞ Gc
      (GL (Fin (n + 1)) ℂ))
    (hρ : ∀ Z : GroupLieAlgebra IC Gc,
      mfderiv IC 𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
          (fun g ↦ (ρ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) 1 (C.cplx Z) =
        Complex.I • (show Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ from
          mfderiv IC 𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
            (fun g ↦ (ρ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) 1 Z))
    (hsmul : ∀ (g : Gc) (v : Fin (n + 1) → ℂ),
      g • v = (ρ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ v)
    (hsmulG : ∀ (u : G) (v : Fin (n + 1) → ℂ),
      u • v = (ρ (C.toHom u) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ v) :
    IsComplexifiedAction C (ofComplexManifold (Fin (n + 1) → ℂ) (Fin (n + 1) → ℂ)) where
  toHom_smul u v := by rw [hsmul, hsmulG]
  fundamentalVectorField_cplx ξ w := by
    refine .trans ?_ (ofComplexManifold_apply (E := Fin (n + 1) → ℂ) w _).symm
    rw [fundamentalVectorField_eq_mfderiv_mulVec ρ hsmul,
      fundamentalVectorField_eq_mfderiv_mulVec ρ hsmul, hρ, smul_mulVec]

end Representation

section Generator

open TauCeti.Lie
open scoped Matrix.Norms.Operator TauCeti.Lie.MatrixUnitary

variable [FiniteDimensional ℝ E]

omit [SMulCommClass G ℂ (Fin (n + 1) → ℂ)] [SMulCommClass Gc ℂ (Fin (n + 1) → ℂ)] in
/-- **Generators of a complexified unitary representation.** In the setting of
`isComplexifiedAction_projectivization`, let `G` act on `ℂⁿ⁺¹` through a homomorphism
`φ : G →* U(n + 1)` that is differentiable at the identity. Then the fundamental vector field of
`Z` in the Lie algebra of `Gc` takes at `w` the value `A w + i B w`, where `A` and `B` are the
skew-Hermitian matrices of `dφ (C.re Z)` and `dφ (C.im Z)` (through
`matrixUnitaryLieAlgebraEquiv`). -/
theorem fundamentalVectorField_eq_mulVec_re_add_I_smul_mulVec_im
    {C : LieComplexification I G IC Gc}
    (h : IsComplexifiedAction C (ofComplexManifold (Fin (n + 1) → ℂ) (Fin (n + 1) → ℂ)))
    (φ : G →* unitarySubgroup (GL (Fin (n + 1)) ℂ))
    (hφ : MDifferentiableAt I 𝓘(ℝ, 𝔨[Fin (n + 1)]) (⇑φ) 1)
    (hsmul : ∀ (g : G) (v : Fin (n + 1) → ℂ), g • v = φ g • v)
    (Z : GroupLieAlgebra IC Gc) (w : Fin (n + 1) → ℂ) :
    (fundamentalVectorField 𝓘(ℝ, Fin (n + 1) → ℂ) Z w : Fin (n + 1) → ℂ) =
      (matrixUnitaryLieAlgebraEquiv (φ.groupLieAlgebraMap I 𝓘(ℝ, 𝔨[Fin (n + 1)]) (C.re Z)) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ w + Complex.I •
        (matrixUnitaryLieAlgebraEquiv (φ.groupLieAlgebraMap I 𝓘(ℝ, 𝔨[Fin (n + 1)]) (C.im Z)) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ w := by
  have := h.contMDiffSMul
  have hX (ξ : GroupLieAlgebra I G) : fundamentalVectorField 𝓘(ℝ, Fin (n + 1) → ℂ) ξ w =
      (matrixUnitaryLieAlgebraEquiv (φ.groupLieAlgebraMap I 𝓘(ℝ, 𝔨[Fin (n + 1)]) ξ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ w := by
    rw [← fundamentalVectorField_unitarySubgroup,
      φ.fundamentalVectorField_groupLieAlgebraMap hφ hsmul]
  rw [h.fundamentalVectorField_eq_re_add_im]
  exact congrArg₂ (· + ·) (hX _) ((ofComplexManifold_apply _ _).trans (congrArg _ (hX _)))

end Generator

section KempfNessFunction

open TauCeti.Lie
open scoped Matrix.Norms.Operator TauCeti.Lie.MatrixUnitary InnerProductSpace

variable [FiniteDimensional ℝ E] [ConnectedSpace G]

/-- **The Kempf–Ness function on `ℂPⁿ`.** In the setting of
`isComplexifiedAction_projectivization`, let `G` act on `ℂⁿ⁺¹` through a homomorphism
`φ : G →* U(n + 1)` that is differentiable at the identity. For `v ≠ 0`, the Kempf–Ness function
of `[v]` for the moment map `projectivizationMoment I φ` is
`g ↦ (log ‖g⁻¹ • v‖² - log ‖v‖²) / 4`, for the Hermitian norm of
`EuclideanSpace ℂ (Fin (n + 1))`. -/
theorem kempfNessFunction_projectivization_mk {C : LieComplexification I G IC Gc}
    (h : IsComplexifiedAction C (ofComplexManifold (Fin (n + 1) → ℂ) (Fin (n + 1) → ℂ)))
    (φ : G →* unitarySubgroup (GL (Fin (n + 1)) ℂ))
    (hφ : MDifferentiableAt I 𝓘(ℝ, 𝔨[Fin (n + 1)]) (⇑φ) 1)
    (hsmul : ∀ (g : G) (v : Fin (n + 1) → ℂ), g • v = φ g • v)
    {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) (g : Gc) :
    kempfNessFunction C (projectivizationMoment I φ) (mk ℂ v hv) g =
      1 / 4 * (Real.log (‖WithLp.toLp 2 (g⁻¹ • v)‖ ^ 2) - Real.log (‖WithLp.toLp 2 v‖ ^ 2)) := by
  have := h.contMDiffSMul
  let : Bundle.RiemannianBundle fun x : ℙ ℂ (Fin (n + 1) → ℂ) ↦ TangentSpace 𝓘(ℝ, Fin n → ℂ) x :=
    ⟨compatible_fubiniStudyForm.metric.toRiemannianMetric⟩
  let T : (Fin (n + 1) → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin (n + 1)) :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (n + 1) ↦ ℂ).symm :
      (Fin (n + 1) → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin (n + 1)))
  have hT (w : Fin (n + 1) → ℂ) : T w = WithLp.toLp 2 w := rfl
  have hTi : Function.Injective T := (PiLp.continuousLinearEquiv 2 ℝ _).symm.injective
  have hf := eq_kempfNessFunction_of_mfderiv_eq C (projectivizationMoment I φ) (mk ℂ v hv)
    (isComplexifiedAction_projectivization h)
    (isEquivariantMomentMap_neg_projectivizationMoment φ hφ hsmul)
    compatible_fubiniStudyForm.inner_eq_eval₂
    (f := fun g ↦ 1 / 4 * (Real.log (‖T (g⁻¹ • v)‖ ^ 2) - Real.log (‖T v‖ ^ 2)))
    ?_ ?_ (by simp)
  · simpa [hT] using (congrFun hf g).symm
  · exact (contMDiff_const.mul ((contMDiff_log_norm_sq_inv_smul (n := ∞) ℂ hTi hv).sub
      contMDiff_const)).mdifferentiable (by simp)
  · intro x ĝ
    have hL := (contMDiff_log_norm_sq_inv_smul (I := IC) ℂ hTi hv (n := ∞)).mdifferentiableAt
      (x := x) (by simp)
    have hA : HasFDerivAt (fun t : ℝ ↦ 1 / 4 * (t - Real.log (‖T v‖ ^ 2)))
        ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (Real.log (‖T (x⁻¹ • v)‖ ^ 2)) :=
      ((hasFDerivAt_id _).sub_const _).const_mul _
    rw [show (fun g : Gc ↦ 1 / 4 * (Real.log (‖T (g⁻¹ • v)‖ ^ 2) - Real.log (‖T v‖ ^ 2))) =
        (fun t : ℝ ↦ 1 / 4 * (t - Real.log (‖T v‖ ^ 2))) ∘
          fun g : Gc ↦ Real.log (‖T (g⁻¹ • v)‖ ^ 2) from rfl,
      mfderiv_comp_apply x hA.differentiableAt.mdifferentiableAt hL, mfderiv_eq_fderiv,
      hA.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      NormedSpace.fromTangentSpace_symm_apply, NormedSpace.fromTangentSpace_apply,
      FunLike.coe_smul, ContinuousLinearMap.coe_id']
    rw [mfderiv_log_norm_sq_inv_smul_apply (𝕜 := ℂ) hTi hv x ĝ, smul_mk,
      projectivizationMoment_mk_apply]
    generalize x⁻¹ • v = w
    suffices key : ∀ Z : GroupLieAlgebra IC Gc,
        1 / 4 * (-2 * RCLike.re
          ⟪T w, T (fundamentalVectorField 𝓘(ℝ, Fin (n + 1) → ℂ) Z w)⟫_ℂ / ‖T w‖ ^ 2) =
        (⟪WithLp.toLp 2 w, WithLp.toLp 2
          ((matrixUnitaryLieAlgebraEquiv (φ.groupLieAlgebraMap I 𝓘(ℝ, 𝔨[Fin (n + 1)]) (C.im Z)) :
            Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ w)⟫_ℂ).im / (2 * ‖WithLp.toLp 2 w‖ ^ 2) from
      key _
    intro Z
    -- The skew-Hermitian matrix of `dφ (C.re Z)` contributes nothing to the real part.
    have hre : (⟪WithLp.toLp 2 w, WithLp.toLp 2
        ((matrixUnitaryLieAlgebraEquiv (φ.groupLieAlgebraMap I 𝓘(ℝ, 𝔨[Fin (n + 1)]) (C.re Z)) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ w)⟫_ℂ).re = 0 := by
      simpa using re_inner_toEuclideanCLM_self_eq_zero_of_conjTranspose_eq_neg
        (conjTranspose_coe_unitaryLieAlgebra _) (WithLp.toLp 2 w)
    rw [fundamentalVectorField_eq_mulVec_re_add_I_smul_mulVec_im h φ hφ hsmul]
    simp only [hT, WithLp.toLp_add, WithLp.toLp_smul, inner_add_right, inner_smul_right,
      RCLike.re_to_complex, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      hre]
    field_simp
    ring

open scoped _root_.Bundle in
/-- **Points whose orbit closure in `ℂⁿ⁺¹` contains `0` are not semistable.** In the setting of
`kempfNessFunction_projectivization_mk`, with `G` compact, let `v ≠ 0` be such that `0` lies in
the closure of the orbit of `v` under `Gc` in `ℂⁿ⁺¹`. Then `[v]` is not semistable for the moment
map `projectivizationMoment I φ`. -/
theorem not_isSemistable_projectivization_mk [I.Boundaryless] [IC.Boundaryless] [CompactSpace G]
    {C : LieComplexification I G IC Gc}
    (h : IsComplexifiedAction C (ofComplexManifold (Fin (n + 1) → ℂ) (Fin (n + 1) → ℂ)))
    (φ : G →* unitarySubgroup (GL (Fin (n + 1)) ℂ))
    (hφ : MDifferentiableAt I 𝓘(ℝ, 𝔨[Fin (n + 1)]) (⇑φ) 1)
    (hsmul : ∀ (g : G) (v : Fin (n + 1) → ℂ), g • v = φ g • v)
    {v : Fin (n + 1) → ℂ} (hv : v ≠ 0)
    (h0 : (0 : Fin (n + 1) → ℂ) ∈ closure (MulAction.orbit Gc v)) :
    ¬ IsSemistable C (projectivizationMoment I φ) (mk ℂ v hv) := by
  have := h.contMDiffSMul
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let := (compatible_fubiniStudyForm (n := n)).riemannianBundle
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin n → ℂ) 1 (Fin n → ℂ)
      (fun x : ℙ ℂ (Fin (n + 1) → ℂ) ↦ TangentSpace 𝓘(ℝ, Fin n → ℂ) x) :=
    have := (compatible_fubiniStudyForm (n := n)).isContMDiffRiemannianBundle
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  obtain ⟨B, hBs, hBp, hBG⟩ :=
    Lie.exists_isSymm_posDef_isInvariantForm_adjointRepresentation (I := I) (G := G)
  rw [isSemistable_iff_bddBelow_kempfNessFunction (isComplexifiedAction_projectivization h)
    (isSymplectic_fubiniStudyForm n).isClosed (isSymplectic_fubiniStudyForm n).isNondegenerate
    (fun g ↦ ?_) (isEquivariantMomentMap_neg_projectivizationMoment φ hφ hsmul)
    compatible_fubiniStudyForm.inner_riemannianBundle hBs hBp hBG]
  · rintro ⟨c, hc⟩
    -- Some `g • v` has `‖g • v‖² < exp (4 c + log ‖v‖²)`, so `Φ (g⁻¹) < c`.
    have hU : IsOpen {w : Fin (n + 1) → ℂ |
        ‖WithLp.toLp 2 w‖ ^ 2 < Real.exp (4 * c + Real.log (‖WithLp.toLp 2 v‖ ^ 2))} :=
      isOpen_lt (by fun_prop) continuous_const
    obtain ⟨_, hw, g, rfl⟩ := mem_closure_iff.1 h0 _ hU (by simpa using Real.exp_pos _)
    have hpos : 0 < ‖WithLp.toLp 2 (g • v)‖ ^ 2 :=
      pow_pos (norm_pos_iff.2 (by
        rw [Ne, WithLp.toLp_eq_zero]; exact (smul_ne_zero_iff_ne g).2 hv)) 2
    have hlt := Real.log_lt_log hpos hw
    have hk := hc ⟨g⁻¹, rfl⟩
    rw [Real.log_exp] at hlt
    rw [kempfNessFunction_projectivization_mk h φ hφ hsmul hv, inv_inv] at hk
    linarith
  · exact mpullback_smul_fubiniStudyForm g
      ⟨((φ g : GL (Fin (n + 1)) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
        mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 (φ g).property⟩ fun w ↦ by
        simp [hsmul, Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec]

open Filter in
open scoped Topology _root_.Bundle in
/-- **Destabilizing periods in the linear case.** Let `G` be compact and connected, and let `Gc`
act on `ℂⁿ⁺¹` through a smooth representation `ρ : Gc → GL(n + 1, ℂ)` whose derivative at `1` is
complex and which restricts along `C.toHom` to `φ : G →* U(n + 1)`, the action being a
complexified action of that of `G` for multiplication by `i`. If `v ≠ 0` and `0` lies in the
closure of the orbit of `v` under `Gc`, then for some nonzero period `λ` of the exponential map of
`G`, `ρ (C.expI (t • λ)) v` is antitone in the Hermitian norm and tends to `0` as `t → ∞`. -/
theorem exists_mem_nonzeroPeriods_tendsto_smul_zero [I.Boundaryless] [IC.Boundaryless]
    [CompactSpace G] [T2Space G] {C : LieComplexification I G IC Gc}
    (h : IsComplexifiedAction C (ofComplexManifold (Fin (n + 1) → ℂ) (Fin (n + 1) → ℂ)))
    (ρ : ContMDiffMonoidMorphism IC 𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ∞ Gc
      (GL (Fin (n + 1)) ℂ))
    (φ : G →* unitarySubgroup (GL (Fin (n + 1)) ℂ))
    (hφ : ∀ g, (φ g : GL (Fin (n + 1)) ℂ) = ρ (C.toHom g))
    (hρ : ∀ Z : GroupLieAlgebra IC Gc,
      mfderiv IC 𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
          (fun g ↦ (ρ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) 1 (C.cplx Z) =
        Complex.I • (show Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ from
          mfderiv IC 𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
            (fun g ↦ (ρ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) 1 Z))
    (hsmul : ∀ (g : Gc) (v : Fin (n + 1) → ℂ),
      g • v = (ρ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ v)
    {v : Fin (n + 1) → ℂ} (hv : v ≠ 0)
    (h0 : (0 : Fin (n + 1) → ℂ) ∈ closure (MulAction.orbit Gc v)) :
    ∃ l ∈ nonzeroPeriods I G,
      Antitone (fun t : ℝ ↦ ‖WithLp.toLp 2
        ((ρ (C.expI (t • l)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ v)‖) ∧
      Tendsto (fun t : ℝ ↦ (ρ (C.expI (t • l)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ v)
        atTop (𝓝 0) := by
  have := h.contMDiffSMul
  have hφd : MDifferentiableAt I 𝓘(ℝ, 𝔨[Fin (n + 1)]) φ 1 :=
    (contMDiff_unitarySubgroup_of_coe_eq C ρ φ hφ).mdifferentiableAt (by simp)
  have hsmulG (g : G) (w : Fin (n + 1) → ℂ) : g • w = φ g • w := by
    rw [← h.toHom_smul, hsmul, ← hφ, Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec]
  let := (compatible_fubiniStudyForm (n := n)).riemannianBundle
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin n → ℂ) 1 (Fin n → ℂ)
      (fun x : ℙ ℂ (Fin (n + 1) → ℂ) ↦ TangentSpace 𝓘(ℝ, Fin n → ℂ) x) :=
    have := (compatible_fubiniStudyForm (n := n)).isContMDiffRiemannianBundle
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  obtain ⟨B, hBs, hBp, hBG⟩ :=
    Lie.exists_isSymm_posDef_isInvariantForm_adjointRepresentation (I := I) (G := G)
  obtain ⟨l, hl, hpos⟩ := exists_momentWeight_pos_of_not_isSemistable
    (isComplexifiedAction_projectivization h)
    (isEquivariantMomentMap_neg_projectivizationMoment φ hφd hsmulG)
    compatible_fubiniStudyForm.inner_riemannianBundle hBs hBp hBG
    (not_isSemistable_projectivization_mk h φ hφd hsmulG hv h0)
  exact ⟨l, hl, (tendsto_smul_zero_of_momentWeight_pos C ρ φ hφ hρ hsmul l hv hpos).2⟩

end KempfNessFunction

end SymplecticGeometry

end
