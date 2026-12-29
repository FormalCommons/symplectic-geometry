/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import SymplecticGeometry.Geometry.Diffeomorphism.Sphere.Mobius
public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.FixingSubgroup
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.RepresentationTheory.SU2.Basic
import SymplecticGeometry.Analysis.Matrix.LinftyOpNorm
import SymplecticGeometry.Geometry.Diffeomorphism.LieGroup
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Dilation
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Geometry.Manifold.Instances.AddCircle.Circle
import TauCeti.Geometry.Manifold.Instances.OnePoint.FirstJet
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# The rotations of the sphere about the axis through `0` and `∞`

The unit circle acts on the Riemann sphere `OnePoint ℂ` by the rotations `u • z = u⁻¹ * z` about
the axis through `0` and `∞`, which it fixes. The map `z ↦ u • z` is the Möbius transformation of
the diagonal matrix `diag(u⁻¹, 1)`. The action is jointly smooth, each rotation lies in the
rotation group `SymplecticGeometry.rotationSubgroup`, and so in the Möbius group
`SymplecticGeometry.mobiusSubgroup` and in `SymplecticGeometry.diffPlus`, and for an integer `n`
the rotations by `e^{2πinθ}`, for `θ` in `AddCircle 1`, form the loop
`SymplecticGeometry.rotationLoop n` of orientation preserving diffeomorphisms of the sphere.

## Main definitions

* `OnePoint.circleToGL`: the homomorphism `u ↦ diag(u⁻¹, 1)` from the circle to `GL(2, ℂ)`.
* `OnePoint.circleAction`: the action of `Circle` on `OnePoint ℂ` through `OnePoint.circleToGL`
  and the Möbius action of `GL(2, ℂ)`. It is a definition that files make a local instance, since
  Tau Ceti's `OnePoint.instMulAction` gives `Circle` the other action `u • z = u * z`. The local
  instance gives the rotations only in files that do not import Tau Ceti's action: where both are
  present, `u • z` resolves to Tau Ceti's action, and one writes the rotation as
  `circleToGL u • z` (`OnePoint.circle_smul_def`) or passes `circleAction` explicitly.
* `SymplecticGeometry.circleRotationHom` and `SymplecticGeometry.circleMobiusHom`: the rotations
  as homomorphisms from the circle to `rotationSubgroup` and to the Möbius group
  `mobiusSubgroup`.
* `SymplecticGeometry.rotationLoop n`: the loop `θ ↦ (z ↦ e^{2πinθ} • z)` in `diffPlus`, on
  `AddCircle 1`.

## Main results

* `OnePoint.circleToGL_eq_dilation`: the matrix `circleToGL u` is the dilation
  `Diffeomorph.dilation` by `u⁻¹`.
* `OnePoint.circle_smul_coe`, `OnePoint.circle_smul_infty`, `OnePoint.circle_smul_zero`: the
  rotation by `u` multiplies a finite point by `u⁻¹`, and fixes `∞` and `0`.
* `OnePoint.mfderiv_circle_smul_zero_apply`, `OnePoint.mfderiv_circle_smul_infty_apply`: its
  derivative is multiplication by `u⁻¹` at `0`, in the affine chart, and by `u` at `∞`, in the
  inverted chart.
* `OnePoint.contMDiff_circleToGL`: the map `circleToGL` is real analytic.
* `OnePoint.instContMDiffSMulCircle`: the rotation action `circleAction` is jointly `C^n` over
  `ℝ`, for every `n`, and so continuous (`OnePoint.instContinuousSMulCircle`).
* `SymplecticGeometry.diffeomorphSmul_circleExp`: the rotation by `e^{it}` is the Möbius
  transformation of `TauCeti.SU2.torusExp (-t / 2)`.
* `SymplecticGeometry.diffeomorphSmul_circle_mem_rotationSubgroup`: each rotation by an element
  of the circle lies in `rotationSubgroup`.
* `OnePoint.isOrientationPreservingAt_circle_smul`: each rotation preserves the complex
  orientation `SymplecticGeometry.complexCurveOrientation` of the sphere.
* `SymplecticGeometry.continuous_circleRotationHom` and
  `SymplecticGeometry.continuous_circleMobiusHom`: the rotations depend continuously on `u`, for
  the weak Whitney topology.
* `SymplecticGeometry.continuous_rotationLoop` and
  `SymplecticGeometry.contMDiff_uncurry_rotationLoop`: the rotation loop is continuous, and
  `(θ, z) ↦ rotationLoop n θ z` is smooth.
* `SymplecticGeometry.rotationLoop_zero_right`: every rotation loop starts at the identity.
* `SymplecticGeometry.rotationLoop_add`, `SymplecticGeometry.rotationLoop_neg` and
  `SymplecticGeometry.rotationLoop_sub`: the rotation loops multiply pointwise as their degrees
  add, and `SymplecticGeometry.coe_rotationLoop_mem_rotationSubgroup`: they take values in the
  rotations.
* `SymplecticGeometry.exists_homotopy_circleMobiusHom_zpow_add_two`: the rotations by `u ^ n` and
  by `u ^ (n + 2)`, for `u` in the circle, are joined by a smooth homotopy through Möbius
  transformations.

## Implementation notes

The map `OnePoint.circleToGL` is Mathlib's `Matrix.GeneralLinearGroup.diagonal` of the family
`(u⁻¹, 1)` of units, and is the dilation `Diffeomorph.dilation` by `u⁻¹`, from whose action on
the points of `ℂ` and on `∞` those of the rotations follow.
The joint smoothness of the circle action is that of the Möbius action of `GL(2, ℂ)` over `ℝ`
(`OnePoint.instContMDiffSMulGLReal`, which restricts scalars in Tau Ceti's jointly analytic
`OnePoint.instContMDiffSMul`), composed with the smooth map `OnePoint.circleToGL` by Mathlib's
`MulAction.contMDiffSMul_compHom`. The circle does not map to `PSL(2, ℂ)` through a homomorphism
to `SL(2, ℂ)`, since `u⁻¹` has no continuous square root on the circle, so the general linear
group is used instead. Each rotation on its own is in `PSU(2)`: writing `u = e^{it}`, it is the
Möbius transformation of the special unitary matrix `diag(e^{-it/2}, e^{it/2})`, which is
Tau Ceti's `TauCeti.SU2.torusExp (-t / 2)`, and whose class in `PSL(2, ℂ)` does not depend on the
choice of `t`. Continuity of `circleRotationHom` comes from
Tau Ceti's `Diffeomorph.smulContinuousMonoidHom`, as for the library's
`SymplecticGeometry.continuous_mobiusHom`, and `circleMobiusHom` is `circleRotationHom` followed
by the inclusion `rotationSubgroup_le_mobiusSubgroup`.

The derivative at `0` is Tau Ceti's `OnePoint.mfderiv_smul_coe_apply` for the matrix
`diag(u⁻¹, 1)`. The derivative at `∞` is Tau Ceti's
`OnePoint.mfderiv_pglFixingZeroInftyEquiv_symm_infty`, applied to the unit `u⁻¹`, over `ℂ`, since
the rotation by `u` is the transformation `pglFixingZeroInftyEquiv.symm u⁻¹`; it passes to
the real derivative by Tau Ceti's
`MDifferentiableAt.mfderiv_modelWithCornersSelf_restrictScalars_apply`.

The homotopy from the rotations by `u ^ n` to those by `u ^ (n + 2)` is the Möbius transformation
of `diag(u⁻ⁿ, 1) * B(t, u) * B(t, 1)⁻¹`, where `B(t, u) = !![t * u⁻¹, -(1 - t); 1 - t, t * u]`.
Its determinant `t ^ 2 + (1 - t) ^ 2` is positive, so `B(t, u)` is a positive multiple of a
matrix of `SU(2)`. At `t = 0` it does not depend on `u`, so the product is `diag(u⁻ⁿ, 1)`; at
`t = 1` it is `diag(u⁻¹, u)`, which acts as the rotation by `u ^ 2`. Every invertible matrix acts
as an element of `PSL(2, ℂ)` (`SymplecticGeometry.diffeomorphSmul_GL_mem_mobiusSubgroup`), and the
smoothness in `(t, u, x)` is that of the action of `GL(2, ℂ)`.

The rotation loop is parametrized by `AddCircle 1`, the circle of the smoothing of homotopies
that the clutching argument uses, and `AddCircle.toCircle` sends `θ` to `e^{2πiθ}`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.2.
-/

public section

open scoped Manifold ContDiff

namespace OnePoint

open Matrix
open scoped MatrixGroups

/-- The diagonal matrix `diag(u⁻¹, 1)` of `GL(2, ℂ)`, as a homomorphism from the unit circle. Its
Möbius transformation is the rotation `z ↦ u⁻¹ * z` of the Riemann sphere. -/
noncomputable def circleToGL : Circle →* GL (Fin 2) ℂ :=
  (Matrix.GeneralLinearGroup.diagonal (n := Fin 2) (R := ℂ)).comp <|
    (MonoidHom.mulSingle (fun _ : Fin 2 ↦ ℂˣ) 0).comp <|
    Circle.toUnits.comp invMonoidHom

/-- The matrix of `circleToGL u` is `diag(u⁻¹, 1)`. -/
@[simp]
theorem coe_circleToGL (u : Circle) :
    (circleToGL u : Matrix (Fin 2) (Fin 2) ℂ) = !![(u : ℂ)⁻¹, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [circleToGL]

/-- The matrix `circleToGL u = diag(u⁻¹, 1)` is the dilation `Diffeomorph.dilation` by `u⁻¹`. -/
theorem circleToGL_eq_dilation (u : Circle) :
    circleToGL u = Diffeomorph.dilation ⟨(u : ℂ)⁻¹, inv_ne_zero u.coe_ne_zero⟩ :=
  Units.ext <| by rw [coe_circleToGL, Diffeomorph.coe_dilation]

/-- The circle acts on the Riemann sphere by the rotations `u • z = u⁻¹ * z`, the Möbius
transformations of the matrices `diag(u⁻¹, 1)`.

This is a definition, not an instance: Tau Ceti's `OnePoint.instMulAction`, with Mathlib's action
of `Circle` on `ℂ`, already makes `Circle` act on `OnePoint ℂ`, by `u • z = u * z`. Files that use
the rotations make it a local instance. That works only in files that do not import Tau Ceti's
action. Where that action is present, `u • z` elaborates through Mathlib's `Circle.instSMul` and
Tau Ceti's action of `ℂ` on `OnePoint ℂ`, even with this local instance, and so means `u * z`.
There one writes the rotation as `circleToGL u • z` (`circle_smul_def`), or passes `circleAction`
explicitly. -/
@[instance_reducible]
noncomputable def circleAction : MulAction Circle (OnePoint ℂ) :=
  MulAction.compHom (OnePoint ℂ) circleToGL

attribute [local instance] circleAction

/-- The rotation by `u` is the Möbius transformation of `circleToGL u`. -/
theorem circle_smul_def (u : Circle) (x : OnePoint ℂ) : u • x = circleToGL u • x :=
  (rfl)

/-- The rotation by `u` multiplies a finite point of the sphere by `u⁻¹`. -/
@[simp]
theorem circle_smul_coe (u : Circle) (z : ℂ) : u • (z : OnePoint ℂ) = ((u : ℂ)⁻¹ * z : ℂ) := by
  rw [circle_smul_def, circleToGL_eq_dilation, Diffeomorph.dilation_smul_coe]

/-- The rotations fix the point at infinity. -/
@[simp]
theorem circle_smul_infty (u : Circle) : u • (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) := by
  rw [circle_smul_def, circleToGL_eq_dilation, Diffeomorph.dilation_smul_infty]

/-- The rotations fix `0`. -/
theorem circle_smul_zero (u : Circle) : u • ((0 : ℂ) : OnePoint ℂ) = (0 : ℂ) := by
  rw [circle_smul_def, circleToGL_eq_dilation, Diffeomorph.dilation_smul_zero]

/-- **The rotation by `u` has derivative `u⁻¹` at `0`**: the real derivative at `0` of
`z ↦ u • z`, read in the affine chart, is multiplication by `u⁻¹`. -/
theorem mfderiv_circle_smul_zero_apply (u : Circle) (v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u • · : OnePoint ℂ → OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ) v =
      (u : ℂ)⁻¹ * v := by
  rw [show (u • · : OnePoint ℂ → OnePoint ℂ) = (circleToGL u • ·) from funext (circle_smul_def u)]
  -- After `simp` the two sides differ only in the type of the product, the tangent space at the
  -- image of `0` on the left, which is `ℂ` by definition.
  exact (mfderiv_smul_coe_apply _ (by simp) v).trans (by simp; rfl)

/-- **The rotation by `u` has derivative `u` at `∞`**: the real derivative at `∞` of
`z ↦ u • z`, read in the inverted chart `w = z⁻¹`, in which the rotation is `w ↦ u * w`, is
multiplication by `u`. -/
theorem mfderiv_circle_smul_infty_apply (u : Circle) (v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u • · : OnePoint ℂ → OnePoint ℂ) (∞ : OnePoint ℂ) v =
      (u : ℂ) * v := by
  have hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (u • · : OnePoint ℂ → OnePoint ℂ) ∞ := by
    rw [show (u • · : OnePoint ℂ → OnePoint ℂ) = (circleToGL u • ·) from
      funext (circle_smul_def u)]
    exact (contMDiff_const_smul (I := 𝓘(ℂ)) (n := 1) (circleToGL u)).mdifferentiableAt
      one_ne_zero
  have h : (u • · : OnePoint ℂ → OnePoint ℂ) =
      fun x ↦ (pglFixingZeroInftyEquiv.symm ((Circle.toUnits u)⁻¹) : PGL(2, ℂ)) • x := by
    funext x
    induction x using OnePoint.rec with
    | infty => rw [pglFixingZeroInftyEquiv_symm_smul_infty]; simp
    | coe z => rw [pglFixingZeroInftyEquiv_symm_smul_coe, circle_smul_coe]; simp [mul_comm]
  rw [hf.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ]
  have := mfderiv_pglFixingZeroInftyEquiv_symm_infty ((Circle.toUnits u)⁻¹) v
  rw [← h] at this
  -- After `simp` the two sides differ only in the type of the product, the tangent space at the
  -- image of `∞` on the left, which is `ℂ` by definition.
  exact this.trans (by simp; rfl)

section Smooth

open scoped Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace

attribute [local instance] finrank_real_complex_fact' in
/-- The map `u ↦ diag(u⁻¹, 1)` from the circle to `GL(2, ℂ)` is real analytic. -/
theorem contMDiff_circleToGL :
    ContMDiff (𝓡 1) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ω circleToGL := by
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ω (fun w : Circle ↦ (w : ℂ)) := contMDiff_coe_sphere
  -- On the circle `u⁻¹ = conj u`, so each entry is a real affine function of `u`.
  have hconj : ContDiff ℝ ω fun z : ℂ ↦ starRingEnd ℂ z := Complex.conjCLE.contDiff
  have hA : ContDiff ℝ ω fun z : ℂ ↦ !![starRingEnd ℂ z, 0; 0, 1] := by
    rw [Matrix.contDiff_linftyOp_iff]
    intro i j
    fin_cases i <;> fin_cases j
    · simpa using hconj
    all_goals simpa using contDiff_const
  refine (hA.comp_contMDiff hc).congr fun u ↦ ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [← Circle.coe_inv_eq_conj]

/-- The action `OnePoint.circleAction` of the circle on the Riemann sphere by the rotations
`u • z = u⁻¹ * z`, with the sphere regarded as a real surface, is jointly `Cⁿ` for every `n`. -/
instance instContMDiffSMulCircle (n : ℕ∞ω) :
    ContMDiffSMul (𝓡 1) 𝓘(ℝ, ℂ) n Circle (OnePoint ℂ) :=
  MulAction.contMDiffSMul_compHom (contMDiff_circleToGL.of_le le_top)

/-- The action `OnePoint.circleAction` of the circle on the Riemann sphere by the rotations
`u • z = u⁻¹ * z` is continuous. -/
instance instContinuousSMulCircle : ContinuousSMul Circle (OnePoint ℂ) :=
  ContMDiffSMul.continuousSMul (I := 𝓡 1) (I' := 𝓘(ℝ, ℂ)) 0

/-- The matrix `!![t * conj u, -(1 - t); 1 - t, t * u]` is invertible: its determinant is
`t ^ 2 + (1 - t) ^ 2`, which is positive. -/
private theorem det_rotationJoin_ne_zero (t : ℝ) (u : Circle) :
    (!![(t : ℂ) * starRingEnd ℂ u, -(1 - t : ℂ); (1 - t : ℂ), (t : ℂ) * u]).det ≠ 0 := by
  have h : (t : ℂ) * starRingEnd ℂ u * (t * u) - -(1 - t : ℂ) * (1 - t) =
      ((t ^ 2 + (1 - t) ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination (t : ℂ) ^ 2 * Circle.conj_coe_mul_self u
  rw [Matrix.det_fin_two_of, h, Complex.ofReal_ne_zero]
  nlinarith [sq_nonneg (t - 1 / 2)]

/-- The invertible matrix `!![t * u⁻¹, -(1 - t); 1 - t, t * u]`, a positive multiple of a matrix
of `SU(2)`. At `t = 0` it does not depend on `u`, and at `t = 1` it is `diag(u⁻¹, u)`, whose
Möbius transformation is the rotation by `u ^ 2`. -/
private noncomputable def rotationJoin (t : ℝ) (u : Circle) : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero _ (det_rotationJoin_ne_zero t u)

private theorem coe_rotationJoin (t : ℝ) (u : Circle) :
    (rotationJoin t u : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(t : ℂ) * starRingEnd ℂ u, -(1 - t : ℂ); (1 - t : ℂ), (t : ℂ) * u] :=
  (rfl)

private theorem rotationJoin_zero (u : Circle) : rotationJoin 0 u = rotationJoin 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_rotationJoin]

private theorem rotationJoin_one_one : rotationJoin 1 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_rotationJoin]

private theorem rotationJoin_one_smul (u : Circle) (x : OnePoint ℂ) :
    rotationJoin 1 u • x = (u ^ 2 : Circle) • x := by
  induction x using OnePoint.rec with
  | infty => simp [smul_infty_eq_ite, coe_rotationJoin]
  | coe z =>
    rw [smul_some_eq_ite, circle_smul_coe]
    simp only [coe_rotationJoin, ← Circle.coe_inv_eq_conj]
    simp
    ring

attribute [local instance] finrank_real_complex_fact' in
private theorem contMDiff_rotationJoin :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ω
      fun p : ℝ × Circle ↦ rotationJoin p.1 p.2 := by
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ × ℂ) ω
      fun p : ℝ × Circle ↦ (p.1, (p.2 : ℂ)) :=
    contMDiff_fst.prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd)
  have h1 : ContDiff ℝ ω fun p : ℝ × ℂ ↦ (p.1 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ω fun p : ℝ × ℂ ↦ starRingEnd ℂ p.2 :=
    Complex.conjCLE.contDiff.comp contDiff_snd
  have hA : ContDiff ℝ ω fun p : ℝ × ℂ ↦
      !![(p.1 : ℂ) * starRingEnd ℂ p.2, -(1 - p.1 : ℂ); (1 - p.1 : ℂ), (p.1 : ℂ) * p.2] := by
    rw [Matrix.contDiff_linftyOp_iff]
    intro i j
    fin_cases i <;> fin_cases j
    · simpa using h1.mul h2
    · simpa using (contDiff_const.sub h1).neg
    · simpa using contDiff_const.sub h1
    · simpa using h1.mul contDiff_snd
  refine (hA.comp_contMDiff hc).congr fun p ↦ ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_rotationJoin]

end Smooth

end OnePoint

namespace SymplecticGeometry

attribute [local instance] OnePoint.circleAction

open scoped TauCeti.DiffeomorphWeakWhitney TauCeti.ComplexManifold

/-- **The rotation by `e^{it}` comes from `SU(2)`**: the rotation of the sphere by
`Circle.exp t` is the Möbius transformation of the special unitary matrix
`diag(e^{-it/2}, e^{it/2})`, Tau Ceti's `TauCeti.SU2.torusExp (-t / 2)`. -/
theorem diffeomorphSmul_circleExp (t : ℝ) :
    Diffeomorph.smul (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Circle.exp t) =
      mobiusHom (Matrix.specialUnitaryGroup.toPSL (TauCeti.SU2.torusExp (-t / 2))) := by
  refine Diffeomorph.ext fun x ↦ ?_
  rw [mobiusHom_apply, Matrix.specialUnitaryGroup.toPSL_apply, OnePoint.pslMk_smul,
    Diffeomorph.smul_apply]
  induction x using OnePoint.rec with
  | infty => simp [OnePoint.smul_infty_eq_ite]
  | coe z =>
    -- `e^{-it/2} * z / e^{it/2} = e^{-it} * z`
    have h : Complex.exp (-t / 2 * Complex.I) / Complex.exp (-(-t / 2 * Complex.I)) =
        (Complex.exp (t * Complex.I))⁻¹ := by
      rw [← Complex.exp_sub, ← Complex.exp_neg]
      ring_nf
    simp [OnePoint.smul_some_eq_ite, mul_div_right_comm _ z, h]

/-- Each rotation of the sphere by an element of the circle lies in `rotationSubgroup`: the
rotation by `u = e^{it}` is the Möbius transformation of the special unitary matrix
`diag(e^{-it/2}, e^{it/2})`. -/
theorem diffeomorphSmul_circle_mem_rotationSubgroup (u : Circle) :
    Diffeomorph.smul (𝓡 1) 𝓘(ℝ, ℂ) ∞ u ∈ rotationSubgroup := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective u
  exact mem_rotationSubgroup_iff.2 ⟨_, (diffeomorphSmul_circleExp t).symm⟩

/-- Each rotation of the sphere by an element of the circle is a Möbius transformation. -/
theorem diffeomorphSmul_circle_mem_mobiusSubgroup (u : Circle) :
    Diffeomorph.smul (𝓡 1) 𝓘(ℝ, ℂ) ∞ u ∈ mobiusSubgroup :=
  rotationSubgroup_le_mobiusSubgroup (diffeomorphSmul_circle_mem_rotationSubgroup u)

/-- **The rotations preserve the complex orientation** of the sphere, at every point: they are
Möbius transformations, which lie in `diffPlus`. -/
theorem _root_.OnePoint.isOrientationPreservingAt_circle_smul (u : Circle) (x : OnePoint ℂ) :
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (complexCurveOrientation ℂ (OnePoint ℂ)) (complexCurveOrientation ℂ (OnePoint ℂ))
      (u • · : OnePoint ℂ → OnePoint ℂ) x := by
  have := mobiusSubgroup_le_diffPlus (diffeomorphSmul_circle_mem_mobiusSubgroup u)
  rw [diffPlus_eq_orientationPreservingSubgroup_complexCurveOrientation,
    Diffeomorph.mem_orientationPreservingSubgroup_iff] at this
  exact this x

/-- The rotations of the sphere by the circle, as a homomorphism into `rotationSubgroup`: `u` goes
to the diffeomorphism `x ↦ u • x`. -/
noncomputable def circleRotationHom : Circle →* rotationSubgroup :=
  (Diffeomorph.smulContinuousMonoidHom (𝓡 1) 𝓘(ℝ, ℂ) ∞ Circle (OnePoint ℂ) :
    Circle →* TauCeti.Diff 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞).codRestrict rotationSubgroup
    fun u ↦ by
      rw [MonoidHom.coe_ofClass, Diffeomorph.smulContinuousMonoidHom_apply]
      exact diffeomorphSmul_circle_mem_rotationSubgroup u

/-- The diffeomorphism `circleRotationHom u` sends `x` to `u • x`. -/
@[simp]
theorem coe_circleRotationHom_apply (u : Circle) (x : OnePoint ℂ) :
    (circleRotationHom u : TauCeti.Diff 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞) x = u • x :=
  Diffeomorph.smulContinuousMonoidHom_apply_apply (I := 𝓡 1) u x

/-- As a diffeomorphism of the sphere, `circleRotationHom u` is the rotation
`Diffeomorph.smul (𝓡 1) 𝓘(ℝ, ℂ) ∞ u`. -/
theorem coe_circleRotationHom (u : Circle) :
    (circleRotationHom u : TauCeti.Diff 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞) =
      Diffeomorph.smul (𝓡 1) 𝓘(ℝ, ℂ) ∞ u := by
  ext x
  simp

/-- The rotations depend continuously on the element of the circle, for the subspace topology of
the weak Whitney topology on `rotationSubgroup`. -/
theorem continuous_circleRotationHom : Continuous circleRotationHom := by
  refine continuous_induced_rng.2 <| (map_continuous <| Diffeomorph.smulContinuousMonoidHom
    (𝓡 1) 𝓘(ℝ, ℂ) ∞ Circle (OnePoint ℂ)).congr fun u ↦ ?_
  ext x
  rw [Function.comp_apply, coe_circleRotationHom_apply,
    Diffeomorph.smulContinuousMonoidHom_apply_apply]

/-- The rotations of the sphere by the circle, as a homomorphism into the Möbius group: `u` goes
to the diffeomorphism `x ↦ u • x`. It is `circleRotationHom` followed by the inclusion of the
rotations into the Möbius group. -/
noncomputable def circleMobiusHom : Circle →* mobiusSubgroup :=
  (Subgroup.inclusion rotationSubgroup_le_mobiusSubgroup).comp circleRotationHom

/-- `circleMobiusHom` is `circleRotationHom` followed by the inclusion of `rotationSubgroup` into
the Möbius group. -/
theorem circleMobiusHom_def :
    circleMobiusHom =
      (Subgroup.inclusion rotationSubgroup_le_mobiusSubgroup).comp circleRotationHom :=
  (rfl)

/-- As a diffeomorphism of the sphere, the Möbius transformation `circleMobiusHom u` is the
rotation `circleRotationHom u`. -/
theorem coe_circleMobiusHom (u : Circle) :
    (circleMobiusHom u : TauCeti.Diff 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞) = circleRotationHom u :=
  (rfl)

/-- The diffeomorphism `circleMobiusHom u` sends `x` to `u • x`. -/
@[simp]
theorem coe_circleMobiusHom_apply (u : Circle) (x : OnePoint ℂ) :
    (circleMobiusHom u : TauCeti.Diff 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞) x = u • x := by
  rw [coe_circleMobiusHom, coe_circleRotationHom_apply]

/-- The rotations depend continuously on the element of the circle, for the subspace topology of
the weak Whitney topology on the Möbius group. -/
theorem continuous_circleMobiusHom : Continuous circleMobiusHom :=
  (continuous_inclusion rotationSubgroup_le_mobiusSubgroup).comp continuous_circleRotationHom

/-- The *rotation loop* of degree `n`: the loop `θ ↦ (z ↦ e^{2πinθ} • z)` of orientation
preserving diffeomorphisms of the sphere, parametrized by `AddCircle 1`. Since the circle acts
by `u • z = u⁻¹ * z`, it sends a finite point `z` to `e^{-2πinθ} * z`. -/
noncomputable def rotationLoop (n : ℤ) (θ : AddCircle (1 : ℝ)) : diffPlus :=
  Subgroup.inclusion mobiusSubgroup_le_diffPlus (circleMobiusHom (θ.toCircle ^ n))

/-- The rotation loop of degree `n` at `θ` is the rotation by `θ.toCircle ^ n`. -/
@[simp]
theorem rotationLoop_apply (n : ℤ) (θ : AddCircle (1 : ℝ)) (x : OnePoint ℂ) :
    (rotationLoop n θ : TauCeti.Diff 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞) x = θ.toCircle ^ n • x := by
  rw [rotationLoop, Subgroup.coe_inclusion, coe_circleMobiusHom_apply]

/-- The rotation loop is continuous for the subspace topology of the weak Whitney topology. -/
theorem continuous_rotationLoop (n : ℤ) : Continuous (rotationLoop n) :=
  (continuous_inclusion mobiusSubgroup_le_diffPlus).comp <| continuous_circleMobiusHom.comp <|
    (continuous_zpow n).comp AddCircle.continuous_toCircle

/-- The uncurried rotation loop `(θ, z) ↦ rotationLoop n θ z` is `Cᵏ` for every `k`. -/
theorem contMDiff_uncurry_rotationLoop (n : ℤ) {k : ℕ∞ω} :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) k fun p : AddCircle (1 : ℝ) × OnePoint ℂ ↦
      (rotationLoop n p.1 : TauCeti.Diff 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞) p.2 := by
  simp only [rotationLoop_apply]
  exact contMDiff_smul.comp
    (((TauCeti.contMDiff_zpow n).comp (AddCircle.contMDiff_toCircle (p := 1) k)).prodMap
      contMDiff_id)

/-- The rotation loop of degree `0` is constant at the identity. -/
@[simp]
theorem rotationLoop_zero (θ : AddCircle (1 : ℝ)) : rotationLoop 0 θ = 1 := by
  ext x
  simp

/-- Every rotation loop starts at the identity. -/
@[simp]
theorem rotationLoop_zero_right (n : ℤ) : rotationLoop n 0 = 1 := by
  ext x
  simp

/-- The rotation loops multiply pointwise as their degrees add. -/
theorem rotationLoop_add (n m : ℤ) (θ : AddCircle (1 : ℝ)) :
    rotationLoop (n + m) θ = rotationLoop n θ * rotationLoop m θ := by
  simp [rotationLoop, _root_.zpow_add]

/-- The rotation loop of degree `-n` is the pointwise inverse of that of degree `n`. -/
@[simp]
theorem rotationLoop_neg (n : ℤ) (θ : AddCircle (1 : ℝ)) :
    rotationLoop (-n) θ = (rotationLoop n θ)⁻¹ := by
  simp [rotationLoop, _root_.zpow_neg]

/-- The rotation loops divide pointwise as their degrees subtract. -/
theorem rotationLoop_sub (n m : ℤ) (θ : AddCircle (1 : ℝ)) :
    rotationLoop (n - m) θ = rotationLoop n θ * (rotationLoop m θ)⁻¹ := by
  rw [sub_eq_add_neg, rotationLoop_add, rotationLoop_neg]

/-- As a diffeomorphism of the sphere, `rotationLoop n θ` is the rotation
`circleRotationHom (θ.toCircle ^ n)`. -/
theorem coe_rotationLoop (n : ℤ) (θ : AddCircle (1 : ℝ)) :
    (rotationLoop n θ : TauCeti.Diff 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞) =
      circleRotationHom (θ.toCircle ^ n) :=
  (rfl)

/-- The rotation loop takes its values in `rotationSubgroup`. -/
theorem coe_rotationLoop_mem_rotationSubgroup (n : ℤ) (θ : AddCircle (1 : ℝ)) :
    (rotationLoop n θ : TauCeti.Diff 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞) ∈ rotationSubgroup :=
  coe_rotationLoop n θ ▸ (circleRotationHom _).property

section Homotopy

open scoped Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace

attribute [local instance] finrank_real_complex_fact' in
/-- **The rotations by `u ^ n` and by `u ^ (n + 2)` are smoothly homotopic through Möbius
transformations.** There is a family `h t u` of orientation preserving diffeomorphisms of the
sphere, for `t : ℝ` and `u` in the circle, each a Möbius transformation, which is the rotation
by `u ^ n` at `t = 0` and the rotation by `u ^ (n + 2)` at `t = 1`, and such that
`(t, u, x) ↦ h t u x` and `(t, u, x) ↦ (h t u)⁻¹ x` are smooth. -/
theorem exists_homotopy_circleMobiusHom_zpow_add_two (n : ℤ) :
    ∃ h : ℝ → Circle → diffPlus,
      (∀ u, h 0 u = Subgroup.inclusion mobiusSubgroup_le_diffPlus (circleMobiusHom (u ^ n))) ∧
      (∀ u, h 1 u =
        Subgroup.inclusion mobiusSubgroup_le_diffPlus (circleMobiusHom (u ^ (n + 2)))) ∧
      (∀ t u, (h t u : TauCeti.Diff 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞) ∈ mobiusSubgroup) ∧
      ContMDiff ((𝓘(ℝ, ℝ).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun p : (ℝ × Circle) × OnePoint ℂ ↦
          (h p.1.1 p.1.2 : TauCeti.Diff 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞) p.2) ∧
      ContMDiff ((𝓘(ℝ, ℝ).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun p : (ℝ × Circle) × OnePoint ℂ ↦
          ((h p.1.1 p.1.2)⁻¹ : TauCeti.Diff 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞) p.2) := by
  -- The Möbius transformation of `G (t, u)` is the homotopy.
  let G : ℝ × Circle → GL (Fin 2) ℂ := fun q ↦
    OnePoint.circleToGL (q.2 ^ n) * OnePoint.rotationJoin q.1 q.2 *
      (OnePoint.rotationJoin q.1 1)⁻¹
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ G := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
        fun q : ℝ × Circle ↦ OnePoint.circleToGL (q.2 ^ n) :=
      (OnePoint.contMDiff_circleToGL.of_le le_top).comp
        ((TauCeti.contMDiff_zpow n).comp contMDiff_snd)
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
        fun q : ℝ × Circle ↦ OnePoint.rotationJoin q.1 q.2 :=
      OnePoint.contMDiff_rotationJoin.of_le le_top
    have hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
        fun q : ℝ × Circle ↦ (q.1, (1 : Circle)) :=
      contMDiff_fst.prodMk contMDiff_const
    have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
        fun q : ℝ × Circle ↦ OnePoint.rotationJoin q.1 1 :=
      (h2.comp hc).congr fun _ ↦ rfl
    exact (h1.mul h2).mul h3.inv
  refine ⟨fun t u ↦ ⟨Diffeomorph.smul 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) 𝓘(ℝ, ℂ) ∞ (G (t, u)),
    mobiusSubgroup_le_diffPlus (diffeomorphSmul_GL_mem_mobiusSubgroup _)⟩,
    fun u ↦ ?_, fun u ↦ ?_, fun t u ↦ diffeomorphSmul_GL_mem_mobiusSubgroup _, ?_, ?_⟩
  · refine Subtype.ext <| Diffeomorph.ext fun x ↦ ?_
    simp only [Subgroup.coe_inclusion, coe_circleMobiusHom_apply, Diffeomorph.smul_apply, G,
      OnePoint.rotationJoin_zero, mul_inv_cancel_right, ← OnePoint.circle_smul_def]
  · refine Subtype.ext <| Diffeomorph.ext fun x ↦ ?_
    simp only [Subgroup.coe_inclusion, coe_circleMobiusHom_apply, Diffeomorph.smul_apply, G,
      OnePoint.rotationJoin_one_one, inv_one, mul_one, mul_smul, OnePoint.rotationJoin_one_smul,
      ← OnePoint.circle_smul_def, _root_.zpow_add, zpow_ofNat]
  · exact contMDiff_smul.comp ((hG.comp contMDiff_fst).prodMk contMDiff_snd)
  · refine (contMDiff_smul.comp ((hG.comp contMDiff_fst).inv.prodMk contMDiff_snd)).congr
      fun p ↦ ?_
    simp only [Function.comp_apply, Diffeomorph.inv_apply, Diffeomorph.smul_symm_apply]

end Homotopy

end SymplecticGeometry

end
