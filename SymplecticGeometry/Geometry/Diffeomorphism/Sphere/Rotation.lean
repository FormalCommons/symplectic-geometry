/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import SymplecticGeometry.Geometry.Diffeomorphism.Sphere.Mobius
public import SymplecticGeometry.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Instances.AddCircle
import SymplecticGeometry.Geometry.Diffeomorphism.Sphere.ComplexStructure
import SymplecticGeometry.Geometry.Diffeomorphism.LieGroup
import TauCeti.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Geometry.Manifold.Instances.AddCircle.Circle
import TauCeti.Geometry.Manifold.Instances.OnePoint.FirstJet
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.RepresentationTheory.SU2.Basic
import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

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
  and the Möbius action of `GL(2, ℂ)`.
* `SymplecticGeometry.circleRotationHom` and `SymplecticGeometry.circleMobiusHom`: the rotations
  as homomorphisms from the circle to `rotationSubgroup` and to the Möbius group
  `mobiusSubgroup`.
* `SymplecticGeometry.rotationLoop n`: the loop `θ ↦ (z ↦ e^{2πinθ} • z)` in `diffPlus`, on
  `AddCircle 1`.

## Main results

* `OnePoint.circle_smul_coe`, `OnePoint.circle_smul_infty`, `OnePoint.circle_smul_zero`: the
  rotation by `u` multiplies a finite point by `u⁻¹`, and fixes `∞` and `0`.
* `OnePoint.mfderiv_circle_smul_zero_apply`, `OnePoint.mfderiv_circle_smul_infty_apply`: its
  derivative is multiplication by `u⁻¹` at `0`, in the affine chart, and by `u` at `∞`, in the
  inverted chart.
* `OnePoint.contMDiff_circleToGL`: the map `circleToGL` is real analytic.
* `OnePoint.instContMDiffSMulCircle`: the action of the circle on the sphere is jointly `C^n` over
  `ℝ`, for every `n`, and so continuous (`OnePoint.instContinuousSMulCircle`).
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
* `SymplecticGeometry.rotationLoop_add`, `SymplecticGeometry.rotationLoop_neg` and
  `SymplecticGeometry.rotationLoop_sub`: the rotation loops multiply pointwise as their degrees
  add, and `SymplecticGeometry.coe_rotationLoop_mem_rotationSubgroup`: they take values in the
  rotations.

## Implementation notes

The map `OnePoint.circleToGL` is Tau Ceti's `TauCeti.diagGL` of the family `(u⁻¹, 1)` of units.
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
  TauCeti.diagGL.comp <| (MonoidHom.mulSingle (fun _ : Fin 2 ↦ ℂˣ) 0).comp <|
    Circle.toUnits.comp invMonoidHom

/-- The matrix of `circleToGL u` is `diag(u⁻¹, 1)`. -/
@[simp]
theorem coe_circleToGL (u : Circle) :
    (circleToGL u : Matrix (Fin 2) (Fin 2) ℂ) = !![(u : ℂ)⁻¹, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [circleToGL]

/-- The circle acts on the Riemann sphere by the rotations `u • z = u⁻¹ * z`, the Möbius
transformations of the matrices `diag(u⁻¹, 1)`. -/
noncomputable instance circleAction : MulAction Circle (OnePoint ℂ) :=
  MulAction.compHom (OnePoint ℂ) circleToGL

/-- The rotation by `u` is the Möbius transformation of `circleToGL u`. -/
theorem circle_smul_def (u : Circle) (x : OnePoint ℂ) : u • x = circleToGL u • x :=
  (rfl)

/-- The rotation by `u` multiplies a finite point of the sphere by `u⁻¹`. -/
@[simp]
theorem circle_smul_coe (u : Circle) (z : ℂ) : u • (z : OnePoint ℂ) = ((u : ℂ)⁻¹ * z : ℂ) := by
  rw [circle_smul_def, smul_some_eq_ite]
  simp

/-- The rotations fix the point at infinity. -/
@[simp]
theorem circle_smul_infty (u : Circle) : u • (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) := by
  rw [circle_smul_def, smul_infty_eq_ite]
  simp

/-- The rotations fix `0`. -/
theorem circle_smul_zero (u : Circle) : u • ((0 : ℂ) : OnePoint ℂ) = (0 : ℂ) := by
  simp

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
  -- On the circle `u⁻¹ = conj u`, so the matrix is a real affine function of `u`.
  have hA : ContDiff ℝ ω fun z : ℂ ↦
      (starRingEnd ℂ z) • !![(1 : ℂ), 0; 0, 0] + !![(0 : ℂ), 0; 0, 1] :=
    (Complex.conjCLE.contDiff.smul contDiff_const).add contDiff_const
  refine (hA.comp_contMDiff hc).congr fun u ↦ ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [← Circle.coe_inv_eq_conj]

/-- The action of the circle on the Riemann sphere, regarded as a real surface, is jointly `Cⁿ`
for every `n`. -/
instance instContMDiffSMulCircle (n : ℕ∞ω) :
    ContMDiffSMul (𝓡 1) 𝓘(ℝ, ℂ) n Circle (OnePoint ℂ) :=
  MulAction.contMDiffSMul_compHom (contMDiff_circleToGL.of_le le_top)

/-- The action of the circle on the Riemann sphere is continuous. -/
instance instContinuousSMulCircle : ContinuousSMul Circle (OnePoint ℂ) :=
  ContMDiffSMul.continuousSMul (I := 𝓡 1) (I' := 𝓘(ℝ, ℂ)) 0

end Smooth

end OnePoint

namespace SymplecticGeometry

open scoped TauCeti.DiffeomorphWeakWhitney TauCeti.ComplexManifold

/-- Each rotation of the sphere by an element of the circle lies in `rotationSubgroup`: the
rotation by `u = e^{it}` is the Möbius transformation of the special unitary matrix
`diag(e^{-it/2}, e^{it/2})`. -/
theorem diffeomorphSmul_circle_mem_rotationSubgroup (u : Circle) :
    Diffeomorph.smul (𝓡 1) 𝓘(ℝ, ℂ) ∞ u ∈ rotationSubgroup := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective u
  refine mem_rotationSubgroup_iff.2 ⟨TauCeti.SU2.torusExp (-t / 2), Diffeomorph.ext fun x ↦ ?_⟩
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

end SymplecticGeometry

end
