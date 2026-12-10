/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Metric
public import SymplecticGeometry.Topology.VectorBundle.Associated.Basic
public import TauCeti.Topology.VectorBundle.Associated.Circle.Character
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Hermitian.CircleBundle
import SymplecticGeometry.Analysis.Normed.Operator.LinearIsometryEquiv

/-!
# Powers of a principal circle bundle

For an integer `k`, the circle acts on `ℂ` with weight `k`, by `g • z = g ^ k * z`. This file
gives this action a type of its own, `SymplecticGeometry.PowerModel k`, a copy of `ℂ` with its
normed, inner product and module structures, and for a principal `Circle`-bundle `P → B` it
defines the complex line bundle `SymplecticGeometry.PowerBundle P k`, Tau Ceti's associated bundle
`TauCeti.AssociatedBundle Circle P (PowerModel k)`. Its point `[p, z]` satisfies
`[p · g, z] = [p, g ^ k z]` (`SymplecticGeometry.PowerBundle.mk_op_smul`). A point `p` of a fibre
of `P` gives the unitary frame `[p, 1]` of the fibre of `PowerBundle P k`, and the coordinate in
that frame is the linear isometry `SymplecticGeometry.PowerBundle.frameEquiv p` onto `ℂ`. The
coordinates of a pair of vectors in that frame are the real linear isometry
`SymplecticGeometry.PowerBundle.pairFrameEquiv p` onto `ℂ × ℂ`, both with the max norm.

When `P` is the bundle of unitary frames of a Hermitian line bundle `L` (the principal
`Circle`-bundle of `Geometry/Manifold/VectorBundle/Hermitian/CircleBundle.lean`), `PowerBundle P k`
stands for the `k`-th tensor power of `L` (of its dual when `k < 0`). For `k = 1` the file
identifies it with `L`: `SymplecticGeometry.PowerBundle.powerOneEquiv` sends the class `[φ, z]` of
a unitary frame `φ` to `φ z`, fibre by fibre, and it and its inverse are continuous on total
spaces, in the form that Tau Ceti's `TauCeti.complexEulerClass_eq_of_fiberwise` takes.
`PowerBundle P k` is built as an associated bundle, and not as an iterated tensor product, so
that its model fibre is `ℂ` for every `k`.

A separate type for each `k` is needed because the instance arguments of Tau Ceti's construction
fix the action of `Circle` on the model fibre. Through its `ℂ`-module structure the type also has
Mathlib's action of weight one (`Circle.instSMul`, `Circle.instMulAction`,
`Circle.instDistribMulAction`); the instances of weight `k` here have higher priority, and
`PowerModel.smul_def` rewrites them as multiplication by `(g : ℂ) ^ k`. The model instances
follow those of Tau Ceti's `TauCeti.SpinCStructure.DeterminantModel`, with the action built by
`DistribMulAction.compHom` as there, and the proof of
`SymplecticGeometry.PowerModel.instContMDiffSMul` follows that of Tau Ceti's
`Circle.instContMDiffSMul`. The bundle declarations adapt Tau Ceti's declarations for the
determinant line of a `Spinᶜ` structure: `SymplecticGeometry.PowerBundle` adapts
`TauCeti.SpinCStructure.determinantLine`, `SymplecticGeometry.PowerBundle.finrank_eq_one` adapts
`TauCeti.SpinCStructure.finrank_determinantLine`, and `SymplecticGeometry.PowerBundle.mk_op_smul`
adapts `TauCeti.SpinCStructure.mk_ofCircle_smul_determinantLine`.
`SymplecticGeometry.PowerBundle.powerOneEquiv`, `SymplecticGeometry.PowerBundle.powerOneEquiv_mk`
and `SymplecticGeometry.PowerBundle.powerOneEquiv_symm_apply` adapt Tau Ceti's
`TauCeti.OrthonormalFrameBundle.associatedLinearIsometryEquiv`,
`TauCeti.OrthonormalFrameBundle.associatedLinearIsometryEquiv_mk` and
`TauCeti.OrthonormalFrameBundle.associatedLinearIsometryEquiv_symm_apply`, from the group
`unitary (ℂ →L[ℂ] ℂ)` to `Circle`, and `SymplecticGeometry.PowerBundle.continuous_powerOneEquiv`
follows the continuity proof of `TauCeti.OrthonormalFrameBundle.associatedBundleHomeomorph`; the
continuity of the inverse comes from Tau Ceti's `TauCeti.continuous_bundle_symm`.

The structures of `PowerBundle P k` come from Tau Ceti, except the compatibility of the real and
complex scalars on the fibres, `TauCeti.AssociatedBundle.instIsScalarTower` of
`SymplecticGeometry/Topology/VectorBundle/Associated/Basic.lean`:

* complex (and real) vector bundle, from `Topology/VectorBundle/Associated/Basic.lean`;
* fibrewise norms, real and Hermitian inner products and the continuity of the norm, from
  `Topology/VectorBundle/Associated/Metric.lean`, since the action is isometric;
* for a smooth principal bundle over a real manifold, the smooth vector bundle structure
  (`SymplecticGeometry.PowerBundle.contMDiffVectorBundle`) and the smoothness of the metric, from
  `Geometry/Manifold/VectorBundle/Associated/` (`Basic.lean` and `Metric.lean`), since the action
  is smooth (`SymplecticGeometry.PowerModel.instContMDiffSMul`).

The bundle of weight `k` is Tau Ceti's line of the character `z ↦ zᵏ` of `Circle`: `PowerModel k`
and `TauCeti.CharacterLine` are both `ℂ` with that action, and Tau Ceti's
`TauCeti.PrincipalBundle.Extend.continuous_associatedEquivOfEquivariant` identifies both bundles
with the line of the extension of `P` along the character. So the Euler class
(`TauCeti.complexEulerClass`) of `PowerBundle P k` is Tau Ceti's
`TauCeti.PrincipalBundle.characterFirstChernClass` of that character
(`SymplecticGeometry.PowerBundle.complexEulerClass_eq_characterFirstChernClass`), and Tau Ceti's
`TauCeti.PrincipalBundle.characterFirstChernClass_zpow` makes it `k` times the class of
`PowerBundle P 1`, over every base. Through `powerOneEquiv`, for the unitary frames of a Hermitian
line bundle `V`, the class of `PowerBundle P 1` is that of `V`
(`SymplecticGeometry.PowerBundle.complexEulerClass_one`), so the class of weight `k` is `k` times
the class of `V` (`SymplecticGeometry.PowerBundle.complexEulerClass_power`).
When the Hermitian structure of `V` comes from a smooth metric `g` invariant under `i`, rather
than from instances, the same holds with `e(V)` taken for `V`'s own vector bundle structure
(`SymplecticGeometry.PowerBundle.zsmul_complexEulerClass_eq_of_metric`); for `k = 1`, the class
of `V` is that of `PowerBundle P 1`
(`SymplecticGeometry.PowerBundle.complexEulerClass_eq_of_metric`).

The file states the instances that Tau Ceti's files ask of the model fibre, and checks the
structures of the bundle by `example`s.

## Main definitions

* `SymplecticGeometry.PowerModel k`: `ℂ` with the circle acting by `g • z = g ^ k * z`.
* `SymplecticGeometry.PowerBundle P k`: the complex line bundle `P ×_{Circle} ℂ` of weight `k`.
* `SymplecticGeometry.PowerBundle.powerOneEquiv`: for the unitary frames of a Hermitian line bundle
  `V`, the fibrewise identification of the bundle of weight one with `V`.

## Main results

* `SymplecticGeometry.PowerBundle.mk_op_smul`: `[p · g, z] = (g : ℂ) ^ k • [p, z]`.
* `SymplecticGeometry.PowerBundle.mk_one_ne_zero`: `[p, 1] ≠ 0`.
* `SymplecticGeometry.PowerBundle.finrank_eq_one`: the fibres are complex lines.
* `SymplecticGeometry.PowerBundle.finrank_real_eq_two`: the fibres have real dimension two.
* `SymplecticGeometry.PowerBundle.frameEquiv_smul_mk_one`: `frameEquiv p₀ v • [p₀, 1] = v`.
* `SymplecticGeometry.PowerBundle.mk_eq_smul_mk`: `[p, x] = (g ^ k * x) • [p₀, 1]` for `p = p₀ · g`.
* `SymplecticGeometry.PowerModel.finrank_real_eq_two`: the model fibre has real dimension two.
* `SymplecticGeometry.PowerBundle.contMDiffVectorBundle`: for a smooth principal bundle, a smooth
  vector bundle.
* `SymplecticGeometry.PowerBundle.continuous_powerOneEquiv`,
  `SymplecticGeometry.PowerBundle.continuous_powerOneEquiv_symm`: `powerOneEquiv` and its inverse
  are continuous on total spaces.
* `SymplecticGeometry.PowerBundle.complexEulerClass_eq_characterFirstChernClass`: the Euler class
  of `PowerBundle P k` is Tau Ceti's first Chern class of the line of the character `z ↦ zᵏ`.
* `SymplecticGeometry.PowerBundle.complexEulerClass_eq_zsmul`:
  `e(PowerBundle P k) = k • e(PowerBundle P 1)`.
* `SymplecticGeometry.PowerBundle.complexEulerClass_one`: for the unitary frames of a Hermitian
  line bundle `V`, the Euler class of the bundle of weight one is `e(V)`.
* `SymplecticGeometry.PowerBundle.complexEulerClass_power`: for the unitary frames of a Hermitian
  line bundle `V`, the Euler class of the bundle of weight `k` is `k • e(V)`.
* `SymplecticGeometry.PowerBundle.zsmul_complexEulerClass_eq_of_metric`: the same for the unitary
  frames of a smooth line bundle `V` with an `i`-invariant smooth metric.
* `SymplecticGeometry.PowerBundle.complexEulerClass_eq_of_metric`: its case `k = 1`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
  (the powers of the prequantum line bundle).
* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996].
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, volume I, Chapter I, §5
  (associated bundles).
-/

public section

noncomputable section

open Bundle MulOpposite Module TauCeti
open scoped Manifold ContDiff InnerProductSpace

namespace SymplecticGeometry

/-! ### The model fibre -/

/-- The **model fibre of weight `k`**: a copy of `ℂ`, on which the circle acts by
`g • z = g ^ k * z`. -/
@[expose] def PowerModel (_k : ℤ) : Type := ℂ

namespace PowerModel

variable {k : ℤ}

instance instNormedAddCommGroup : NormedAddCommGroup (PowerModel k) :=
  inferInstanceAs (NormedAddCommGroup ℂ)

instance instInnerProductSpace : InnerProductSpace ℂ (PowerModel k) :=
  inferInstanceAs (InnerProductSpace ℂ ℂ)

instance instInnerProductSpaceReal : InnerProductSpace ℝ (PowerModel k) :=
  inferInstanceAs (InnerProductSpace ℝ ℂ)

instance instIsScalarTower : IsScalarTower ℝ ℂ (PowerModel k) :=
  inferInstanceAs (IsScalarTower ℝ ℂ ℂ)

instance instFiniteDimensional : FiniteDimensional ℂ (PowerModel k) :=
  inferInstanceAs (FiniteDimensional ℂ ℂ)

instance instFiniteDimensionalReal : FiniteDimensional ℝ (PowerModel k) :=
  inferInstanceAs (FiniteDimensional ℝ ℂ)

/-- The model fibre of weight `k` as `ℂ`. -/
def toComplex : PowerModel k ≃ₗᵢ[ℂ] ℂ := LinearIsometryEquiv.refl ℂ ℂ

/-- The model fibre of weight `k` as `ℂ`, as a real continuous linear equivalence: the map
`PowerModel.toComplex` with scalars restricted to `ℝ`. -/
def toComplexReal : PowerModel k ≃L[ℝ] ℂ :=
  (toComplex (k := k)).toContinuousLinearEquiv.restrictScalars ℝ

/-- `PowerModel.toComplexReal` agrees with `PowerModel.toComplex` as a function. -/
@[simp]
theorem toComplexReal_apply (w : PowerModel k) : toComplexReal w = toComplex w :=
  ContinuousLinearEquiv.restrictScalars_apply ℝ _ w

/-- The inverse of `PowerModel.toComplexReal` agrees with that of `PowerModel.toComplex`. -/
@[simp]
theorem toComplexReal_symm_apply (w : ℂ) : toComplexReal.symm w = (toComplex (k := k)).symm w :=
  toComplexReal.injective (by
    rw [ContinuousLinearEquiv.apply_symm_apply, toComplexReal_apply,
      LinearIsometryEquiv.apply_symm_apply])

variable (k) in
/-- The model fibre has complex dimension one. -/
theorem finrank_eq_one : finrank ℂ (PowerModel k) = 1 :=
  (toComplex (k := k)).finrank_eq.trans (finrank_self ℂ)

/-- The model fibre has complex dimension one, as a `Fact` for instance arguments. -/
instance instFactFinrankEqOne : Fact (finrank ℂ (PowerModel k) = 1) :=
  ⟨finrank_eq_one k⟩

variable (k) in
/-- The model fibre has real dimension two. -/
theorem finrank_real_eq_two : finrank ℝ (PowerModel k) = 2 :=
  finrank_real_eq_two_of_finrank_complex_eq_one (finrank_eq_one k)

/-- The circle acts on the model fibre of weight `k` by multiplication by `g ^ k`, through the
homomorphism `g ↦ (g : ℂ) ^ k` and the `ℂ`-module structure. -/
instance (priority := high) instDistribMulAction : DistribMulAction Circle (PowerModel k) :=
  DistribMulAction.compHom (PowerModel k) (Circle.coeHom.comp (zpowGroupHom k))

/-- The action of weight `k`, rather than the action through the `ℂ`-module structure. -/
instance (priority := high) instSMul : SMul Circle (PowerModel k) :=
  instDistribMulAction.toSMul

/-- The action of weight `k`, rather than the action through the `ℂ`-module structure. -/
instance (priority := high) instMulAction : MulAction Circle (PowerModel k) :=
  instDistribMulAction.toMulAction

/-- The action of `g` on the model fibre of weight `k` is scalar multiplication by `g ^ k`. -/
theorem smul_def (g : Circle) (w : PowerModel k) : g • w = ((g : ℂ) ^ k) • w :=
  (rfl)

/-- `g` acts on the model fibre of weight `k` by multiplication by `g ^ k`. -/
@[simp]
theorem toComplex_smul (g : Circle) (w : PowerModel k) :
    toComplex (g • w) = (g : ℂ) ^ k * toComplex w := by
  rw [smul_def, map_smul, smul_eq_mul]

/-- The real inner product of the model fibre is the real part of its Hermitian inner product. -/
theorem real_inner_eq_re_inner (u w : PowerModel k) : inner ℝ u w = (inner ℂ u w).re :=
  _root_.real_inner_eq_re_inner ℂ u w

instance instSMulCommClass : SMulCommClass Circle ℂ (PowerModel k) where
  smul_comm g c w := smul_comm ((g : ℂ) ^ k) c w

instance instSMulCommClassReal : SMulCommClass Circle ℝ (PowerModel k) where
  smul_comm g c w := smul_comm ((g : ℂ) ^ k) c w

instance instContinuousSMul : ContinuousSMul Circle (PowerModel k) where
  continuous_smul := by
    have h : Continuous fun p : Circle × PowerModel k ↦ ((p.1 ^ k : Circle) : ℂ) • p.2 :=
      (continuous_subtypeVal.comp ((continuous_zpow (G := Circle) k).comp continuous_fst)).smul
        continuous_snd
    exact h.congr fun p ↦ by rw [Circle.coe_zpow, smul_def]

instance instIsIsometricSMul : IsIsometricSMul Circle (PowerModel k) where
  isometry_smul g := AddMonoidHomClass.isometry_of_norm (DistribSMul.toAddMonoidHom _ g)
    fun w ↦ by
      rw [DistribSMul.toAddMonoidHom_apply, smul_def, norm_smul, norm_zpow, Circle.norm_coe,
        one_zpow, one_mul]

attribute [local instance] finrank_real_complex_fact'

/-- The circle acts smoothly on the model fibre of weight `k`. -/
instance instContMDiffSMul {n : ℕ∞ω} :
    ContMDiffSMul (𝓡 1) 𝓘(ℝ, PowerModel k) n Circle (PowerModel k) where
  contMDiff_smul := by
    -- The action is multiplication by the image of `g ^ k` in `ℂ`.
    have hsmul : ContDiff ℝ n fun p : ℂ × PowerModel k ↦ p.1 • p.2 :=
      contDiff_fst.smul contDiff_snd
    exact (hsmul.comp_contMDiff (((contMDiff_coe_sphere.comp
      (contMDiff_zpow (I := 𝓡 1) (G := Circle) k)).comp contMDiff_fst).prodMk_space
        contMDiff_snd)).congr
      fun p ↦ by
        rw [Function.comp_apply, smul_def]
        exact congrArg (· • p.2) (Circle.coe_zpow p.1 k).symm
end PowerModel

/-! ### The bundle of weight `k` -/

variable {B : Type*} [TopologicalSpace B] (P : B → Type*) [TopologicalSpace (TotalSpace Circle P)]
  [∀ b, TopologicalSpace (P b)] [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)]
  [PrincipalBundle Circle P]

/-- The **complex line bundle of weight `k`** of a principal `Circle`-bundle `P`: the associated
bundle `P ×_{Circle} ℂ` for the action `g • z = g ^ k * z`. -/
abbrev PowerBundle (k : ℤ) : B → Type _ :=
  AssociatedBundle Circle P (PowerModel k)

namespace PowerBundle

variable {P} {k : ℤ}

/-- **The circle acts with weight `k`**: `[p · g, z] = g ^ k • [p, z]`. -/
theorem mk_op_smul {b : B} (p : P b) (g : Circle) (z : PowerModel k) :
    AssociatedBundle.mk Circle (op g • p) z =
      ((g : ℂ) ^ k) • (AssociatedBundle.mk Circle p z : PowerBundle P k b) := by
  rw [AssociatedBundle.mk_smul, PowerModel.smul_def, AssociatedBundle.mk_smul_scalar]

/-- The class `[p, 1]` in a fibre of `PowerBundle P k` is nonzero. -/
theorem mk_one_ne_zero {b : B} (p : P b) :
    (AssociatedBundle.mk Circle p (PowerModel.toComplex.symm 1) : PowerBundle P k b) ≠ 0 :=
  norm_ne_zero_iff.1 (by simp)

variable (P k) in
/-- The fibres of `PowerBundle P k` are complex lines. -/
theorem finrank_eq_one (b : B) : finrank ℂ (PowerBundle P k b) = 1 := by
  rw [AssociatedBundle.finrank_eq ℂ Circle _ P b, PowerModel.finrank_eq_one]

variable (P k) in
/-- The fibres of `PowerBundle P k` have real dimension two. -/
theorem finrank_real_eq_two (b : B) : finrank ℝ (PowerBundle P k b) = 2 :=
  finrank_real_eq_two_of_finrank_complex_eq_one (finrank_eq_one P k b)

/-- The coordinate of the fibre of `PowerBundle P k` at `b` in the unitary frame `[p, 1]` given by
a point `p` of the fibre of `P`: the complex linear isometry onto `ℂ` that sends the class `[p, w]`
to `w` (`SymplecticGeometry.PowerBundle.frameEquiv_mk`). -/
def frameEquiv {b : B} (p : P b) : PowerBundle P k b ≃ₗᵢ[ℂ] ℂ :=
  (AssociatedBundle.mkLinearIsometryEquiv ℂ Circle p).symm.trans PowerModel.toComplex

theorem frameEquiv_def {b : B} (p : P b) :
    frameEquiv (k := k) p =
      (AssociatedBundle.mkLinearIsometryEquiv ℂ Circle p).symm.trans PowerModel.toComplex :=
  (rfl)

/-- The coordinate of a class `[q, w]` in the frame `[p, 1]` is `g ^ k * w`, where `g` is the
division of `q` by `p`, so that `q = p · g`. -/
theorem frameEquiv_apply_mk {b : B} (p q : P b) (w : PowerModel k) :
    frameEquiv p (AssociatedBundle.mk Circle q w : PowerBundle P k b) =
      (PrincipalBundle.division Circle p q : ℂ) ^ k * PowerModel.toComplex w := by
  rw [frameEquiv_def, LinearIsometryEquiv.trans_apply,
    AssociatedBundle.mkLinearIsometryEquiv_symm_apply_mk, PowerModel.toComplex_smul]

/-- The coordinate of the class `[p, w]` in the frame `[p, 1]` is `w`, as a complex number. -/
@[simp]
theorem frameEquiv_mk {b : B} (p : P b) (w : PowerModel k) :
    frameEquiv p (AssociatedBundle.mk Circle p w : PowerBundle P k b) = PowerModel.toComplex w := by
  rw [frameEquiv_apply_mk, PrincipalBundle.division_self, Circle.coe_one, one_zpow, one_mul]

/-- The vector of coordinate `w` in the frame `[p, 1]` is the class `[p, w]`, with `w` seen in
the model fibre `PowerModel k`. -/
@[simp]
theorem frameEquiv_symm_apply {b : B} (p : P b) (w : ℂ) :
    (frameEquiv (k := k) p).symm w = AssociatedBundle.mk Circle p (PowerModel.toComplex.symm w) :=
  (frameEquiv p).injective <| by simp

/-- Every vector `v` of the fibre of `PowerBundle P k` at `b` is the multiple of the unit vector
`[p₀, 1]` by its coordinate `frameEquiv p₀ v` in that frame, for any point `p₀` of the fibre of
`P` at `b`. -/
theorem frameEquiv_smul_mk_one {b : B} (p₀ : P b) (v : PowerBundle P k b) :
    (frameEquiv p₀ v • AssociatedBundle.mk Circle p₀ (PowerModel.toComplex.symm 1) :
      PowerBundle P k b) = v :=
  (frameEquiv p₀).injective <| by simp

/-- The coordinates of a pair of vectors of the fibre of `PowerBundle P k` at `b` in the unitary
frame `[p, 1]`: the real linear isometry onto `ℂ × ℂ`, both with the norm of the larger
component, that applies `SymplecticGeometry.PowerBundle.frameEquiv p` to each component. -/
def pairFrameEquiv {b : B} (p : P b) :
    PowerBundle P k b × PowerBundle P k b ≃ₗᵢ[ℝ] ℂ × ℂ :=
  ((frameEquiv p).restrictScalars ℝ).prodCongr ((frameEquiv p).restrictScalars ℝ)

@[simp]
theorem pairFrameEquiv_apply {b : B} (p : P b) (w : PowerBundle P k b × PowerBundle P k b) :
    pairFrameEquiv p w = (frameEquiv p w.1, frameEquiv p w.2) :=
  by simp [pairFrameEquiv]

@[simp]
theorem pairFrameEquiv_symm_apply {b : B} (p : P b) (w : ℂ × ℂ) :
    (pairFrameEquiv (k := k) p).symm w = ((frameEquiv p).symm w.1, (frameEquiv p).symm w.2) :=
  by simp [pairFrameEquiv]

/-- Every point `[p, x]` of a fibre of `PowerBundle P k` is a multiple of `[p₀, 1]`, for any point
`p₀` of the same fibre of `P`: the factor is `g ^ k * x`, where `g` is the division of `p`
by `p₀`, so that `p = p₀ · g`. -/
theorem mk_eq_smul_mk {b : B} (p₀ p : P b) (x : PowerModel k) :
    AssociatedBundle.mk Circle p x =
      (((PrincipalBundle.division Circle p₀ p : ℂ) ^ k * PowerModel.toComplex x) •
        AssociatedBundle.mk Circle p₀ (PowerModel.toComplex.symm 1) : PowerBundle P k b) := by
  rw [← frameEquiv_apply_mk, frameEquiv_smul_mk_one]

/-! The vector bundle and metric structures of Tau Ceti apply. -/

example : VectorBundle ℂ (PowerModel k) (PowerBundle P k) := inferInstance

example : VectorBundle ℝ (PowerModel k) (PowerBundle P k) := inferInstance

example (b : B) : InnerProductSpace ℂ (PowerBundle P k b) := inferInstance

example (b : B) : InnerProductSpace ℝ (PowerBundle P k b) := inferInstance

example (b : B) : IsScalarTower ℝ ℂ (PowerBundle P k b) := inferInstance

example : ContinuousFiberNorm (PowerModel k) (PowerBundle P k) := inferInstance

example {b : B} (p : P b) (z w : PowerModel k) :
    ⟪(AssociatedBundle.mk Circle p z : PowerBundle P k b), AssociatedBundle.mk Circle p w⟫_ℂ =
      ⟪z, w⟫_ℂ :=
  AssociatedBundle.inner_mk p z w

example {b : B} (p : P b) (z : PowerModel k) :
    ‖(AssociatedBundle.mk Circle p z : PowerBundle P k b)‖ = ‖z‖ :=
  AssociatedBundle.norm_mk p z

/-! ### Smooth structure -/

section Smooth

attribute [local instance] finrank_real_complex_fact'

variable {n : ℕ∞ω} {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B]
  [ContMDiffFiberBundle n Circle P IB (𝓡 1)]

/-- For a smooth principal `Circle`-bundle, `PowerBundle P k` is a smooth real vector bundle. -/
instance contMDiffVectorBundle :
    ContMDiffVectorBundle n (PowerModel k) (PowerBundle P k) IB :=
  AssociatedBundle.contMDiffVectorBundle (𝓡 1)

example : IsContMDiffRiemannianBundle IB n (PowerModel k) (PowerBundle P k) := inferInstance

/- The smooth circle bundle of `Hermitian/CircleBundle.lean` applies to `PowerBundle P k` with its
own fibre instances, those of Tau Ceti's associated-bundle metric. -/
example [IsManifold IB n B] :
    ContMDiffFiberBundle n Circle
      (OrthonormalFrameBundle.Fiber ℂ (PowerModel k) (PowerBundle P k) ℂ) IB (𝓡 1) :=
  Bundle.contMDiffFiberBundle_circleFiber

example [IsManifold IB n B] [IB.Boundaryless] [FiniteDimensional ℝ EB] (hn : 1 ≤ n) (z : Circle)
    {b : B} (φ : OrthonormalFrameBundle.Fiber ℂ (PowerModel k) (PowerBundle P k) ℂ b) :
    Bundle.circleBundleDiffeomorph IB hn (ManifoldTotalSpace.homeomorph _ _ ⟨b, op z • φ⟩) =
      z • Bundle.circleBundleDiffeomorph IB hn (ManifoldTotalSpace.homeomorph _ _ ⟨b, φ⟩) :=
  Bundle.circleBundleDiffeomorph_op_smul hn z φ

end Smooth

/-! ### The bundle of weight one of a Hermitian line bundle -/

section PowerOne

open OrthonormalFrameBundle

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [Fact (finrank ℂ F = 1)] {V : B → Type*} [∀ b, NormedAddCommGroup (V b)]
  [∀ b, InnerProductSpace ℂ (V b)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [ContinuousFiberNorm F V]

variable (F V) in
/-- For a Hermitian line bundle `V` with its principal `Circle`-bundle of unitary frames, the
fibre at `b` of the bundle of weight one is identified with `V b`, complex linearly and
isometrically, by sending the class `[φ, z]` of a unitary frame `φ` to `φ z`
(`SymplecticGeometry.PowerBundle.powerOneEquiv_mk`). -/
def powerOneEquiv (b : B) : PowerBundle (Fiber ℂ F V ℂ) 1 b ≃ₗᵢ[ℂ] V b :=
  let p₀ := (FiberBundle.homeomorphAt Circle (Fiber ℂ F V ℂ) b).symm 1
  (frameEquiv p₀).trans p₀.frame

/-- `powerOneEquiv` sends the class `[φ, z]` to `φ z`. -/
@[simp]
theorem powerOneEquiv_mk {b : B} (φ : Fiber ℂ F V ℂ b) (z : PowerModel 1) :
    powerOneEquiv F V b (AssociatedBundle.mk Circle φ z) = φ.frame (PowerModel.toComplex z) := by
  rw [powerOneEquiv, LinearIsometryEquiv.trans_apply, frameEquiv_apply_mk, zpow_one,
    ← Fiber.frame_op_circle_smul_apply, PrincipalBundle.smul_division]

/-- The inverse of `powerOneEquiv` writes `w : V b` in a unitary frame `φ` as `[φ, φ⁻¹ w]`. -/
theorem powerOneEquiv_symm_apply {b : B} (φ : Fiber ℂ F V ℂ b) (w : V b) :
    (powerOneEquiv F V b).symm w =
      AssociatedBundle.mk Circle φ (PowerModel.toComplex.symm (φ.frame.symm w)) :=
  (powerOneEquiv F V b).injective <| by simp

/-- The map of total spaces induced by `powerOneEquiv` is continuous. -/
theorem continuous_powerOneEquiv :
    Continuous fun v : TotalSpace (PowerModel 1) (PowerBundle (Fiber ℂ F V ℂ) 1) ↦
      TotalSpace.mk' F v.proj (powerOneEquiv F V v.proj v.snd) := by
  rw [(AssociatedBundle.isOpenQuotientMap_totalSpaceMk_mk Circle (Fiber ℂ F V ℂ)
    (PowerModel 1)).isQuotientMap.continuous_iff]
  refine (continuous_totalSpace_frame_apply.comp
    (Bundle.isInducing_totalSpaceMk'_circleFiber.continuous.prodMap
      PowerModel.toComplex.continuous)).congr fun ⟨⟨b, φ⟩, z⟩ ↦ ?_
  rw [Function.comp_apply, Prod.map_apply]
  simp

/-- The map of total spaces induced by the inverse of `powerOneEquiv` is continuous. -/
theorem continuous_powerOneEquiv_symm :
    Continuous fun v : TotalSpace F V ↦
      TotalSpace.mk' (PowerModel 1) (E := PowerBundle (Fiber ℂ F V ℂ) 1) v.proj
        ((powerOneEquiv F V v.proj).symm v.snd) :=
  continuous_bundle_symm (fun b ↦ (powerOneEquiv F V b).toContinuousLinearEquiv)
    continuous_powerOneEquiv

end PowerOne

end PowerBundle

/-! ### The Euler classes of the bundles of weight `k` -/

namespace PowerBundle

section EulerClass

variable {B : Type} [TopologicalSpace B]
  (P : B → Type) [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)] [PrincipalBundle Circle P]

/-- **The bundle of weight `k` is the line of the character `z ↦ zᵏ`**: the Euler class of
`PowerBundle P k` is Tau Ceti's first Chern class of the line of the `k`-th power of the identity
character of `Circle`. -/
theorem complexEulerClass_eq_characterFirstChernClass (k : ℤ) :
    complexEulerClass (r := 0) (PowerModel k) (PowerBundle P k) (PowerModel.finrank_eq_one _) =
      PrincipalBundle.characterFirstChernClass P (ContinuousMonoidHom.id Circle ^ k) := by
  rw [PrincipalBundle.characterFirstChernClass_eq_extend, lineFirstChernClass_def]
  -- `PowerModel.toComplex` intertwines the action of weight `k` with that of the character.
  refine complexEulerClass_eq_of_fiberwise _ _
    (PrincipalBundle.Extend.continuous_associatedEquivOfEquivariant (P := P)
      ((ContinuousMonoidHom.id Circle ^ k : Circle →ₜ* Circle) : Circle →* Circle)
      (map_continuous (ContinuousMonoidHom.id Circle ^ k))
      (PowerModel.toComplex (k := k)).toContinuousLinearEquiv fun g w ↦ ?_)
  simp [Circle.smul_def]

/-- The Euler class of `PowerBundle P k` is `k` times that of `PowerBundle P 1`. -/
theorem complexEulerClass_eq_zsmul (k : ℤ) :
    complexEulerClass (r := 0) (PowerModel k) (PowerBundle P k) (PowerModel.finrank_eq_one _) =
      k • complexEulerClass (r := 0) (PowerModel 1) (PowerBundle P 1)
        (PowerModel.finrank_eq_one _) := by
  rw [complexEulerClass_eq_characterFirstChernClass, complexEulerClass_eq_characterFirstChernClass,
    PrincipalBundle.characterFirstChernClass_zpow, zpow_one]

end EulerClass

section PowerOneEulerClass

open OrthonormalFrameBundle

variable {B F : Type} [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [Fact (finrank ℂ F = 1)] {V : B → Type}
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℂ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
  [ContinuousFiberNorm F V]

/-- **The Euler class of the bundle of weight one**: for the principal `Circle`-bundle of unitary
frames of a Hermitian line bundle `V`, the Euler class of the bundle of weight one is that of `V`.
-/
theorem complexEulerClass_one :
    complexEulerClass (r := 0) (PowerModel 1) (PowerBundle (Fiber ℂ F V ℂ) 1)
        (PowerModel.finrank_eq_one _) =
      complexEulerClass (r := 0) F V Fact.out :=
  complexEulerClass_eq_of_fiberwise _ _
    (φ := fun b ↦ (powerOneEquiv F V b).toContinuousLinearEquiv) continuous_powerOneEquiv

/-- **The Euler class of a power of a Hermitian line bundle**: for
the principal `Circle`-bundle of unitary frames of a Hermitian line bundle `V`, the Euler class of
the bundle of weight `k` is `k` times that of `V`. -/
theorem complexEulerClass_power (k : ℤ) :
    complexEulerClass (r := 0) (PowerModel k) (PowerBundle (Fiber ℂ F V ℂ) k)
        (PowerModel.finrank_eq_one _) =
      k • complexEulerClass (r := 0) F V Fact.out := by
  rw [complexEulerClass_eq_zsmul, complexEulerClass_one]

end PowerOneEulerClass

section MetricEulerClass

open OrthonormalFrameBundle

variable {E H B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace B] [ChartedSpace H B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [Fact (finrank ℂ F = 1)]
  {V : B → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]

attribute [local instance] finrank_real_complex_fact'

open scoped VectorBundle.ComplexToReal

/-- **The Euler class of a smooth Hermitian line bundle is that of its bundle of weight one.**
Let `g` be a smooth metric on a complex line bundle `V` over a manifold, invariant under
multiplication by `i`, and `P` the principal `Circle`-bundle of `g`-unitary frames of `V`.
Then the Euler class of `V` is that of `PowerBundle P 1`.

The Euler class of `V` on the left is that of `V` with the structure it has as a vector bundle;
on the right, the Hermitian products of the fibres are given by `g`. -/
theorem complexEulerClass_eq_of_metric (g : ContMDiffRiemannianMetric I ∞ F V)
    (hI : ∀ x (v w : V x), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w) :
    complexEulerClass (r := 0) F V Fact.out =
      letI : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
      letI : ∀ x, InnerProductSpace ℂ (V x) := g.complexInnerProductSpace hI
      letI : IsContinuousRiemannianBundle F V :=
        instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
      complexEulerClass (r := 0) (PowerModel 1) (PowerBundle (Fiber ℂ F V ℂ) 1)
        (PowerModel.finrank_eq_one _) := by
  let : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
  let : ∀ x, InnerProductSpace ℂ (V x) := g.complexInnerProductSpace hI
  let : IsContinuousRiemannianBundle F V :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  -- `powerOneEquiv` identifies `PowerBundle P 1` with `V`, whose instances are those of `g`.
  exact (complexEulerClass_eq_of_fiberwise (E := V) (hF := Fact.out)
    (hF' := PowerModel.finrank_eq_one 1)
    (φ := fun b ↦ (powerOneEquiv F V b).toContinuousLinearEquiv)
    continuous_powerOneEquiv).symm

/-- **The Euler class of a power of a smooth Hermitian line bundle.** Let `g` be a smooth metric on
a complex line bundle `V` over a manifold, invariant under multiplication by `i`,
and `P` the principal `Circle`-bundle of `g`-unitary frames of `V`. Then `k` times the Euler class
of `V` is the Euler class of the bundle `PowerBundle P k` of weight `k`.

This is `SymplecticGeometry.PowerBundle.complexEulerClass_power` with the Hermitian products of
the fibres given by `g` rather than by instances; the Euler class of `V` on the left is that of
`V` with the structure it has as a vector bundle. -/
theorem zsmul_complexEulerClass_eq_of_metric (g : ContMDiffRiemannianMetric I ∞ F V)
    (hI : ∀ x (v w : V x), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w) (k : ℤ) :
    k • complexEulerClass (r := 0) F V Fact.out =
      letI : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
      letI : ∀ x, InnerProductSpace ℂ (V x) := g.complexInnerProductSpace hI
      letI : IsContinuousRiemannianBundle F V :=
        instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
      complexEulerClass (r := 0) (PowerModel k) (PowerBundle (Fiber ℂ F V ℂ) k)
        (PowerModel.finrank_eq_one _) := by
  rw [complexEulerClass_eq_of_metric g hI]
  let : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
  let : ∀ x, InnerProductSpace ℂ (V x) := g.complexInnerProductSpace hI
  let : IsContinuousRiemannianBundle F V :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  exact (complexEulerClass_eq_zsmul _ k).symm

end MetricEulerClass

end PowerBundle

end SymplecticGeometry

end
