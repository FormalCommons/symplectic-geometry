/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.VectorBundle.Associated.Metric
public import TauCeti.Topology.VectorBundle.Associated.LinearMap
public import SymplecticGeometry.Topology.VectorBundle.Associated.Basic
public import SymplecticGeometry.Topology.VectorBundle.Associated.Circle.Character
import SymplecticGeometry.Analysis.Normed.Operator.LinearIsometryEquiv
import SymplecticGeometry.LinearAlgebra.Complex.Finrank

/-!
# The line bundles of weight `k` of a principal circle bundle

Let `P → B` be a principal `Circle`-bundle and `k` an integer. The circle acts on `ℂ` with
weight `k`, `g • z = g ^ k * z`: this is Tau Ceti's line
`TauCeti.CharacterLine (ContinuousMonoidHom.id Circle ^ k)`, written `𝕃 k`, whose inner products
and isometric action are in
`SymplecticGeometry/Topology/VectorBundle/Associated/Circle/Character.lean`. This file defines
the complex line bundle `SymplecticGeometry.PowerBundle P k` as Tau Ceti's associated bundle
`TauCeti.AssociatedBundle` of `P` with fibre `𝕃 k`, and gives the part of its API that needs
only the topology of `P`.

Its points `[p, z]` satisfy `[p · g, z] = g ^ k • [p, z]`
(`SymplecticGeometry.PowerBundle.mk_op_smul`). A point `p` of a fibre of `P` is a unitary frame
`[p, 1]` of the matching fibre of `PowerBundle P k`; the coordinate in that frame is the complex
linear isometry `SymplecticGeometry.PowerBundle.frameEquiv p` onto `ℂ`, and the coordinates of a
pair of vectors form the real linear isometry `SymplecticGeometry.PowerBundle.pairFrameEquiv p`
onto `ℂ × ℂ`, both with the max norm.

Its structures come from Tau Ceti: complex and real vector bundle
(`Topology/VectorBundle/Associated/Basic.lean`), and fibrewise norms, real and Hermitian inner
products and the continuity of the norm (`Topology/VectorBundle/Associated/Metric.lean`), since
the action of `Circle` on `𝕃 k` is isometric. The compatibility of real and complex scalars on
the fibres is `TauCeti.AssociatedBundle.instIsScalarTower`, in
`SymplecticGeometry/Topology/VectorBundle/Associated/Basic.lean`. The `example`s of the file
check these structures. The relation between the Euler classes of the weights `k` and one is in
`SymplecticGeometry/Topology/VectorBundle/Associated/Circle/EulerClass.lean`. The smooth
structure, the identification of the bundle of weight one of the unitary frames of a Hermitian
line bundle with that bundle, and the Euler classes that it gives are in
`SymplecticGeometry/Geometry/Symplectic/AsymptoticallyHolomorphic/Power/Basic.lean`.

`PowerBundle P k` is built as an associated bundle, not as a tensor power, so that its model fibre
is `ℂ` for every `k`. The declarations adapt Tau Ceti's for the determinant line of a `Spinᶜ`
structure: `SymplecticGeometry.PowerBundle` adapts `TauCeti.SpinCStructure.determinantLine`,
`SymplecticGeometry.PowerBundle.finrank_eq_one` adapts
`TauCeti.SpinCStructure.finrank_determinantLine`, and `SymplecticGeometry.PowerBundle.mk_op_smul`
adapts `TauCeti.SpinCStructure.mk_ofCircle_smul_determinantLine`.

Through its `ℂ`-module structure the model fibre also has Mathlib's action of weight one
(`Circle.instSMul`, `Circle.instMulAction`, `Circle.instDistribMulAction`); the action through the
character has higher priority, and `TauCeti.CharacterLine.smul_def_id_zpow` (in
`SymplecticGeometry/Topology/VectorBundle/Associated/Circle/Character.lean`) rewrites it as
multiplication by `(g : ℂ) ^ k`.

## Main definitions

* `SymplecticGeometry.PowerBundle P k`: the complex line bundle `P ×_{Circle} ℂ` of weight `k`.
* `SymplecticGeometry.PowerBundle.frameEquiv`: the coordinate in the frame `[p, 1]`.
* `SymplecticGeometry.PowerBundle.pairFrameEquiv`: the coordinates of pairs in that frame.

## Main results

* `SymplecticGeometry.PowerBundle.mk_op_smul`: `[p · g, z] = (g : ℂ) ^ k • [p, z]`.
* `SymplecticGeometry.PowerBundle.mk_one_ne_zero`: `[p, 1] ≠ 0`.
* `SymplecticGeometry.PowerBundle.finrank_eq_one`: the fibres are complex lines.
* `SymplecticGeometry.PowerBundle.finrank_real_eq_two`: the fibres have real dimension two.
* `SymplecticGeometry.PowerBundle.frameEquiv_smul_mk_one`: `frameEquiv p₀ v • [p₀, 1] = v`.
* `SymplecticGeometry.PowerBundle.mk_eq_smul_mk`: `[p, x] = (g ^ k * x) • [p₀, 1]` for `p = p₀ · g`.
* `SymplecticGeometry.PowerBundle.continuousLinearMap_lsmul_apply`: multiplication by a complex
  number `c` on the model fibre descends to multiplication by `c` on the fibres.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
  (the powers of the prequantum line bundle).
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, volume I, Chapter I, §5
  (associated bundles).
-/

public section

noncomputable section

open Bundle MulOpposite Module TauCeti
open scoped InnerProductSpace

namespace SymplecticGeometry

/-! ### The bundle of weight `k` -/

variable {B : Type*} [TopologicalSpace B] (P : B → Type*) [TopologicalSpace (TotalSpace Circle P)]
  [∀ b, TopologicalSpace (P b)] [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)]
  [PrincipalBundle Circle P]

/-- The **complex line bundle of weight `k`** of a principal `Circle`-bundle `P`: the associated
bundle `P ×_{Circle} ℂ` for the action `g • z = g ^ k * z`. -/
abbrev PowerBundle (k : ℤ) : B → Type _ :=
  AssociatedBundle Circle P (𝕃 k)

namespace PowerBundle

variable {P} {k : ℤ}

/-- **The circle acts with weight `k`**: `[p · g, z] = g ^ k • [p, z]`. -/
theorem mk_op_smul {b : B} (p : P b) (g : Circle) (z : 𝕃 k) :
    AssociatedBundle.mk Circle (op g • p) z =
      ((g : ℂ) ^ k) • (AssociatedBundle.mk Circle p z : PowerBundle P k b) := by
  rw [AssociatedBundle.mk_smul, CharacterLine.smul_def_id_zpow, AssociatedBundle.mk_smul_scalar]

/-- The class `[p, 1]` in a fibre of `PowerBundle P k` is nonzero. -/
theorem mk_one_ne_zero {b : B} (p : P b) :
    (AssociatedBundle.mk Circle p ((CharacterLine.toComplex _).symm 1) : PowerBundle P k b) ≠ 0 :=
  norm_ne_zero_iff.1 (by simp)

variable (P k) in
/-- The fibres of `PowerBundle P k` are complex lines. -/
theorem finrank_eq_one (b : B) : finrank ℂ (PowerBundle P k b) = 1 := by
  rw [AssociatedBundle.finrank_eq ℂ Circle _ P b, CharacterLine.finrank_eq_one]

variable (P k) in
/-- The fibres of `PowerBundle P k` have real dimension two. -/
theorem finrank_real_eq_two (b : B) : finrank ℝ (PowerBundle P k b) = 2 :=
  finrank_real_eq_two_of_finrank_complex_eq_one (finrank_eq_one P k b)

/-- The coordinate of the fibre of `PowerBundle P k` at `b` in the unitary frame `[p, 1]` given by
a point `p` of the fibre of `P`: the complex linear isometry onto `ℂ` that sends the class `[p, w]`
to `w` (`SymplecticGeometry.PowerBundle.frameEquiv_mk`). -/
def frameEquiv {b : B} (p : P b) : PowerBundle P k b ≃ₗᵢ[ℂ] ℂ :=
  (AssociatedBundle.mkLinearIsometryEquiv ℂ Circle p).symm.trans (CharacterLine.toComplexLIE _)

theorem frameEquiv_def {b : B} (p : P b) :
    frameEquiv (k := k) p =
      (AssociatedBundle.mkLinearIsometryEquiv ℂ Circle p).symm.trans
        (CharacterLine.toComplexLIE _) :=
  (rfl)

/-- The coordinate of a class `[q, w]` in the frame `[p, 1]` is `g ^ k * w`, where `g` is the
division of `q` by `p`, so that `q = p · g`. -/
theorem frameEquiv_apply_mk {b : B} (p q : P b) (w : 𝕃 k) :
    frameEquiv p (AssociatedBundle.mk Circle q w : PowerBundle P k b) =
      (PrincipalBundle.division Circle p q : ℂ) ^ k * CharacterLine.toComplex _ w := by
  rw [frameEquiv_def, LinearIsometryEquiv.trans_apply,
    AssociatedBundle.mkLinearIsometryEquiv_symm_apply_mk, CharacterLine.coe_toComplexLIE,
    CharacterLine.toComplex_smul_id_zpow]

/-- The coordinate of the class `[p, w]` in the frame `[p, 1]` is `w`, as a complex number. -/
@[simp]
theorem frameEquiv_mk {b : B} (p : P b) (w : 𝕃 k) :
    frameEquiv p (AssociatedBundle.mk Circle p w : PowerBundle P k b) =
      CharacterLine.toComplex _ w := by
  rw [frameEquiv_apply_mk, PrincipalBundle.division_self, Circle.coe_one, one_zpow, one_mul]

/-- The vector of coordinate `w` in the frame `[p, 1]` is the class `[p, w]`, with `w` seen in
the model fibre `CharacterLine (ContinuousMonoidHom.id Circle ^ k)`. -/
@[simp]
theorem frameEquiv_symm_apply {b : B} (p : P b) (w : ℂ) :
    (frameEquiv (k := k) p).symm w =
      AssociatedBundle.mk Circle p ((CharacterLine.toComplex _).symm w) :=
  (frameEquiv p).injective <| by simp

/-- Every vector `v` of the fibre of `PowerBundle P k` at `b` is the multiple of the unit vector
`[p₀, 1]` by its coordinate `frameEquiv p₀ v` in that frame, for any point `p₀` of the fibre of
`P` at `b`. -/
theorem frameEquiv_smul_mk_one {b : B} (p₀ : P b) (v : PowerBundle P k b) :
    (frameEquiv p₀ v • AssociatedBundle.mk Circle p₀ ((CharacterLine.toComplex _).symm 1) :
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
theorem mk_eq_smul_mk {b : B} (p₀ p : P b) (x : 𝕃 k) :
    AssociatedBundle.mk Circle p x =
      (((PrincipalBundle.division Circle p₀ p : ℂ) ^ k * CharacterLine.toComplex _ x) •
        AssociatedBundle.mk Circle p₀ ((CharacterLine.toComplex _).symm 1) :
          PowerBundle P k b) := by
  rw [← frameEquiv_apply_mk, frameEquiv_smul_mk_one]

/-- **Scalar multiplication descends**: multiplication by a complex number `c`, a real-linear map
of the model fibre `𝕃 k` that commutes with the circle action, descends
(`TauCeti.AssociatedBundle.continuousLinearMap`) to multiplication by `c` on the fibres of
`PowerBundle P k`. -/
theorem continuousLinearMap_lsmul_apply (c : ℂ)
    (hc : ∀ (g : Circle) (w : 𝕃 k), ContinuousLinearMap.lsmul ℝ ℂ c (g • w) =
      g • ContinuousLinearMap.lsmul ℝ ℂ c w) {b : B} (v : PowerBundle P k b) :
    AssociatedBundle.continuousLinearMap (P := P) (ContinuousLinearMap.lsmul ℝ ℂ c) hc b v =
      c • v := by
  obtain ⟨p, v, rfl⟩ := AssociatedBundle.exists_mk v
  rw [AssociatedBundle.continuousLinearMap_mk, ContinuousLinearMap.lsmul_apply,
    AssociatedBundle.mk_smul_scalar]

/-! The vector bundle and metric structures of Tau Ceti apply. -/

example : VectorBundle ℂ (𝕃 k) (PowerBundle P k) := inferInstance

example : VectorBundle ℝ (𝕃 k) (PowerBundle P k) := inferInstance

example (b : B) : InnerProductSpace ℂ (PowerBundle P k b) := inferInstance

example (b : B) : InnerProductSpace ℝ (PowerBundle P k b) := inferInstance

example (b : B) : IsScalarTower ℝ ℂ (PowerBundle P k b) := inferInstance

example : ContinuousFiberNorm (𝕃 k) (PowerBundle P k) := inferInstance

example {b : B} (p : P b) (z w : 𝕃 k) :
    ⟪(AssociatedBundle.mk Circle p z : PowerBundle P k b), AssociatedBundle.mk Circle p w⟫_ℂ =
      ⟪z, w⟫_ℂ :=
  AssociatedBundle.inner_mk p z w

example {b : B} (p : P b) (z : 𝕃 k) :
    ‖(AssociatedBundle.mk Circle p z : PowerBundle P k b)‖ = ‖z‖ :=
  AssociatedBundle.norm_mk p z

end PowerBundle

end SymplecticGeometry

end
