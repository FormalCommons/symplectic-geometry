/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Metric
public import SymplecticGeometry.Topology.VectorBundle.Associated.Circle.Power
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Hermitian.CircleBundle
public import SymplecticGeometry.Geometry.Manifold.GroupAction.CharacterLine
import TauCeti.Topology.VectorBundle.Associated.EulerClass

/-!
# Powers of a principal circle bundle: smooth structure and Euler classes

For a principal `Circle`-bundle `P → B` and an integer `k`, the complex line bundle
`SymplecticGeometry.PowerBundle P k` of weight `k`, with its points `[p, z]`, its frames
`SymplecticGeometry.PowerBundle.frameEquiv` and its topological API, is defined in
`SymplecticGeometry/Topology/VectorBundle/Associated/Circle/Power.lean`. This file adds what
needs more than the topology of `P`.

For a smooth principal bundle over a real manifold, `PowerBundle P k` is a smooth vector bundle
(`SymplecticGeometry.PowerBundle.contMDiffVectorBundle`) with a smooth metric, from Tau Ceti's
`Geometry/Manifold/VectorBundle/Associated/` (`Basic.lean` and `Metric.lean`), since the action
of `Circle` on the fibre is smooth (`TauCeti.CharacterLine.instContMDiffSMulIdZPow`, in
`SymplecticGeometry/Geometry/Manifold/GroupAction/CharacterLine.lean`).

When `P` is the bundle of unitary frames of a Hermitian line bundle `L` (the principal
`Circle`-bundle of `Geometry/Manifold/VectorBundle/Hermitian/CircleBundle.lean`), `PowerBundle P k`
stands for the `k`-th tensor power of `L` (of its dual when `k < 0`). For `k = 1` the file
identifies it with `L`: `SymplecticGeometry.PowerBundle.powerOneEquiv` sends the class `[φ, z]` of
a unitary frame `φ` to `φ z`, fibre by fibre, and it and its inverse are continuous on total
spaces, in the form that Tau Ceti's `TauCeti.complexEulerClass_eq_of_fiberwise` takes.
`SymplecticGeometry.PowerBundle.powerOneEquiv`, `SymplecticGeometry.PowerBundle.powerOneEquiv_mk`
and `SymplecticGeometry.PowerBundle.powerOneEquiv_symm_apply` adapt Tau Ceti's
`TauCeti.OrthonormalFrameBundle.associatedLinearIsometryEquiv`,
`TauCeti.OrthonormalFrameBundle.associatedLinearIsometryEquiv_mk` and
`TauCeti.OrthonormalFrameBundle.associatedLinearIsometryEquiv_symm_apply`, from the group
`unitary (ℂ →L[ℂ] ℂ)` to `Circle`, and `SymplecticGeometry.PowerBundle.continuous_powerOneEquiv`
follows the continuity proof of `TauCeti.OrthonormalFrameBundle.associatedBundleHomeomorph`; the
continuity of the inverse comes from Tau Ceti's `TauCeti.continuous_bundle_symm`.

The bundle of weight `k` is the associated bundle of Tau Ceti's line of the character `z ↦ zᵏ` of
`Circle`, so its Euler class (`TauCeti.complexEulerClass`) is Tau Ceti's
`TauCeti.PrincipalBundle.characterFirstChernClass` of that character
(`TauCeti.PrincipalBundle.complexEulerClass_associatedBundle_characterLine`), and Tau Ceti's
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

The file checks the smooth structures of the bundle by `example`s.

## Main definitions

* `SymplecticGeometry.PowerBundle.powerOneEquiv`: for the unitary frames of a Hermitian line bundle
  `V`, the fibrewise identification of the bundle of weight one with `V`.

## Main results

* `SymplecticGeometry.PowerBundle.contMDiffVectorBundle`: for a smooth principal bundle, a smooth
  vector bundle.
* `SymplecticGeometry.PowerBundle.continuous_powerOneEquiv`,
  `SymplecticGeometry.PowerBundle.continuous_powerOneEquiv_symm`: `powerOneEquiv` and its inverse
  are continuous on total spaces.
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
-/

public section

noncomputable section

open Bundle MulOpposite Module TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {B : Type*} [TopologicalSpace B] (P : B → Type*) [TopologicalSpace (TotalSpace Circle P)]
  [∀ b, TopologicalSpace (P b)] [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)]
  [PrincipalBundle Circle P]

namespace PowerBundle

variable {P} {k : ℤ}

/-! ### Smooth structure -/

section Smooth

attribute [local instance] finrank_real_complex_fact'

variable {n : ℕ∞ω} {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B]
  [ContMDiffFiberBundle n Circle P IB (𝓡 1)]

/-- For a smooth principal `Circle`-bundle, `PowerBundle P k` is a smooth real vector bundle. -/
instance contMDiffVectorBundle :
    ContMDiffVectorBundle n (𝕃 k) (PowerBundle P k) IB :=
  AssociatedBundle.contMDiffVectorBundle (𝓡 1)

example : IsContMDiffRiemannianBundle IB n (𝕃 k) (PowerBundle P k) := inferInstance

/- The smooth circle bundle of `Hermitian/CircleBundle.lean` applies to `PowerBundle P k` with its
own fibre instances, those of Tau Ceti's associated-bundle metric. -/
example [IsManifold IB n B] :
    ContMDiffFiberBundle n Circle
      (OrthonormalFrameBundle.Fiber ℂ (𝕃 k) (PowerBundle P k) ℂ) IB (𝓡 1) :=
  Bundle.contMDiffFiberBundle_circleFiber

example [IsManifold IB n B] [IB.Boundaryless] [FiniteDimensional ℝ EB] (hn : 1 ≤ n) (z : Circle)
    {b : B} (φ : OrthonormalFrameBundle.Fiber ℂ (𝕃 k) (PowerBundle P k) ℂ b) :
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
theorem powerOneEquiv_mk {b : B} (φ : Fiber ℂ F V ℂ b) (z : 𝕃 1) :
    powerOneEquiv F V b (AssociatedBundle.mk Circle φ z) =
      φ.frame (CharacterLine.toComplex _ z) := by
  rw [powerOneEquiv, LinearIsometryEquiv.trans_apply, frameEquiv_apply_mk, zpow_one,
    ← Fiber.frame_op_circle_smul_apply, PrincipalBundle.smul_division]

/-- The inverse of `powerOneEquiv` writes `w : V b` in a unitary frame `φ` as `[φ, φ⁻¹ w]`. -/
theorem powerOneEquiv_symm_apply {b : B} (φ : Fiber ℂ F V ℂ b) (w : V b) :
    (powerOneEquiv F V b).symm w =
      AssociatedBundle.mk Circle φ ((CharacterLine.toComplex _).symm (φ.frame.symm w)) :=
  (powerOneEquiv F V b).injective <| by simp

/-- The map of total spaces induced by `powerOneEquiv` is continuous. -/
theorem continuous_powerOneEquiv :
    Continuous fun v : TotalSpace (𝕃 1) (PowerBundle (Fiber ℂ F V ℂ) 1) ↦
      TotalSpace.mk' F v.proj (powerOneEquiv F V v.proj v.snd) := by
  rw [(AssociatedBundle.isOpenQuotientMap_totalSpaceMk_mk Circle (Fiber ℂ F V ℂ)
    (𝕃 1)).isQuotientMap.continuous_iff]
  refine (continuous_totalSpace_frame_apply.comp
    (Bundle.isInducing_totalSpaceMk'_circleFiber.continuous.prodMap
      (CharacterLine.toComplex _).continuous)).congr fun ⟨⟨b, φ⟩, z⟩ ↦ ?_
  rw [Function.comp_apply, Prod.map_apply]
  simp

/-- The map of total spaces induced by the inverse of `powerOneEquiv` is continuous. -/
theorem continuous_powerOneEquiv_symm :
    Continuous fun v : TotalSpace F V ↦
      TotalSpace.mk' (𝕃 1) (E := PowerBundle (Fiber ℂ F V ℂ) 1) v.proj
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

/-- The Euler class of `PowerBundle P k` is `k` times that of `PowerBundle P 1`. -/
theorem complexEulerClass_eq_zsmul (k : ℤ) :
    complexEulerClass (r := 0) (𝕃 k) (PowerBundle P k) (CharacterLine.finrank_eq_one _) =
      k • complexEulerClass (r := 0) (𝕃 1) (PowerBundle P 1)
        (CharacterLine.finrank_eq_one _) := by
  rw [PrincipalBundle.complexEulerClass_associatedBundle_characterLine,
    PrincipalBundle.complexEulerClass_associatedBundle_characterLine,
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
    complexEulerClass (r := 0) (𝕃 1) (PowerBundle (Fiber ℂ F V ℂ) 1)
        (CharacterLine.finrank_eq_one _) =
      complexEulerClass (r := 0) F V Fact.out :=
  complexEulerClass_eq_of_fiberwise _ _
    (φ := fun b ↦ (powerOneEquiv F V b).toContinuousLinearEquiv) continuous_powerOneEquiv

/-- **The Euler class of a power of a Hermitian line bundle**: for
the principal `Circle`-bundle of unitary frames of a Hermitian line bundle `V`, the Euler class of
the bundle of weight `k` is `k` times that of `V`. -/
theorem complexEulerClass_power (k : ℤ) :
    complexEulerClass (r := 0) (𝕃 k) (PowerBundle (Fiber ℂ F V ℂ) k)
        (CharacterLine.finrank_eq_one _) =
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
  [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousConstSMul ℂ (V x)]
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
      complexEulerClass (r := 0) (𝕃 1) (PowerBundle (Fiber ℂ F V ℂ) 1)
        (CharacterLine.finrank_eq_one _) := by
  let : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
  let : ∀ x, InnerProductSpace ℂ (V x) := g.complexInnerProductSpace hI
  let : IsContinuousRiemannianBundle F V :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  -- `powerOneEquiv` identifies `PowerBundle P 1` with `V`, whose instances are those of `g`.
  exact (complexEulerClass_eq_of_fiberwise (E := V) (hF := Fact.out)
    (hF' := CharacterLine.finrank_eq_one _)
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
      complexEulerClass (r := 0) (𝕃 k) (PowerBundle (Fiber ℂ F V ℂ) k)
        (CharacterLine.finrank_eq_one _) := by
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
