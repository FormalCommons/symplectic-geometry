/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.Basic
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralCohomologyULift
import TauCeti.Topology.VectorBundle.Orientation.Complex.Whitney
public import SymplecticGeometry.AlgebraicTopology.Cohomology.FundamentalClass

/-!
# The Euler number of the bundle of pairs

A pair `s = (s⁰, s¹)` of sections of `PowerBundle P k` (the bundle `L^{⊗k}` of
`AsymptoticallyHolomorphic/Power/Basic.lean`) is a section of the fibrewise direct sum
`PowerBundle P k ×ᵇ PowerBundle P k`, the bundle `L^{⊗k} ⊗ ℂ²`, a complex vector bundle of rank
two. Over a closed oriented four-manifold, the number of zeros of a transverse pair, counted with
signs, is the evaluation of the Euler class of this bundle on the fundamental class. This file
computes that Euler class.

Write `e = e(PowerBundle P 1)` for the Euler class (`TauCeti.complexEulerClass`) of the bundle of
weight one, a class of degree two with values in `ULift ℤ`, and `e ⌣ e` for its cup square (the
cup product of `TauCeti.complexEulerClass_prod`). By the Whitney formula
`TauCeti.complexEulerClass_prod` and `e(PowerBundle P k) = k • e`
(`SymplecticGeometry.PowerBundle.complexEulerClass_eq_zsmul`), the cup product being bilinear,

  `e(PowerBundle P k ×ᵇ PowerBundle P k) = k ^ 2 • (e ⌣ e)`

over every base (`SymplecticGeometry.PowerBundle.complexEulerClass_prod_self`).
Evaluated on the fundamental class of a compact oriented four-manifold, this is
`⟨e(L^{⊗k} ⊗ ℂ²), [M]⟩ = k ^ 2 * m` with `m = ⟨e ⌣ e, [M]⟩`
(`SymplecticGeometry.PowerBundle.evalFundamentalClass_complexEulerClass_prod_self`), for every
homological orientation of `M`, in particular for the one of a symplectic form.

When `P` is the bundle of unitary frames of a smooth complex line bundle `V` for a smooth metric
invariant under `i`, as for the prequantum line bundle of
`AsymptoticallyHolomorphic/LineBundle.lean`, the same holds with `e(V)` in place of `e`
(`SymplecticGeometry.PowerBundle.complexEulerClass_prod_self_of_metric`), by
`SymplecticGeometry.PowerBundle.complexEulerClass_eq_of_metric`. For the prequantum line
bundle, `e(V) = -a` for the integral lift `a` of `[σ]`, so `e(V) ⌣ e(V) = a ⌣ a`.

## Main results

* `SymplecticGeometry.PowerBundle.complexEulerClass_prod_self`:
  `e(PowerBundle P k ×ᵇ PowerBundle P k) = k ^ 2 • (e(PowerBundle P 1) ⌣ e(PowerBundle P 1))`.
* `SymplecticGeometry.PowerBundle.evalFundamentalClass_complexEulerClass_prod_self`: its
  evaluation on the fundamental class of a compact oriented four-manifold is `k ^ 2 * m`.
* `SymplecticGeometry.PowerBundle.complexEulerClass_prod_self_of_metric`: the same with the Euler
  class of a smooth Hermitian line bundle `V` in place of `e(PowerBundle P 1)`.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. Auroux, *Asymptotically holomorphic families of symplectic submanifolds*][Auroux1997]
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, §9 and §14 (the Whitney formula).
-/

public section

noncomputable section

open Bundle CategoryTheory Module TauCeti
open scoped ContDiff

/-- The line `TauCeti.CharacterLine (ContinuousMonoidHom.id Circle ^ k)` of the character
`z ↦ zᵏ` of the circle. -/
local notation:max "𝕃" k:max => CharacterLine (ContinuousMonoidHom.id Circle ^ (k : ℤ))

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace SymplecticGeometry

namespace PowerBundle

section EulerClass

variable {B : Type} [TopologicalSpace B]
  (P : B → Type) [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)] [PrincipalBundle Circle P]

/-- **The Euler class of the bundle of pairs.** The Euler class of the
rank-two complex bundle `PowerBundle P k ×ᵇ PowerBundle P k` is `k ^ 2` times the cup square of
the Euler class of `PowerBundle P 1`. -/
theorem complexEulerClass_prod_self (k : ℤ) :
    complexEulerClass (r := 1) (𝕃 k × 𝕃 k)
        (PowerBundle P k ×ᵇ PowerBundle P k)
        (by rw [finrank_prod, CharacterLine.finrank_eq_one]) =
      k ^ 2 • (TopCat.of B).singularCup ℤ integralCoeffComul
        (ModuleCat.uliftTensorSelfIso ℤ).hom 2 2 4 rfl
        (complexEulerClass (r := 0) (𝕃 1) (PowerBundle P 1)
          (CharacterLine.finrank_eq_one _))
        (complexEulerClass (r := 0) (𝕃 1) (PowerBundle P 1)
          (CharacterLine.finrank_eq_one _)) := by
  rw [integralCoeffComul_eq_uliftTensorSelfIso_inv,
    complexEulerClass_prod (CharacterLine.finrank_eq_one _) (CharacterLine.finrank_eq_one _),
    complexEulerClass_eq_zsmul, map_zsmul, map_zsmul, ← LinearMap.evalAddMonoidHom_apply,
    map_zsmul, LinearMap.evalAddMonoidHom_apply, smul_smul, ← sq]

end EulerClass

section EvalFundamentalClass

variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace B] [T2Space B] [ChartedSpace E B] [CompactSpace B]
  (o : HomologicalOrientation B E 4) (hE : finrank ℝ E = 4)
  (P : B → Type) [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)] [PrincipalBundle Circle P]

/-- **The Euler number of the bundle of pairs.** On a compact oriented four-manifold `B`, the
evaluation on the fundamental class of the Euler class of
`PowerBundle P k ×ᵇ PowerBundle P k` is `k ^ 2 * m`, where `m` is the evaluation of the cup
square of the Euler class of `PowerBundle P 1`. -/
theorem evalFundamentalClass_complexEulerClass_prod_self (k : ℤ) :
    (o.evalFundamentalClass hE (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id B)
        (complexEulerClass (r := 1) (𝕃 k × 𝕃 k)
          (PowerBundle P k ×ᵇ PowerBundle P k)
          (by rw [finrank_prod, CharacterLine.finrank_eq_one]))).down =
      k ^ 2 * o.uliftCupPairing hE (p := 2) (q := 2) rfl
        (complexEulerClass (r := 0) (𝕃 1) (PowerBundle P 1)
          (CharacterLine.finrank_eq_one _))
        (complexEulerClass (r := 0) (𝕃 1) (PowerBundle P 1)
          (CharacterLine.finrank_eq_one _)) := by
  rw [complexEulerClass_prod_self, map_zsmul, ULift.smul_down, smul_eq_mul,
    HomologicalOrientation.uliftCupPairing_apply]

end EvalFundamentalClass

section MetricEulerClass

open OrthonormalFrameBundle
open scoped VectorBundle.ComplexToReal

attribute [local instance] finrank_real_complex_fact'

variable {E H B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace B] [ChartedSpace H B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [Fact (finrank ℂ F = 1)]
  {V : B → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]

/-- **The Euler class of the bundle of pairs of a smooth Hermitian line bundle.** Let `g` be a
smooth metric on a complex line bundle `V` over a manifold, invariant under
multiplication by `i`, and `P` the principal `Circle`-bundle of `g`-unitary frames of `V`. Then
the Euler class of `PowerBundle P k ×ᵇ PowerBundle P k` is `k ^ 2` times the cup square of the
Euler class of `V`, taken for `V`'s own vector bundle structure. -/
theorem complexEulerClass_prod_self_of_metric (g : ContMDiffRiemannianMetric I ∞ F V)
    (hI : ∀ x (v w : V x), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w) (k : ℤ) :
    letI : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
    letI : ∀ x, InnerProductSpace ℂ (V x) := g.complexInnerProductSpace hI
    letI : IsContinuousRiemannianBundle F V :=
      instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
    complexEulerClass (r := 1) (𝕃 k × 𝕃 k)
        (PowerBundle (Fiber ℂ F V ℂ) k ×ᵇ PowerBundle (Fiber ℂ F V ℂ) k)
        (by rw [finrank_prod, CharacterLine.finrank_eq_one]) =
      k ^ 2 • (TopCat.of B).singularCup ℤ integralCoeffComul
        (ModuleCat.uliftTensorSelfIso ℤ).hom 2 2 4 rfl
        (complexEulerClass (r := 0) F V Fact.out) (complexEulerClass (r := 0) F V Fact.out) := by
  let : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
  let : ∀ x, InnerProductSpace ℂ (V x) := g.complexInnerProductSpace hI
  let : IsContinuousRiemannianBundle F V :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  rw [complexEulerClass_prod_self, ← complexEulerClass_eq_of_metric g hI]

end MetricEulerClass

end PowerBundle

end SymplecticGeometry

end
