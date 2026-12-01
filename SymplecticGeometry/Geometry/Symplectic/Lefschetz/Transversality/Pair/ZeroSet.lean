/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Pair.Basic
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Symplectic.Manifold.Volume
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Pair.Dominant
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Pair.EulerNumber
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.ZeroCount

/-!
# The zero set of a uniformly transverse pair

Let `M` be a closed four-manifold with a two-form `σ` compatible with an almost complex structure
`J`, let `α` be a connection form on a principal `Circle`-bundle `P → M`, and let `s` be a
sequence of pairs `s k = (s⁰_k, s¹_k)` of sections of `PowerBundle P k` whose two component
sequences are asymptotically holomorphic and which is uniformly transverse with a constant
`η > 0` (`SymplecticGeometry.IsUniformlyTransversePair`). Then, for `k` large:

* the zero set of `s k` is finite (`SymplecticGeometry.IsUniformlyTransversePair.finite_zeroSet`);
* its number of points is `k ^ 2 * m`, where `m` is the evaluation on the fundamental class of the
  symplectic orientation of `M` of the cup square of the Euler class of `PowerBundle P 1`
  (`SymplecticGeometry.IsUniformlyTransversePair.zeroSet_card_eq`).

## Proof

For `k` large, `s k` is smooth and, at each of its zeros, the complex-linear part of its
linearization has a right inverse `g` with `‖∂̄‖ * ‖g‖ < 1`
(`SymplecticGeometry.IsUniformlyTransversePair.eventually_exists_rightInverse_complexLinearPart`).
Under this domination, the zeros of a section of a complex vector bundle of rank two over a
compact four-manifold are finite in number
(`TauCeti.SmoothTwoForm.Tames.finite_setOf_eq_zero`), all positive, and as many as the Euler
number of the bundle
(`TauCeti.SmoothTwoForm.Tames.evalFundamentalClass_complexEulerClass_eq_ncard`). For the bundle
`PowerBundle P k ×ᵇ PowerBundle P k`, this Euler number is `k ^ 2 * m`
(`SymplecticGeometry.PowerBundle.evalFundamentalClass_complexEulerClass_prod_self`).

## References

* [D. Auroux, *Asymptotically holomorphic families of symplectic submanifolds*][Auroux1997]
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
-/

public section

open scoped Manifold ContDiff
open TauCeti Bundle Module CategoryTheory

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace SymplecticGeometry

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I ∞ M] [CompactSpace M] {ι : Type*} [Fintype ι]
  {P : M → Type} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, Nonempty (P x)] [∀ x, MulAction Circleᵐᵒᵖ (P x)]
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}

omit [∀ x, Nonempty (P x)] in
/-- **Uniformly transverse pairs have finitely many zeros.** Let `M` be a compact boundaryless
four-manifold with a continuous Riemannian metric, `σ` compatible with `J`, `α` a connection form,
and `D` rescaled unitary charts of radius `ρ₀ > 0`. Let `s` be a sequence of pairs of sections of
`PowerBundle P k` whose two component sequences are asymptotically holomorphic for `D`, and which
is uniformly transverse with constant `η > 0`. Then for `k` large the zero set of `s k` is
finite. -/
theorem IsUniformlyTransversePair.finite_zeroSet
    (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) (hc : σ.Compatible J)
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₁ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s k y).1)
    (hs₂ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s k y).2)
    (ht : IsUniformlyTransversePair J α η s) (hE : finrank ℝ E = 4) :
    ∀ᶠ k : ℕ in Filter.atTop, {x | s k x = 0}.Finite := by
  filter_upwards [ht.eventually_exists_rightInverse_complexLinearPart D hc hα hρ₀ hη hs₁ hs₂]
    with k ⟨hsm, hdom⟩
  exact hc.tames.finite_setOf_eq_zero (r := 1) hE
    (by rw [finrank_prod, PowerModel.finrank_eq_one]) (hsm.of_le (by simp)) hdom

omit [∀ x, Nonempty (P x)] in
/-- **The number of zeros of a uniformly transverse pair.** Let `M` be a compact Hausdorff
boundaryless four-manifold with a continuous Riemannian metric, `σ` compatible with `J`, `α` a
connection form, and `D` rescaled unitary charts of radius `ρ₀ > 0`. Let `s` be a sequence of
pairs of sections of `PowerBundle P k` whose two component sequences are asymptotically
holomorphic for `D`, and which is uniformly transverse with constant `η > 0`. Then for `k` large
the number of zeros of `s k` is `k ^ 2 * m`, where `m` is the evaluation on the fundamental class
of the symplectic orientation of `σ` of the cup square of the Euler class of `PowerBundle P 1`. -/
theorem IsUniformlyTransversePair.zeroSet_card_eq [T2Space M]
    (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) (hc : σ.Compatible J)
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₁ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s k y).1)
    (hs₂ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s k y).2)
    (ht : IsUniformlyTransversePair J α η s) (hE : finrank ℝ E = 4) :
    ∀ᶠ k : ℕ in Filter.atTop, ({x | s k x = 0}.ncard : ℤ) =
      (k : ℤ) ^ 2 *
        (((hc.tames.isNondegenerate.volumeOrientation (n := 2) hE).toHomologicalOrientation
            (n := 3) hE).evalFundamentalClass hE (ModuleCat.of ℤ (ULift.{0} ℤ))
          (ContinuousMap.id M)
          ((TopCat.of M).singularCup ℤ integralCoeffComul
            (ModuleCat.uliftTensorSelfIso ℤ).hom 2 2 4 rfl
            (complexEulerClass (r := 0) (PowerModel 1) (PowerBundle P 1)
              (PowerModel.finrank_eq_one _))
            (complexEulerClass (r := 0) (PowerModel 1) (PowerBundle P 1)
              (PowerModel.finrank_eq_one _)))).down := by
  filter_upwards [ht.eventually_exists_rightInverse_complexLinearPart D hc hα hρ₀ hη hs₁ hs₂]
    with k ⟨hsm, hdom⟩
  rw [← hc.tames.evalFundamentalClass_complexEulerClass_eq_ncard (r := 1) hE
      (by rw [finrank_prod, PowerModel.finrank_eq_one]) (hsm.of_le (by simp)) hdom]
  exact PowerBundle.evalFundamentalClass_complexEulerClass_prod_self _ hE P k

end SymplecticGeometry

end
