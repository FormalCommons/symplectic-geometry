/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.FiberZeroSet
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.FiberConnectivity
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.Existence
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Pair.ZeroSet
public import SymplecticGeometry.AlgebraicTopology.Cohomology.RealImage
public import TauCeti.Geometry.Manifold.SmoothSingular.SingularCohomology
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Hermitian.RealChernClass
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.Basic
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.LineBundle
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.RescaledChart.Unitary
import SymplecticGeometry.Topology.VectorBundle.OrthonormalFrame
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.SymplecticSurface
import SymplecticGeometry.AlgebraicTopology.Cohomology.Cap.IntegralKronecker
import SymplecticGeometry.Algebra.Category.ModuleCat.ULiftTensor
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity

/-!
# The fibre closures of Donaldson's pencils

Let `M` be a closed connected four-manifold with a nondegenerate two-form `σ`. This file
puts together the pencils of
`SymplecticGeometry.RescaledUnitaryCharts.exists_isLefschetzPencil_pencilMap` and what the files
under `Lefschetz/Perturbation/` prove about their fibre closures.

* `SymplecticGeometry.eventually_exists_isLefschetzPencil_pencilMap`: for a principal
  `Circle`-bundle `P → M` with a connection form of curvature `-2π σ`, for all large `k` there
  are a pair `s = (s⁰, s¹)` of sections of `PowerBundle P k`, a structure `J` tamed by `σ`, and
  the finite zero set `B` of `s`, such that the pencil map of `s` is a Lefschetz pencil with base
  locus `B`, and:
  - `B` has `k² m` points, where `m` is the self-intersection of the Euler class of
    `PowerBundle P 1` (`SymplecticGeometry.IsUniformlyTransversePair.zeroSet_card_eq`);
  - the fibre closure over `[a : b]` is the zero set of `b s⁰ - a s¹`
    (`SymplecticGeometry.fiberClosure_pencilMap_mk_eq`);
  - over a regular value, the fibre closure is the image of a symplectic embedding of a closed
    surface whose fundamental class is pushed forward to the cap product of the Euler class of
    `PowerBundle P k` with `[M]`
    (`RescaledUnitaryCharts.exists_symplecticSubmanifoldEmbedding_fiberClosure_of_isRegularValue`);
  - the fibre closures over `[0 : 1]` and `[1 : 0]` are path connected
    (`RescaledUnitaryCharts.exists_isPathConnected_fiberClosure_pencilMap`).
* `SymplecticGeometry.eventually_exists_isLefschetzPencil_of_isConnectionCurvature`: the same,
  stated without the sections, for the circle bundle of unit vectors of a Hermitian line bundle
  `V` with a unitary connection of curvature `-2π σ`: the base locus has `k² ⟨e(V) ⌣ e(V), [M]⟩`
  points, and the fibre closures over regular values represent `(k e(V)) ⌢ [M]`.
* `SymplecticGeometry.eventually_exists_isLefschetzPencil_of_integral`: the same for the
  prequantum line bundle of an integral lift `a` of `[σ]`
  (`SymplecticGeometry.exists_prequantumLineBundle`): the base locus has `k² ⟨a ⌣ a, [M]⟩`
  points, and the fibre closures over regular values represent
  `(-k a) ⌢ [M]`.
* `SymplecticGeometry.two_mul_genus_sub_two`: a closed connected symplectic surface `Z` in `M`
  with `i_*[Z] = (-k a) ⌢ [M]`, such as a connected fibre closure over a regular value, has genus
  `g` with `2 g - 2 = k² ⟨a ⌣ a, [M]⟩ - k ⟨K ⌣ a, [M]⟩`, where `K = -c₁(TM, J)` for any `J`
  tamed by `σ`. It is the adjunction formula
  `IsSymplecticSubmanifoldEmbedding.two_mul_surfaceGenus_sub_two` (in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`) for the class `-k a`, with
  `⟨c₁, i_*[Z]⟩ = ⟨(-k a) ⌣ c₁, [M]⟩`
  (`TopCat.singularKronecker_singularCup_integralCoeffComul`) and the graded commutativity of the
  cup product (`TopCat.singularCup_gradedComm`). Because of the sign of the class, the last term
  has the sign opposite to the usual one; `ERRATA.md` records this.

The class `-k a` is the Euler class of the `k`-th power of the prequantum bundle
(`SymplecticGeometry.PowerBundle.zsmul_complexEulerClass_eq_of_metric`), and the sign is needed.
The real image of `a` is `deRhamHom [σ]`, which pairs with the fundamental class of a closed
oriented surface as minus the integral of `σ` over it
(`TauCeti.Manifold.Orientation.integralTopForm_eq_closedFormHomologyPeriod`). On a symplectic
fibre closure that integral is positive, so the class of the fibre closure is not zero in real
homology, and it cannot equal both `(-k a) ⌢ [M]` and `(k a) ⌢ [M]` there. So, in real homology,
the fibre closures represent `(-k [σ]) ⌢ [M]` and not `(k [σ]) ⌢ [M]`; `ERRATA.md` records this
sign convention.

The proofs follow those of
`SymplecticGeometry.eventually_exists_symplecticSubmanifoldEmbedding`,
`SymplecticGeometry.eventually_exists_symplecticSubmanifoldEmbedding_of_isConnectionCurvature`
and `SymplecticGeometry.exists_symplecticHypersurface`.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
-/

public section

open Bundle Module TauCeti CategoryTheory MonoidalCategory
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace SymplecticGeometry

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- **The fibre closures of Donaldson's pencils.** Let `M` be a closed connected four-manifold,
modelled on `E`, with a nondegenerate two-form `σ`, and let `α` be a connection form on a
principal `Circle`-bundle `P → M` with curvature `-2π σ`. Then for all large `k` there are a
pair `s = (s⁰, s¹)` of sections of `PowerBundle P k`, an almost complex structure `J` and a finite
set `B` such that:

* `B` is the zero set of `s`, with `k ^ 2 * m` points, where `m` is the evaluation on `[M]` of
  the cup square of the Euler class of `PowerBundle P 1`;
* the pencil map of `s` on the complement of `B` is a Lefschetz pencil for `σ` and `J`;
* for every `[a : b]`, its fibre closure is the zero set of `b • s⁰ - a • s¹`;
* for every regular value `[a : b]`, there are a closed surface `Z` modelled on `E'` and a
  symplectic submanifold embedding `i : Z → M` whose image is the fibre closure, such that, for
  the fundamental classes of the symplectic orientations, `i` pushes `[Z]` forward to the cap
  product of the Euler class of `PowerBundle P k` with `[M]`;
* the fibre closures over `[0 : 1]` and `[1 : 0]` are path connected. -/
theorem eventually_exists_isLefschetzPencil_pencilMap (hE : finrank ℝ E = 4)
    (hE' : finrank ℝ E' = 2)
    {P : M → Type} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
    [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
    [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
    (hα : IsCircleConnectionForm α) (hασ : hα.curvature = -(2 * Real.pi) • σ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∃ (s : Π y, PowerBundle P k y × PowerBundle P k y)
      (J : SmoothAlmostComplexStructure I M) (B : Finset M),
      (B : Set M) = {y | s y = 0} ∧
      (B.card : ℤ) = (k : ℤ) ^ 2 *
        (((hσ.volumeOrientation (n := 2) hE).toHomologicalOrientation (n := 3) hE
          ).evalFundamentalClass
          hE (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
          ((TopCat.of M).singularCup ℤ integralCoeffComul
            (ModuleCat.uliftTensorSelfIso ℤ).hom 2 2 4 rfl
            (complexEulerClass (r := 0) (PowerModel 1) (PowerBundle P 1)
              (PowerModel.finrank_eq_one _))
            (complexEulerClass (r := 0) (PowerModel 1) (PowerBundle P 1)
              (PowerModel.finrank_eq_one _)))).down ∧
      IsLefschetzPencil σ J B (fun y : B.complOpens ↦ pencilMap k s y) ∧
      (∀ (a b : ℂ) (hab : ![a, b] ≠ 0),
        fiberClosure B (fun y : B.complOpens ↦ pencilMap k s y)
          (Projectivization.mk ℂ ![a, b] hab) = {y | b • (s y).1 - a • (s y).2 = 0}) ∧
      (∀ (a b : ℂ) (hab : ![a, b] ≠ 0),
        IsRegularValue I 𝓘(ℝ, Fin 1 → ℂ) (fun y : B.complOpens ↦ pencilMap k s y)
          (Projectivization.mk ℂ ![a, b] hab) →
        ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace E' Z)
          (_ : IsManifold 𝓘(ℝ, E') ∞ Z) (_ : CompactSpace Z) (_ : T2Space Z) (i : Z → M)
          (hi : hσ.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, E') i),
          Set.range i = fiberClosure B (fun y : B.complOpens ↦ pencilMap k s y)
            (Projectivization.mk ℂ ![a, b] hab) ∧
          ((TopCat.of M).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 2 4 rfl
              (complexEulerClass (PowerModel k) (PowerBundle P k) (r := 0)
                (PowerModel.finrank_eq_one k))).hom
            (((hσ.volumeOrientation (n := 2) hE).toHomologicalOrientation
              (n := 3) hE).fundamentalClass hE) =
            ((hi.isNondegenerate_mpullback.volumeOrientation (n := 1) hE').toHomologicalOrientation
              (n := 1) hE').mapFundamentalClass hE'
              ⟨i, hi.isSmoothEmbedding.contMDiff.continuous⟩) ∧
      IsPathConnected (fiberClosure B (fun y : B.complOpens ↦ pencilMap k s y)
        (Projectivization.mk ℂ ![0, 1] fun h ↦ one_ne_zero (congrFun h 1))) ∧
      IsPathConnected (fiberClosure B (fun y : B.complOpens ↦ pencilMap k s y)
        (Projectivization.mk ℂ ![1, 0] fun h ↦ one_ne_zero (congrFun h 0))) := by
  obtain ⟨J, hc⟩ := hσ.exists_compatible
  let := hc.riemannianBundle
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨ρ₀, hρ₀, ⟨D⟩⟩ :=
    exists_rescaledUnitaryCharts (ι := Fin 2) (by simpa using hE) hc hα hασ
  obtain ⟨s₀, hs₁, hs₂, η, hη, ht, ht₁, ht₂, hpencil⟩ :=
    D.exists_isLefschetzPencil_pencilMap hc.inner_eq_eval₂ hc hα hρ₀
  obtain ⟨lam, hlam, hconn⟩ := D.exists_isPathConnected_fiberClosure_pencilMap (n := 0)
    (by omega) hc.inner_eq_eval₂ hσ hα hασ hρ₀ hη hs₁ hs₂ ht₁ ht₂
  obtain ⟨r, -, hpencil⟩ := hpencil lam hlam
  filter_upwards [hpencil, hconn, ht.zeroSet_card_eq D hc hα hρ₀ hη hs₁ hs₂ hE,
    Filter.eventually_ge_atTop 1] with k hk' hconnk hcard hk
  obtain ⟨s, J', B, hB₀, hB, -, hsr, hj₁, hj₂, hL, hlt₁, hlt₂, hbase, -⟩ := hk'
  rw [← hB₀, Set.ncard_coe_finset] at hcard
  refine ⟨s, J', B, hB, hcard, hL, fun a b hab ↦ fiberClosure_pencilMap_mk_eq hB hab,
    fun a b hab hreg ↦ ?_, hconnk s B hB hsr hj₁ hj₂⟩
  exact D.exists_symplecticSubmanifoldEmbedding_fiberClosure_of_isRegularValue hρ₀ hk
    (by omega) hc hc.inner_eq_eval₂ hB hsr hlt₁ hlt₂ hbase (j := 0) (by omega) (by omega) hab
    hreg

section LineBundle

open scoped VectorBundle.ComplexToReal SymplecticGeometry.Bundle.ContMDiffHermitianMetric

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [Fact (finrank ℂ F = 1)]
  {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V I]

attribute [local instance] finrank_real_complex_fact'

/-- **Donaldson's pencils for a Hermitian line bundle.** Let `M` be a closed connected
four-manifold, modelled on `E`, with a nondegenerate two-form `σ`, and let `V` be a smooth complex
line bundle over `M` with a smooth metric `g`, invariant under multiplication by `i`, such that
`-2π σ` is the curvature of a unitary connection on `(V, g)`. Then for all large `k` there are an
almost complex structure `J`, a finite set `B` of `k ^ 2 * ⟨e(V) ⌣ e(V), [M]⟩` points, where
`e(V)` is the Euler class of `V`, and a Lefschetz pencil `p` for `σ` and `J` with base locus `B`
such that:

* for every regular value `t` of `p`, there are a closed surface `Z` modelled on `E'` and a
  symplectic submanifold embedding `i : Z → M` whose image is the fibre closure over `t`, such
  that, for the fundamental classes of the symplectic orientations, `i` pushes `[Z]` forward to
  `(k e(V)) ⌢ [M]`;
* the fibre closures over `[0 : 1]` and `[1 : 0]` are path connected.

The pencil is that of `SymplecticGeometry.eventually_exists_isLefschetzPencil_pencilMap` for the
circle bundle of unit vectors of `V`. -/
theorem eventually_exists_isLefschetzPencil_of_isConnectionCurvature (hE : finrank ℝ E = 4)
    (hE' : finrank ℝ E' = 2) {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (g : ContMDiffRiemannianMetric I ∞ F V)
    (hI : ∀ x (v w : V x), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w)
    (hcurv : g.IsConnectionCurvature hI (-(2 * Real.pi) • σ)) :
    ∀ᶠ k : ℕ in Filter.atTop, ∃ (J : SmoothAlmostComplexStructure I M) (B : Finset M)
      (p : B.complOpens → ℙ ℂ (Fin 2 → ℂ)),
      (B.card : ℤ) = (k : ℤ) ^ 2 *
        (((hσ.volumeOrientation (n := 2) hE).toHomologicalOrientation (n := 3)
            hE).evalFundamentalClass hE (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
          ((TopCat.of M).singularCup ℤ integralCoeffComul
            (ModuleCat.uliftTensorSelfIso ℤ).hom 2 2 4 rfl
            (complexEulerClass (r := 0) F V Fact.out)
            (complexEulerClass (r := 0) F V Fact.out))).down ∧
      IsLefschetzPencil σ J B p ∧
      (∀ t, IsRegularValue I 𝓘(ℝ, Fin 1 → ℂ) p t →
        ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace E' Z)
          (_ : IsManifold 𝓘(ℝ, E') ∞ Z) (_ : CompactSpace Z) (_ : T2Space Z) (i : Z → M)
          (hi : hσ.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, E') i),
          Set.range i = fiberClosure B p t ∧
          ((TopCat.of M).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 2 4 rfl
              ((k : ℤ) • complexEulerClass (r := 0) F V Fact.out)).hom
            (((hσ.volumeOrientation (n := 2) hE).toHomologicalOrientation
              (n := 3) hE).fundamentalClass hE) =
            ((hi.isNondegenerate_mpullback.volumeOrientation (n := 1) hE').toHomologicalOrientation
              (n := 1) hE').mapFundamentalClass hE'
              ⟨i, hi.isSmoothEmbedding.contMDiff.continuous⟩) ∧
      IsPathConnected (fiberClosure B p
        (Projectivization.mk ℂ ![0, 1] fun h ↦ one_ne_zero (congrFun h 1))) ∧
      IsPathConnected (fiberClosure B p
        (Projectivization.mk ℂ ![1, 0] fun h ↦ one_ne_zero (congrFun h 0))) := by
  let : Bundle.ContMDiffHermitianMetric I ∞ F V := ⟨g, hI⟩
  obtain ⟨α, hα, hασ⟩ := hcurv.exists_isCircleConnectionForm
  filter_upwards [eventually_exists_isLefschetzPencil_pencilMap hE hE' hσ hα hασ] with k hk
  obtain ⟨s, J, B, -, hcard, hL, -, hreg, h₀, h₁⟩ := hk
  refine ⟨J, B, _, ?_, hL, fun t ht ↦ ?_, h₀, h₁⟩
  · rwa [PowerBundle.complexEulerClass_eq_of_metric g hI]
  · induction t using Projectivization.ind with
    | h v hv =>
      obtain ⟨x, y, rfl⟩ : ∃ x y : ℂ, v = ![x, y] := ⟨v 0, v 1, by ext i; fin_cases i <;> rfl⟩
      rw [PowerBundle.zsmul_complexEulerClass_eq_of_metric g hI]
      exact hreg x y hv ht

end LineBundle

open scoped VectorBundle.ComplexToReal in
/-- **Donaldson's pencils for an integral lift.** Let `(M, σ)` be a closed connected symplectic
four-manifold, modelled on `E`, and let `a ∈ H²(M; ℤ)` (with `ULift ℤ` values) be an integral lift
of `[σ]`: its image in real singular cohomology is the image of `[σ]` under the de Rham
homomorphism. Then for all large `k` there are an almost complex structure `J`, a finite set `B`
of `k ^ 2 * ⟨a ⌣ a, [M]⟩` points and a Lefschetz pencil `p` for `σ` and `J` with base locus `B`
such that:

* for every regular value `t` of `p`, there are a closed surface `Z` modelled on `E'` and a
  symplectic submanifold embedding `i : Z → M` whose image is the fibre closure over `t`, such
  that, for the fundamental classes of the symplectic orientations, `i` pushes `[Z]` forward to
  `(-k a) ⌢ [M]`;
* the fibre closures over `[0 : 1]` and `[1 : 0]` are path connected.

The pencil is that of `SymplecticGeometry.eventually_exists_isLefschetzPencil_pencilMap` for the
prequantum bundle of `a` (`SymplecticGeometry.exists_prequantumLineBundle`), whose Euler class is
`-a`. The sign cannot be dropped: the fibre closures are not zero in real homology, so they do
not also represent `(k a) ⌢ [M]` (see the module docstring). -/
theorem eventually_exists_isLefschetzPencil_of_integral (hE : finrank ℝ E = 4)
    (hE' : finrank ℝ E' = 2) {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    (a : (TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (ha : (TopCat.of M).singularCohomologyRealImageAddMonoidHom 2 a =
      deRhamHom I M 2 (deRhamCohomology.mk I 2 ⟨σ, hσ.isClosed.mem_closedForms⟩)) :
    ∀ᶠ k : ℕ in Filter.atTop, ∃ (J : SmoothAlmostComplexStructure I M) (B : Finset M)
      (p : B.complOpens → ℙ ℂ (Fin 2 → ℂ)),
      (B.card : ℤ) = (k : ℤ) ^ 2 *
        (((hσ.isNondegenerate.volumeOrientation (n := 2) hE).toHomologicalOrientation (n := 3)
            hE).evalFundamentalClass hE (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
          ((TopCat.of M).singularCup ℤ integralCoeffComul
            (ModuleCat.uliftTensorSelfIso ℤ).hom 2 2 4 rfl a a)).down ∧
      IsLefschetzPencil σ J B p ∧
      (∀ t, IsRegularValue I 𝓘(ℝ, Fin 1 → ℂ) p t →
        ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace E' Z)
          (_ : IsManifold 𝓘(ℝ, E') ∞ Z) (_ : CompactSpace Z) (_ : T2Space Z) (i : Z → M)
          (hi : hσ.isNondegenerate.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, E') i),
          Set.range i = fiberClosure B p t ∧
          ((TopCat.of M).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 2 4 rfl (-((k : ℤ) • a))).hom
            (((hσ.isNondegenerate.volumeOrientation (n := 2) hE).toHomologicalOrientation
              (n := 3) hE).fundamentalClass hE) =
            ((hi.isNondegenerate_mpullback.volumeOrientation (n := 1) hE').toHomologicalOrientation
              (n := 1) hE').mapFundamentalClass hE'
              ⟨i, hi.isSmoothEmbedding.contMDiff.continuous⟩) ∧
      IsPathConnected (fiberClosure B p
        (Projectivization.mk ℂ ![0, 1] fun h ↦ one_ne_zero (congrFun h 1))) ∧
      IsPathConnected (fiberClosure B p
        (Projectivization.mk ℂ ![1, 0] fun h ↦ one_ne_zero (congrFun h 0))) := by
  refine exists_prequantumLineBundle_elim σ hσ.isClosed.mem_closedForms a ha
    fun F ↦ fun V ↦ fun g hI hcurv ↦ ?_
  filter_upwards [eventually_exists_isLefschetzPencil_of_isConnectionCurvature hE hE'
    hσ.isNondegenerate g hI hcurv] with k hk
  simpa only [map_neg, LinearMap.neg_apply, neg_neg, zsmul_neg] using hk

omit [ConnectedSpace M] in
/-- **The genus of a fibre closure.** Let `M` be a closed connected four-manifold, modelled on
`E`, with a nondegenerate two-form `σ`, let `a ∈ H²(M; ℤ)` (with `ULift ℤ` values) and `k ∈ ℤ`,
and let `i : Z → M` be a symplectic submanifold embedding of a closed connected surface `Z` with
`(-k a) ⌢ [M] = i_*[Z]`, both fundamental classes taken for the symplectic orientations. Let
`J` be a smooth almost complex structure tamed by `σ`, `G` a complex model of its tangent bundle,
and `K = -c₁(TM, J)`. Then the genus `g` of `Z` satisfies
`2 g - 2 = k ^ 2 * ⟨a ⌣ a, [M]⟩ - k * ⟨K ⌣ a, [M]⟩`.

This applies to the fibre closures over regular values of the pencils of
`SymplecticGeometry.eventually_exists_isLefschetzPencil_of_integral`, where `a` is an integral
lift of `[σ]` and the fibre closures represent `(-k a) ⌢ [M]`. With that class, the last term
has the sign opposite to that of the usual `2 g - 2 = k² m + k ⟨K ⌣ a, [M]⟩`; `ERRATA.md`
records this. -/
theorem two_mul_genus_sub_two (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 2)
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    {Z : Type} [TopologicalSpace Z] [ChartedSpace E' Z] [IsManifold 𝓘(ℝ, E') ∞ Z]
    [CompactSpace Z] [T2Space Z] [ConnectedSpace Z] {i : Z → M}
    (hi : hσ.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, E') i)
    (a : (TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) (k : ℤ)
    (hk : ((TopCat.of M).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 2 4 rfl (-(k • a))).hom
        (((hσ.volumeOrientation (n := 2) hE).toHomologicalOrientation (n := 3) hE).fundamentalClass
          hE) =
      ((hi.isNondegenerate_mpullback.volumeOrientation (n := 1) hE').toHomologicalOrientation
        (n := 1) hE').mapFundamentalClass hE' ⟨i, hi.isSmoothEmbedding.contMDiff.continuous⟩)
    {J : SmoothAlmostComplexStructure I M} (hJ : σ.Tames J)
    (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ E = 2 * finrank ℂ G)] :
    2 * (surfaceGenus Z : ℤ) - 2 =
      k ^ 2 * (((hσ.volumeOrientation (n := 2) hE).toHomologicalOrientation (n := 3) hE
        ).evalFundamentalClass hE (ModuleCat.of ℤ (ULift ℤ)) (ContinuousMap.id M)
        ((TopCat.of M).singularCup ℤ integralCoeffComul (ModuleCat.uliftTensorSelfIso ℤ).hom
          2 2 4 rfl a a)).down -
      k * (((hσ.volumeOrientation (n := 2) hE).toHomologicalOrientation (n := 3) hE
        ).evalFundamentalClass hE (ModuleCat.of ℤ (ULift ℤ)) (ContinuousMap.id M)
        ((TopCat.of M).singularCup ℤ integralCoeffComul (ModuleCat.uliftTensorSelfIso ℤ).hom
          2 2 4 rfl (-firstChernClass G (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)
          a)).down := by
  have := ChartedSpace.secondCountable_of_sigmaCompact E M
  have hc : ∀ c, ((hi.isNondegenerate_mpullback.volumeOrientation (n := 1) hE'
      ).toHomologicalOrientation (n := 1) hE').evalFundamentalClass hE' (ModuleCat.of ℤ (ULift ℤ))
        ⟨i, hi.isSmoothEmbedding.contMDiff.continuous⟩ c =
      ((hσ.volumeOrientation (n := 2) hE).toHomologicalOrientation (n := 3) hE
        ).evalFundamentalClass hE (ModuleCat.of ℤ (ULift ℤ)) (ContinuousMap.id M)
        ((TopCat.of M).singularCup ℤ integralCoeffComul (ModuleCat.uliftTensorSelfIso ℤ).hom
          2 2 4 rfl (-(k • a)) c) := fun c ↦ by
    rw [HomologicalOrientation.evalFundamentalClass_apply,
      HomologicalOrientation.evalFundamentalClass_apply,
      HomologicalOrientation.mapFundamentalClass_id, ← hk]
    exact (TopCat.singularKronecker_singularCup_integralCoeffComul _ _ _ _ _).symm
  rw [hi.two_mul_surfaceGenus_sub_two hE hE' hk hJ G, hc]
  set ev := ((hσ.volumeOrientation (n := 2) hE).toHomologicalOrientation (n := 3) hE
    ).evalFundamentalClass hE (ModuleCat.of ℤ (ULift ℤ)) (ContinuousMap.id M)
  set cup := (TopCat.of M).singularCup ℤ integralCoeffComul (ModuleCat.uliftTensorSelfIso ℤ).hom
    2 2 4 rfl
  have hl : ∀ c, ev (cup (-(k • a)) c) = -(k • ev (cup a c)) := fun c ↦ by
    -- `ev (cup x c)` is additive in `x`; the bilinear lemmas `LinearMap.map_smul₂` and
    -- `LinearMap.flip` would need an instance `SMulCommClass ℤ ℤ` that is not found here
    simpa using map_zsmul (AddMonoidHom.mk' (fun x ↦ ev (cup x c)) (by simp)) (-k) a
  have hr : ev (cup a (-(k • a))) = -(k • ev (cup a a)) := by
    rw [map_neg, map_zsmul, map_neg, map_zsmul]
  have hK : cup (-firstChernClass G (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber) a =
      cup a (-firstChernClass G (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber) := by
    simpa using (TopCat.of M).singularCup_gradedComm ℤ integralCoeffComul_comm
      (μ := (ModuleCat.uliftTensorSelfIso ℤ).hom) (μ' := (ModuleCat.uliftTensorSelfIso ℤ).hom)
      (IsCommMonObj.mul_comm _) rfl a _
  rw [hK, hl, hl, hr, map_neg (cup a), map_neg ev]
  simp only [ULift.neg_down, ULift.smul_down, smul_eq_mul]
  ring

end SymplecticGeometry

end
