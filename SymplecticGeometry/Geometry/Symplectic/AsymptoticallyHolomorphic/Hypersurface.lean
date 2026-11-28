/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.Basic
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Principal.CircleConnection
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Connectivity
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ZeroSet
public import SymplecticGeometry.AlgebraicTopology.Cohomology.RealImage
public import SymplecticGeometry.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.SmoothSingular.SingularCohomology
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Hermitian.RealChernClass
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.UnitFrame
import TauCeti.Topology.VectorBundle.Orientation.Complex.FiberwiseEquiv
import SymplecticGeometry.Topology.Homotopy.HomotopyGroup.ConnectedMap.PathConnected
import SymplecticGeometry.Geometry.Symplectic.Manifold.LiouvilleMeasure
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.LineBundle
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.GlobalTransversality
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.RescaledChart

/-!
# Symplectic hypersurfaces as zero sets of sections

Let `σ` be a nondegenerate two-form on a closed manifold `M` of positive dimension, and `P → M` a
principal `Circle`-bundle with a connection form `α` whose curvature is `-2π σ`. This file shows
that for every nonzero integer `k`, every smooth section of the complex line bundle
`PowerBundle P k` has a zero (`SymplecticGeometry.zeroSet_nonempty`). The zero sets of such
sections are the candidate hypersurfaces of Donaldson's theorem, and this guarantees that they
are not empty.

The argument avoids cup products. A smooth section with no zero makes `k F_α` exact
(`SymplecticGeometry.smul_curvature_mem_exactForms_of_ne_zero`, through the unit section
`s / ‖s‖` and the one-form of `powerConnection α k` in it). Here `k F_α = -2πk σ`, so `σ` would be
exact, which a nondegenerate two-form on a closed manifold of positive dimension is not
(`TauCeti.SmoothTwoForm.IsNondegenerate.notMem_exactForms`).

The file then gathers what a single asymptotically holomorphic, uniformly transverse sequence
`s` gives for its zero sets `Z_k = {s k = 0}` on a closed connected manifold of dimension at
least four (`SymplecticGeometry.IsUniformlyTransverse.eventually_zeroSet`). For `k` large, `s k`
is smooth (`RescaledUnitaryCharts.IsAsymptoticallyHolomorphic.eventually_contMDiff`) and its
derivative is dominated by its complex-linear part at the zeros
(`IsUniformlyTransverse.eventually_norm_complexAntilinearPart_lt_norm_complexLinearPart`), so the
zero set criterion `dualClass_zeroSet_eq_complexEulerClass_of_norm_dbar_lt` makes `Z_k` a
symplectic submanifold Poincaré dual to the Euler class of `PowerBundle P k`. The set `Z_k` is
nonempty by `zeroSet_nonempty`, its inclusion is `(dim M / 2 - 1)`-connected
(`IsUniformlyTransverse.isNConnected_zeroSet_inclusion`), and hence `Z_k` is path connected
(`ContinuousMap.IsNConnected.pathConnectedSpace_iff`). The connectivity result asks for smooth
sections for every `k`; the finitely many sections that are not smooth are replaced by zero,
which changes neither asymptotic holomorphy nor uniform transversality
(`RescaledUnitaryCharts.IsAsymptoticallyHolomorphic.congr`, `IsUniformlyTransverse.congr`). The
metric of the hypotheses is that of the compatible pair
(`TauCeti.SmoothTwoForm.Compatible.eq_riemannianBundle`), which the criterion uses.

Finally the file proves Donaldson's theorem (`SymplecticGeometry.exists_symplecticHypersurface`).
For a fixed bundle `P` and connection form `α`, a compatible almost complex structure
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_compatible`), rescaled unitary charts
(`SymplecticGeometry.exists_rescaledUnitaryCharts`) and a uniformly transverse sequence
(`SymplecticGeometry.RescaledUnitaryCharts.exists_isUniformlyTransverse`) give the zero sets above,
packaged as abstract manifolds `Z` with an embedding
(`SymplecticGeometry.eventually_exists_symplecticSubmanifoldEmbedding`). For the unitary frames of
a Hermitian line bundle `V`, the Euler class of `PowerBundle P k` is `k e(V)`
(`SymplecticGeometry.PowerBundle.zsmul_complexEulerClass_eq_of_metric`, a form of
`SymplecticGeometry.PowerBundle.complexEulerClass_power` for a Hermitian structure given by a
metric). The prequantum line bundle of an integral lift `a` of `[σ]`
(`SymplecticGeometry.exists_prequantumLineBundle`) has Euler class `-a`, so the class of `Z` is
`(-k a) ⌢ [M]`: the Poincaré dual of `k a` under the library's sign conventions.

## Main results

* `SymplecticGeometry.zeroSet_nonempty`: every smooth section of `PowerBundle P k`, `k ≠ 0`,
  vanishes somewhere.
* `SymplecticGeometry.IsUniformlyTransverse.eventually_zeroSet`: for `k` large, the zero set of
  `s k` is a nonempty, path connected symplectic submanifold with `(dim M / 2 - 1)`-connected
  inclusion, whose fundamental class is the cap product of the Euler class of `PowerBundle P k`
  with `[M]`.
* `SymplecticGeometry.PowerBundle.zsmul_complexEulerClass_eq_of_metric`: for the unitary frames
  of a smooth Hermitian line bundle `V`, the Euler class of `PowerBundle P k` is `k e(V)`.
* `SymplecticGeometry.eventually_exists_symplecticSubmanifoldEmbedding_of_isConnectionCurvature`:
  for a Hermitian line bundle `V` with a unitary connection of curvature `-2π σ`, for `k` large
  there is a closed connected symplectic submanifold of codimension two with
  `(dim M / 2 - 1)`-connected inclusion, whose class is `(k e(V)) ⌢ [M]`.
* `SymplecticGeometry.exists_symplecticHypersurface`: Donaldson's theorem, with the class
  `(-k a) ⌢ [M]` for an integral lift `a` of `[σ]`.

## References

* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996].
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4.
* [D. Auroux, *Asymptotically holomorphic families of symplectic submanifolds*][Auroux1997].
-/

public section

noncomputable section

open Bundle Module TauCeti TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open Projectivization (twistCore)
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)] [∀ x, Nonempty (P x)]

/-- **Sections of the powers of a prequantum bundle have zeros.** Let `M` be a nonempty compact
Hausdorff boundaryless manifold modelled on a space of dimension `2 * n` with `n ≠ 0`, `σ` a
fiberwise nondegenerate two-form on `M`, and `α` a connection form on a principal `Circle`-bundle
`P → M` with curvature `-2π σ`. Then for every nonzero integer `k`, every smooth section of
`PowerBundle P k` has a zero.

Both `n ≠ 0` and `k ≠ 0` are needed: on a manifold of dimension `0`, and for `k = 0`, the line
bundle `PowerBundle P k` is trivial and has a nowhere zero section. -/
theorem zeroSet_nonempty [CompactSpace M] [Nonempty M] [T2Space M] {n : ℕ}
    (hn : finrank ℝ E = 2 * n) (hn₀ : n ≠ 0)
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
    (hα : IsCircleConnectionForm α) (hασ : hα.curvature = -(2 * Real.pi) • σ)
    {k : ℤ} (hk : k ≠ 0) {s : Π x, PowerBundle P k x}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))) :
    {x | s x = 0}.Nonempty := by
  by_contra h
  have h0 : ∀ x, s x ≠ 0 := fun x hx ↦ h ⟨x, hx⟩
  have hex := smul_curvature_mem_exactForms_of_ne_zero α k hα hs h0
  rw [hασ, smul_smul, Submodule.smul_mem_iff _ (by simp [hk, Real.pi_ne_zero])] at hex
  exact hσ.notMem_exactForms hn hn₀ hex

section Assembly

open CategoryTheory MonoidalCategory

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  [SecondCountableTopology M] [ChartedSpace E M] {ι : Type*} [Fintype ι]
  {P : M → Type} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)] [∀ x, Nonempty (P x)]
  [g : RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- **Zero sets of uniformly transverse sequences.** Let `M` be a closed connected manifold of
dimension `2 (j + 2)` with a two-form `σ` compatible with `J`, carrying the metric
`g(u, w) = σ(u, J w)`, let `α` be a connection form on a principal `Circle`-bundle `P → M` with
curvature `-2π σ`, and let `D` be rescaled unitary charts of radius `ρ₀ > 0`. Let `s` be an
asymptotically holomorphic sequence for `D` that is uniformly transverse with constant `η > 0`.
Then for all large `k` the section `s k` of `PowerBundle P k` is smooth, the complex-antilinear
part of `∇ s_k` is smaller than its complex-linear part at each zero, for the connection
`powerConnection α k` and the metric `σ(·, J ·)`, and its zero set `Z_k`, with the charts of
`transverseZeroSetChartedSpace` modelled on `E'` of dimension `2 (j + 1)`:

1. is nonempty and path connected;
2. has a `(j + 1)`-connected inclusion into `M`, where `j + 1 = dim M / 2 - 1`;
3. is a symplectic submanifold of `(M, σ)`;
4. represents the Poincaré dual of the Euler class of `PowerBundle P k`: for the fundamental
   classes of the symplectic orientations of `M` and of `Z_k`, the push-forward of `[Z_k]` is
   the cap product of `TauCeti.complexEulerClass (PowerModel k) (PowerBundle P k)` with `[M]`. -/
theorem IsUniformlyTransverse.eventually_zeroSet
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hc : σ.Compatible J) (hα : IsCircleConnectionForm α)
    (hασ : hα.curvature = -(2 * Real.pi) • σ)
    (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s)
    (ht : IsUniformlyTransverse J α η s) {j : ℕ} (hn : finrank ℝ E = 2 * (j + 2))
    (hE' : finrank ℝ E' = 2 * (j + 1)) :
    ∀ᶠ k : ℕ in Filter.atTop,
      ∃ (hsm : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
          (fun y ↦ TotalSpace.mk' (PowerModel k) y (s k y)))
        (hdom : ∀ x, s k x = 0 →
          letI := hc.riemannianBundle
          ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism x)
              (Complex.smulIEquiv (PowerBundle P k x) :
                PowerBundle P k x →L[ℝ] PowerBundle P k x) (powerConnection α k (s k) x)‖ <
            ‖complexLinearPartContinuousLinearMap (J.toEndomorphism x)
              (Complex.smulIEquiv (PowerBundle P k x) :
                PowerBundle P k x →L[ℝ] PowerBundle P k x) (powerConnection α k (s k) x)‖),
        {x | s k x = 0}.Nonempty ∧ PathConnectedSpace {x | s k x = 0} ∧
        (ContinuousMap.subtypeVal {x : M | s k x = 0}).IsNConnected (j + 1) ∧
        (letI := transverseZeroSetChartedSpace (E := E') (by simp) hsm
          (isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle)
            (PowerBundle.finrank_eq_one P k) (powerConnection α k)
            (fun x _ ↦ (hsm x).mdifferentiableAt (by simp)) hdom)
          (by rw [finrank_real_eq_two_mul_finrank_complex (V := PowerModel k),
            PowerModel.finrank_eq_one, hn, hE']; ring)
        hc.tames.isNondegenerate.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, E')
          (SmoothEmbedding.ofTransverseSection (E := E') (by simp) hsm
            (isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle)
              (PowerBundle.finrank_eq_one P k) (powerConnection α k)
              (fun x _ ↦ (hsm x).mdifferentiableAt (by simp)) hdom)
            (by rw [finrank_real_eq_two_mul_finrank_complex (V := PowerModel k),
              PowerModel.finrank_eq_one, hn, hE']; ring))) ∧
        (letI := transverseZeroSetChartedSpace (E := E') (by simp) hsm
          (isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle)
            (PowerBundle.finrank_eq_one P k) (powerConnection α k)
            (fun x _ ↦ (hsm x).mdifferentiableAt (by simp)) hdom)
          (by rw [finrank_real_eq_two_mul_finrank_complex (V := PowerModel k),
            PowerModel.finrank_eq_one, hn, hE']; ring)
        haveI := isManifold_transverseZeroSet (E := E') (by simp) hsm
          (isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle)
            (PowerBundle.finrank_eq_one P k) (powerConnection α k)
            (fun x _ ↦ (hsm x).mdifferentiableAt (by simp)) hdom)
          (by rw [finrank_real_eq_two_mul_finrank_complex (V := PowerModel k),
            PowerModel.finrank_eq_one, hn, hE']; ring)
        haveI : CompactSpace ↥{x : M | s k x = 0} :=
          (VectorBundle.isClosed_setOfPred_eq_zero ℝ (b := _root_.id)
            hsm.continuous).isClosedEmbedding_subtypeVal.compactSpace
        ((TopCat.of M).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 (2 * j + 1 + 1) (2 * j + 3 + 1)
            (by omega) (complexEulerClass (PowerModel k) (PowerBundle P k) (r := 0)
              (PowerModel.finrank_eq_one k))).hom
          (((hc.tames.isNondegenerate.volumeOrientation (n := j + 2) (by rw [hn])
              ).toHomologicalOrientation (n := 2 * j + 3) (by rw [hn]; ring)).fundamentalClass
            (by rw [hn]; ring)) =
          (((isSymplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt hc
              (PowerBundle.finrank_eq_one P k) (powerConnection α k) hsm hdom
              (by rw [finrank_real_eq_two_mul_finrank_complex (V := PowerModel k),
                PowerModel.finrank_eq_one, hn, hE']; ring)
              ).isNondegenerate_mpullback.volumeOrientation hE').toHomologicalOrientation
              (n := 2 * j + 1) (by omega)).mapFundamentalClass
            (by omega) ⟨Subtype.val, continuous_subtypeVal⟩) := by
  classical
  obtain rfl := hc.eq_riemannianBundle hg
  let := hc.riemannianBundle
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  -- Replace the sections that are not smooth, finitely many, by zero.
  let s' : ∀ k : ℕ, Π y, PowerBundle P k y := fun k ↦
    if ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s k y)) then s k else 0
  have hsm := RescaledUnitaryCharts.IsAsymptoticallyHolomorphic.eventually_contMDiff D hρ₀ hs
  have hss' : ∀ᶠ k in Filter.atTop, s k = s' k := hsm.mono fun k hk ↦ by simp [s', hk]
  have hsm' (k : ℕ) : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s' k y)) := by
    by_cases hk : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s k y))
    · simp [s', hk]
    · simp only [s', hk, ↓reduceIte, Pi.zero_apply]
      exact Bundle.contMDiff_zeroSection ℝ (PowerBundle P k)
  have hE (k : ℤ) : finrank ℝ E' + finrank ℝ (PowerModel k) = finrank ℝ E := by
    rw [finrank_real_eq_two_mul_finrank_complex (V := PowerModel k), PowerModel.finrank_eq_one, hn,
      hE']
    ring
  filter_upwards [hsm,
    ht.eventually_norm_complexAntilinearPart_lt_norm_complexLinearPart D hc hα hρ₀ hη hs,
    (ht.congr hss').isNConnected_zeroSet_inclusion D hc hα hρ₀ hη (hs.congr hss') hsm', hss',
    Filter.eventually_ne_atTop 0] with k hsm hdom hconn heq hk0
  rw [← heq] at hconn
  have hne : {x | s k x = 0}.Nonempty := zeroSet_nonempty hn (by omega)
    hc.tames.isNondegenerate hα hασ (by exact_mod_cast hk0) hsm
  have hconn := hconn hne
  rw [hn, show 2 * (j + 2) / 2 - 1 = j + 1 by omega] at hconn
  have := ChartedSpace.locallyPathConnectedSpace E M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  exact ⟨hsm, hdom, hne, (hconn.pathConnectedSpace_iff (by omega)).2 this, hconn,
    isSymplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt hc
      (PowerBundle.finrank_eq_one P k) (powerConnection α k) hsm hdom
      (hE k),
    singularCap_complexEulerClass_fundamentalClass_of_norm_dbar_lt hc
      (PowerModel.finrank_eq_one k) (powerConnection α k) hsm hdom
      (hE k) hE'⟩

end Assembly

section EulerClass

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  [NormalSpace M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [Fact (finrank ℂ F = 1)]
  {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]

attribute [local instance] finrank_real_complex_fact'

open scoped VectorBundle.ComplexToReal

/-- **The Euler class of a power of a smooth Hermitian line bundle.** Let `g` be a smooth metric on
a complex line bundle `V` over a compact normal manifold, invariant under multiplication by `i`,
and `P` the principal `Circle`-bundle of `g`-unitary frames of `V`. Then `k` times the Euler class
of `V` is the Euler class of the bundle `PowerBundle P k` of weight `k`.

This is `SymplecticGeometry.PowerBundle.complexEulerClass_power` with the Hermitian products of
the fibres given by `g` rather than by instances; the Euler class of `V` on the left is that of
`V` with the structure it has as a vector bundle. -/
theorem PowerBundle.zsmul_complexEulerClass_eq_of_metric (g : ContMDiffRiemannianMetric I ∞ F V)
    (hI : ∀ x (v w : V x), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w) (k : ℤ) :
    k • complexEulerClass (r := 0) F V Fact.out =
      letI : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
      letI : ∀ x, InnerProductSpace ℂ (V x) := g.complexInnerProductSpace hI
      letI : IsContinuousRiemannianBundle F V :=
        instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
      complexEulerClass (r := 0) (PowerModel k) (PowerBundle (Fiber ℂ F V ℂ) k)
        (PowerModel.finrank_eq_one _) := by
  let : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
  let : ∀ x, InnerProductSpace ℂ (V x) := g.complexInnerProductSpace hI
  let : IsContinuousRiemannianBundle F V :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  rw [PowerBundle.complexEulerClass_eq_zsmul]
  congr 1
  -- `powerOneEquiv` identifies `PowerBundle P 1` with `V`, whose instances are those of `g`.
  exact (complexEulerClass_eq_of_fiberwise (E := V) (hF := Fact.out)
    (hF' := PowerModel.finrank_eq_one 1)
    (φ := fun b ↦ (PowerBundle.powerOneEquiv F V b).toContinuousLinearEquiv)
    PowerBundle.continuous_powerOneEquiv).symm

end EulerClass

section Milestone

open CategoryTheory MonoidalCategory

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- **Symplectic hypersurfaces dual to the Euler classes of a prequantum bundle.** Let `M` be a
closed connected manifold of dimension `2 (n + 2)`, modelled on `E`, with a nondegenerate two-form
`σ`, and let `α` be a connection form on a principal `Circle`-bundle `P → M` with curvature
`-2π σ`. Then for all large `k` there are a closed connected manifold `Z` modelled on `E'` of
dimension `2 (n + 1)` and a symplectic submanifold embedding `i : Z → M` whose inclusion is
`(n + 1)`-connected, such that, for the fundamental classes of the symplectic orientations, `i`
pushes `[Z]` forward to the cap product of the Euler class of `PowerBundle P k` with `[M]`.

`Z` is the zero set of the `k`-th section of an asymptotically holomorphic, uniformly transverse
sequence (`SymplecticGeometry.IsUniformlyTransverse.eventually_zeroSet`), for a compatible almost
complex structure and rescaled unitary charts. -/
theorem eventually_exists_symplecticSubmanifoldEmbedding
    {P : M → Type} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
    [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
    [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)] [∀ x, Nonempty (P x)]
    {n : ℕ} (hn : finrank ℝ E = 2 * (n + 2)) (hE' : finrank ℝ E' = 2 * (n + 1))
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
    (hα : IsCircleConnectionForm α) (hασ : hα.curvature = -(2 * Real.pi) • σ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace E' Z)
      (_ : IsManifold 𝓘(ℝ, E') ∞ Z) (_ : CompactSpace Z) (_ : T2Space Z) (_ : ConnectedSpace Z)
      (i : Z → M) (hi : hσ.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, E') i),
      (⟨i, hi.isSmoothEmbedding.contMDiff.continuous⟩ : C(Z, M)).IsNConnected (n + 1) ∧
      ((TopCat.of M).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 (2 * n + 1 + 1) (2 * n + 3 + 1)
          (by omega) (complexEulerClass (PowerModel k) (PowerBundle P k) (r := 0)
            (PowerModel.finrank_eq_one k))).hom
        (((hσ.volumeOrientation (n := n + 2) hn).toHomologicalOrientation (n := 2 * n + 3)
          (by rw [hn]; ring)).fundamentalClass (by rw [hn]; ring)) =
        ((hi.isNondegenerate_mpullback.volumeOrientation hE').toHomologicalOrientation
          (n := 2 * n + 1) (by omega)).mapFundamentalClass
          (by omega) ⟨i, hi.isSmoothEmbedding.contMDiff.continuous⟩ := by
  obtain ⟨J, hc⟩ := hσ.exists_compatible
  let := hc.riemannianBundle
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨ρ₀, hρ₀, ⟨D⟩⟩ :=
    exists_rescaledUnitaryCharts (ι := Fin (n + 2)) (by simpa using hn) hc hα hασ
  obtain ⟨s, hs, η, hη, ht⟩ := D.exists_isUniformlyTransverse hc.inner_riemannianBundle hc hα hρ₀
  filter_upwards [IsUniformlyTransverse.eventually_zeroSet hc.inner_riemannianBundle hc hα hασ D
    hρ₀ hη hs ht hn hE'] with k ⟨hsm, hdom, _, hpc, hconn, hsymp, hclass⟩
  have hT := isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle)
    (PowerBundle.finrank_eq_one P k) (powerConnection α k)
    (fun x _ ↦ (hsm x).mdifferentiableAt (by simp)) hdom
  have hE : finrank ℝ E' + finrank ℝ (PowerModel k) = finrank ℝ E := by
    rw [finrank_real_eq_two_mul_finrank_complex (V := PowerModel k), PowerModel.finrank_eq_one,
      hn, hE']
    ring
  let := transverseZeroSetChartedSpace (E := E') (by simp) hsm hT hE
  have := isManifold_transverseZeroSet (E := E') (by simp) hsm hT hE
  have : CompactSpace {x : M | s k x = 0} :=
    (VectorBundle.isClosed_setOfPred_eq_zero ℝ (b := _root_.id)
      hsm.continuous).isClosedEmbedding_subtypeVal.compactSpace
  have hi : hσ.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, E') (Subtype.val : {x | s k x = 0} → M) := by
    simpa using hsymp
  -- The orientation of the zero set in `hclass` is that of the pull-back of `σ` along the
  -- embedding `SmoothEmbedding.ofTransverseSection`, whose underlying map is `Subtype.val`.
  exact ⟨{x | s k x = 0}, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Subtype.val, hi, hconn, by convert hclass using 4; simp⟩

section LineBundle

open scoped VectorBundle.ComplexToReal

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [Fact (finrank ℂ F = 1)]
  {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V I]

attribute [local instance] finrank_real_complex_fact'

/-- **Symplectic hypersurfaces dual to the powers of a Hermitian line bundle.** Let `M` be a
closed connected manifold of dimension `2 (n + 2)`, modelled on `E`, with a nondegenerate two-form
`σ`, and let `V` be a smooth complex line bundle over `M` with a smooth metric `g`, invariant under
multiplication by `i`, such that `-2π σ` is the curvature of a unitary connection on `(V, g)`.
Then for all large `k` there are a closed connected manifold `Z` modelled on `E'` of dimension
`2 (n + 1)` and a symplectic submanifold embedding `i : Z → M` whose inclusion is
`(n + 1)`-connected, such that, for the fundamental classes of the symplectic orientations, `i`
pushes `[Z]` forward to `(k e(V)) ⌢ [M]`, where `e(V)` is the Euler class of `V`. -/
theorem eventually_exists_symplecticSubmanifoldEmbedding_of_isConnectionCurvature {n : ℕ}
    (hn : finrank ℝ E = 2 * (n + 2)) (hE' : finrank ℝ E' = 2 * (n + 1))
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (g : ContMDiffRiemannianMetric I ∞ F V)
    (hI : ∀ x (v w : V x), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w)
    (hcurv : g.IsConnectionCurvature hI (-(2 * Real.pi) • σ)) :
    ∀ᶠ k : ℕ in Filter.atTop, ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace E' Z)
      (_ : IsManifold 𝓘(ℝ, E') ∞ Z) (_ : CompactSpace Z) (_ : T2Space Z) (_ : ConnectedSpace Z)
      (i : Z → M) (hi : hσ.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, E') i),
      (⟨i, hi.isSmoothEmbedding.contMDiff.continuous⟩ : C(Z, M)).IsNConnected (n + 1) ∧
      ((TopCat.of M).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 (2 * n + 1 + 1) (2 * n + 3 + 1)
          (by omega) ((k : ℤ) • complexEulerClass (r := 0) F V Fact.out)).hom
        (((hσ.volumeOrientation (n := n + 2) hn).toHomologicalOrientation
          (n := 2 * n + 3) (by rw [hn]; ring)).fundamentalClass (by rw [hn]; ring)) =
        ((hi.isNondegenerate_mpullback.volumeOrientation hE').toHomologicalOrientation
          (n := 2 * n + 1) (by omega)).mapFundamentalClass
          (by omega) ⟨i, hi.isSmoothEmbedding.contMDiff.continuous⟩ := by
  let : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
  let : ∀ x, InnerProductSpace ℂ (V x) := g.complexInnerProductSpace hI
  let : IsContinuousRiemannianBundle F V :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  have : ContMDiffFiberBundle ∞ Circle (Fiber ℂ F V ℂ) I (𝓡 1) :=
    Bundle.contMDiffFiberBundle_circleFiber g hI
  have (x : M) : Nonempty (Fiber ℂ F V ℂ x) := ⟨(FiberBundle.homeomorphAt Circle _ x).symm 1⟩
  obtain ⟨α, hα, hασ⟩ :=
    (isCircleConnectionCurvature_def _ _).1 ((g.isConnectionCurvature_def hI _).1 hcurv)
  filter_upwards [eventually_exists_symplecticSubmanifoldEmbedding hn hE' hσ hα hασ] with k hk
  rwa [PowerBundle.zsmul_complexEulerClass_eq_of_metric g hI]

end LineBundle

open scoped VectorBundle.ComplexToReal in
/-- **Donaldson's symplectic hypersurface theorem.** Let `(M, σ)` be a closed connected symplectic
manifold of dimension `2 (n + 2)`, modelled on `E`, and let `a ∈ H²(M; ℤ)` (with `ULift ℤ`
values) be an integral lift of `[σ]`: its image in real singular cohomology is the image of `[σ]`
under the de Rham homomorphism. Then for all large `k` there are a closed connected manifold `Z`
modelled on `E'` of dimension `2 (n + 1)` and a symplectic submanifold embedding `i : Z → M`, of
codimension two, whose inclusion is `(n + 1)`-connected, such that, for the fundamental classes
of the symplectic orientations of `M` and `Z`, `i` pushes `[Z]` forward to `(-k a) ⌢ [M]`.

The class `-k a` is the Euler class of the `k`-th power of the prequantum line bundle of
`SymplecticGeometry.exists_prequantumLineBundle`, so `[Z]` is Poincaré dual to `k a` up to the
library's sign conventions for Euler classes.

Milestone: *Donaldson's symplectic hypersurface theorem*. -/
theorem exists_symplecticHypersurface {n : ℕ} (hn : finrank ℝ E = 2 * (n + 2))
    (hE' : finrank ℝ E' = 2 * (n + 1)) {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    (a : (TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (ha : (TopCat.of M).singularCohomologyRealImageAddMonoidHom 2 a =
      deRhamHom I M 2 (deRhamCohomology.mk I 2 ⟨σ, hσ.isClosed.mem_closedForms⟩)) :
    ∀ᶠ k : ℕ in Filter.atTop, ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace E' Z)
      (_ : IsManifold 𝓘(ℝ, E') ∞ Z) (_ : CompactSpace Z) (_ : T2Space Z) (_ : ConnectedSpace Z)
      (i : Z → M) (hi : hσ.isNondegenerate.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, E') i),
      (⟨i, hi.isSmoothEmbedding.contMDiff.continuous⟩ : C(Z, M)).IsNConnected (n + 1) ∧
      ((TopCat.of M).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 (2 * n + 1 + 1) (2 * n + 3 + 1)
          (by omega) (-((k : ℤ) • a))).hom
        (((hσ.isNondegenerate.volumeOrientation (n := n + 2) hn).toHomologicalOrientation
          (n := 2 * n + 3) (by rw [hn]; ring)).fundamentalClass (by rw [hn]; ring)) =
        ((hi.isNondegenerate_mpullback.volumeOrientation hE').toHomologicalOrientation
          (n := 2 * n + 1) (by omega)).mapFundamentalClass
          (by omega) ⟨i, hi.isSmoothEmbedding.contMDiff.continuous⟩ := by
  obtain ⟨N, f, hf, g, hI, he, hcurv⟩ :=
    exists_prequantumLineBundle σ hσ.isClosed.mem_closedForms a ha
  have := _root_.Bundle.Pullback.contMDiffVectorBundle (F := ℂ)
    (E := (twistCore (𝕜 := ℂ) (n := N) 1).Fiber) hf
  have : Fact (finrank ℂ ℂ = 1) := ⟨finrank_self ℂ⟩
  filter_upwards [eventually_exists_symplecticSubmanifoldEmbedding_of_isConnectionCurvature hn hE'
    hσ.isNondegenerate g hI hcurv] with k hk
  rwa [he, zsmul_neg] at hk

end Milestone

end SymplecticGeometry

end
