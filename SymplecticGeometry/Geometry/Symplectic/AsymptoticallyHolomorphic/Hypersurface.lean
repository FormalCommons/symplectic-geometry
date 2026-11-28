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
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.UnitFrame
import SymplecticGeometry.Topology.Homotopy.HomotopyGroup.ConnectedMap.PathConnected
import SymplecticGeometry.Geometry.Symplectic.Manifold.LiouvilleMeasure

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

## Main results

* `SymplecticGeometry.zeroSet_nonempty`: every smooth section of `PowerBundle P k`, `k ≠ 0`,
  vanishes somewhere.

## References

* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996].
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4.
-/

public section

noncomputable section

open Bundle Module TauCeti TauCeti.PrincipalBundle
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

/-- Asymptotic holomorphy only depends on the sections for `k` large: a sequence that agrees
with an asymptotically holomorphic one for all large `k` is asymptotically holomorphic. -/
theorem RescaledUnitaryCharts.IsAsymptoticallyHolomorphic.congr {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {ι : Type*} [Fintype ι]
    {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
    [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
    [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
    {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
    {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
    {D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀} {s t : ∀ k : ℕ, Π y, PowerBundle P k y}
    (hs : D.IsAsymptoticallyHolomorphic s) (hst : ∀ᶠ k in Filter.atTop, s k = t k) :
    D.IsAsymptoticallyHolomorphic t := by
  rw [RescaledUnitaryCharts.isAsymptoticallyHolomorphic_def] at hs ⊢
  refine ⟨(hs.1.and hst).mono fun k ⟨hk, he⟩ ↦ he ▸ hk, fun r ↦ ?_⟩
  obtain ⟨C, hC⟩ := hs.2 r
  exact ⟨C, (hC.and hst).mono fun k ⟨hk, he⟩ ↦ he ▸ hk⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Uniform transversality only depends on the sections for `k` large. -/
theorem IsUniformlyTransverse.congr [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {J : SmoothAlmostComplexStructure I M}
    {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {η : ℝ}
    {s t : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : IsUniformlyTransverse J α η s)
    (hst : ∀ᶠ k in Filter.atTop, s k = t k) : IsUniformlyTransverse J α η t := by
  rw [isUniformlyTransverse_def] at hs ⊢
  exact (hs.and hst).mono fun k ⟨hk, he⟩ ↦ he ▸ hk

/-- A Riemannian metric on `TM` whose inner product is `σ(u, J w)` is the metric
`TauCeti.SmoothTwoForm.Compatible.riemannianBundle` of the compatible pair `(σ, J)`. -/
theorem _root_.TauCeti.SmoothTwoForm.Compatible.eq_riemannianBundle {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
    [g : RiemannianBundle (fun x : M ↦ TangentSpace I x)] (hc : σ.Compatible J)
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w)) :
    g = hc.riemannianBundle := by
  obtain ⟨g⟩ := g
  rw [hc.riemannianBundle_def]
  congr 1
  ext y v w
  exact (hg y v w).trans (hc.metric_inner y v w).symm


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
            (fun x ↦ (VectorBundle.finrank_eq ℂ (PowerModel k) (PowerBundle P k) x).trans
              (PowerModel.finrank_eq_one k)) (powerConnection α k)
            (fun x _ ↦ (hsm x).mdifferentiableAt (by simp)) hdom)
          (by rw [finrank_real_eq_two_mul_finrank_complex (V := PowerModel k),
            PowerModel.finrank_eq_one, hn, hE']; ring)
        hc.tames.isNondegenerate.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, E')
          (SmoothEmbedding.ofTransverseSection (E := E') (by simp) hsm
            (isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle)
              (fun x ↦ (VectorBundle.finrank_eq ℂ (PowerModel k) (PowerBundle P k) x).trans
                (PowerModel.finrank_eq_one k)) (powerConnection α k)
              (fun x _ ↦ (hsm x).mdifferentiableAt (by simp)) hdom)
            (by rw [finrank_real_eq_two_mul_finrank_complex (V := PowerModel k),
              PowerModel.finrank_eq_one, hn, hE']; ring))) ∧
        (letI := transverseZeroSetChartedSpace (E := E') (by simp) hsm
          (isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle)
            (fun x ↦ (VectorBundle.finrank_eq ℂ (PowerModel k) (PowerBundle P k) x).trans
              (PowerModel.finrank_eq_one k)) (powerConnection α k)
            (fun x _ ↦ (hsm x).mdifferentiableAt (by simp)) hdom)
          (by rw [finrank_real_eq_two_mul_finrank_complex (V := PowerModel k),
            PowerModel.finrank_eq_one, hn, hE']; ring)
        haveI := isManifold_transverseZeroSet (E := E') (by simp) hsm
          (isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle)
            (fun x ↦ (VectorBundle.finrank_eq ℂ (PowerModel k) (PowerBundle P k) x).trans
              (PowerModel.finrank_eq_one k)) (powerConnection α k)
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
              (fun x ↦ (VectorBundle.finrank_eq ℂ (PowerModel k) (PowerBundle P k) x).trans
                (PowerModel.finrank_eq_one k)) (powerConnection α k) hsm hdom
              (by rw [finrank_real_eq_two_mul_finrank_complex (V := PowerModel k),
                PowerModel.finrank_eq_one, hn, hE']; ring)
              ).isNondegenerate_mpullback.volumeOrientation hE').toHomologicalOrientation (n := 2 * j + 1) (by omega)).mapFundamentalClass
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
      (fun x ↦ (VectorBundle.finrank_eq ℂ (PowerModel k) (PowerBundle P k) x).trans
        (PowerModel.finrank_eq_one k)) (powerConnection α k) hsm hdom
      (hE k),
    singularCap_complexEulerClass_fundamentalClass_of_norm_dbar_lt hc
      (PowerModel.finrank_eq_one k) (powerConnection α k) hsm hdom
      (hE k) hE'⟩

end Assembly

end SymplecticGeometry

end
