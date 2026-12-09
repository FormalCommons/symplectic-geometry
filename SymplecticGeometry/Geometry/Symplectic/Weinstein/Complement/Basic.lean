/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Stein
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Modification.Basic
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Transversality.Global
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.GlobalTransversality
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Connectivity
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.Riemannian.Basic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Hermitian.CircleBundle
import SymplecticGeometry.Geometry.Manifold.FiberBundle.SphereBundle.UnitVectors
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import SymplecticGeometry.Topology.VectorBundle.Associated.Pullback
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import SymplecticGeometry.Geometry.Manifold.FiberBundle.Associated.Pullback.Basic

/-!
# Stein and Weinstein complements of Donaldson hypersurfaces

Let `M` be closed, of dimension `2 (n + 1)`, with a symplectic form `σ`, a compatible almost
complex structure `J` and a connection form `α` of curvature `-2π σ` on a principal
`Circle`-bundle `P → M`, the unitary frames of a prequantum line bundle
(`SymplecticGeometry.exists_prequantumLineBundle`). This file proves Giroux's Theorems 1 and 2: for
every large `k` there is a smooth section `s` of `PowerBundle P k` whose derivative at each zero is
dominated by its complex-linear part, so that its zero set `Z` is a symplectic hypersurface of
degree `k` (`SymplecticGeometry.isSymplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt`), whose
complement `M \ Z` is both

* a Stein manifold of finite type, with a negative strictly plurisubharmonic potential of `σ`
  (`SymplecticGeometry.exists_isSteinFunction_compl_zeroSet`), and
* the interior of a Weinstein domain `W`, by a symplectic diffeomorphism that extends to a map
  `W → M` sending `∂W` onto `Z` as the projection of the unit circle bundle of the restriction of
  `PowerBundle P k` to `Z` (`SymplecticGeometry.exists_isWeinsteinDomain_compl_zeroSet`).

`M` need not be connected, nor nonempty.

The boundary `∂W` is then the unit circle bundle of the normal bundle of `Z`
(`SymplecticGeometry.exists_isWeinsteinDomain_compl_isSmoothEmbedding_normalSpace`). The normal
bundle carries no fibre inner products of its own, only the metric carried from the line bundle
along the normal-space equivalence `SymplecticGeometry.normalSpaceEquivOfNormDbarLt`
(`SymplecticGeometry.normalSpaceMetricOfTransverseSection`), so its unit vectors are not a
manifold of their own here; the statement gives instead a smooth embedding of `∂W` into the total
space of the normal bundle whose image is the set of those unit vectors. It is the composite of
the diffeomorphism of `∂W` with the unitary frames of `PowerBundle (ι *ᵖ P) k`, the diffeomorphism
`SymplecticGeometry.Bundle.circleBundleDiffeomorph` of the frames with the unit vectors, their
inclusion in the total space, the pull-back comparison
`TauCeti.AssociatedBundle.pullbackContinuousLinearEquiv` of `PowerBundle (ι *ᵖ P) k` with
`ι *ᵖ PowerBundle P k`, smooth on total spaces
(`TauCeti.AssociatedBundle.contMDiff_totalSpaceMk_pullbackContinuousLinearEquiv`) and isometric
on the fibres, and the inverse of the normal-space equivalence
as a diffeomorphism of total spaces (Tau Ceti's `TauCeti.bundleDiffeomorph`)
(`SymplecticGeometry.exists_isSmoothEmbedding_unitFrame_normalSpace`).

## Main results

* `SymplecticGeometry.exists_isSteinFunction_and_isWeinsteinDomain_compl`: the theorem above.
* `SymplecticGeometry.exists_isWeinsteinDomain_compl_isSmoothEmbedding_normalSpace`: `∂W` as the
  unit normal circle bundle of `Z`.
* `SymplecticGeometry.exists_isSmoothEmbedding_unitFrame_normalSpace`: the unitary frames of the
  line bundle over the zero set embed onto the unit normal vectors.

## Implementation notes

For a nonempty `M`, the section is built in three steps, for rescaled unitary charts of
`(σ, J, α)` (`SymplecticGeometry.exists_rescaledUnitaryCharts`):

* an asymptotically holomorphic, uniformly transverse sequence `s₀`
  (`SymplecticGeometry.RescaledUnitaryCharts.exists_isUniformlyTransverse`, Donaldson's theorem);
* a sequence `s₁` that is moreover uniformly transverse in the sense of `∂`
  (`SymplecticGeometry.IsUniformlyTransverse.exists_isUniformlyTransverseDel`, Giroux's
  Lemma 14), which is uniformly transverse with half the constant of `s₀`;
* sections `s k`, for `k` large, that are `1 / 2`-quasiholomorphic, with `-log ‖s k‖` Morse on
  the complement of the zero set and `s k = s₁ k` near the zero set of `s₁ k`, which is that of
  `s k`
  (`SymplecticGeometry.RescaledUnitaryCharts.IsUniformlyTransverseDel.exists_isQuasiholomorphic`,
  Giroux's Proposition 13).

The derivative of `s₁ k` is dominated by its complex-linear part at its zeros for `k` large
(`IsUniformlyTransverse.eventually_norm_complexAntilinearPart_lt_norm_complexLinearPart`,
in the namespace `SymplecticGeometry`),
and the covariant derivatives of `s k` and `s₁ k` agree there, since the sections agree near the
zero set. So `s k` satisfies the hypotheses of the two theorems of the complement. For an empty
`M`, every conclusion holds with empty manifolds `N` and `W`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Theorems 1 and 2
* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996]
-/

public section

open scoped Manifold ContDiff Topology TauCeti.ComplexManifold
open Set Module TauCeti TauCeti.SmoothAlmostComplexStructure TauCeti.OrthonormalFrameBundle Bundle
  Manifold

namespace SymplecticGeometry

attribute [local instance] SymplecticGeometry.Bundle.contMDiffFiberBundle_circleFiber

universe u

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M] [CompactSpace M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
/-- **The unitary frames of the line bundle over a zero set as its unit normal vectors.** Let `s`
be a smooth section of `PowerBundle P k` whose derivative `D s` at each zero has a
complex-antilinear part smaller than its complex-linear part, for a connection `D` and the metric
of `(σ, J)`, and let `ι` be the inclusion `SmoothEmbedding.ofNormDbarLt …` of its zero set `Z`.
Then there is a smooth embedding `j` of the bundle of unitary frames of `PowerBundle (ι *ᵖ P) k`
into the total space of the normal bundle of `Z` (Tau Ceti's
`SmoothEmbedding.normalSpaceFiberBundle`), over the identity of `Z`, whose image is the set of
normal vectors `v` that the normal-space equivalence `normalSpaceEquivOfNormDbarLt` sends to
vectors of norm one. These are the unit vectors of the fibre metric carried to the normal bundle
along that equivalence (`normalSpaceMetricOfTransverseSection_inner_self`), so `j` identifies
the unitary frames, over `Z`, with the unit normal circle bundle of `Z`. -/
theorem exists_isSmoothEmbedding_unitFrame_normalSpace {k : ℤ} (hc : σ.Compatible J)
    (D : CovariantDerivative I (PowerModel k) (PowerBundle P k)) {s : Π x, PowerBundle P k x}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (hdom : ∀ x, s x = 0 →
      letI := hc.riemannianBundle
      ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (PowerBundle P k x) : PowerBundle P k x →L[ℝ] PowerBundle P k x)
          (D s x)‖ <
        ‖complexLinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (PowerBundle P k x) : PowerBundle P k x →L[ℝ] PowerBundle P k x)
          (D s x)‖)
    (hE : finrank ℝ E' + finrank ℝ (PowerModel k) = finrank ℝ E) :
    letI := zeroSetChartedSpaceOfNormDbarLt hc (PowerBundle.finrank_eq_one P k) D hs hdom hE
    haveI := isManifold_zeroSetOfNormDbarLt hc (PowerBundle.finrank_eq_one P k) D hs hdom hE
    let ι := SmoothEmbedding.ofNormDbarLt hc (PowerBundle.finrank_eq_one P k) D hs hdom hE
    letI := ι.normalSpaceFiberBundle (P := PowerModel k) (by simp) (Nat.eq_sub_of_add_eq' hE)
    ∃ j : ManifoldTotalSpace Circle
        (Fiber ℂ (PowerModel k) (PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k) ℂ) →
        TotalSpace (PowerModel k) fun z ↦
          ι.isImmersion.NormalSpace z (WithTop.coe_ne_zero.2 ENat.top_ne_zero),
      IsSmoothEmbedding (𝓘(ℝ, E').prod (𝓡 1)) (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)) ∞ j ∧
      range j = {v | ‖normalSpaceEquivOfNormDbarLt hc (PowerBundle.finrank_eq_one P k) D hs hdom
        hE v.proj v.snd‖ = 1} ∧
      ∀ p, (j p).proj = ManifoldTotalSpace.proj _ _ p := by
  let := zeroSetChartedSpaceOfNormDbarLt hc (PowerBundle.finrank_eq_one P k) D hs hdom hE
  have := isManifold_zeroSetOfNormDbarLt hc (PowerBundle.finrank_eq_one P k) D hs hdom hE
  intro ι
  let := ι.normalSpaceFiberBundle (P := PowerModel k) (by simp) (Nat.eq_sub_of_add_eq' hE)
  let := ι.normalSpaceVectorBundle (P := PowerModel k) (by simp) (Nat.eq_sub_of_add_eq' hE)
  have := ι.normalSpaceContMDiffVectorBundle (P := PowerModel k) (m := ∞) (by simp) (by simp)
    (Nat.eq_sub_of_add_eq' hE)
  let V := PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k
  let φ := normalSpaceEquivOfNormDbarLt hc (PowerBundle.finrank_eq_one P k) D hs hdom hE
  -- The fibre of `V` at `z` is that of `PowerBundle P k` at `ι z` (Tau Ceti's pull-back
  -- comparison), which the inverse of the normal-space equivalence sends to the normal space.
  let e : ∀ z, V z ≃L[ℝ] ι.isImmersion.NormalSpace z (WithTop.coe_ne_zero.2 ENat.top_ne_zero) :=
    fun z ↦ (AssociatedBundle.pullbackContinuousLinearEquiv ℝ ι.toContMDiffMap z).trans (φ z).symm
  have he : ContMDiff (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)) (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)) ∞
      fun p : TotalSpace (PowerModel k) V ↦ TotalSpace.mk' (PowerModel k) p.proj
        (e p.proj p.snd) :=
    ((contMDiff_normalSpaceEquivOfNormDbarLt_symm hc (PowerBundle.finrank_eq_one P k) D hs hdom
      hE).comp (AssociatedBundle.contMDiff_totalSpaceMk_pullbackContinuousLinearEquiv
        (n := ∞) (IB' := 𝓘(ℝ, E')) (𝕜' := ℝ) (f := ι.toContMDiffMap))).congr fun p ↦
      congrArg (TotalSpace.mk' (PowerModel k) p.proj) (ContinuousLinearEquiv.trans_apply _ _ _)
  let B := bundleDiffeomorph e he
  -- A frame `φ` goes to its unit vector `φ 1`, then into the total space of `V`, then by `B`.
  let := Bundle.UnitVectors.levelSetChartedSpace (F := PowerModel k) (V := V) 𝓘(ℝ, E') (n := ∞)
    (by simp)
  have := Bundle.UnitVectors.isManifold_levelSetChartedSpace (F := PowerModel k) (V := V) 𝓘(ℝ, E')
    (n := ∞) (by simp)
  let C := Bundle.circleBundleDiffeomorph 𝓘(ℝ, E') (F := PowerModel k) (V := V) (n := ∞)
    (by simp)
  have hval := Bundle.UnitVectors.isSmoothEmbedding_val_levelSetChartedSpace (F := PowerModel k)
    (V := V) 𝓘(ℝ, E') (n := ∞) (by simp)
  refine ⟨B ∘ (fun p ↦ p.val) ∘ C,
    isSmoothEmbedding_diffeomorph_comp (isSmoothEmbedding_comp_diffeomorph_of_boundaryless C
      (by simp) hval) B, ?_, ?_⟩
  · have hφe (z : ↥{x : M | s x = 0}) (w : V z) :
        φ z (e z w) = AssociatedBundle.pullbackContinuousLinearEquiv ℝ ι.toContMDiffMap z w :=
      (φ z).apply_symm_apply _
    have heφ (z : ↥{x : M | s x = 0}) (y : ι.isImmersion.NormalSpace z
        (WithTop.coe_ne_zero.2 ENat.top_ne_zero)) : (e z).symm y =
        (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
          (F := PowerModel k) ℝ ι.toContMDiffMap z).symm (φ z y) :=
      ContinuousLinearEquiv.symm_trans_apply _ _ _
    ext v
    constructor
    · rintro ⟨p, rfl⟩
      simp only [Function.comp_apply, B, bundleDiffeomorph_apply, mem_ofPred_eq]
      exact (congrArg norm (hφe _ _)).trans
        ((AssociatedBundle.norm_pullbackContinuousLinearEquiv _ _ _).trans (C p).norm_val)
    · intro hv
      have hu : ‖(B.symm v).snd‖ = 1 := by
        rw [bundleDiffeomorph_symm_apply, heφ]
        exact (AssociatedBundle.norm_pullbackContinuousLinearEquiv_symm _ _ _).trans hv
      refine ⟨C.symm (Bundle.UnitVectors.mk (B.symm v) hu), ?_⟩
      simp only [Function.comp_apply, Diffeomorph.apply_symm_apply, Bundle.UnitVectors.val_mk]
  · intro p
    obtain ⟨q, rfl⟩ := (ManifoldTotalSpace.homeomorph _ _).surjective p
    rw [Function.comp_apply, Function.comp_apply, bundleDiffeomorph_apply,
      Bundle.coe_circleBundleDiffeomorph_homeomorph, ManifoldTotalSpace.proj_homeomorph]

/-- **Stein and Weinstein complements of Donaldson hypersurfaces.** Let `M` be a closed manifold
of dimension `2 (n + 1)`, not necessarily connected, with a two-form `σ`, a compatible almost
complex structure `J`, and a connection form `α` on a principal `Circle`-bundle `P → M` with
curvature `-2π σ`, so that `σ` is symplectic and integral (for every integral lift of `[σ]`, the
unitary frames of its prequantum line bundle, `exists_prequantumLineBundle`, carry such a form
`α`). Let `E'` be a real space of dimension `2 n` and `F` a complex space of real dimension
`2 (n + 1)`. Then for every large `k` there is a smooth section `s` of `PowerBundle P k` whose
derivative `∇s = powerConnection α k s` at each zero has a complex-antilinear part smaller than its
complex-linear part, for the metric of `(σ, J)`, so that its zero set `Z`, with the embedding
`ι = SmoothEmbedding.ofNormDbarLt …` of the manifold `Z` modelled on `E'`, is a symplectic
hypersurface Poincaré dual to the Euler class of `PowerBundle P k`, a hypersurface of degree `k`
(`isSymplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt`,
`dualClass_zeroSet_eq_complexEulerClass_of_norm_dbar_lt`), and such that:

* **Stein.** There are a complex manifold `N` modelled on `F`, a smooth function `ψ < 0` on `N`,
  strictly plurisubharmonic at every point, and a diffeomorphism `e` of `N` onto the complement
  `nonzeroOpens hs` of `Z` that pulls the restriction of `σ` back to the form
  `ω_ψ = d(-dψ ∘ i)` of `ψ`, so that `ψ` is a potential of `σ` on the complement. The function
  `ψ` is exhausting in the sense that each of its sublevels `ψ ⁻¹' Iic (-ε)`, `ε > 0`, is compact.
  It has finitely many critical points, all in one such sublevel, so none near `Z`. The function
  `-log (-ψ)` is a Stein function on `N`, exhausting in the usual sense, with the same critical
  points as `ψ`; so `N` is a Stein manifold of finite type.
* **Weinstein.** There are a compact Weinstein domain `(W, σ_W, Y, f, c)`, modelled on the
  half-space of dimension `2 (n + 1)`, a continuous map `q : W → M`, a diffeomorphism `e` of `∂W`
  onto the bundle of unitary frames of `PowerBundle (ι *ᵖ P) k`, the restriction of the line
  bundle to `Z`, and a diffeomorphism `Ψ` of the interior of `W` onto the complement of `Z` that
  pulls the restriction of `σ` back to that of `σ_W`, such that `q` is `Ψ` on the interior and
  sends each `x ∈ ∂W` to the base point `ι (π (e x))` of the frame `e x`.

Milestone: *Stein and Weinstein complements of Donaldson hypersurfaces*. -/
theorem exists_isSteinFunction_and_isWeinsteinDomain_compl {n : ℕ}
    (hn : finrank ℝ E = 2 * (n + 1)) (hE' : finrank ℝ E' = 2 * n)
    (hc : σ.Compatible J) (hα : IsCircleConnectionForm α)
    (hασ : hα.curvature = -(2 * Real.pi) • σ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (hF : finrank ℝ F = 2 * (n + 1)) :
    ∀ᶠ k : ℕ in Filter.atTop,
      have hE : finrank ℝ E' + finrank ℝ (PowerModel k) = finrank ℝ E := by
        rw [PowerModel.finrank_real_eq_two, hn, hE']; ring
      ∃ (s : Π x, PowerBundle P k x)
        (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
          fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
        (hdom : ∀ x, s x = 0 →
          letI := hc.riemannianBundle
          ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism x)
              (Complex.smulIEquiv (PowerBundle P k x) : PowerBundle P k x →L[ℝ] PowerBundle P k x)
              (powerConnection α k s x)‖ <
            ‖complexLinearPartContinuousLinearMap (J.toEndomorphism x)
              (Complex.smulIEquiv (PowerBundle P k x) : PowerBundle P k x →L[ℝ] PowerBundle P k x)
              (powerConnection α k s x)‖),
        (∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace F N)
          (_ : IsManifold 𝓘(ℂ, F) ∞ N) (ψ : C^∞⟮𝓘(ℝ, F), N; ℝ⟯)
          (e : N ≃ₘ⟮𝓘(ℝ, F), I⟯ nonzeroOpens hs),
          (∀ p, ψ p < 0) ∧ (∀ p, IsManifoldStrictlyPlurisubharmonicAt F ψ p) ∧
          (∀ ε > 0, IsCompact (ψ ⁻¹' Iic (-ε))) ∧
          SmoothForm.mpullback e e.contMDiff
              (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ) =
            mextDerivₗ 𝓘(ℝ, F) 1 ((ofComplexManifold F N).covectorComplexStructure
              (mextDerivₗ 𝓘(ℝ, F) 0 (SmoothForm.ofFunction ψ))) ∧
          (criticalPoints 𝓘(ℝ, F) ψ).Finite ∧
          (∃ ε > 0, criticalPoints 𝓘(ℝ, F) ψ ⊆ ψ ⁻¹' Iic (-ε)) ∧
          IsSteinFunction F (fun p ↦ -Real.log (-ψ p)) ∧
          criticalPoints 𝓘(ℝ, F) (fun p ↦ -Real.log (-ψ p)) = criticalPoints 𝓘(ℝ, F) ψ) ∧
        letI := zeroSetChartedSpaceOfNormDbarLt hc (PowerBundle.finrank_eq_one P k)
          (powerConnection α k) hs hdom hE
        haveI := isManifold_zeroSetOfNormDbarLt hc (PowerBundle.finrank_eq_one P k)
          (powerConnection α k) hs hdom hE
        let ι := SmoothEmbedding.ofNormDbarLt hc (PowerBundle.finrank_eq_one P k)
          (powerConnection α k) hs hdom hE
        ∃ (W : Type u) (_ : TopologicalSpace W)
          (_ : ChartedSpace (EuclideanHalfSpace (2 * n + 1 + 1)) W)
          (_ : IsManifold (𝓡∂ (2 * n + 1 + 1)) ∞ W) (_ : T2Space W) (_ : CompactSpace W)
          (σW : SmoothTwoForm (𝓡∂ (2 * n + 1 + 1)) W)
          (Y : Π x, TangentSpace (𝓡∂ (2 * n + 1 + 1)) x)
          (f : W → ℝ) (c : ℝ) (q : C(W, M))
          (e : (𝓡∂ (2 * n + 1 + 1)).boundary W ≃ₘ⟮𝓡 (2 * n + 1), (𝓘(ℝ, E').prod (𝓡 1))⟯
            ManifoldTotalSpace Circle
              (Fiber ℂ (PowerModel k) (PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k) ℂ))
          (Ψ : (𝓡∂ (2 * n + 1 + 1)).interior W ≃ₘ⟮𝓡 (2 * n + 1 + 1), I⟯ nonzeroOpens hs),
          IsWeinsteinDomain σW Y f c ∧
          (∀ x : (𝓡∂ (2 * n + 1 + 1)).interior W, q x = Ψ x) ∧
          SmoothTwoForm.IsSymplecticMap
            (SmoothForm.mpullback Subtype.val
              ((𝓡∂ (2 * n + 1 + 1)).isLocalDiffeomorph_subtypeVal_interior (n := ∞)).contMDiff σW)
            (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ) Ψ ∧
          ∀ x : (𝓡∂ (2 * n + 1 + 1)).boundary W,
            q x = ι (ManifoldTotalSpace.proj _ _ (e x)) := by
  have hn' : finrank ℝ E = 2 * n + 1 + 1 := by omega
  -- `σ` is closed, as `-2π σ` is a curvature form, and nondegenerate, as `J` is compatible.
  have hσ : σ.IsSymplectic :=
    ⟨hα.isClosed_of_curvature_eq_smul (by simp [Real.pi_ne_zero]) hασ, hc.tames.isNondegenerate⟩
  rcases isEmpty_or_nonempty M with hM | hM
  · -- For an empty `M`, everything is empty: take empty manifolds `N` and `W`.
    refine Filter.Eventually.of_forall fun k ↦ ?_
    intro hE
    have hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
        fun x ↦ TotalSpace.mk' (PowerModel k) x (isEmptyElim x : PowerBundle P k x) :=
      fun x ↦ isEmptyElim x
    have : IsEmpty (nonzeroOpens hs) := ⟨fun x ↦ isEmptyElim (x : M)⟩
    refine ⟨fun x ↦ isEmptyElim x, hs, fun x ↦ isEmptyElim x, ?_, ?_⟩
    · let := ChartedSpace.empty F PEmpty.{u + 1}
      refine ⟨PEmpty, inferInstance, inferInstance, IsManifold.empty _, ⟨isEmptyElim, isEmptyElim⟩,
        .ofIsEmpty, isEmptyElim, isEmptyElim, fun _ _ ↦ (Set.toFinite _).isCompact, ?_,
        Set.toFinite _, ⟨1, one_pos, fun x ↦ isEmptyElim x⟩, .of_isEmpty _ _, ?_⟩
      · ext x
        exact isEmptyElim x
      · ext x
        exact isEmptyElim x
    · intro ι
      let := zeroSetChartedSpaceOfNormDbarLt hc (PowerBundle.finrank_eq_one P k)
        (powerConnection α k) hs (fun x ↦ isEmptyElim x) hE
      have := isManifold_zeroSetOfNormDbarLt hc (PowerBundle.finrank_eq_one P k)
        (powerConnection α k) hs (fun x ↦ isEmptyElim x) hE
      let := ChartedSpace.empty (EuclideanHalfSpace (2 * n + 1 + 1)) PEmpty.{u + 1}
      have : IsEmpty (ManifoldTotalSpace Circle
          (Fiber ℂ (PowerModel k) (PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k) ℂ)) :=
        ⟨fun p ↦ isEmptyElim (p.proj : M)⟩
      exact ⟨PEmpty, inferInstance, inferInstance, IsManifold.empty _, inferInstance,
        inferInstance, 0, isEmptyElim, isEmptyElim, 0,
        ⟨isEmptyElim, continuous_of_discreteTopology⟩, .ofIsEmpty, .ofIsEmpty, .of_isEmpty,
        fun x ↦ isEmptyElim (x : PEmpty),
        SmoothTwoForm.isSymplecticMap_iff.2 fun x ↦ isEmptyElim (x : PEmpty),
        fun x ↦ isEmptyElim (x : PEmpty)⟩
  let := hc.riemannianBundle
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.isContinuousRiemannianBundle_tangentSpace
  obtain ⟨ρ₀, hρ₀, ⟨D⟩⟩ :=
    exists_rescaledUnitaryCharts (ι := Fin (n + 1)) (by simpa using hn) hc hα hασ
  obtain ⟨s₀, hs₀, η₀, hη₀, ht₀⟩ := D.exists_isUniformlyTransverse hc.inner_eq_eval₂ hc hα hρ₀
  obtain ⟨s₁, hs₁, ⟨η, hη, htd⟩, hhom⟩ :=
    ht₀.exists_isUniformlyTransverseDel D hc.inner_eq_eval₂ hc hα hρ₀ hη₀ hs₀
  -- At `t = 1` the homotopy of Lemma 14 is `s₁`, so `s₁` is uniformly transverse.
  have ht₁ : IsUniformlyTransverse J α (η₀ / 2) s₁ := isUniformlyTransverse_def.2 <| by
    filter_upwards [hhom] with k hk x
    simpa using hk 1 ⟨zero_le_one, le_rfl⟩ x
  obtain ⟨s, hsev⟩ := RescaledUnitaryCharts.IsUniformlyTransverseDel.exists_isQuasiholomorphic D
    hc.inner_eq_eval₂ hc hα hρ₀ (half_pos hη₀) hη one_half_pos one_half_lt_one hs₁ ht₁ htd
  filter_upwards [hsev, ht₁.eventually_norm_complexAntilinearPart_lt_norm_complexLinearPart D hc
    hα hρ₀ (half_pos hη₀) hs₁, Filter.eventually_gt_atTop 0] with k ⟨hs, hq, hnear, hzero, hmorse⟩
    hdom₁ hk
  intro hE
  -- At a zero `x` of `s k`, `s k = s₁ k` near `x`, so their covariant derivatives agree there.
  have hzero' (x : M) (hx : s k x = 0) : s₁ k x = 0 := by
    simpa using (hzero ▸ hx : x ∈ {y | s₁ k y = 0})
  have hD (x : M) (hx : s k x = 0) : powerConnection α k (s k) x = powerConnection α k (s₁ k) x :=
    (powerConnection α k).isCovariantDerivativeOn.congr_of_eventuallyEq_of_mem
      ((hs x).mdifferentiableAt (by simp))
      (hnear.filter_mono (nhds_le_nhdsSet (show x ∈ {y | s₁ k y = 0} from hzero' x hx)))
      (mem_univ x)
  have hdom (x : M) (hx : s k x = 0) := hD x hx ▸ hdom₁ x (hzero' x hx)
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  exact ⟨s k, hs, hdom,
    exists_isSteinFunction_compl_zeroSet hn' hk' hα hσ hc hασ _ hs hdom hE one_half_lt_one hq
      hmorse (by omega),
    exists_isWeinsteinDomain_compl_zeroSet hn' hk' hα hσ hc hασ _ hs hdom hE one_half_lt_one hq
      hmorse⟩

/-- **The boundary of Giroux's Weinstein domain is the unit normal circle bundle of `Z`.** In
the setting of `exists_isSteinFunction_and_isWeinsteinDomain_compl`, for every large `k` there are a
section `s` of `PowerBundle P k` with dominant complex-linear derivative at its zeros, with zero
set `Z` and inclusion `ι`, and a compact Weinstein domain `W` with a continuous map `q : W → M`
and a symplectic diffeomorphism `Ψ` of its interior onto the complement of `Z`, equal to `q` on
the interior, as there, and moreover a smooth embedding `j` of `∂W` into the total space of the
normal bundle of `Z` whose image is the set of normal vectors sent to vectors of norm one by the
normal-space equivalence `normalSpaceEquivOfNormDbarLt`, that is, the unit normal circle bundle
of `Z` for the fibre metric carried along that equivalence, and such that `q` sends each
`x ∈ ∂W` to the base point `ι (j x).proj` of `j x`. So `∂W` is diffeomorphic to the unit normal
circle bundle of `Z`, and `q` collapses each of its circles onto its base point. -/
theorem exists_isWeinsteinDomain_compl_isSmoothEmbedding_normalSpace {n : ℕ}
    (hn : finrank ℝ E = 2 * (n + 1)) (hE' : finrank ℝ E' = 2 * n)
    (hc : σ.Compatible J) (hα : IsCircleConnectionForm α)
    (hασ : hα.curvature = -(2 * Real.pi) • σ) :
    ∀ᶠ k : ℕ in Filter.atTop,
      have hE : finrank ℝ E' + finrank ℝ (PowerModel k) = finrank ℝ E := by
        rw [PowerModel.finrank_real_eq_two, hn, hE']; ring
      ∃ (s : Π x, PowerBundle P k x)
        (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
          fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
        (hdom : ∀ x, s x = 0 →
          letI := hc.riemannianBundle
          ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism x)
              (Complex.smulIEquiv (PowerBundle P k x) : PowerBundle P k x →L[ℝ] PowerBundle P k x)
              (powerConnection α k s x)‖ <
            ‖complexLinearPartContinuousLinearMap (J.toEndomorphism x)
              (Complex.smulIEquiv (PowerBundle P k x) : PowerBundle P k x →L[ℝ] PowerBundle P k x)
              (powerConnection α k s x)‖),
        letI := zeroSetChartedSpaceOfNormDbarLt hc (PowerBundle.finrank_eq_one P k)
          (powerConnection α k) hs hdom hE
        haveI := isManifold_zeroSetOfNormDbarLt hc (PowerBundle.finrank_eq_one P k)
          (powerConnection α k) hs hdom hE
        let ι := SmoothEmbedding.ofNormDbarLt hc (PowerBundle.finrank_eq_one P k)
          (powerConnection α k) hs hdom hE
        letI := ι.normalSpaceFiberBundle (P := PowerModel k) (by simp) (Nat.eq_sub_of_add_eq' hE)
        ∃ (W : Type u) (_ : TopologicalSpace W)
          (_ : ChartedSpace (EuclideanHalfSpace (2 * n + 1 + 1)) W)
          (_ : IsManifold (𝓡∂ (2 * n + 1 + 1)) ∞ W) (_ : T2Space W) (_ : CompactSpace W)
          (σW : SmoothTwoForm (𝓡∂ (2 * n + 1 + 1)) W)
          (Y : Π x, TangentSpace (𝓡∂ (2 * n + 1 + 1)) x)
          (f : W → ℝ) (c : ℝ) (q : C(W, M))
          (j : (𝓡∂ (2 * n + 1 + 1)).boundary W → TotalSpace (PowerModel k) fun z ↦
            ι.isImmersion.NormalSpace z (WithTop.coe_ne_zero.2 ENat.top_ne_zero))
          (Ψ : (𝓡∂ (2 * n + 1 + 1)).interior W ≃ₘ⟮𝓡 (2 * n + 1 + 1), I⟯ nonzeroOpens hs),
          IsWeinsteinDomain σW Y f c ∧
          (∀ x : (𝓡∂ (2 * n + 1 + 1)).interior W, q x = Ψ x) ∧
          SmoothTwoForm.IsSymplecticMap
            (SmoothForm.mpullback Subtype.val
              ((𝓡∂ (2 * n + 1 + 1)).isLocalDiffeomorph_subtypeVal_interior (n := ∞)).contMDiff σW)
            (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ) Ψ ∧
          IsSmoothEmbedding (𝓡 (2 * n + 1)) (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)) ∞ j ∧
          range j = {v | ‖normalSpaceEquivOfNormDbarLt hc (PowerBundle.finrank_eq_one P k)
            (powerConnection α k) hs hdom hE v.proj v.snd‖ = 1} ∧
          ∀ x : (𝓡∂ (2 * n + 1 + 1)).boundary W, q x = ι (j x).proj := by
  have hF : finrank ℝ (EuclideanSpace ℂ (Fin (n + 1))) = 2 * (n + 1) := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  filter_upwards [exists_isSteinFunction_and_isWeinsteinDomain_compl hn hE' hc hα hασ hF]
    with k hk
  intro hE
  obtain ⟨s, hs, hdom, -, hW⟩ := hk
  let := zeroSetChartedSpaceOfNormDbarLt hc (PowerBundle.finrank_eq_one P k)
    (powerConnection α k) hs hdom hE
  have := isManifold_zeroSetOfNormDbarLt hc (PowerBundle.finrank_eq_one P k)
    (powerConnection α k) hs hdom hE
  let ι := SmoothEmbedding.ofNormDbarLt hc (PowerBundle.finrank_eq_one P k)
    (powerConnection α k) hs hdom hE
  let := ι.normalSpaceFiberBundle (P := PowerModel k) (by simp) (Nat.eq_sub_of_add_eq' hE)
  let := ι.normalSpaceVectorBundle (P := PowerModel k) (by simp) (Nat.eq_sub_of_add_eq' hE)
  have := ι.normalSpaceContMDiffVectorBundle (P := PowerModel k) (m := ∞) (by simp) (by simp)
    (Nat.eq_sub_of_add_eq' hE)
  obtain ⟨W, tW, cW, mW, hT2, hcpt, σW, Y, f, c, q, e, Ψ, hW, hq, hΨ, hqe⟩ := hW
  obtain ⟨j, hj, hrange, hproj⟩ := exists_isSmoothEmbedding_unitFrame_normalSpace hc
    (powerConnection α k) hs hdom hE
  have hje := isSmoothEmbedding_comp_diffeomorph_of_boundaryless e (by simp) hj
  have hrange' : range (j ∘ e) = range j := e.surjective.range_comp j
  refine ⟨s, hs, hdom, W, tW, cW, mW, hT2, hcpt, σW, Y, f, c, q, j ∘ e, Ψ, hW, hq, hΨ, hje,
    hrange'.trans hrange, fun x ↦ (hqe x).trans ?_⟩
  rw [Function.comp_apply, hproj]

end SymplecticGeometry

end
