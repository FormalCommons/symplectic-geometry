/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Stein
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Modification.Basic
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Transversality.Global
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.GlobalTransversality
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Connectivity
import SymplecticGeometry.Geometry.Manifold.Riemannian.Basic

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

## Main results

* `SymplecticGeometry.exists_isSteinFunction_and_isWeinsteinDomain_compl`: the theorem above.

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
      let e : PEmpty.{u + 1} ≃ₘ⟮𝓘(ℝ, F), I⟯ nonzeroOpens hs :=
        { Equiv.equivOfIsEmpty _ _ with
          contMDiff_toFun := isEmptyElim
          contMDiff_invFun := isEmptyElim }
      refine ⟨PEmpty, inferInstance, inferInstance, IsManifold.empty _, ⟨isEmptyElim, isEmptyElim⟩,
        e, isEmptyElim, isEmptyElim, fun _ _ ↦ (Set.toFinite _).isCompact, ?_, Set.toFinite _,
        ⟨1, one_pos, fun x ↦ isEmptyElim x⟩,
        ⟨fun x ↦ isEmptyElim x, continuous_of_discreteTopology.isProperMap,
          ⟨0, fun _ ⟨x, _⟩ ↦ isEmptyElim x⟩, isEmptyElim⟩, ?_⟩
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
      let e : (𝓡∂ (2 * n + 1 + 1)).boundary PEmpty.{u + 1} ≃ₘ⟮𝓡 (2 * n + 1), (𝓘(ℝ, E').prod (𝓡 1))⟯
          ManifoldTotalSpace Circle
            (Fiber ℂ (PowerModel k) (PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k) ℂ) :=
        { Equiv.equivOfIsEmpty _ _ with
          contMDiff_toFun := fun x ↦ isEmptyElim (x : PEmpty)
          contMDiff_invFun := isEmptyElim }
      let Ψ : (𝓡∂ (2 * n + 1 + 1)).interior PEmpty.{u + 1} ≃ₘ⟮𝓡 (2 * n + 1 + 1), I⟯
          nonzeroOpens hs :=
        { Equiv.equivOfIsEmpty _ _ with
          contMDiff_toFun := fun x ↦ isEmptyElim (x : PEmpty)
          contMDiff_invFun := isEmptyElim }
      refine ⟨PEmpty, inferInstance, inferInstance, IsManifold.empty _, inferInstance,
        inferInstance, 0, isEmptyElim, isEmptyElim, 0,
        ⟨isEmptyElim, continuous_of_discreteTopology⟩, e, Ψ,
        ?_, fun x ↦ isEmptyElim (x : PEmpty),
        SmoothTwoForm.isSymplecticMap_iff.2 fun x ↦ isEmptyElim (x : PEmpty),
        fun x ↦ isEmptyElim (x : PEmpty)⟩
      have hW : PEmpty.{u + 1} → False := isEmptyElim
      refine ⟨⟨⟨SmoothForm.isClosed_zero,
          SmoothTwoForm.isNondegenerate_iff_separatingLeft.2 fun x ↦ (hW x).elim⟩, isOpen_univ,
          subset_univ _, isOutwardPointingField_iff.2 ⟨fun x ↦ (hW x).elim, fun x ↦ (hW x).elim⟩,
          fun x ↦ (hW x).elim⟩,
        fun x ↦ (hW x).elim, fun x ↦ (hW x).elim, fun x ↦ (hW x).elim, fun x ↦ (hW x).elim,
        isGeneralizedMorse_iff.2 ⟨fun x ↦ (hW x).elim, fun x ↦ (hW x).elim⟩,
        (isGradientLike_def _ _).2 ⟨⟨fun x ↦ (hW x).elim, fun x ↦ (hW x).elim,
          fun x ↦ (hW x).elim, fun x ↦ (hW x).elim, fun x ↦ (hW x).elim⟩, fun _ ↦ 1,
          continuous_const, fun _ ↦ one_pos, fun x ↦ (hW x).elim⟩⟩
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

end SymplecticGeometry

end
