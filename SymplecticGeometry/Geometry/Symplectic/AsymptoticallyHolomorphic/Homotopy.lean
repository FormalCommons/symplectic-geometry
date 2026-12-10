/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Connectivity
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# Linear homotopies of asymptotically holomorphic sequences

Let `s₀` and `s₁` be asymptotically holomorphic sequences of sections of the powers
`PowerBundle P k`, and suppose that the transversality quantity of every section
`s₀ k + t • (s₁ k - s₀ k)` of their linear homotopy, `t ∈ [0, 1]`, is at least `η > 0` everywhere
once `k` is large, with a threshold in `k` that does not depend on `t`. Then, again with one
threshold in `k` for all `t`:

* the homotopy is smooth jointly in `(t, y) ∈ [0, 1] × M`, as a map into the total space;
* each of its sections is smooth;
* at each zero of each of its sections, the complex-antilinear part of the covariant derivative
  has smaller operator norm than its complex-linear part.

Applying the result for one sequence,
`IsUniformlyTransverse.eventually_norm_complexAntilinearPart_lt_norm_complexLinearPart`,
to the homotopy at each `t` separately would give a threshold depending on `t`. Instead, if the
domination failed for infinitely many `k`, a choice of a bad time `τ k` for each such `k`
gives one sequence `s₀ k + τ k • (s₁ k - s₀ k)`, which is asymptotically holomorphic
(`SymplecticGeometry.RescaledUnitaryCharts.IsAsymptoticallyHolomorphic.smul_of_eventually_norm_le`
for the scalars `τ k`, of norm at most `1`) and uniformly transverse, so that the result for one
sequence applies to it and contradicts the choice.

The uniform transversality along the homotopy is what the last conclusion of Lemma 14 of
[Giroux2017] gives, and the result is used for the isotopy of its Remark 3.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Lemma 14 and
  Remark 3
* [D. Auroux, *Asymptotically holomorphic families of symplectic submanifolds*][Auroux1997]
-/

public section

open scoped Manifold ContDiff
open TauCeti Bundle

/-- The line `TauCeti.CharacterLine (ContinuousMonoidHom.id Circle ^ k)` of the character
`z ↦ zᵏ` of the circle. -/
local notation:max "𝕃" k:max => CharacterLine (ContinuousMonoidHom.id Circle ^ (k : ℤ))

namespace SymplecticGeometry

universe u

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] {ι : Type*} [Fintype ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)]
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}

namespace RescaledUnitaryCharts

namespace IsAsymptoticallyHolomorphic

/-- **Linear homotopies of uniformly transverse asymptotically holomorphic sequences.** Let `M`
be compact, with a continuous Riemannian metric, `σ` compatible with `J`, `α` a connection form,
and `D` rescaled unitary charts of radius `ρ₀ > 0`. Let `s₀`, `s₁` be asymptotically holomorphic
for `D`, and suppose that for `k` large, for every `t ∈ [0, 1]` and every point `x`, the
transversality quantity of `s₀ k + t • (s₁ k - s₀ k)` at `x` is at least `η > 0`. Then for `k`
large:
* the map `(t, y) ↦ s₀ k y + t • (s₁ k y - s₀ k y)` from `[0, 1] × M` to the total space of
  `PowerBundle P k` is smooth;
* for every `t ∈ [0, 1]`, the section `s₀ k + t • (s₁ k - s₀ k)` is smooth and, at each of its
  zeros `x`, the complex-antilinear part of its covariant derivative `powerConnection α k`, for
  `J` on `T_x M` and multiplication by `i` on the fibre, has smaller operator norm than its
  complex-linear part. -/
theorem eventually_homotopy_contMDiff_and_norm_complexAntilinearPart_lt_norm_complexLinearPart
    (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) (hJ : σ.Compatible J)
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s₀ s₁ : ∀ k : ℕ, Π y, PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic s₀) (hs₁ : D.IsAsymptoticallyHolomorphic s₁)
    (ht : ∀ᶠ k in Filter.atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : M,
      η ≤ transversalityQuantity J α k (s₀ k + (t : ℂ) • (s₁ k - s₀ k)) x) :
    ∀ᶠ k : ℕ in Filter.atTop,
      ContMDiff ((𝓡∂ 1).prod I) (I.prod 𝓘(ℝ, 𝕃 k)) ∞
        (fun q : unitInterval × M ↦ TotalSpace.mk' (𝕃 k) q.2
          (s₀ k q.2 + ((q.1 : ℝ) : ℂ) • (s₁ k q.2 - s₀ k q.2))) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ContMDiff I (I.prod 𝓘(ℝ, 𝕃 k)) ∞ (fun y ↦ TotalSpace.mk' (𝕃 k) y
          ((s₀ k + (t : ℂ) • (s₁ k - s₀ k)) y)) ∧
        ∀ x, (s₀ k + (t : ℂ) • (s₁ k - s₀ k)) x = 0 →
          ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism x)
              (Complex.smulIEquiv (PowerBundle P k x) :
                PowerBundle P k x →L[ℝ] PowerBundle P k x)
              (powerConnection α k (s₀ k + (t : ℂ) • (s₁ k - s₀ k)) x)‖ <
            ‖complexLinearPartContinuousLinearMap (J.toEndomorphism x)
              (Complex.smulIEquiv (PowerBundle P k x) :
                PowerBundle P k x →L[ℝ] PowerBundle P k x)
              (powerConnection α k (s₀ k + (t : ℂ) • (s₁ k - s₀ k)) x)‖ := by
  -- `Q k t`: at the zeros of the section at time `t`, the complex-linear part dominates.
  let Q : ℕ → ℝ → Prop := fun k t ↦ ∀ x, (s₀ k + (t : ℂ) • (s₁ k - s₀ k)) x = 0 →
    ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism x)
        (Complex.smulIEquiv (PowerBundle P k x) : PowerBundle P k x →L[ℝ] PowerBundle P k x)
        (powerConnection α k (s₀ k + (t : ℂ) • (s₁ k - s₀ k)) x)‖ <
      ‖complexLinearPartContinuousLinearMap (J.toEndomorphism x)
        (Complex.smulIEquiv (PowerBundle P k x) : PowerBundle P k x →L[ℝ] PowerBundle P k x)
        (powerConnection α k (s₀ k + (t : ℂ) • (s₁ k - s₀ k)) x)‖
  -- The domination, with one threshold for all `t`, by contradiction along one sequence.
  have hdom : ∀ᶠ k : ℕ in Filter.atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1, Q k t := by
    by_contra h
    rw [Filter.not_eventually] at h
    have h' : ∃ᶠ k in Filter.atTop, ∃ t : unitInterval, ¬ Q k t := h.mono fun k hk ↦
      let ⟨t, ht, hq⟩ := not_forall₂.mp hk
      ⟨⟨t, ht⟩, hq⟩
    choose! τ hτ using fun k (hk : ∃ t : unitInterval, ¬ Q k t) ↦ hk
    have hu : D.IsAsymptoticallyHolomorphic
        fun k ↦ s₀ k + (((τ k : unitInterval) : ℝ) : ℂ) • (s₁ k - s₀ k) :=
      hs₀.add D <| (hs₁.sub D hs₀).smul_of_eventually_norm_le D (B := 1) <|
        .of_forall fun k ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (τ k).property.1]
          exact (τ k).property.2
    have hT : IsUniformlyTransverse J α η
        fun k ↦ s₀ k + (((τ k : unitInterval) : ℝ) : ℂ) • (s₁ k - s₀ k) :=
      isUniformlyTransverse_def.mpr <| ht.mono fun k hk x ↦ hk (τ k) (τ k).property x
    obtain ⟨k, hk, hlt⟩ := ((h'.mono hτ).and_eventually
      (hT.eventually_norm_complexAntilinearPart_lt_norm_complexLinearPart D hJ hα hρ₀ hη
        hu)).exists
    exact hk hlt
  filter_upwards [hs₀.eventually_contMDiff D hρ₀, hs₁.eventually_contMDiff D hρ₀, hdom]
    with k hk₀ hk₁ hk
  -- The joint smoothness in `(t, y)`.
  have hc : ContMDiff ((𝓡∂ 1).prod I) 𝓘(ℝ, ℂ) ∞ fun q : unitInterval × M ↦ ((q.1 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contMDiff.comp (contMDiff_subtypeVal_Icc.comp contMDiff_fst)
  have h₀ : ContMDiff ((𝓡∂ 1).prod I) (I.prod 𝓘(ℝ, 𝕃 k)) ∞
      fun q : unitInterval × M ↦ TotalSpace.mk' (𝕃 k) q.2 (s₀ k q.2) :=
    hk₀.comp contMDiff_snd
  have h₁ : ContMDiff ((𝓡∂ 1).prod I) (I.prod 𝓘(ℝ, 𝕃 k)) ∞
      fun q : unitInterval × M ↦ TotalSpace.mk' (𝕃 k) q.2 (s₁ k q.2) :=
    hk₁.comp contMDiff_snd
  have h₂ : ContMDiff ((𝓡∂ 1).prod I) (I.prod 𝓘(ℝ, 𝕃 k)) ∞
      fun q : unitInterval × M ↦ TotalSpace.mk' (𝕃 k) q.2
        (((q.1 : ℝ) : ℂ) • (s₁ k q.2 - s₀ k q.2)) :=
    hc.smul_totalSpace (h₁.sub_sectionAlong h₀)
  have hjoint := h₀.add_sectionAlong h₂
  refine ⟨hjoint, fun t ht' ↦ ⟨?_, hk t ht'⟩⟩
  -- Each time slice is the joint map composed with `y ↦ (t, y)`.
  exact
    hjoint.comp (contMDiff_const (c := (⟨t, ht'⟩ : unitInterval)).prodMk contMDiff_id)

end IsAsymptoticallyHolomorphic

end RescaledUnitaryCharts

end SymplecticGeometry

end
