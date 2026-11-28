/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.Separation.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Topology.MetricSpace.Thickening
import TauCeti.Topology.PartialHomeomorph.Basic
import SymplecticGeometry.Analysis.Calculus.BumpFunction.Thickening
import SymplecticGeometry.Analysis.Calculus.FDeriv.FirstOrderVanishing
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Indicator
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import SymplecticGeometry.Geometry.Manifold.Riemannian.PartialDiffeomorph

/-!
# Cut-offs near a compact set with differential small against a function

Let `M` be a Hausdorff manifold whose tangent spaces carry a Riemannian metric, `h : M → ℝ` and
`K ⊆ M` compact. We look for smooth cut-offs `β : M → ℝ` with values in `[0, 1]`, equal to `1`
near `K`, with compact support inside a prescribed open `W ⊇ K`, and with
`|h x| * ‖dβ_x v‖ ≤ ε * ‖v‖` for all `x` and all tangent vectors `v`.

This file reduces the construction of such cut-offs to compact sets that lie in the source of one
chart: two cut-offs `β₁`, `β₂` for `K₁` and `K₂` combine into the cut-off
`1 - (1 - β₁) * (1 - β₂)` for `K₁ ∪ K₂`, whose differential
`(1 - β₂) dβ₁ + (1 - β₁) dβ₂` has norm at most `‖dβ₁‖ + ‖dβ₂‖`, so the bounds add up. A compact
`K` is a finite union of compact pieces inside chart sources (`IsCompact.finite_compact_cover`).

Inside one chart `ψ` of a boundaryless manifold, such a cut-off exists when `h` is `C²` near `K`
and vanishes to first order on `K`. Read in the chart, `|h| ≤ A d²` near the image `K̃` of `K`,
`d` the distance to `K̃`
(`IsCompact.exists_eventually_norm_le_mul_infDist_sq_and_norm_fderiv_le_mul_infDist`).
The Euclidean cut-off `b` of the `δ`-thickening of `K̃`
(`SymplecticGeometry.exists_contDiff_cutoff_cthickening`) is supported where `d ≤ 3 δ` and has
`‖db‖ ≤ 1 / δ`, so `|h| * ‖db‖ ≤ 9 A δ`. Pulled back by `ψ` and extended by `0`, its differential
is at most a constant times `‖db‖`, the constant depending only on `ψ` and a compact set of the
chart containing the support, since the Riemannian norm and the norm of the model space are
comparable there (`PartialDiffeomorph.exists_mul_norm_le_norm_mfderiv_symm_le`). Taking `δ` small
gives the bound `ε`.

## Main results

* `IsCompact.exists_cutoff_of_forall_subset_chart_source`: if every compact subset of `K` inside
  the source of a chart has cut-offs whose differential is as small as wanted against `h`, so has
  `K`.
* `PartialDiffeomorph.exists_norm_mfderiv_indicator_comp_le`: a function on the model space with
  support in a compact subset `T` of the target of `ψ`, pulled back by `ψ` and extended by `0`,
  has differential bounded by a constant, depending only on `ψ` and `T`, times its derivative.
* `IsCompact.exists_cutoff_of_subset_chart_source`: the cut-off for a compact set inside the
  source of one chart of a boundaryless manifold, when `h` is `C²` near `K` and `h` and `dh`
  vanish on `K`.

## References

These cut-offs serve the first step of the proof of Lemma 12.9 in

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The cut-off `1 - (1 - β₁) * (1 - β₂)` combines cut-offs for `K₁` and `K₂`, with bounds `ε₁`
and `ε₂` against `h`, into a cut-off for `K₁ ∪ K₂` with bound `ε₁ + ε₂`. -/
private theorem exists_cutoff_union {h : M → ℝ} {K₁ K₂ W : Set M} {ε₁ ε₂ : ℝ} {β₁ β₂ : M → ℝ}
    (hβ₁ : ContMDiff I 𝓘(ℝ) ∞ β₁) (h0₁ : ∀ x, β₁ x ∈ Icc 0 1)
    (h1₁ : ∀ᶠ x in 𝓝ˢ K₁, β₁ x = 1) (hc₁ : HasCompactSupport β₁) (hW₁ : tsupport β₁ ⊆ W)
    (hd₁ : ∀ x (v : TangentSpace I x), |h x| * ‖mfderiv I 𝓘(ℝ) β₁ x v‖ ≤ ε₁ * ‖v‖)
    (hβ₂ : ContMDiff I 𝓘(ℝ) ∞ β₂) (h0₂ : ∀ x, β₂ x ∈ Icc 0 1)
    (h1₂ : ∀ᶠ x in 𝓝ˢ K₂, β₂ x = 1) (hc₂ : HasCompactSupport β₂) (hW₂ : tsupport β₂ ⊆ W)
    (hd₂ : ∀ x (v : TangentSpace I x), |h x| * ‖mfderiv I 𝓘(ℝ) β₂ x v‖ ≤ ε₂ * ‖v‖) :
    ∃ β : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ β ∧ (∀ x, β x ∈ Icc 0 1) ∧
      (∀ᶠ x in 𝓝ˢ (K₁ ∪ K₂), β x = 1) ∧ HasCompactSupport β ∧ tsupport β ⊆ W ∧
      ∀ x (v : TangentSpace I x), |h x| * ‖mfderiv I 𝓘(ℝ) β x v‖ ≤ (ε₁ + ε₂) * ‖v‖ := by
  set β : M → ℝ := fun y ↦ 1 - (1 - β₁ y) * (1 - β₂ y) with hβ
  have hsupp : tsupport β ⊆ tsupport β₁ ∪ tsupport β₂ := by
    rw [tsupport, tsupport, tsupport, ← closure_union]
    refine closure_mono fun x hx ↦ ?_
    by_contra hx'
    simp only [mem_union, Function.mem_support, not_or, not_not] at hx'
    exact hx (by simp [hβ, hx'.1, hx'.2])
  refine ⟨β, contMDiff_const.sub ((contMDiff_const.sub hβ₁).mul (contMDiff_const.sub hβ₂)),
    fun x ↦ ?_, ?_, (hc₁.union hc₂).of_isClosed_subset (isClosed_tsupport _) hsupp,
    hsupp.trans (union_subset hW₁ hW₂), fun x v ↦ ?_⟩
  · obtain ⟨a₁, b₁⟩ := h0₁ x
    obtain ⟨a₂, b₂⟩ := h0₂ x
    constructor <;> simp only [hβ] <;> nlinarith
  · rw [nhdsSet_union, eventually_sup]
    exact ⟨h1₁.mono fun x hx ↦ by simp [hβ, hx], h1₂.mono fun x hx ↦ by simp [hβ, hx]⟩
  · obtain ⟨a₁, b₁⟩ := h0₁ x
    obtain ⟨a₂, b₂⟩ := h0₂ x
    -- The norm of a differential of a real function is the absolute value of `mvfderiv`.
    have hn : ∀ f : M → ℝ, ‖mfderiv I 𝓘(ℝ) f x v‖ = |mvfderiv I f x v| := fun f ↦ by
      simp [norm_tangentSpace_vectorSpace, mvfderiv]
    have hD₁ : MDifferentiableAt I 𝓘(ℝ) β₁ x := hβ₁.mdifferentiableAt (by simp)
    have hD₂ : MDifferentiableAt I 𝓘(ℝ) β₂ x := hβ₂.mdifferentiableAt (by simp)
    have h₁ : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ 1 - β₁ y) x := mdifferentiableAt_const.sub hD₁
    have h₂ : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ 1 - β₂ y) x := mdifferentiableAt_const.sub hD₂
    -- `dβ = (1 - β₂) dβ₁ + (1 - β₁) dβ₂`, of norm at most `‖dβ₁‖ + ‖dβ₂‖`.
    have hdβ : mvfderiv I β x v =
        (1 - β₂ x) * mvfderiv I β₁ x v + (1 - β₁ x) * mvfderiv I β₂ x v := by
      rw [hβ, mvfderiv_fun_sub (g := fun _ ↦ (1 : ℝ))
        (g' := fun y ↦ (1 - β₁ y) * (1 - β₂ y)) mdifferentiableAt_const (h₁.mul h₂),
        mvfderiv_fun_mul h₁ h₂, mvfderiv_fun_sub (g := fun _ ↦ (1 : ℝ)) mdifferentiableAt_const hD₁,
        mvfderiv_fun_sub (g := fun _ ↦ (1 : ℝ)) mdifferentiableAt_const hD₂, mvfderiv_const]
      simp only [add_apply, smul_apply, sub_apply, zero_apply, smul_eq_mul]
      ring
    have hle : ‖mfderiv I 𝓘(ℝ) β x v‖ ≤
        ‖mfderiv I 𝓘(ℝ) β₁ x v‖ + ‖mfderiv I 𝓘(ℝ) β₂ x v‖ := by
      rw [hn, hn, hn, hdβ]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
        rw [abs_mul, abs_of_nonneg (by linarith)] <;>
        exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    calc |h x| * ‖mfderiv I 𝓘(ℝ) β x v‖
        ≤ |h x| * ‖mfderiv I 𝓘(ℝ) β₁ x v‖ + |h x| * ‖mfderiv I 𝓘(ℝ) β₂ x v‖ := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      _ ≤ (ε₁ + ε₂) * ‖v‖ := by
          rw [add_mul]
          exact add_le_add (hd₁ x v) (hd₂ x v)

variable [T2Space M]

/-- Let `h : M → ℝ` and `K` be a compact subset of a Hausdorff manifold with a Riemannian metric
on its tangent spaces. Suppose that every compact `K' ⊆ K` inside the source of some chart has, for
every `ε > 0` and every open `W ⊇ K'`, a smooth cut-off `β : M → ℝ` with values in `[0, 1]`, equal
to `1` near `K'`, with compact support inside `W`, and with `|h x| * ‖dβ_x v‖ ≤ ε * ‖v‖` for all
`x` and `v`. Then `K` itself has such cut-offs, for every `ε > 0` and every open `W ⊇ K`. -/
theorem IsCompact.exists_cutoff_of_forall_subset_chart_source {h : M → ℝ} {K : Set M}
    (hK : IsCompact K)
    (hloc : ∀ K' ⊆ K, IsCompact K' → (∃ p, K' ⊆ (chartAt H p).source) →
      ∀ ε > 0, ∀ W : Set M, IsOpen W → K' ⊆ W →
        ∃ β : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ β ∧ (∀ x, β x ∈ Icc 0 1) ∧
          (∀ᶠ x in 𝓝ˢ K', β x = 1) ∧ HasCompactSupport β ∧ tsupport β ⊆ W ∧
          ∀ x (v : TangentSpace I x), |h x| * ‖mfderiv I 𝓘(ℝ) β x v‖ ≤ ε * ‖v‖)
    {ε : ℝ} (hε : 0 < ε) {W : Set M} (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ β : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ β ∧ (∀ x, β x ∈ Icc 0 1) ∧
      (∀ᶠ x in 𝓝ˢ K, β x = 1) ∧ HasCompactSupport β ∧ tsupport β ⊆ W ∧
      ∀ x (v : TangentSpace I x), |h x| * ‖mfderiv I 𝓘(ℝ) β x v‖ ≤ ε * ‖v‖ := by
  classical
  -- Finitely many chart sources cover `K`; split `K` into compact pieces inside them.
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun p : K ↦ (chartAt H (p : M)).source)
    (fun p ↦ (chartAt H (p : M)).open_source)
    (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, mem_chart_source H x⟩)
  obtain ⟨L, hLc, hLs, hKL⟩ := hK.finite_compact_cover t (fun p : K ↦ (chartAt H (p : M)).source)
    (fun p _ ↦ (chartAt H (p : M)).open_source) ht
  -- For a finite union of pieces, cut-offs with bound `δ` per piece give the bound `#s * δ`.
  have key : ∀ (s : Finset K), s ⊆ t → ∀ δ > 0,
      ∃ β : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ β ∧ (∀ x, β x ∈ Icc 0 1) ∧
        (∀ᶠ x in 𝓝ˢ (⋃ i ∈ s, L i), β x = 1) ∧ HasCompactSupport β ∧ tsupport β ⊆ W ∧
        ∀ x (v : TangentSpace I x), |h x| * ‖mfderiv I 𝓘(ℝ) β x v‖ ≤ (s.card * δ) * ‖v‖ := by
    intro s hs δ hδ
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ ↦ 0, contMDiff_const, fun _ ↦ by simp, by simp, HasCompactSupport.zero,
        by simp, fun x v ↦ by simp [mfderiv_const]⟩
    | insert i s hi ih =>
      have hiK : L i ⊆ K := hKL ▸ subset_biUnion_of_mem (u := L) (hs (Finset.mem_insert_self _ _))
      obtain ⟨β₁, hβ₁, h0₁, h1₁, hc₁, hW₁, hd₁⟩ := hloc (L i) hiK (hLc i) ⟨i, hLs i⟩ δ hδ W hW
        (hiK.trans hKW)
      obtain ⟨β₂, hβ₂, h0₂, h1₂, hc₂, hW₂, hd₂⟩ :=
        ih ((Finset.subset_insert _ _).trans hs)
      obtain ⟨β, hβ, h0, h1, hc, hβW, hd⟩ :=
        exists_cutoff_union hβ₁ h0₁ h1₁ hc₁ hW₁ hd₁ hβ₂ h0₂ h1₂ hc₂ hW₂ hd₂
      refine ⟨β, hβ, h0, by rwa [Finset.set_biUnion_insert], hc, hβW, fun x v ↦ ?_⟩
      rw [Finset.card_insert_of_notMem hi]
      exact (hd x v).trans_eq (by push_cast; ring)
  obtain ⟨β, hβ, h0, h1, hc, hβW, hd⟩ := key t subset_rfl (ε / (t.card + 1)) (by positivity)
  refine ⟨β, hβ, h0, hKL ▸ h1, hc, hβW, fun x v ↦ (hd x v).trans ?_⟩
  gcongr
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

/-! ### Cut-offs pulled back from a chart -/

namespace PartialDiffeomorph

variable [FiniteDimensional ℝ E] [IsManifold I 1 M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Let `ψ` be a partial diffeomorphism from a Hausdorff manifold with a continuous Riemannian
metric onto an open subset of a finite-dimensional real normed space, and `T ⊆ ψ.target`
compact. There is a constant `C ≥ 0` such that for every `C¹` function `β` on the model space
supported in `T`, the function `β ∘ ψ`, extended by `0` off the source of `ψ`, has differential
zero off `ψ.symm '' T`, and at `ψ.symm y` for `y ∈ T` a differential of norm at most
`C * ‖fderiv ℝ β y‖`, the norm on tangent vectors being the Riemannian one. -/
theorem exists_norm_mfderiv_indicator_comp_le (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)
    {T : Set E} (hT : IsCompact T) (hTψ : T ⊆ ψ.target) :
    ∃ C, 0 ≤ C ∧ ∀ β : E → ℝ, ContDiff ℝ 1 β → tsupport β ⊆ T →
      (∀ x ∉ ψ.symm '' T, mfderiv I 𝓘(ℝ) (ψ.source.indicator (β ∘ ψ)) x = 0) ∧
      ∀ y ∈ T, ∀ v : TangentSpace I (ψ.symm y),
        ‖mfderiv I 𝓘(ℝ) (ψ.source.indicator (β ∘ ψ)) (ψ.symm y) v‖ ≤
          C * ‖fderiv ℝ β y‖ * ‖v‖ := by
  obtain ⟨c, _, hc, hcT⟩ := ψ.exists_mul_norm_le_norm_mfderiv_symm_le (by simp) hT hTψ
  refine ⟨c⁻¹, inv_nonneg.2 hc.le, fun β hβ hβT ↦ ⟨fun x hx ↦ ?_, fun y hy v ↦ ?_⟩⟩
  · -- Off the closed set `ψ.symm '' T`, the function vanishes near `x`.
    have hcl : IsClosed (ψ.symm '' T) :=
      ψ.toOpenPartialHomeomorph.toPartialHomeomorph.isClosed_image_symm_of_isCompact hT hTψ
    have h0 : ψ.source.indicator (β ∘ ψ) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hcl.isOpen_compl.mem_nhds hx] with x' hx'
      refine indicator_apply_eq_zero.2 fun hs ↦ ?_
      by_contra hne
      exact hx' ⟨ψ x', hβT (subset_tsupport _ hne), ψ.left_inv hs⟩
    exact ((hasMFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq h0).mfderiv
  · have hx : ψ.symm y ∈ ψ.source := ψ.map_target (hTψ hy)
    have h1 : ψ.source.indicator (β ∘ ψ) =ᶠ[𝓝 (ψ.symm y)] β ∘ ψ := by
      filter_upwards [ψ.open_source.mem_nhds hx] with x' hx' using indicator_of_mem hx' _
    have hβd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) β (ψ (ψ.symm y)) :=
      (hβ.differentiable one_ne_zero _).mdifferentiableAt
    have hd : NormedSpace.fromTangentSpace _
        (mfderiv I 𝓘(ℝ) (ψ.source.indicator (β ∘ ψ)) (ψ.symm y) v) =
        fderiv ℝ β y (mfderiv I 𝓘(ℝ, E) ψ (ψ.symm y) v) := by
      rw [h1.mfderiv_eq, mfderiv_comp _ hβd (ψ.mdifferentiableAt (by simp) hx), mfderiv_eq_fderiv]
      have hy' : ψ (ψ.symm y) = y := ψ.right_inv (hTψ hy)
      -- The identifications of the tangent spaces of `E` and `ℝ` with `E` and `ℝ` are the identity.
      simp only [tangentSpaceCast, NormedSpace.fromTangentSpace, tangentSpaceCastModel]
      exact congrArg (fun z ↦ fderiv ℝ β z (mfderiv I 𝓘(ℝ, E) ψ (ψ.symm y) v)) hy'
    -- The chart differential `w` of `v` has norm at most `c⁻¹ * ‖v‖`, as `dψ⁻¹ w = v`.
    have hv := (hcT y hy (mfderiv I 𝓘(ℝ, E) ψ (ψ.symm y) v)).1
    rw [ψ.mfderiv_symm_apply_mfderiv_apply_of_mem_target (by simp) (hTψ hy)] at hv
    set w : E := mfderiv I 𝓘(ℝ, E) ψ (ψ.symm y) v
    rw [norm_tangentSpace_vectorSpace, hd]
    calc ‖fderiv ℝ β y w‖
        ≤ ‖fderiv ℝ β y‖ * ‖w‖ := (fderiv ℝ β y).le_opNorm _
      _ ≤ ‖fderiv ℝ β y‖ * (c⁻¹ * ‖v‖) := by
          gcongr
          rw [le_inv_mul_iff₀ hc]
          exact hv
      _ = c⁻¹ * ‖fderiv ℝ β y‖ * ‖v‖ := by ring

end PartialDiffeomorph

/-- Let `K` be a compact subset of the source of one chart of a Hausdorff boundaryless manifold,
modelled on a finite-dimensional real normed space, with a continuous Riemannian metric on its
tangent spaces. Let `h : M → ℝ` be `C²` on an open `U ⊇ K`, with `h` and its differential zero on
`K`. Then for every `ε > 0` and every open `W ⊇ K` there is a smooth cut-off `β : M → ℝ` with
values in `[0, 1]`, equal to `1` near `K`, with compact support inside `W`, and with
`|h x| * ‖dβ_x v‖ ≤ ε * ‖v‖` for all `x` and all tangent vectors `v`. -/
theorem IsCompact.exists_cutoff_of_subset_chart_source [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {h : M → ℝ} {K U : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hh : ContMDiffOn I 𝓘(ℝ) 2 h U) (h0 : ∀ x ∈ K, h x = 0)
    (h1 : ∀ x ∈ K, mfderiv I 𝓘(ℝ) h x = 0) {p : M} (hKp : K ⊆ (chartAt H p).source)
    {ε : ℝ} (hε : 0 < ε) {W : Set M} (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ β : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ β ∧ (∀ x, β x ∈ Icc 0 1) ∧
      (∀ᶠ x in 𝓝ˢ K, β x = 1) ∧ HasCompactSupport β ∧ tsupport β ⊆ W ∧
      ∀ x (v : TangentSpace I x), |h x| * ‖mfderiv I 𝓘(ℝ) β x v‖ ≤ ε * ‖v‖ := by
  -- The chart at `p`, as a partial diffeomorphism onto its (open) target.
  set ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞ := TauCeti.extChartPartialDiffeomorph I ∞ p
  have hl : ∀ x ∈ ψ.source, ψ.symm (ψ x) = x := fun x hx ↦ ψ.left_inv hx
  have hψc : ContinuousOn ψ ψ.source := ψ.toOpenPartialHomeomorph.continuousOn
  have hψsc : ContinuousOn ψ.symm ψ.target := ψ.symm.toOpenPartialHomeomorph.continuousOn
  have hKs : K ⊆ ψ.source := by
    rw [TauCeti.extChartPartialDiffeomorph_source, (isOpen_extChartAt_target p).interior_eq]
    exact fun x hx ↦ ⟨by simpa using hKp hx,
      (extChartAt I p).map_source (by simpa using hKp hx)⟩
  -- `K` and the set where `h` is read, in the chart.
  set Kt := ψ '' K
  set O := ψ '' (U ∩ W ∩ ψ.source)
  have hKt : IsCompact Kt := hK.image_of_continuousOn (hψc.mono hKs)
  have hO : IsOpen O := by
    simpa using ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      ((hU.inter hW).inter ψ.open_source) (by simp)
  have hKO : Kt ⊆ O := image_mono (subset_inter (subset_inter hKU hKW) hKs)
  have hsymmO : ∀ z ∈ O, ψ.symm z ∈ U ∩ W ∩ ψ.source := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [hl x hx.2]
  have hOt : O ⊆ ψ.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact ψ.map_source hx.2
  have hD : ContDiffOn ℝ 2 (h ∘ ψ.symm) O :=
    contMDiffOn_iff_contDiffOn.1 (hh.comp ((ψ.symm.contMDiffOn.mono hOt).of_le
      (by simp)) fun z hz ↦ (hsymmO z hz).1.1)
  have hD0 : ∀ z ∈ Kt ∩ O, (h ∘ ψ.symm) z = 0 := by
    rintro _ ⟨⟨x, hx, rfl⟩, -⟩
    rw [Function.comp_apply, hl x (hKs hx), h0 x hx]
  have hD1 : ∀ z ∈ Kt ∩ O, fderiv ℝ (h ∘ ψ.symm) z = 0 := by
    rintro _ ⟨⟨x, hx, rfl⟩, -⟩
    have hhx : MDifferentiableAt I 𝓘(ℝ) h (ψ.symm (ψ x)) := by
      rw [hl x (hKs hx)]
      exact (hh.contMDiffAt (hU.mem_nhds (hKU hx))).mdifferentiableAt (by simp)
    have h1' : mfderiv I 𝓘(ℝ) h (ψ.symm (ψ x)) = 0 := by
      rw [hl x (hKs hx)]
      exact h1 x hx
    have hcomp := hhx.hasMFDerivAt.comp (ψ x)
      (ψ.symm.mdifferentiableAt (by simp) (ψ.map_source (hKs hx))).hasMFDerivAt
    have hz : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ) (h ∘ ψ.symm) (ψ x) 0 := by
      rw [h1'] at hcomp
      simpa using hcomp
    have hm := hz.mfderiv
    rw [mfderiv_eq_fderiv] at hm
    ext w
    -- The identifications of the tangent spaces of `E` and `ℝ` with `E` and `ℝ` are the identity.
    exact congrArg (· w) hm
  -- `|h| ≤ A d²` near `Kt`, `d` the distance to `Kt`, on a closed thickening `T` of `Kt` in `O`.
  obtain ⟨A, hA⟩ := hKt.exists_eventually_norm_le_mul_infDist_sq_and_norm_fderiv_le_mul_infDist
    subset_rfl hO hKO hD hD0 hD1
  obtain ⟨V, hVo, hKV, hVA⟩ := mem_nhdsSet_iff_exists.1 hA
  obtain ⟨r, hr, hrV⟩ := hKt.exists_cthickening_subset_open (hVo.inter hO) (subset_inter hKV hKO)
  set T := Metric.cthickening r Kt
  have hT : IsCompact T := hKt.cthickening
  have hTO : T ⊆ O := hrV.trans inter_subset_right
  obtain ⟨C, hC0, hC⟩ := ψ.exists_norm_mfderiv_indicator_comp_le hT (hTO.trans hOt)
  -- The Euclidean cut-off of the `δ`-thickening of `Kt`, for `δ` small.
  set A' := max A 0
  set δ := min (r / 3) (ε / (9 * (A' + 1) * (C + 1)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδr : δ ≤ r / 3 := min_le_left _ _
  obtain ⟨b, hb, hb01, hb1, hbs, hbd⟩ :=
    SymplecticGeometry.exists_contDiff_cutoff_cthickening Kt hδ
  have hbT : tsupport b ⊆ T :=
    hbs.trans (Metric.cthickening_mono (by linarith [hδr]) _)
  have hbc : IsCompact (tsupport b) := hT.of_isClosed_subset (isClosed_tsupport b) hbT
  have hbψ : tsupport b ⊆ ψ.symm.source := hbT.trans (hTO.trans hOt)
  have hbW : ψ.symm '' tsupport b ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hsymmO z (hTO (hbT hz))).1.2
  -- The cut-off read on `M`: `b ∘ ψ` on the source of `ψ`, and `0` off it.
  set β := ψ.source.indicator (b ∘ ψ)
  have hβ : ContMDiff I 𝓘(ℝ) ∞ β := ψ.symm.contMDiff_indicator_comp_symm hb.contMDiff hbc hbψ
  have hβs : tsupport β ⊆ ψ.symm '' tsupport b :=
    ψ.symm.tsupport_indicator_comp_symm_subset hbc hbψ
  have hβc : IsCompact (ψ.symm '' tsupport b) := hbc.image_of_continuousOn (hψsc.mono hbψ)
  obtain ⟨hz, hd⟩ := hC b (hb.of_le (by simp)) hbT
  refine ⟨β, hβ, fun x ↦ ?_, ?_, hβc.of_isClosed_subset (isClosed_tsupport β) hβs,
    hβs.trans hbW, fun x v ↦ ?_⟩
  · by_cases hx : x ∈ ψ.source
    · simpa [β, indicator_of_mem hx] using hb01 (ψ x)
    · simp [β, indicator_of_notMem hx]
  · -- `β = 1` on the open set of points of the source sent into the `δ`-thickening of `Kt`.
    have hN : IsOpen (ψ.source ∩ ψ ⁻¹' Metric.thickening δ Kt) :=
      hψc.isOpen_inter_preimage ψ.open_source Metric.isOpen_thickening
    refine Filter.eventually_of_mem (hN.mem_nhdsSet.2 fun x hx ↦
      ⟨hKs hx, Metric.self_subset_thickening hδ _ ⟨x, hx, rfl⟩⟩) fun x hx ↦ ?_
    simpa [β, indicator_of_mem hx.1] using hb1 (Metric.thickening_subset_cthickening _ _ hx.2)
  · by_cases hx : x ∈ ψ.symm '' T
    swap
    · rw [hz x hx]
      simp only [zero_apply, norm_zero, mul_zero]
      positivity
    obtain ⟨y, hy, rfl⟩ := hx
    -- At `y ∈ T`, `|h| * ‖db‖ ≤ A' (3 δ)² / δ`, at most `ε / (C + 1)`.
    have key : |h (ψ.symm y)| * ‖fderiv ℝ b y‖ ≤ ε / (C + 1) := by
      by_cases hyb : y ∈ tsupport b
      · have hy3 := hbs hyb
        have hKne : Kt.Nonempty := by
          by_contra hne
          rw [not_nonempty_iff_eq_empty.1 hne, Metric.cthickening_empty] at hy3
          exact hy3
        have hdist : Metric.infDist y Kt ≤ 3 * δ :=
          (TauCeti.mem_cthickening_iff_infDist_le hKne (by positivity)).1 hy3
        have hhy : |h (ψ.symm y)| ≤ A' * (3 * δ) ^ 2 := by
          have := ((hVA (hrV hy).1).1).trans
            (mul_le_mul_of_nonneg_right (le_max_left A 0) (sq_nonneg _))
          rw [Real.norm_eq_abs, Function.comp_apply] at this
          exact this.trans (by gcongr; exact Metric.infDist_nonneg)
        have hδε : δ ≤ ε / (9 * (A' + 1) * (C + 1)) := min_le_right _ _
        calc |h (ψ.symm y)| * ‖fderiv ℝ b y‖ ≤ A' * (3 * δ) ^ 2 * (1 / δ) := by
              gcongr
              exact hbd y
          _ = 9 * A' * δ := by field_simp; ring
          _ ≤ 9 * A' * (ε / (9 * (A' + 1) * (C + 1))) := by gcongr
          _ = A' / (A' + 1) * (ε / (C + 1)) := by field_simp
          _ ≤ ε / (C + 1) :=
              mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (by linarith))
      · rw [fderiv_of_notMem_tsupport ℝ hyb, norm_zero, mul_zero]
        positivity
    calc |h (ψ.symm y)| * ‖mfderiv I 𝓘(ℝ) β (ψ.symm y) v‖
        ≤ |h (ψ.symm y)| * (C * ‖fderiv ℝ b y‖ * ‖v‖) := by gcongr; exact hd y hy v
      _ = C * (|h (ψ.symm y)| * ‖fderiv ℝ b y‖) * ‖v‖ := by ring
      _ ≤ C * (ε / (C + 1)) * ‖v‖ := by gcongr
      _ ≤ ε * ‖v‖ := by
          gcongr
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          nlinarith
