/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.Separation.Basic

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

## Main results

* `IsCompact.exists_cutoff_of_forall_subset_chart_source`: if every compact subset of `K` inside
  the source of a chart has cut-offs whose differential is as small as wanted against `h`, so has
  `K`.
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
