/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.Separation.Basic
import SymplecticGeometry.Analysis.Calculus.BumpFunction.Thickening
import SymplecticGeometry.Analysis.Calculus.FDeriv.FirstOrderVanishing
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Indicator
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.Riemannian.PartialDiffeomorph

/-!
# Cut-offs near a compact set with differential small against a function

Let `M` be a Hausdorff manifold whose tangent spaces carry a Riemannian metric, `h : M → ℝ` and
`K ⊆ M` compact. We look for smooth cut-offs `β : M → ℝ` with values in `[0, 1]`, equal to `1`
near `K`, with compact support inside a prescribed open `W ⊇ K`, and with
`|h x| * ‖dβ_x v‖ ≤ ε * ‖v‖` for all `x` and all tangent vectors `v`. The predicate
`SymplecticGeometry.IsSmallCutoff I h K W ε β` says that `β` is such a cut-off.

This file reduces the construction of such cut-offs to compact sets that lie in the source of one
chart: two cut-offs `β₁`, `β₂` for `K₁` and `K₂` combine into the cut-off
`1 - (1 - β₁) * (1 - β₂)` for `K₁ ∪ K₂`, whose differential
`(1 - β₂) dβ₁ + (1 - β₁) dβ₂` has norm at most `‖dβ₁‖ + ‖dβ₂‖`, so the bounds add up. A compact
`K` is a finite union of compact pieces inside chart sources (`IsCompact.finite_compact_cover`).

Inside one chart `ψ` of a boundaryless manifold, such a cut-off exists when `h` is `C¹` near `K`
and zero on `K`. Read in the chart, `h` is `C¹` (`PartialDiffeomorph.contDiffOn_comp_symm`) and
zero on the image `K̃` of `K`, so `|h| ≤ A d` near `K̃`, `d` the distance to `K̃`
(`IsCompact.exists_eventually_norm_le_mul_infDist`). A cut-off at a single scale `δ` has
`‖db‖` of size `1 / δ` where `d` is of size `δ`, so the product stays of size `A`. The average
of cut-offs at many scales does better: the Euclidean cut-off `b` around `K̃` of
`SymplecticGeometry.exists_contDiff_cutoff_infDist_mul_norm_fderiv_le` has `d * ‖db‖ ≤ η`, so
`|h| * ‖db‖ ≤ A η`. Pulled back by `ψ`
and extended by `0`, its differential is at most a constant times `‖db‖`, the constant depending
only on `ψ` and a compact set of the chart containing the support, since the differential of `ψ`
is bounded there for the Riemannian
norm (`PartialDiffeomorph.exists_norm_mfderiv_indicator_comp_le`, which rests on
`PartialDiffeomorph.exists_norm_mvfderiv_le_mul_norm`). Taking `η` small gives the bound `ε`.

With the reduction above, this gives the cut-off for every compact `K` of a boundaryless manifold
on which a function `h`, `C¹` near `K`, vanishes; no condition on the differential of `h` on `K`
is needed.

## Main definitions

* `SymplecticGeometry.IsSmallCutoff`: `β` is a smooth cut-off for `K` inside `W` with
  `|h x| * ‖dβ_x v‖ ≤ ε * ‖v‖`.

## Main results

* `SymplecticGeometry.IsSmallCutoff.union`: the cut-off `1 - (1 - β₁) * (1 - β₂)` for
  `K₁ ∪ K₂`, with the sum of the bounds.
* `IsCompact.exists_cutoff_of_forall_subset_chart_source`: if every compact subset of `K` inside
  the source of a chart has cut-offs whose differential is as small as wanted against `h`, so has
  `K`.
* `IsCompact.exists_cutoff_of_subset_chart_source`: the cut-off for a compact set inside the
  source of one chart of a boundaryless manifold, when `h` is `C¹` near `K` and zero on `K`.
* `IsCompact.exists_cutoff_of_forall_eq_zero`: the cut-off for any compact `K` of a Hausdorff
  boundaryless manifold, when `h` is `C¹` near `K` and zero on `K`, from the two results above.
* `IsCompact.exists_cutoff_of_mfderiv_eq_zero`: the special case where `h` is `C²` near `K` and
  `h` and `dh` vanish on `K`.

## References

These cut-offs serve the first step of the proof of Lemma 12.9 and the proof of
Proposition 9.23 in

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

namespace SymplecticGeometry

variable (I) in
/-- `β : M → ℝ` is a cut-off for `K` inside `W` whose differential is at most `ε` against `h`: `β`
is smooth with values in `[0, 1]`, equal to `1` on a neighbourhood of `K`, with compact support
inside `W`, and `|h x| * ‖dβ_x v‖ ≤ ε * ‖v‖` for every `x` and every tangent vector `v` at `x`. -/
structure IsSmallCutoff (h : M → ℝ) (K W : Set M) (ε : ℝ) (β : M → ℝ) : Prop where
  /-- `β` is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ β
  /-- `β` takes values in `[0, 1]`. -/
  mem_Icc : ∀ x, β x ∈ Icc 0 1
  /-- `β = 1` on a neighbourhood of `K`. -/
  eventually_eq_one : ∀ᶠ x in 𝓝ˢ K, β x = 1
  /-- `β` has compact support. -/
  hasCompactSupport : HasCompactSupport β
  /-- The support of `β` lies in `W`. -/
  tsupport_subset : tsupport β ⊆ W
  /-- The differential of `β` is at most `ε` against `h`. -/
  abs_mul_norm_mfderiv_le : ∀ x (v : TangentSpace I x), |h x| * ‖mfderiv I 𝓘(ℝ) β x v‖ ≤ ε * ‖v‖

namespace IsSmallCutoff

variable {h : M → ℝ} {K K' K₁ K₂ W W' : Set M} {ε ε' ε₁ ε₂ : ℝ} {β β₁ β₂ : M → ℝ}

/-- A cut-off for `K` inside `W` with bound `ε` is one for any `K' ⊆ K`, inside any `W' ⊇ W`, with
any bound `ε' ≥ ε`. -/
theorem mono (hβ : IsSmallCutoff I h K W ε β) (hK : K' ⊆ K) (hW : W ⊆ W') (hε : ε ≤ ε') :
    IsSmallCutoff I h K' W' ε' β where
  contMDiff := hβ.contMDiff
  mem_Icc := hβ.mem_Icc
  eventually_eq_one := hβ.eventually_eq_one.filter_mono (nhdsSet_mono hK)
  hasCompactSupport := hβ.hasCompactSupport
  tsupport_subset := hβ.tsupport_subset.trans hW
  abs_mul_norm_mfderiv_le x v :=
    (hβ.abs_mul_norm_mfderiv_le x v).trans (by gcongr)

/-- The zero function is a cut-off for the empty set inside any `W`, with any bound `ε ≥ 0`. -/
theorem zero (hε : 0 ≤ ε) : IsSmallCutoff I h ∅ W ε 0 where
  contMDiff := contMDiff_const
  mem_Icc _ := by simp
  eventually_eq_one := by simp
  hasCompactSupport := HasCompactSupport.zero
  tsupport_subset := by simp
  abs_mul_norm_mfderiv_le x v := by
    rw [Pi.zero_def, mfderiv_const]
    simp only [zero_apply, norm_zero, mul_zero]
    positivity

/-- Cut-offs `β₁` for `K₁` and `β₂` for `K₂` inside `W`, with bounds `ε₁` and `ε₂` against `h`,
combine into the cut-off `1 - (1 - β₁) * (1 - β₂)` for `K₁ ∪ K₂` inside `W`, with bound
`ε₁ + ε₂`. -/
theorem union (hβ₁ : IsSmallCutoff I h K₁ W ε₁ β₁) (hβ₂ : IsSmallCutoff I h K₂ W ε₂ β₂) :
    IsSmallCutoff I h (K₁ ∪ K₂) W (ε₁ + ε₂) fun y ↦ 1 - (1 - β₁ y) * (1 - β₂ y) := by
  set β : M → ℝ := fun y ↦ 1 - (1 - β₁ y) * (1 - β₂ y) with hβ
  have hsupp : tsupport β ⊆ tsupport β₁ ∪ tsupport β₂ := by
    rw [tsupport, tsupport, tsupport, ← closure_union]
    refine closure_mono fun x hx ↦ ?_
    by_contra hx'
    simp only [mem_union, Function.mem_support, not_or, not_not] at hx'
    exact hx (by simp [hβ, hx'.1, hx'.2])
  refine ⟨contMDiff_const.sub ((contMDiff_const.sub hβ₁.contMDiff).mul
      (contMDiff_const.sub hβ₂.contMDiff)), fun x ↦ ?_, ?_,
    (hβ₁.hasCompactSupport.union hβ₂.hasCompactSupport).of_isClosed_subset
      (isClosed_tsupport _) hsupp,
    hsupp.trans (union_subset hβ₁.tsupport_subset hβ₂.tsupport_subset), fun x v ↦ ?_⟩
  · obtain ⟨a₁, b₁⟩ := hβ₁.mem_Icc x
    obtain ⟨a₂, b₂⟩ := hβ₂.mem_Icc x
    constructor <;> simp only [hβ] <;> nlinarith
  · rw [nhdsSet_union, eventually_sup]
    exact ⟨hβ₁.eventually_eq_one.mono fun x hx ↦ by simp [hβ, hx],
      hβ₂.eventually_eq_one.mono fun x hx ↦ by simp [hβ, hx]⟩
  · obtain ⟨a₁, b₁⟩ := hβ₁.mem_Icc x
    obtain ⟨a₂, b₂⟩ := hβ₂.mem_Icc x
    -- The norm of a differential of a real function is the absolute value of `mvfderiv`.
    have hn : ∀ f : M → ℝ, ‖mfderiv I 𝓘(ℝ) f x v‖ = |mvfderiv I f x v| := fun f ↦ by
      simp [norm_tangentSpace_vectorSpace, mvfderiv]
    have hD₁ : MDifferentiableAt I 𝓘(ℝ) β₁ x := hβ₁.contMDiff.mdifferentiableAt (by simp)
    have hD₂ : MDifferentiableAt I 𝓘(ℝ) β₂ x := hβ₂.contMDiff.mdifferentiableAt (by simp)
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
          exact add_le_add (hβ₁.abs_mul_norm_mfderiv_le x v) (hβ₂.abs_mul_norm_mfderiv_le x v)

end IsSmallCutoff

end SymplecticGeometry

open SymplecticGeometry

variable [T2Space M]

/-- Let `h : M → ℝ` and `K` be a compact subset of a Hausdorff manifold with a Riemannian metric
on its tangent spaces. Suppose that every compact `K' ⊆ K` inside the source of some chart has, for
every `ε > 0` and every open `W ⊇ K'`, a cut-off for `K'` inside `W` whose differential is at most
`ε` against `h` (`SymplecticGeometry.IsSmallCutoff`). Then `K` itself has such cut-offs, for every
`ε > 0` and every open `W ⊇ K`. -/
theorem IsCompact.exists_cutoff_of_forall_subset_chart_source {h : M → ℝ} {K : Set M}
    (hK : IsCompact K)
    (hloc : ∀ K' ⊆ K, IsCompact K' → (∃ p, K' ⊆ (chartAt H p).source) →
      ∀ ε > 0, ∀ W : Set M, IsOpen W → K' ⊆ W → ∃ β, IsSmallCutoff I h K' W ε β)
    {ε : ℝ} (hε : 0 < ε) {W : Set M} (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ β, IsSmallCutoff I h K W ε β := by
  classical
  -- Finitely many chart sources cover `K`; split `K` into compact pieces inside them.
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun p : K ↦ (chartAt H (p : M)).source)
    (fun p ↦ (chartAt H (p : M)).open_source)
    (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, mem_chart_source H x⟩)
  obtain ⟨L, hLc, hLs, hKL⟩ := hK.finite_compact_cover t (fun p : K ↦ (chartAt H (p : M)).source)
    (fun p _ ↦ (chartAt H (p : M)).open_source) ht
  -- For a finite union of pieces, cut-offs with bound `δ` per piece give the bound `#s * δ`.
  have key : ∀ (s : Finset K), s ⊆ t → ∀ δ > 0,
      ∃ β, IsSmallCutoff I h (⋃ i ∈ s, L i) W (s.card * δ) β := by
    intro s hs δ hδ
    induction s using Finset.induction_on with
    | empty => exact ⟨0, (IsSmallCutoff.zero le_rfl).mono (by simp) subset_rfl (by simp)⟩
    | insert i s hi ih =>
      have hiK : L i ⊆ K := hKL ▸ subset_biUnion_of_mem (u := L) (hs (Finset.mem_insert_self _ _))
      obtain ⟨β₁, hβ₁⟩ := hloc (L i) hiK (hLc i) ⟨i, hLs i⟩ δ hδ W hW (hiK.trans hKW)
      obtain ⟨β₂, hβ₂⟩ := ih ((Finset.subset_insert _ _).trans hs)
      refine ⟨_, (hβ₁.union hβ₂).mono (by rw [Finset.set_biUnion_insert]) subset_rfl ?_⟩
      rw [Finset.card_insert_of_notMem hi]
      push_cast
      linarith
  obtain ⟨β, hβ⟩ := key t subset_rfl (ε / (t.card + 1)) (by positivity)
  refine ⟨β, hβ.mono hKL.le subset_rfl ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

/-! ### The cut-off inside one chart -/

/-- Let `K` be a compact subset of the source of one chart of a Hausdorff boundaryless manifold,
modelled on a finite-dimensional real normed space, with a continuous Riemannian metric on its
tangent spaces. Let `h : M → ℝ` be `C¹` on an open `U ⊇ K`, with `h` zero on `K`. Then for every
`ε > 0` and every open `W ⊇ K` there is a cut-off for `K` inside `W` whose differential is at most
`ε` against `h` (`SymplecticGeometry.IsSmallCutoff`). -/
theorem IsCompact.exists_cutoff_of_subset_chart_source [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {h : M → ℝ} {K U : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hh : ContMDiffOn I 𝓘(ℝ) 1 h U) (h0 : ∀ x ∈ K, h x = 0) {p : M}
    (hKp : K ⊆ (chartAt H p).source) {ε : ℝ} (hε : 0 < ε) {W : Set M} (hW : IsOpen W)
    (hKW : K ⊆ W) :
    ∃ β, IsSmallCutoff I h K W ε β := by
  -- The chart at `p`, as a partial diffeomorphism onto its (open) target.
  set ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞ := TauCeti.extChartPartialDiffeomorph I ∞ p
  have hl : ∀ x ∈ ψ.source, ψ.symm (ψ x) = x := fun x hx ↦ ψ.left_inv hx
  have hψc : ContinuousOn ψ ψ.source := ψ.toOpenPartialHomeomorph.continuousOn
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
  -- `h` read in the chart is `C¹` on `O`, and vanishes on `Kt`.
  have hD : ContDiffOn ℝ 1 (h ∘ ψ.symm) O :=
    (ψ.contDiffOn_comp_symm (by simp) hh).mono fun z hz ↦ ⟨hOt hz, (hsymmO z hz).1.1⟩
  have hD0 : ∀ z ∈ Kt ∩ O, (h ∘ ψ.symm) z = 0 := by
    rintro _ ⟨⟨x, hx, rfl⟩, -⟩
    rw [Function.comp_apply, hl x (hKs hx), h0 x hx]
  -- `|h| ≤ A d` near `Kt`, `d` the distance to `Kt`, on a closed thickening `T` of `Kt` in `O`.
  obtain ⟨A, hA⟩ := hKt.exists_eventually_norm_le_mul_infDist subset_rfl hO hKO hD hD0
  obtain ⟨V, hVo, hKV, hVA⟩ := mem_nhdsSet_iff_exists.1 hA
  obtain ⟨r, hr, hrV⟩ := hKt.exists_cthickening_subset_open (hVo.inter hO) (subset_inter hKV hKO)
  set T := Metric.cthickening r Kt
  have hT : IsCompact T := hKt.cthickening
  have hTO : T ⊆ O := hrV.trans inter_subset_right
  obtain ⟨C, hC0, hC⟩ := ψ.exists_norm_mfderiv_indicator_comp_le (by simp) hT (hTO.trans hOt)
  -- The Euclidean cut-off around `Kt` with `d * ‖db‖ ≤ η`, supported in `T`.
  set A' := max A 0
  set η := ε / ((A' + 1) * (C + 1))
  obtain ⟨b, hb, hb01, ⟨δ, hδ, hb1⟩, hbT, hbd⟩ :=
    SymplecticGeometry.exists_contDiff_cutoff_infDist_mul_norm_fderiv_le Kt hr
      (by positivity : 0 < η)
  have hbc : IsCompact (tsupport b) := hT.of_isClosed_subset (isClosed_tsupport b) hbT
  have hbψ : tsupport b ⊆ ψ.symm.source := hbT.trans (hTO.trans hOt)
  have hbW : ψ.symm '' tsupport b ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hsymmO z (hTO (hbT hz))).1.2
  -- `|h| * ‖db‖ ≤ A' η`, at most `ε / (C + 1)`.
  have key (y : E) : |h (ψ.symm y)| * ‖fderiv ℝ b y‖ ≤ ε / (C + 1) := by
    by_cases hy : y ∈ tsupport b
    · have hy' : |h (ψ.symm y)| ≤ A' * Metric.infDist y Kt := by
        have : ‖(h ∘ ψ.symm) y‖ ≤ A * Metric.infDist y Kt := hVA (hrV (hbT hy)).1
        rw [Function.comp_apply, Real.norm_eq_abs] at this
        exact this.trans (by gcongr; exacts [Metric.infDist_nonneg, le_max_left A 0])
      calc |h (ψ.symm y)| * ‖fderiv ℝ b y‖
          ≤ A' * Metric.infDist y Kt * ‖fderiv ℝ b y‖ := by gcongr
        _ = A' * (Metric.infDist y Kt * ‖fderiv ℝ b y‖) := by ring
        _ ≤ A' * η := by gcongr; exact hbd y
        _ = A' / (A' + 1) * (ε / (C + 1)) := by
            simp only [η]
            field_simp
        _ ≤ ε / (C + 1) := mul_le_of_le_one_left (by positivity)
            ((div_le_one (by positivity)).2 (by linarith))
    · rw [fderiv_of_notMem_tsupport ℝ hy, norm_zero, mul_zero]
      positivity
  -- The cut-off read on `M`: `b ∘ ψ` on the source of `ψ`, and `0` off it.
  set β := ψ.source.indicator (b ∘ ψ)
  have hβ : ContMDiff I 𝓘(ℝ) ∞ β := ψ.symm.contMDiff_indicator_comp_symm hb.contMDiff hbc hbψ
  have hβs : tsupport β ⊆ ψ.symm '' tsupport b :=
    ψ.symm.tsupport_indicator_comp_symm_subset hbc hbψ
  obtain ⟨hz, hd⟩ := hC b (hb.differentiable (by simp)) hbT
  refine ⟨β, hβ, fun x ↦ ?_, ?_, ψ.symm.hasCompactSupport_indicator_comp_symm hbc hbψ,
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
    calc |h (ψ.symm y)| * ‖mfderiv I 𝓘(ℝ) β (ψ.symm y) v‖
        ≤ |h (ψ.symm y)| * (C * ‖fderiv ℝ b y‖ * ‖v‖) := by gcongr; exact hd y hy v
      _ = C * (|h (ψ.symm y)| * ‖fderiv ℝ b y‖) * ‖v‖ := by ring
      _ ≤ C * (ε / (C + 1)) * ‖v‖ := by gcongr; exact key y
      _ ≤ ε * ‖v‖ := by
          gcongr
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          nlinarith

/-! ### The cut-off near a compact set -/

/-- Let `K` be a compact subset of a Hausdorff boundaryless manifold, modelled on a
finite-dimensional real normed space, with a continuous Riemannian metric on its tangent spaces.
Let `h : M → ℝ` be `C¹` on an open `U ⊇ K`, with `h` zero on `K`. Then for every `ε > 0` and every
open `W ⊇ K` there is a cut-off for `K` inside `W` whose differential is at most `ε` against `h`
(`SymplecticGeometry.IsSmallCutoff`). -/
theorem IsCompact.exists_cutoff_of_forall_eq_zero [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {h : M → ℝ} {K U : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hh : ContMDiffOn I 𝓘(ℝ) 1 h U) (h0 : ∀ x ∈ K, h x = 0) {ε : ℝ} (hε : 0 < ε) {W : Set M}
    (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ β, IsSmallCutoff I h K W ε β :=
  hK.exists_cutoff_of_forall_subset_chart_source
    (fun _ hK'K hK' ⟨_, hK'p⟩ _ hε' _ hW' hK'W ↦
      hK'.exists_cutoff_of_subset_chart_source hU (hK'K.trans hKU) hh
        (fun x hx ↦ h0 x (hK'K hx)) hK'p hε' hW' hK'W)
    hε hW hKW

/-- Let `K` be a compact subset of a Hausdorff boundaryless manifold, modelled on a
finite-dimensional real normed space, with a continuous Riemannian metric on its tangent spaces.
Let `h : M → ℝ` be `C²` on an open `U ⊇ K`, with `h` and its differential zero on `K`. Then for
every `ε > 0` and every open `W ⊇ K` there is a cut-off for `K` inside `W` whose differential is
at most `ε` against `h` (`SymplecticGeometry.IsSmallCutoff`). The hypothesis on the differential
is not needed: this is a special case of `IsCompact.exists_cutoff_of_forall_eq_zero`. -/
theorem IsCompact.exists_cutoff_of_mfderiv_eq_zero [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {h : M → ℝ} {K U : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hh : ContMDiffOn I 𝓘(ℝ) 2 h U) (h0 : ∀ x ∈ K, h x = 0)
    (_h1 : ∀ x ∈ K, mfderiv I 𝓘(ℝ) h x = 0) {ε : ℝ} (hε : 0 < ε) {W : Set M} (hW : IsOpen W)
    (hKW : K ⊆ W) :
    ∃ β, IsSmallCutoff I h K W ε β :=
  hK.exists_cutoff_of_forall_eq_zero hU hKU (hh.of_le (by norm_num)) h0 hε hW hKW
