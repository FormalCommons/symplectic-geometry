/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.TangentCone.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Measure.Differentiable
import TauCeti.Geometry.Manifold.Sard.Transversality.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Parametric transversality for a family defined on an open set

Let `M` and `Z` be manifolds without boundary over finite-dimensional models, `g : Z → M` a `C^n`
map that is a topological embedding, and `V`, `Λ` finite-dimensional real normed spaces, with an
additive Haar measure `ν` on `Λ`. Let `F : V × Λ → M` be `C^n` on an open set `W ⊆ V × Λ`, and
transverse to `g` at the points of `W`. If `n > dim V + dim Z - dim M` and `n ≥ 1`, then for
`ν`-almost every parameter `l` the slice `F (·, l)` is transverse to `g` at the points of `W`, and
so its derivative together with the tangent space of `range g` (the span of its tangent cone
`TauCeti.mtangentConeAt`) spans the tangent space of `M` wherever the slice meets `range g`.

## Main results

* `ContMDiffOn.ae_sup_range_mfderiv_eq_top`: for almost every parameter, the slice is transverse
  to `g` at the points of `W`.
* `ContMDiffOn.ae_range_mfderiv_sup_span_mtangentConeAt_eq_top`: for almost every parameter, the
  derivative of the slice and the span of the tangent cone of `range g` span the tangent space.

This is a manifold form of Tau Ceti's flat theorem
`TauCeti.ae_range_fderiv_comp_inl_sup_span_tangentConeAt_eq_top`, and a local, measure-theoretic
form of Tau Ceti's parametric transversality theorem
`ContMDiff.isNullSet_setOf_exists_not_transverse`.

## Proof

The open set `W` is a countable union of products `U ×ˢ P` of open sets, so it suffices to treat
one such product. There, restrict `F` to the product of the open submanifolds `U` and `P`; the
restriction is `C^n` and has the same derivatives as `F`, so Tau Ceti's
`ContMDiff.isNullSet_setOf_exists_not_transverse` shows that the bad parameters form a null set of
`P`. Its image in `Λ` is null (`TauCeti.IsNullSet.image_of_mdifferentiableOn`), hence `ν`-null
(`TauCeti.isNullSet_modelWithCornersSelf_iff`). Finally the range of the derivative of `g` lies in
the span of the tangent cone of its range (`HasMFDerivAt.range_le_span_mtangentConeAt_range`).
The application of `ContMDiff.isNullSet_setOf_exists_not_transverse` and the step from the range
of the derivative of `g` to the span of the tangent cone follow the proof of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.isNullSet_setOf_not_isMorseSmaleMap`
(`Geometry/Manifold/Morse/Stable/Continuation/Generic.lean`); the reduction to countably many
pieces follows that of `TauCeti.ae_range_fderiv_comp_inl_sup_span_tangentConeAt_eq_top`.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Theorem 6.35 (the parametric
  transversality theorem).
-/

public section

open Function MeasureTheory Module Set Topology TopologicalSpace TauCeti TauCeti.Manifold
open scoped Manifold ContDiff

variable {V Λ E H M EZ HZ Z : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [MeasurableSpace Λ] [BorelSpace Λ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [FiniteDimensional ℝ EZ]
  [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ} [IZ.Boundaryless]
  [TopologicalSpace Z] [ChartedSpace HZ Z]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold IZ n Z]
  {F : V × Λ → M} {g : Z → M}

/-- The case of `ContMDiffOn.ae_sup_range_mfderiv_eq_top` where `W` is a product `U ×ˢ P` of open
sets. -/
private theorem ae_sup_range_mfderiv_eq_top_of_prod (ν : Measure Λ) [ν.IsAddHaarMeasure]
    {U : Set V} {P : Set Λ} (hU : IsOpen U) (hP : IsOpen P)
    (hF : ContMDiffOn (𝓘(ℝ, V).prod 𝓘(ℝ, Λ)) I n F (U ×ˢ P)) (hg : ContMDiff IZ I n g)
    (hgi : IsEmbedding g)
    (hk : ((finrank ℝ V + finrank ℝ EZ - finrank ℝ E + 1 : ℕ) : ℕ∞ω) ≤ n)
    (htrans : ∀ v ∈ U, ∀ l ∈ P, ∀ z, F (v, l) = g z →
      (mfderiv (𝓘(ℝ, V).prod 𝓘(ℝ, Λ)) I F (v, l)).range ⊔
        (((tangentSpaceCast I (g z) (F (v, l))).toContinuousLinearMap).comp
          (mfderiv IZ I g z)).range = ⊤) :
    ∀ᵐ l ∂ν, l ∈ P → ∀ v ∈ U, ∀ z, F (v, l) = g z →
      (mfderiv 𝓘(ℝ, V) I (fun v ↦ F (v, l)) v).range ⊔
        (((tangentSpaceCast I (g z) (F (v, l))).toContinuousLinearMap).comp
          (mfderiv IZ I g z)).range = ⊤ := by
  have hn : (n : ℕ∞ω) ≠ 0 := ne_of_gt (lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos _) hk)
  let U' : Opens V := ⟨U, hU⟩
  let P' : Opens Λ := ⟨P, hP⟩
  -- The restriction of `F` to the product of the open submanifolds `U` and `P`.
  let F' : U' × P' → M := fun p ↦ F (p.1, p.2)
  have hval : ContMDiff (𝓘(ℝ, V).prod 𝓘(ℝ, Λ)) (𝓘(ℝ, V).prod 𝓘(ℝ, Λ)) n
      (Prod.map Subtype.val Subtype.val : U' × P' → V × Λ) :=
    contMDiff_subtypeVal.prodMap contMDiff_subtypeVal
  have hFat (p : U' × P') :
      ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, Λ)) I n F (Prod.map Subtype.val Subtype.val p) :=
    hF.contMDiffAt (prod_mem_nhds (hU.mem_nhds p.1.property) (hP.mem_nhds p.2.property))
  have hF' : ContMDiff (𝓘(ℝ, V).prod 𝓘(ℝ, Λ)) I n F' := fun p ↦ (hFat p).comp p (hval p)
  -- The restriction has the derivatives of `F`.
  have hd (p : U' × P') (w : TangentSpace (𝓘(ℝ, V).prod 𝓘(ℝ, Λ)) p) :
      mfderiv (𝓘(ℝ, V).prod 𝓘(ℝ, Λ)) I F' p w =
        mfderiv (𝓘(ℝ, V).prod 𝓘(ℝ, Λ)) I F (Prod.map Subtype.val Subtype.val p) w := by
    have h := mfderiv_comp p ((hFat p).mdifferentiableAt hn) ((hval p).mdifferentiableAt hn)
    have hw : mfderiv (𝓘(ℝ, V).prod 𝓘(ℝ, Λ)) (𝓘(ℝ, V).prod 𝓘(ℝ, Λ))
        (Prod.map Subtype.val Subtype.val : U' × P' → V × Λ) p w = w := by
      rw [mfderiv_prodMap (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero)
        (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero)]
      exact Prod.ext (mfderiv_subtype_val_apply _ _) (mfderiv_subtype_val_apply _ _)
    exact (DFunLike.congr_fun h w).trans (congrArg _ hw)
  have hrange (p : U' × P') : (mfderiv (𝓘(ℝ, V).prod 𝓘(ℝ, Λ)) I F' p).range =
      (mfderiv (𝓘(ℝ, V).prod 𝓘(ℝ, Λ)) I F (Prod.map Subtype.val Subtype.val p)).range := by
    ext w
    exact exists_congr fun u ↦ Iff.of_eq (congrArg (· = w) (hd p u))
  have hnull := hF'.isNullSet_setOf_exists_not_transverse hg hgi hk fun p hp ↦ by
    rw [hrange]; exact htrans _ p.1.1.property _ p.1.2.property _ hp
  -- The bad parameters form a `ν`-null set of `Λ`.
  have hnull' := (isNullSet_modelWithCornersSelf_iff ν).1
    (hnull.image_of_mdifferentiableOn le_rfl
      (contMDiff_subtypeVal.mdifferentiable one_ne_zero).mdifferentiableOn)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull'] with l hl hlP v hvU z hz
  by_contra hne
  refine hl ⟨⟨l, hlP⟩, ⟨(⟨v, hvU⟩, z), hz, ?_⟩, rfl⟩
  -- The slice of the restriction is the restriction of the slice.
  have hs : (fun x : U' ↦ F' (x, ⟨l, hlP⟩)) = (fun v ↦ F (v, l)) ∘ Subtype.val := rfl
  have hsr : (mfderiv 𝓘(ℝ, V) I (fun x : U' ↦ F' (x, ⟨l, hlP⟩)) ⟨v, hvU⟩).range =
      (mfderiv 𝓘(ℝ, V) I (fun v ↦ F (v, l)) v).range := by
    rw [hs]
    exact range_mfderiv_comp_subtype_val _
  simpa only [hsr] using hne

/-- **Parametric transversality for a family on an open set, measure form.** Let `M` and `Z` be
manifolds without boundary over finite-dimensional models, `g : Z → M` a `C^n` map that is a
topological embedding, `V` and `Λ` finite-dimensional real normed spaces, and `ν` an additive Haar
measure on `Λ`. Let `F : V × Λ → M` be `C^n` on an open set `W ⊆ V × Λ`, where
`n > dim V + dim Z - dim M` and `n ≥ 1`, and suppose that at each point `p ∈ W` with `F p = g z`
the ranges of the derivatives of `F` at `p` and of `g` at `z` span the tangent space. Then for
`ν`-almost every `l`, at each `v` with `(v, l) ∈ W` and `F (v, l) = g z`, the ranges of the
derivatives of `F (·, l)` at `v` and of `g` at `z` span the tangent space. -/
theorem ContMDiffOn.ae_sup_range_mfderiv_eq_top (ν : Measure Λ) [ν.IsAddHaarMeasure]
    {W : Set (V × Λ)} (hW : IsOpen W) (hF : ContMDiffOn (𝓘(ℝ, V).prod 𝓘(ℝ, Λ)) I n F W)
    (hg : ContMDiff IZ I n g) (hgi : IsEmbedding g)
    (hk : ((finrank ℝ V + finrank ℝ EZ - finrank ℝ E + 1 : ℕ) : ℕ∞ω) ≤ n)
    (htrans : ∀ p ∈ W, ∀ z, F p = g z →
      (mfderiv (𝓘(ℝ, V).prod 𝓘(ℝ, Λ)) I F p).range ⊔
        (((tangentSpaceCast I (g z) (F p)).toContinuousLinearMap).comp
          (mfderiv IZ I g z)).range = ⊤) :
    ∀ᵐ l ∂ν, ∀ v, (v, l) ∈ W → ∀ z, F (v, l) = g z →
      (mfderiv 𝓘(ℝ, V) I (fun v ↦ F (v, l)) v).range ⊔
        (((tangentSpaceCast I (g z) (F (v, l))).toContinuousLinearMap).comp
          (mfderiv IZ I g z)).range = ⊤ := by
  -- The products of basic open sets contained in `W`, countably many, cover `W`.
  have hb := (isBasis_countableBasis V).prod (isBasis_countableBasis Λ)
  let T : Set (Set V × Set Λ) :=
    {q | q ∈ countableBasis V ×ˢ countableBasis Λ ∧ q.1 ×ˢ q.2 ⊆ W}
  have hT : T.Countable :=
    ((countable_countableBasis V).prod (countable_countableBasis Λ)).mono fun _ h ↦ h.1
  filter_upwards [(ae_ball_iff hT).2 fun q hq ↦ ae_sup_range_mfderiv_eq_top_of_prod ν
    (isOpen_of_mem_countableBasis hq.1.1) (isOpen_of_mem_countableBasis hq.1.2)
    (hF.mono hq.2) hg hgi hk fun v hv l hl z hz ↦ htrans _ (hq.2 ⟨hv, hl⟩) z hz]
    with l hl v hvW z hz
  obtain ⟨_, ⟨u, hu, p, hp, rfl⟩, hvl, hsub⟩ := hb.exists_subset_of_mem_open hvW hW
  exact hl (u, p) ⟨⟨hu, hp⟩, hsub⟩ hvl.2 v hvl.1 z hz

/-- **Parametric transversality to an embedded set, measure form.** Let `M` and `Z` be
manifolds without boundary over finite-dimensional models, `g : Z → M` a `C^n` map that is a
topological embedding, `V` and `Λ` finite-dimensional real normed spaces, and `ν` an additive Haar
measure on `Λ`. Let `F : V × Λ → M` be `C^n` on an open set `W ⊆ V × Λ`, where
`n > dim V + dim Z - dim M` and `n ≥ 1`, and suppose that at each point `p ∈ W` with `F p = g z`
the ranges of the derivatives of `F` at `p` and of `g` at `z` span the tangent space. Then for
`ν`-almost every `l`, at each `v` with `(v, l) ∈ W` and `F (v, l) ∈ range g`, the range of the
derivative of `F (·, l)` at `v` and the span of the tangent cone of `range g` span the tangent
space. -/
theorem ContMDiffOn.ae_range_mfderiv_sup_span_mtangentConeAt_eq_top (ν : Measure Λ)
    [ν.IsAddHaarMeasure] {W : Set (V × Λ)} (hW : IsOpen W)
    (hF : ContMDiffOn (𝓘(ℝ, V).prod 𝓘(ℝ, Λ)) I n F W) (hg : ContMDiff IZ I n g)
    (hgi : IsEmbedding g)
    (hk : ((finrank ℝ V + finrank ℝ EZ - finrank ℝ E + 1 : ℕ) : ℕ∞ω) ≤ n)
    (htrans : ∀ p ∈ W, ∀ z, F p = g z →
      (mfderiv (𝓘(ℝ, V).prod 𝓘(ℝ, Λ)) I F p).range ⊔
        (((tangentSpaceCast I (g z) (F p)).toContinuousLinearMap).comp
          (mfderiv IZ I g z)).range = ⊤) :
    ∀ᵐ l ∂ν, ∀ v, (v, l) ∈ W → F (v, l) ∈ range g →
      LinearMap.range ((mfderiv 𝓘(ℝ, V) I (fun v ↦ F (v, l)) v).toLinearMap : V →ₗ[ℝ] E) ⊔
        Submodule.span ℝ (mtangentConeAt (E := E) I (range g) (F (v, l))) = ⊤ := by
  have hn : (n : ℕ∞ω) ≠ 0 := ne_of_gt (lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos _) hk)
  filter_upwards [hF.ae_sup_range_mfderiv_eq_top ν hW hg hgi hk htrans] with l hl v hvW ⟨z, hz⟩
  refine eq_top_iff.2 ((hl v hvW z hz.symm).symm.le.trans (sup_le_sup_left ?_ _))
  -- The range of the derivative of `g` lies in the tangent space of `range g`.
  rintro _ ⟨w, rfl⟩
  have h := ((hg z).mdifferentiableAt hn).hasMFDerivAt.range_le_span_mtangentConeAt_range ⟨w, rfl⟩
  rw [← hz]
  exact h
