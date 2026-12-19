/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.TangentCone.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Geometry.Manifold.Measure
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Measure.Differentiable
import TauCeti.Geometry.Manifold.Sard.Transversality.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Parametric transversality for a family defined on an open set

Let `M`, `S`, `N` and `Z` be manifolds without boundary over finite-dimensional models, with `M`
Lindelöf, and `g : Z → N` a `C^n` map that is a topological embedding. Let `F : M × S → N` be
`C^n` on an open set `W ⊆ M × S`, and transverse to `g` at the points of `W`.
If `n > dim M + dim Z - dim N` and `n ≥ 1`, then the parameters `s` whose slice `F (·, s)` fails
to be transverse to `g` at some point `x` with `(x, s) ∈ W` form a null set of `S`.

When `M = V` and `S = Λ` are finite-dimensional real normed spaces and `ν` is an additive Haar
measure on `Λ`, this says that for `ν`-almost every parameter `l` the slice `F (·, l)` is
transverse to `g` at the points of `W`, and so its derivative together with the tangent space of
`range g` (the span of its tangent cone `TauCeti.mtangentConeAt`) spans the tangent space of `N`
wherever the slice meets `range g`.

## Main results

* `ContMDiffOn.isNullSet_setOfPred_exists_not_transverse`: the parameters whose slice is not
  transverse to `g` at some point of `W` form a null set.
* `ContMDiffOn.ae_sup_range_mfderiv_eq_top`: for a family on an open set of `V × Λ`, for almost
  every parameter, the slice is transverse to `g` at the points of `W`.
* `ContMDiffOn.ae_range_mfderiv_sup_span_mtangentConeAt_eq_top`: for almost every parameter, the
  derivative of the slice and the span of the tangent cone of `range g` span the tangent space.

The first is a local form of Tau Ceti's parametric transversality theorem
`ContMDiff.isNullSet_setOf_exists_not_transverse`, for a family defined only on an open set; the
others are manifold forms of Tau Ceti's flat theorem
`TauCeti.ae_range_fderiv_comp_inl_sup_span_tangentConeAt_eq_top`.

## Proof

Nullity is local (`TauCeti.isNullSet_iff_forall_exists_nhds`), so it suffices to treat the
parameters in a chart domain `C` of `S`, which is second countable, as Tau Ceti's proof of
`ContMDiff.isNullSet_setOf_exists_not_transverse` does. Since `M` and `C` are second countable,
the part of `W` over `C` is a countable union of products `U ×ˢ P` of open sets with `P ⊆ C`
Lindelöf, so it suffices to treat one such product. There, restrict `F` to the product of the
open submanifolds `U` and `P`; the restriction is `C^n`, and since the inclusion of that product
is a local diffeomorphism (`TauCeti.isLocalDiffeomorph_subtype_val`,
`IsLocalDiffeomorph.prodMap`) its derivatives have the same ranges as those of `F`
(`IsLocalDiffeomorphAt.range_mfderiv_comp`), so Tau Ceti's
`ContMDiff.isNullSet_setOf_exists_not_transverse` shows that the bad parameters form a null set of
`P`. Its image in `S` is null (`TauCeti.IsNullSet.image_of_mdifferentiableOn`). On `Λ`, a null set
is `ν`-null (`TauCeti.isNullSet_modelWithCornersSelf_iff`). Finally the range of the derivative of
`g` lies in the span of the tangent cone of its range
(`HasMFDerivAt.range_le_span_mtangentConeAt_range`).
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

section Manifold

variable {EM HM M ES HS S EN HN N EZ HZ Z : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [TopologicalSpace HZ]
  {IM : ModelWithCorners ℝ EM HM} {IS : ModelWithCorners ℝ ES HS}
  {IN : ModelWithCorners ℝ EN HN} {IZ : ModelWithCorners ℝ EZ HZ}
  [TopologicalSpace M] [ChartedSpace HM M] [TopologicalSpace S] [ChartedSpace HS S]
  [TopologicalSpace N] [ChartedSpace HN N] [TopologicalSpace Z] [ChartedSpace HZ Z]
  [IM.Boundaryless] [IS.Boundaryless] [IN.Boundaryless] [IZ.Boundaryless]
  [FiniteDimensional ℝ EM] [FiniteDimensional ℝ ES] [FiniteDimensional ℝ EN]
  [FiniteDimensional ℝ EZ]
  {n : ℕ∞ω} [IsManifold IM n M] [IsManifold IS n S] [IsManifold IN n N] [IsManifold IZ n Z]
  [LindelofSpace M] [MeasurableSpace ES] [BorelSpace ES]
  {F : M × S → N} {g : Z → N}

/-- The case of `ContMDiffOn.isNullSet_setOfPred_exists_not_transverse` where `W` is a product
`U ×ˢ P` of open sets, with `P` Lindelöf. -/
private theorem isNullSet_setOfPred_exists_not_transverse_of_prod {U : Set M} {P : Set S}
    (hU : IsOpen U) (hP : IsOpen P) (hPL : IsLindelof P)
    (hF : ContMDiffOn (IM.prod IS) IN n F (U ×ˢ P))
    (hg : ContMDiff IZ IN n g) (hgi : IsEmbedding g)
    (hk : ((finrank ℝ EM + finrank ℝ EZ - finrank ℝ EN + 1 : ℕ) : ℕ∞ω) ≤ n)
    (htrans : ∀ x ∈ U, ∀ s ∈ P, ∀ z, F (x, s) = g z →
      (mfderiv (IM.prod IS) IN F (x, s)).range ⊔
        (((tangentSpaceCast IN (g z) (F (x, s))).toContinuousLinearMap).comp
          (mfderiv IZ IN g z)).range = ⊤) :
    IsNullSet IS {s | ∃ x z, (x, s) ∈ U ×ˢ P ∧ F (x, s) = g z ∧
      (mfderiv IM IN (fun x ↦ F (x, s)) x).range ⊔
        (((tangentSpaceCast IN (g z) (F (x, s))).toContinuousLinearMap).comp
          (mfderiv IZ IN g z)).range ≠ ⊤} := by
  have hn : 1 ≤ n := le_trans (by exact_mod_cast Nat.le_add_left 1 _) hk
  have := IsManifold.of_le (I := IM) (M := M) hn
  have := IsManifold.of_le (I := IS) (M := S) hn
  -- `M` is second countable, so its open subset `U` is Lindelöf.
  have := IM.secondCountableTopology
  have := ChartedSpace.secondCountable_of_lindelof HM M
  have := isLindelof_iff_lindelofSpace.1 hPL
  let U' : Opens M := ⟨U, hU⟩
  let P' : Opens S := ⟨P, hP⟩
  -- The restriction of `F` to the product of the open submanifolds `U` and `P`, which is
  -- `F ∘ Prod.map Subtype.val Subtype.val` by definition. It is `C^n`, and since that product map
  -- is a local diffeomorphism, the ranges of its derivatives are those of `F`.
  let F' : U' × P' → N := fun p ↦ F (p.1, p.2)
  have hF' : ContMDiff (IM.prod IS) IN n F' :=
    hF.comp_contMDiff (contMDiff_subtypeVal.prodMap contMDiff_subtypeVal) fun p ↦
      ⟨p.1.property, p.2.property⟩
  have hrange (p : U' × P') : (mfderiv (IM.prod IS) IN F' p).range =
      (mfderiv (IM.prod IS) IN F (Prod.map Subtype.val Subtype.val p)).range :=
    ((isLocalDiffeomorph_subtype_val (n := 1)).prodMap isLocalDiffeomorph_subtype_val
      p).range_mfderiv_comp (g := F) one_ne_zero
  have hnull := hF'.isNullSet_setOf_exists_not_transverse hg hgi hk fun p hp ↦ by
    rw [hrange]; exact htrans _ p.1.1.property _ p.1.2.property _ hp
  -- Its image in `S` contains the bad parameters.
  refine (hnull.image_of_mdifferentiableOn le_rfl
    (contMDiff_subtypeVal.mdifferentiable one_ne_zero).mdifferentiableOn).mono ?_
  rintro s ⟨x, z, ⟨hxU, hsP⟩, hz, hne⟩
  refine ⟨⟨s, hsP⟩, ⟨(⟨x, hxU⟩, z), hz, ?_⟩, rfl⟩
  -- The slice of the restriction is the restriction of the slice.
  have hs : (fun y : U' ↦ F' (y, ⟨s, hsP⟩)) = (fun x ↦ F (x, s)) ∘ Subtype.val := rfl
  have hsr : (mfderiv IM IN (fun y : U' ↦ F' (y, ⟨s, hsP⟩)) ⟨x, hxU⟩).range =
      (mfderiv IM IN (fun x ↦ F (x, s)) x).range := by
    rw [hs]
    exact range_mfderiv_comp_subtype_val _
  simpa only [hsr] using hne

/-- **Parametric transversality for a family on an open set.** Let `M`, `S`, `N` and `Z` be
manifolds without boundary over finite-dimensional models, with `M` Lindelöf, and `g : Z → N` a
`C^n` map that is a topological embedding. Let `F : M × S → N` be `C^n` on an open set
`W ⊆ M × S`, where `n > dim M + dim Z - dim N` and `n ≥ 1`, and suppose that at each point
`p ∈ W` with `F p = g z` the ranges of the derivatives of `F` at `p` and of `g` at `z` span the
tangent space. Then the parameters `s` for which there are `x` with `(x, s) ∈ W` and `z` with
`F (x, s) = g z` at which the ranges of the derivatives of `F (·, s)` at `x` and of `g` at `z`
do not span the tangent space form a null set of `S`. -/
theorem ContMDiffOn.isNullSet_setOfPred_exists_not_transverse {W : Set (M × S)} (hW : IsOpen W)
    (hF : ContMDiffOn (IM.prod IS) IN n F W) (hg : ContMDiff IZ IN n g) (hgi : IsEmbedding g)
    (hk : ((finrank ℝ EM + finrank ℝ EZ - finrank ℝ EN + 1 : ℕ) : ℕ∞ω) ≤ n)
    (htrans : ∀ p ∈ W, ∀ z, F p = g z →
      (mfderiv (IM.prod IS) IN F p).range ⊔
        (((tangentSpaceCast IN (g z) (F p)).toContinuousLinearMap).comp
          (mfderiv IZ IN g z)).range = ⊤) :
    IsNullSet IS {s | ∃ x z, (x, s) ∈ W ∧ F (x, s) = g z ∧
      (mfderiv IM IN (fun x ↦ F (x, s)) x).range ⊔
        (((tangentSpaceCast IN (g z) (F (x, s))).toContinuousLinearMap).comp
          (mfderiv IZ IN g z)).range ≠ ⊤} := by
  have := IS.secondCountableTopology
  -- Nullity is local, so it suffices to look at the parameters in a chart domain `C` of `S`,
  -- which is second countable.
  rw [isNullSet_iff_forall_exists_nhds]
  rintro s₀ -
  let C := (chartAt HS s₀).source
  refine ⟨C, chart_source_mem_nhds HS s₀, ?_⟩
  have : SecondCountableTopology C := (chartAt HS s₀).secondCountableTopology_source
  have := IM.secondCountableTopology
  have := ChartedSpace.secondCountable_of_lindelof HM M
  -- The products of a basic open set of `M` and the image of a basic open set of `C` that are
  -- contained in `W`, countably many, cover the part of `W` over `C`.
  have hb := (isBasis_countableBasis M).prod (isBasis_countableBasis C)
  let T : Set (Set M × Set C) :=
    {q | q ∈ countableBasis M ×ˢ countableBasis C ∧ q.1 ×ˢ ((↑) '' q.2) ⊆ W}
  have hT : T.Countable :=
    ((countable_countableBasis M).prod (countable_countableBasis C)).mono fun _ h ↦ h.1
  refine (IsNullSet.biUnion hT fun q hq ↦ isNullSet_setOfPred_exists_not_transverse_of_prod
    (isOpen_of_mem_countableBasis hq.1.1)
    ((chartAt HS s₀).open_source.isOpenMap_subtypeVal _ (isOpen_of_mem_countableBasis hq.1.2))
    ((HereditarilyLindelofSpace.isLindelof _).image continuous_subtypeVal)
    (hF.mono hq.2) hg hgi hk fun x hx s hs z hz ↦ htrans _ (hq.2 ⟨hx, hs⟩) z hz).mono ?_
  rintro s ⟨⟨x, z, hxW, hz, hne⟩, hsC⟩
  have hW' : IsOpen (Prod.map id Subtype.val ⁻¹' W : Set (M × C)) :=
    hW.preimage (continuous_id.prodMap continuous_subtypeVal)
  obtain ⟨_, ⟨u, hu, p, hp, rfl⟩, hxs, hsub⟩ :=
    hb.exists_subset_of_mem_open (a := (x, ⟨s, hsC⟩)) hxW hW'
  refine mem_biUnion (x := (u, p)) ⟨⟨hu, hp⟩, ?_⟩ ⟨x, z, ⟨hxs.1, ⟨s, hsC⟩, hxs.2, rfl⟩, hz, hne⟩
  rintro ⟨y, _⟩ ⟨hy, t, ht, rfl⟩
  exact hsub (a := (y, t)) ⟨hy, ht⟩

end Manifold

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
  have hnull := (isNullSet_modelWithCornersSelf_iff ν).1
    (hF.isNullSet_setOfPred_exists_not_transverse hW hg hgi hk htrans)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with l hl v hvW z hz
  by_contra hne
  exact hl ⟨v, z, hvW, hz, hne⟩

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
