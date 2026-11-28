/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Manifold.SmoothIsotopy.Basic
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import TauCeti.Geometry.Manifold.SmoothIsotopy.Diffeotopy
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Flow.Family
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Opens
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.SmoothFamily.Basic
import SymplecticGeometry.Geometry.Manifold.TubularNeighborhood.RelativePoincare
import SymplecticGeometry.Geometry.Symplectic.Moser.Family
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Extend
import TauCeti.Geometry.Symplectic.Manifold.Opens
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Smooth

/-!
# The Moser isotopy along a compact subset of a submanifold

Let `σ₀`, `σ₁` be closed two-forms on a boundaryless manifold `M` with the same pullback to an
embedded submanifold `f : Q → M`, and let `σ_t = σ₀ + t (σ₁ - σ₀)` be the segment between them.
For a compact set `K ⊆ f(Q)` and an open set `V ⊇ K`, this file builds a diffeotopy `Ψ` of `M`,
supported in a compact subset of `V`, with `Ψ_t^* σ_t = σ₀` near `K`, for every `t ∈ [0, 1]` at
once, and with `Ψ_t` fixing `K` pointwise. Given an open set `O` on which `σ₁ = σ₀` and a closed
`L ⊆ O`, `Ψ_t` also fixes every point of an open set `O'` with `L ⊆ O' ⊆ O`. With `Q` compact,
`K = f(Q)`, `V = M` and `O = L = ∅`, it derives the relative Moser theorem fixing a submanifold
from it.

## Main results

* `TauCeti.SmoothEmbedding.exists_diffeotopy_fix_eventually_mpullback_eq`: the diffeotopy near
  a compact subset `K` of the image of an embedded submanifold `f : Q → M`, supported in a given
  open set `V ⊇ K`, assuming `f^* σ₁ = f^* σ₀` and nondegeneracy only at the points of `K`, and
  fixing an open neighbourhood `O'` of a closed set `L` inside an open set where `σ₁ = σ₀`. The
  primitive comes from Tau Ceti's relative Poincaré lemma on a tube around `f(Q)`
  (`TauCeti.SmoothEmbedding.exists_isSmoothForm_relative_primitive`), corrected so that it also
  vanishes on `O'`
  (`TauCeti.SmoothEmbedding.exists_smoothForm_relative_primitive_sub_eq_zero_of_eqOn`),
  and restricted to the intersection `W` of its domain with `V ∪ O'`. On `W`, Moser's argument
  along a family relative to a compact set
  (`TauCeti.SmoothForm.exists_diffeotopy_fix_eventually_mpullback_eq_of_timeDeriv`, in
  `Moser/Family.lean`) runs for the segment `SmoothForm.lineMapFamily` with that primitive
  constant in time; it fixes the points where the primitive vanishes, among them those of `O'`.
  The diffeotopy built on `W` is extended by the identity
  (`TauCeti.Diffeotopy.exists_extend_of_isCompact`); it moves only points of a compact subset of
  `W \ O' ⊆ V`.
* `TauCeti.SmoothEmbedding.exists_smoothIsotopy_fix_mpullback_eq`: the relative Moser theorem
  fixing a submanifold, with a primitive `σ` of `σ₁ - σ₀` such that `f^* σ = 0`, as a smooth
  isotopy of embeddings of an open neighbourhood `U` of `f(Q)` starting at the inclusion, whose
  time-one map is a diffeomorphism from `U` onto an open set.

The first proof adapts the reduction to a tube in Tau Ceti's
`TauCeti.SmoothTwoForm.exists_diffeomorph_fix_embedding_eventually_mpullback_eq`, and the
restriction of the time-one map to open sets in the second follows
`TauCeti.SmoothTwoForm.exists_diffeomorph_opens_of_eq_along`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §3.2,
  Exercise 3.2.6.
* [A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, Berlin, 2001][CannasdaSilva2001Lectures], Lectures 6–7.
* J. Moser, *On the volume elements on a manifold*, Transactions of the American Mathematical
  Society 120 (1965), 286–294.
-/

public section

noncomputable section

open Bundle Set Filter TauCeti SymplecticGeometry
open scoped Manifold Topology ContDiff

namespace TauCeti.SmoothEmbedding

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M]
  {E' H' Q : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]

open TopologicalSpace in
/-- **The Moser diffeotopy along a compact subset of a submanifold.** Let `σ₀`, `σ₁` be closed
two-forms on a boundaryless second-countable Hausdorff manifold `M` with the same pullback to an
embedded submanifold `f : Q → M`, let `K ⊆ f(Q)` be compact, and let every form
`σ_s = σ₀ + s (σ₁ - σ₀)`, `s ∈ [0, 1]`, be nondegenerate at the points of `K`. Let `O` be an open
set on which `σ₁ = σ₀`, and `L ⊆ O` closed. Then for every open `V ⊇ K` there are a diffeotopy
`Ψ` of `M` and an open set `O'` with `L ⊆ O' ⊆ O` such that `Ψ` fixes every point outside a
compact subset of `V` at all times, fixes every point of `K` and of `O'` at all times, and
satisfies `Ψ_t^* σ_t = σ₀` for every `t ∈ [0, 1]` on one neighbourhood of `K`. For `O = L = ∅`
there is no condition where the forms agree. -/
theorem exists_diffeotopy_fix_eventually_mpullback_eq (f : SmoothEmbedding J I ∞ Q M)
    {σ₀ σ₁ : SmoothTwoForm I M} (h₀ : σ₀.IsClosed) (h₁ : σ₁.IsClosed)
    (hf : SmoothForm.mpullback f f.contMDiff σ₁ = SmoothForm.mpullback f f.contMDiff σ₀)
    {K : Set M} (hK : IsCompact K) (hKf : K ⊆ range f) {V : Set M} (hV : IsOpen V)
    (hKV : K ⊆ V)
    (hnd : ∀ x ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, ((σ₀ + s • (σ₁ - σ₀)).bilinFormAt x).Nondegenerate)
    {O L : Set M} (hO : IsOpen O) (hσO : ∀ x ∈ O, σ₁.val x = σ₀.val x) (hL : IsClosed L)
    (hLO : L ⊆ O) :
    ∃ (Ψ : Diffeotopy I ∞ M) (O' : Set M), IsOpen O' ∧ L ⊆ O' ∧ O' ⊆ O ∧
      (∃ C ⊆ V, IsCompact C ∧ ∀ t, ∀ x ∉ C, Ψ (t, x) = x) ∧
      (∀ t, ∀ x ∈ K, Ψ (t, x) = x) ∧ (∀ t, ∀ x ∈ O', Ψ (t, x) = x) ∧
      ∀ᶠ x in 𝓝ˢ K, ∀ t : unitInterval,
        (SmoothForm.mpullback (Ψ.timeSlice t) (Ψ.timeSlice t).contMDiff
          (σ₀ + (t : ℝ) • (σ₁ - σ₀))).val x = σ₀.val x := by
  -- A primitive `β₀` of `σ₁ - σ₀` on an open set `W₀ ⊇ f(Q)`, vanishing along `f(Q)` and on an
  -- open set `O' ⊇ L` where the forms agree; restrict it to the open set `W = W₀ ∩ (V ∪ O')`.
  obtain ⟨W₀, O', hO', hLO', hO'W₀, -, hfW₀, β₀, hdβ₀, hβ₀0, hβ₀O'⟩ :=
    f.exists_smoothForm_relative_primitive_sub_eq_zero_of_eqOn (k := 0) h₀ h₁ hf isOpen_univ
      (subset_univ _) hO hσO hL hLO
  set W : Opens M := W₀ ⊓ ⟨V ∪ O', hV.union hO'⟩
  have hWW₀ : W ≤ W₀ := inf_le_left
  have hKW : K ⊆ W := fun x hx ↦ Opens.mem_inf.2 ⟨hfW₀ (hKf hx), Or.inl (hKV hx)⟩
  have hO'W : O' ⊆ W := fun x hx ↦ Opens.mem_inf.2 ⟨(hO'W₀ hx).2, Or.inr hx⟩
  set βW := SmoothForm.mpullback (Opens.inclusion hWW₀) (contMDiff_inclusion hWW₀) β₀
  set τ₀ := SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal σ₀
  set τ₁ := SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal σ₁
  have hdβW : mextDeriv βW.val = (τ₁ - τ₀).val := by
    simpa only [map_sub] using
      SmoothForm.mextDeriv_mpullback_inclusion_eq hWW₀ (η := σ₁ - σ₀) (by rwa [map_sub])
  -- The compact set `K` seen in `W`; `βW` vanishes at its points and at those of `O'`.
  have hK'K : Subtype.val '' (Subtype.val ⁻¹' K : Set W) = K :=
    image_preimage_eq_of_subset (by rwa [Subtype.range_coe])
  set K' : Set W := Subtype.val ⁻¹' K
  have hK' : IsCompact K' := Subtype.isCompact_iff.2 (hK'K ▸ hK)
  have hβK' (x : W) (hx : x ∈ K') : βW.val x = 0 := by
    obtain ⟨_, hxW⟩ := x
    obtain ⟨q, rfl⟩ := hKf hx
    rw [SmoothForm.coe_mpullback, mpullback_inclusion_apply]
    exact hβ₀0 q
  have hβO' (x : W) (hx : (x : M) ∈ O') : βW.val x = 0 := by
    rw [SmoothForm.coe_mpullback, mpullback_inclusion_apply]
    exact hβ₀O' _ hx
  -- Moser's argument along the segment of the restricted forms, with the primitive `βW` constant
  -- in time, runs on the open submanifold `W`.
  have hτ₀ : τ₀.IsClosed := h₀.mpullback _ _
  have hτ : (τ₁ - τ₀).IsClosed := (h₁.mpullback _ _).sub hτ₀
  have hσt (u : ℝ) :
      SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id)
        (SmoothForm.lineMapFamily τ₀ τ₁ (contDiff_id (n := ∞))) = τ₀ + u • (τ₁ - τ₀) :=
    SmoothForm.mpullback_prodMk_lineMapFamily τ₀ τ₁ _ u
  set γ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × W) ℝ 1 := SmoothForm.mpullback Prod.snd contMDiff_snd βW
  have hβt (u : ℝ) :
      SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) γ = βW :=
    SmoothForm.mpullback_prodMk_mpullback_snd βW u
  obtain ⟨Λ, ⟨C, hC, hΛC⟩, hΛK, hΛ0, hΛ⟩ :=
    SmoothForm.exists_diffeotopy_fix_eventually_mpullback_eq_of_timeDeriv
    (SmoothForm.lineMapFamily τ₀ τ₁ (contDiff_id (n := ∞)))
    (fun t _ ↦ by rw [hσt]; exact hτ₀.add (hτ.smul t))
    γ hK'
    (Eventually.of_forall fun p ↦ by
      rw [SmoothForm.coe_mpullback, SmoothForm.coe_timeDeriv,
        SmoothForm.mpullback_prodMk_mlieDerivForm_lineMapFamily, deriv_id, one_smul, hβt, hdβW])
    (fun t _ x hx ↦ by rw [hβt]; exact hβK' x hx)
    (fun t ht x hx ↦ by
      rw [hσt, ← map_sub, ← map_smul, ← map_add]
      exact (SmoothTwoForm.nondegenerate_bilinFormAt_mpullback_subtype_val_iff x).2
        (hnd x hx t ht))
  simp only [hσt, zero_smul, add_zero] at hΛ
  -- Extend the compactly supported diffeotopy of `W` by the identity.
  obtain ⟨Ψ, hΨW, hΨC⟩ := Λ.exists_extend_of_isCompact isLocalDiffeomorph_subtype_val
    W.isOpen.isOpenEmbedding_subtypeVal hC hΛC
  have hcomp (t : unitInterval) :
      ⇑(Ψ.timeSlice t) ∘ (Subtype.val : W → M) = Subtype.val ∘ ⇑(Λ.timeSlice t) :=
    funext fun z ↦ by simp only [Function.comp_apply, Diffeotopy.timeSlice_apply, hΨW]
  have hΨO' (t) (x : M) (hx : x ∈ O') : Ψ (t, x) = x := by
    exact (hΨW t ⟨x, hO'W hx⟩).trans
      (congrArg Subtype.val (hΛ0 t _ fun s _ ↦ by rw [hβt]; exact hβO' _ hx))
  -- `Ψ` moves only points of `C \ O'`, a compact subset of `V`.
  refine ⟨Ψ, O', hO', hLO', fun x hx ↦ (hO'W₀ hx).1, ⟨Subtype.val '' C \ O', fun x hx ↦ ?_,
    (hC.image continuous_subtypeVal).diff hO', fun t x hx ↦ ?_⟩, fun t x hx ↦ ?_, hΨO', ?_⟩
  · obtain ⟨⟨z, -, rfl⟩, hz⟩ := hx
    exact ((Opens.mem_inf.1 z.property).2).resolve_right hz
  · by_cases hxO' : x ∈ O'
    · exact hΨO' t x hxO'
    · exact hΨC t x fun h ↦ hx ⟨h, hxO'⟩
  · obtain ⟨z, hz, rfl⟩ := hK'K.symm ▸ hx
    rw [hΨW, hΛK t z hz]
  -- On `W`, the pullback by `Ψ_t` is the pullback by `Λ_t` of the restricted forms.
  obtain ⟨U, ⟨hU, hKU⟩, hUΛ⟩ := (hasBasis_nhdsSet K').mem_iff.1 hΛ
  refine mem_of_superset ((W.isOpen.isOpenEmbedding_subtypeVal.isOpenMap U hU).mem_nhdsSet.2
    (hK'K ▸ image_mono hKU)) ?_
  rintro _ ⟨z, hz, rfl⟩ t
  have h := hUΛ hz t
  rw [← map_sub, ← map_smul, ← map_add] at h
  rw [← SmoothForm.coe_mpullback_subtype_val_apply,
    SmoothForm.mpullback_mpullback_of_comp_eq _ _ (Λ.timeSlice t).contMDiff
      contMDiff_subtypeVal (hcomp t)]
  exact h.trans (SmoothForm.coe_mpullback_subtype_val_apply σ₀ z)

variable [CompactSpace Q]

open TopologicalSpace in
/-- **The relative Moser theorem fixing a submanifold.** Let `σ₀`, `σ₁` be two-forms on a
boundaryless second-countable Hausdorff manifold `M`, with `σ₀` closed and `σ₁ - σ₀ = dσ` for a
smooth one-form `σ` whose pullback to a compact embedded submanifold `f : Q → M` vanishes, and let
every form `σ_t = σ₀ + t (σ₁ - σ₀)`, `t ∈ [0, 1]`, be nondegenerate at the points of `f(Q)`. (Then
`σ₁` is closed too.) Then there are an open neighbourhood `U` of `f(Q)` and a smooth isotopy of
embeddings `ψ_t : U → M` starting at the inclusion, with `ψ_t` fixing every point of `f(Q)` and
`ψ_t^* σ_t = σ₀` on `U` for every `t ∈ [0, 1]`. Its time-one map `g` is a diffeomorphism from `U`
onto an open set `V`.

For forms given only on an open set `O ⊇ f(Q)`, apply the theorem to the open submanifold `O` and
to `f.codRestrict O`; composing the isotopy with the inclusion of `O` gives one into `M`.

Milestone: *Relative Moser theorem fixing a submanifold*. -/
theorem exists_smoothIsotopy_fix_mpullback_eq (f : SmoothEmbedding J I ∞ Q M)
    {σ₀ σ₁ : SmoothTwoForm I M} (h₀ : σ₀.IsClosed)
    {σ : SmoothForm I M ℝ 1} (hσ : mextDeriv σ.val = (σ₁ - σ₀).val)
    (hfσ : SmoothForm.mpullback f f.contMDiff σ = 0)
    (hnd : ∀ q, ∀ s ∈ Icc (0 : ℝ) 1,
      ((σ₀ + s • (σ₁ - σ₀)).bilinFormAt (f q)).Nondegenerate) :
    ∃ (U : Opens M) (hU : range f ⊆ U) (g : C^∞⟮I, U; I, M⟯)
      (ψ : SmoothIsotopy (SmoothEmbedding.ofOpens (I := I) (n := ∞) U).toContMDiffMap g),
      (∀ t q, ψ (t, ⟨f q, hU (mem_range_self q)⟩) = f q) ∧
      (∀ t : unitInterval, SmoothForm.mpullback (ψ.timeSlice t) (ψ.timeSlice t).contMDiff
          (σ₀ + (t : ℝ) • (σ₁ - σ₀)) =
        SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ₀) ∧
      ∃ (V : Opens M) (φ : U ≃ₘ⟮I, I⟯ V), ∀ x, (φ x : M) = g x := by
  -- `σ₁ - σ₀ = dσ`, so `σ₁` is closed and `f^*(σ₁ - σ₀) = d(f^*σ) = 0`.
  have hdσ : mextDerivₗ I 1 σ = σ₁ - σ₀ := Subtype.ext ((mextDerivₗ_apply _ _ _).trans hσ)
  have h₁ : σ₁.IsClosed := h₀.of_mextDeriv_eq_sub hσ
  have hf : SmoothForm.mpullback f f.contMDiff σ₁ = SmoothForm.mpullback f f.contMDiff σ₀ := by
    rw [← sub_eq_zero, ← map_sub, ← hdσ, ← SmoothForm.mextDerivₗ_mpullback, hfσ, map_zero]
  obtain ⟨Ψ, -, -, -, -, -, hΨf, -, hΨ⟩ :=
    exists_diffeotopy_fix_eventually_mpullback_eq f h₀ h₁ hf
      (isCompact_range f.contMDiff.continuous) subset_rfl isOpen_univ (subset_univ _)
      (by rintro _ ⟨q, rfl⟩; exact hnd q) isOpen_empty (fun _ h ↦ h.elim) isClosed_empty
      (empty_subset _)
  obtain ⟨U, ⟨hU, hfU⟩, hUΨ⟩ := (hasBasis_nhdsSet (range f)).mem_iff.1 hΨ
  let U' : Opens M := ⟨U, hU⟩
  let V : Opens M := ⟨Ψ.final.symm ⁻¹' U, hU.preimage Ψ.final.symm.continuous⟩
  have hUV (x : M) : x ∈ U' ↔ Ψ.final x ∈ V := by
    rw [Opens.mem_mk, Opens.mem_mk, mem_preimage, Diffeomorph.symm_apply_apply]
  let ψ := Ψ.smoothIsotopy _ (SmoothEmbedding.ofOpens (I := I) (n := ∞) U').isSmoothEmbedding
  refine ⟨U', hfU, _, ψ, fun t q ↦ by simpa [ψ] using hΨf t _ (mem_range_self q), fun t ↦ ?_, V,
    Ψ.final.subtype hUV, fun x ↦ ?_⟩
  · have hψ : ⇑(ψ.timeSlice t) = ⇑(Ψ.timeSlice t) ∘ Subtype.val := by
      funext x
      simp [ψ]
    refine (SmoothForm.mpullback_eq_iff _).2 (funext fun z ↦ ?_)
    rw [hψ,
      ← SmoothForm.coe_mpullback _ ((Ψ.timeSlice t).contMDiff.comp contMDiff_subtypeVal),
      ← SmoothForm.mpullback_mpullback _ _ contMDiff_subtypeVal,
      SmoothForm.coe_mpullback_subtype_val_apply,
      SmoothForm.coe_mpullback_subtype_val_apply]
    exact hUΨ z.property t
  · simp

end TauCeti.SmoothEmbedding
