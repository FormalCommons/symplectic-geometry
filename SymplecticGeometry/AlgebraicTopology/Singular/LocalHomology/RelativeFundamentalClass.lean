/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.RelativeFundamentalClass

/-!
# The relative fundamental class is determined at one interior point

Let `ι : M → X` be an open embedding of a Hausdorff space `M` modelled on a finite-dimensional real
normed space into a Hausdorff space `X`, and let `T ⊆ X` contain `ι(U)` for an open `U ⊆ M`. For a
class `θ ∈ Hₖ(X, X ∖ T)`, whether its image in the local homology `Hₖ(X, X ∖ {ι x})` vanishes is
locally constant in `x ∈ U`: near a point, the images at all nearby points are read off from one
class of `Hₖ(M, M ∖ B)` for a compact neighbourhood `B`, through excision along `ι`. So on a
preconnected subset of `U` it vanishes at every point as soon as it vanishes at one
(`TauCeti.localHomologyRestriction_eq_zero_of_isPreconnected_of_isOpenEmbedding`).

Applied to the difference of a class and the relative fundamental class
`TauCeti.HomologicalOrientation.fundamentalClassRel` of a compact manifold `X` whose interior `M`
is connected, this shows that a class of `Hₙ(X, ∂X; ℤ)` with the local orientation at a single
interior point is the relative fundamental class
(`TauCeti.HomologicalOrientation.eq_fundamentalClassRel_of_localHomologyRestriction_eq`).

The first proof adapts Tau Ceti's `TauCeti.localHomologyRestriction_eq_zero_of_isPreconnected`,
the case `ι = id`, to an open embedding.

## Main results

* `TauCeti.localHomologyRestriction_eq_zero_of_isPreconnected_of_isOpenEmbedding`: along an open
  embedding of a manifold, vanishing of the local classes of a class propagates over a
  preconnected set.
* `TauCeti.HomologicalOrientation.eq_fundamentalClassRel_of_localHomologyRestriction_eq`: on a
  connected interior, a class with the local orientation at one interior point is the relative
  fundamental class.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 3.3, Lemma 3.27 and its proof: for
  compact `A`, a class of `Hₙ(M, M ∖ A)` is determined by its images at the points of `A`, and near
  each point these images come from a single class along a ball.
-/

public section

open CategoryTheory Set Topology Module

universe w

namespace TauCeti

section Preconnected

variable {M X E : Type w} [TopologicalSpace M] [TopologicalSpace X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {Λ : Type*} [Ring Λ] (N : ModuleCat.{w} Λ)

/-- **Vanishing of local classes propagates along an open embedding.** Let `ι : M → X` be an open
embedding of a Hausdorff manifold `M` modelled on a finite-dimensional real normed space into a
Hausdorff space `X`, let `U ⊆ M` be open, and let `T ⊆ X` contain `ι(U)`. If the image of a class
`θ ∈ Hₖ(X, X ∖ T; N)` in the local homology at `ι x` vanishes for one point `x` of a preconnected
set `S ⊆ U`, it vanishes at `ι y` for every `y ∈ S`. -/
theorem localHomologyRestriction_eq_zero_of_isPreconnected_of_isOpenEmbedding [T2Space X]
    [T2Space M] [ChartedSpace E M] [FiniteDimensional ℝ E] {ι : M → X} (hι : IsOpenEmbedding ι)
    {U S : Set M} (hU : IsOpen U) (hS : IsPreconnected S) (hSU : S ⊆ U) {T : Set X}
    (hUT : ι '' U ⊆ T) {k : ℕ} {θ : (localHomology N T k : ModuleCat.{w} Λ)} {x y : M}
    (hx : x ∈ S) (hy : y ∈ S)
    (hθ : localHomologyRestriction N
      (singleton_subset_iff.2 (hUT (mem_image_of_mem ι (hSU hx)))) k θ = 0) :
    localHomologyRestriction N (singleton_subset_iff.2 (hUT (mem_image_of_mem ι (hSU hy)))) k
      θ = 0 := by
  -- Near a point `z` of `U`, the local class at `ι w` vanishes exactly when the local class at
  -- `ι z` does.
  have hloc (z : M) (hz : z ∈ U) : ∀ᶠ w in 𝓝 z, ∀ hw : w ∈ U,
      (localHomologyRestriction N (singleton_subset_iff.2 (hUT (mem_image_of_mem ι hw))) k θ = 0 ↔
        localHomologyRestriction N (singleton_subset_iff.2 (hUT (mem_image_of_mem ι hz))) k
          θ = 0) := by
    obtain ⟨B, hB, hBc, hBU, hiso⟩ :=
      exists_isCompact_subset_mem_nhds_isIso_localHomologyRestriction (E := E) N (hU.mem_nhds hz) k
    -- Excision identifies `Hₖ(M, M ∖ B)` with `Hₖ(X, X ∖ ι(B))`.
    have hpre : ι ⁻¹' (ι '' B) = B := hι.injective.preimage_image B
    have hBT : ι '' B ⊆ T := (image_mono hBU).trans hUT
    have := isIso_localHomologyMap N ⟨ι, hι.continuous⟩ hι hpre (hBc.image hι.continuous).isClosed
      (image_subset_range ι B) k
    set θ' := inv (localHomologyMap N ⟨ι, hι.continuous⟩ hpre.subset k)
      (localHomologyRestriction N hBT k θ)
    have hzero (w : M) (hwB : w ∈ B) (hw : w ∈ U) :
        localHomologyRestriction N (singleton_subset_iff.2 (hUT (mem_image_of_mem ι hw))) k θ = 0 ↔
          θ' = 0 := by
      have hθ' : localHomologyRestriction N (singleton_subset_iff.2 (hUT (mem_image_of_mem ι hw)))
          k θ = (localHomologyIsoOfIsOpenEmbedding N hι w k).hom
            (localHomologyRestriction N (singleton_subset_iff.2 hwB) k θ') := by
        have ha : localHomologyMap N ⟨ι, hι.continuous⟩ hpre.subset k θ' =
            localHomologyRestriction N hBT k θ := by
          rw [← ConcreteCategory.comp_apply, IsIso.inv_hom_id, ModuleCat.id_apply]
        rw [← localHomologyMap_comp_localHomologyRestriction_singleton_apply N hι hpre.subset
          (mem_image_of_mem ι hwB), ha, localHomologyRestriction_comp_apply]
      have := hiso w hwB
      rw [hθ', map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).1,
        map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).1]
    filter_upwards [hB] with w hwB hw
    rw [hzero w hwB hw, hzero z (mem_of_mem_nhds hB) hz]
  -- So vanishing of the local class is a locally constant condition on `S`.
  have := isPreconnected_iff_preconnectedSpace.1 hS
  let f : S → Prop := fun z ↦ localHomologyRestriction N
    (singleton_subset_iff.2 (hUT (mem_image_of_mem ι (hSU z.property)))) k θ = 0
  have hf : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq f).2 fun z ↦ ?_
    filter_upwards [(continuous_subtypeVal.tendsto z).eventually (hloc z (hSU z.property))]
      with w hw
    exact propext (hw (hSU w.property))
  exact Eq.mp (hf.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩) hθ

end Preconnected

namespace HomologicalOrientation

variable {X M : Type} {N : Type*} [TopologicalSpace X] [TopologicalSpace N] {ι : M → X}
  {f : N → X} [TopologicalSpace M] [T2Space X] [CompactSpace X] [T2Space M] {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ}
  (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n) (hι : IsOpenEmbedding ι)
  (hιf : range ι = (range f)ᶜ) (hf : IsCollared f)

/-- **The relative fundamental class is determined at one interior point.** Let `ι : M → X` be an
open embedding of a connected oriented `n`-manifold `M` into a compact Hausdorff space `X` whose
complement `∂X = X ∖ ι(M)` is the image of a collared map. A class of `Hₙ(X, ∂X; ℤ)` whose image
in the local homology at one interior point `ι x₀` is the local orientation `o x₀` is the relative
fundamental class.

Hatcher's uniqueness statement (Section 3.3, Lemma 3.27) compares the local images at every point;
here one point suffices, because `M` is connected and the local images of the difference of the
two classes vanish on an open and closed set. -/
theorem eq_fundamentalClassRel_of_localHomologyRestriction_eq [ConnectedSpace M]
    {γ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) (range ι) n}
    (x₀ : M) (hγ : localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
      (singleton_subset_iff.2 (mem_range_self x₀)) n γ =
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hι x₀ n).hom
          (o x₀).val) :
    γ = o.fundamentalClassRel hn hι hιf hf := by
  refine o.eq_fundamentalClassRel hn hι hιf hf fun x ↦ ?_
  -- The difference of `γ` and the relative fundamental class vanishes at `ι x₀`, so everywhere.
  have h := localHomologyRestriction_eq_zero_of_isPreconnected_of_isOpenEmbedding (E := E)
    (ModuleCat.of ℤ (ULift.{0} ℤ)) hι isOpen_univ isPreconnected_univ subset_rfl
    (image_univ.subset) (θ := γ - o.fundamentalClassRel hn hι hιf hf) (mem_univ x₀) (mem_univ x)
    (by rw [map_sub, hγ, o.localHomologyRestriction_fundamentalClassRel, sub_self])
  rwa [map_sub, o.localHomologyRestriction_fundamentalClassRel, sub_eq_zero] at h

end HomologicalOrientation

end TauCeti
