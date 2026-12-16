/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Integrable
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.LocalPullback
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Topology.Sets.OpenCover

/-!
# A structure changed in a chart, carried back to the manifold

Let `G` be a partial diffeomorphism from a manifold `N` to a Hausdorff manifold `M`, `J` a smooth
almost complex structure on `M`, and `K` one on `N`. Suppose that, off a compact set `Z₁` inside
the source of `G`, the differential of `G` is complex linear from `K` to `J`: there `K` is the
pullback `G^* J`. Then there is a smooth almost complex structure `J'` on `M` that is `J` off the
compact set `G '' Z₁` and the pushforward `G_* K` on the target of `G`
(`TauCeti.SmoothAlmostComplexStructure.exists_eq_pushforward_of_isCompact`). It is integrable on
the part of an open set `U₀` outside `G '' Z₁` where `J` is integrable, and on the image of an
open set where `K` is integrable.

The structure `J'` is glued (`TauCeti.SmoothAlmostComplexStructure.glueOfIsOpenCover`) from the
pushforward of `K` on the target of `G`, the pullback of `K` along `G⁻¹`, and the restriction of `J`
to the complement of `G '' Z₁`, which agree on the overlap by
`TauCeti.SmoothAlmostComplexStructure.agreeOnOverlaps_localPullback_toDiffeomorphSourceTarget_symm`.
Integrability on the image of an open set `O₁` is
`TauCeti.SmoothAlmostComplexStructure.isIntegrable_restrictOpen_of_subset_image`.

When `K` lives on the source `S` of a partial diffeomorphism `Ψ` from `N`, as an open subset of
`N`, and agrees with the pullback of `J` to `S` off a compact set, the same holds with `Ψ` read as
a partial diffeomorphism from `S`, and `K` is then the field `Ψ⁻¹_* J'` on `S`
(`TauCeti.SmoothAlmostComplexStructure.exists_eq_pushforward_localPullback_of_isCompact`).

This is how a structure built in a chart, in the construction of an integrable structure near a
totally real disc after [CieliebakEliashberg2012], Proposition 8.12, is carried back to the
manifold.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 8.
-/

public section

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti.SmoothAlmostComplexStructure

variable {EN HN N E H M : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **A structure changed in a chart, carried back to the manifold.** Let `G` be a partial
diffeomorphism from `N` to a Hausdorff manifold `M`, `J` a structure on `M` and `K` one on `N`,
and `Z₁` a compact subset of the source of `G` off which the differential of `G` is complex
linear from `K` to `J`. Then there is a structure `J'` on `M` such that
* `J'` is `J` off `G '' Z₁`;
* at every point of the source, the differential of `G` is complex linear from `K` to `J'`, that
  is, `J'` is the pushforward of `K` on the target of `G`;
* if `J` is integrable on an open set `U₀` and `K` on an open set `O₁`, then `J'` is integrable
  on an open set containing `U₀ \ G '' Z₁` and `G '' (O₁ ∩ G.source)`. -/
theorem exists_eq_pushforward_of_isCompact [T2Space M] (G : PartialDiffeomorph IN I N M ∞)
    (J : SmoothAlmostComplexStructure I M) (K : SmoothAlmostComplexStructure IN N) {Z₁ : Set N}
    (hZ₁ : IsCompact Z₁) (hZ₁G : Z₁ ⊆ G.source)
    (hK : ∀ z ∈ G.source, z ∉ Z₁ → ∀ v : TangentSpace IN z,
      mfderiv IN I G z (K z v) = J (G z) (mfderiv IN I G z v)) :
    ∃ J' : SmoothAlmostComplexStructure I M,
      (∀ y ∉ G '' Z₁, ∀ v : TangentSpace I y, J' y v = J y v) ∧
      (∀ z ∈ G.source, ∀ v : TangentSpace IN z,
        mfderiv IN I G z (K z v) = J' (G z) (mfderiv IN I G z v)) ∧
      ∀ {U₀ : Opens M} {O₁ : Opens N}, (J.restrictOpen U₀).IsIntegrable →
        (K.restrictOpen O₁).IsIntegrable → ∃ O : Opens M,
          (U₀ : Set M) \ G '' Z₁ ∪ G '' (O₁ ∩ G.source) ⊆ O ∧ (J'.restrictOpen O).IsIntegrable := by
  -- The cover of `M` by the target of `G` and the complement of `Z = G '' Z₁`.
  have hZc : IsCompact (G '' Z₁) := hZ₁.image_of_continuousOn (G.contMDiffOn.continuousOn.mono hZ₁G)
  set V : Opens M := ⟨(G '' Z₁)ᶜ, hZc.isClosed.isOpen_compl⟩
  set U : Bool → Opens M := fun b ↦ bif b then ⟨G.target, G.open_target⟩ else V
  have hU : IsOpenCover U := by
    refine IsOpenCover.of_forall_exists_mem fun y ↦ ?_
    by_cases hy : y ∈ G '' Z₁
    · obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨true, G.map_source (hZ₁G hz)⟩
    · exact ⟨false, hy⟩
  have hagree := agreeOnOverlaps_localPullback_toDiffeomorphSourceTarget_symm G K (V := V)
    (J := J) fun z hz hzV ↦ hK z hz fun hzZ ↦ hzV ⟨z, hzZ, rfl⟩
  set J' := glueOfIsOpenCover hU hagree
  have hoff : ∀ y ∉ G '' Z₁, ∀ v : TangentSpace I y, J' y v = J y v := fun y hy v ↦ by
    rw [glueOfIsOpenCover_apply hU hagree false y hy]
    simp [U]
  have hpush : ∀ z ∈ G.source, ∀ v : TangentSpace IN z,
      mfderiv IN I G z (K z v) = J' (G z) (mfderiv IN I G z v) := fun z hz v ↦ by
    rw [glueOfIsOpenCover_apply hU hagree true (G z) (G.map_source hz),
      mfderiv_apply_localPullback_toDiffeomorphSourceTarget_symm G K hz,
      Manifold.tangentSpaceOpenEquiv_symm_apply, Manifold.tangentSpaceOpenEquiv_apply]
  refine ⟨J', hoff, hpush, fun {U₀ O₁} hJ hKO ↦ ?_⟩
  -- The image of `O₁` is open, and the two parts are integrable.
  set O₂ : Opens M := ⟨G '' (O₁ ∩ G.source),
    G.toOpenPartialHomeomorph.isOpen_image_of_subset_source (O₁.isOpen.inter G.open_source)
      inter_subset_right⟩
  refine ⟨U₀ ⊓ V ⊔ O₂, fun y hy ↦ ?_, J'.isIntegrable_restrictOpen_sup ?_ ?_⟩
  · rcases hy with ⟨hy₀, hyZ⟩ | hy
    · exact Or.inl ⟨hy₀, hyZ⟩
    · exact Or.inr hy
  · exact (hJ.restrictOpen_of_le inf_le_left).restrictOpen_of_eqOn fun y hy v ↦
      (hoff y hy.2 v).symm
  · exact isIntegrable_restrictOpen_of_subset_image G (fun z hz ↦ hpush z hz.1) hKO subset_rfl

/-- **A structure changed on the source of a partial diffeomorphism, carried back.** Let `Ψ` be a
partial diffeomorphism from `N` to a Hausdorff manifold `M`, `J` a structure on `M`, `S` the
source of `Ψ` read as an open subset of `N`, and `K` a structure on `S` equal to the pullback of
`J` to `S` off a compact set `Z ⊆ S`. Then there is a structure `J'` on `M` such that
* `J'` is `J` off `Ψ '' Z`;
* at every point of `S`, `K` is the field `Ψ⁻¹_* J'`;
* if `J` is integrable on an open set `U₀` and `K` on an open set `O₁`, then `J'` is integrable
  on an open set containing `U₀ \ Ψ '' Z` and `Ψ '' O₁`.

This is `exists_eq_pushforward_of_isCompact` for `Ψ` read as a partial diffeomorphism from `S`. -/
theorem exists_eq_pushforward_localPullback_of_isCompact [FiniteDimensional ℝ EN] [T2Space M]
    (Ψ : PartialDiffeomorph IN I N M ∞) (J : SmoothAlmostComplexStructure I M)
    (K : SmoothAlmostComplexStructure IN (⟨Ψ.source, Ψ.open_source⟩ : Opens N))
    {Z : Set (⟨Ψ.source, Ψ.open_source⟩ : Opens N)} (hZ : IsCompact Z)
    (hKZ : ∀ z ∉ Z, ∀ v : TangentSpace IN z,
      K z v = localPullback Ψ.toDiffeomorphSourceTarget.isLocalDiffeomorph_subtypeVal_comp J z v) :
    ∃ J' : SmoothAlmostComplexStructure I M,
      (∀ y ∉ Ψ '' (Subtype.val '' Z), ∀ v : TangentSpace I y, J' y v = J y v) ∧
      (∀ z, K.toEndomorphism z = Ψ.symm.pushforwardEndomorphism J' z) ∧
      ∀ {U₀ : Opens M} {O₁ : Opens (⟨Ψ.source, Ψ.open_source⟩ : Opens N)},
        (J.restrictOpen U₀).IsIntegrable → (K.restrictOpen O₁).IsIntegrable → ∃ O : Opens M,
          (U₀ : Set M) \ Ψ '' (Subtype.val '' Z) ∪
            Ψ '' (Subtype.val '' (O₁ : Set (⟨Ψ.source, Ψ.open_source⟩ : Opens N))) ⊆ O ∧
            (J'.restrictOpen O).IsIntegrable := by
  rcases isEmpty_or_nonempty (⟨Ψ.source, Ψ.open_source⟩ : Opens N) with hS | hS
  · exact ⟨J, fun _ _ _ ↦ rfl, isEmptyElim, fun {U₀ _} hJ _ ↦ ⟨U₀, by simp, hJ⟩⟩
  -- `Ψ` read as a partial diffeomorphism `G` from `S`, defined on all of `S`.
  set G := Ψ.subtypeRestr _ hS
  have hGs : G.source = univ := Ψ.subtypeRestr_source_eq_univ hS subset_rfl
  have hG (s : Set (⟨Ψ.source, Ψ.open_source⟩ : Opens N)) :
      G '' s = Ψ '' (Subtype.val '' s) := by
    rw [image_image]
    exact image_congr fun z _ ↦ Ψ.subtypeRestr_apply _ hS z
  obtain ⟨J', hoff, hpush, hint⟩ := exists_eq_pushforward_of_isCompact G J K hZ
    (by simp [hGs]) fun z _ hzZ v ↦ by
      rw [hKZ z hzZ v]
      exact mfderiv_subtypeRestr_apply_localPullback_toDiffeomorphSourceTarget Ψ J hS z v
  refine ⟨J', fun y hy ↦ hoff y (hG Z ▸ hy), fun z ↦ ?_, fun hJ hK ↦ ?_⟩
  · refine ContinuousLinearMap.ext fun v ↦
      (Ψ.isInvertible_mfderiv (by simp) z.property).injective ?_
    have h := hpush z (by simp [hGs]) v
    beta_reduce at h
    rw [Ψ.mfderiv_subtypeRestr_apply, Ψ.mfderiv_subtypeRestr_apply, Ψ.subtypeRestr_apply] at h
    exact h.trans (Ψ.mfderiv_apply_pushforwardEndomorphism_symm_apply J' z.property v).symm
  · obtain ⟨O, hO, hOint⟩ := hint hJ hK
    rw [hGs, inter_univ, hG, hG] at hO
    exact ⟨O, hO, hOint⟩

end TauCeti.SmoothAlmostComplexStructure

end
