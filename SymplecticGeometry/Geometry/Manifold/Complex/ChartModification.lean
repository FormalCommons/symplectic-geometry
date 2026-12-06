/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Integrable
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.LocalPullback
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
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

The structure `J'` is glued (`TauCeti.SmoothAlmostComplexStructure.glue`) from the pushforward of
`K` on the target of `G`, the pullback of `K` along `G⁻¹`, and the restriction of `J` to the
complement of `G '' Z₁`, which agree on the overlap by
`TauCeti.SmoothAlmostComplexStructure.agreeOnOverlaps_localPullback_toDiffeomorphSourceTarget_symm`.
Integrability on the image of an open set `O₁` uses, around each point, a chart `ψ` of `N`
inside `O₁` in which `K` is constant, read on `M` as `ψ ∘ G⁻¹`.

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

omit [FiniteDimensional ℝ E] in
/-- **The pushforward of an integrable structure is integrable on the image of an open set.** Let
`G` be a partial diffeomorphism from `N` to `M`, and `J` a structure on `M` for which the
differential of `G` is complex linear from `K` at every point of the source. If the restriction
of `K` to an open set `O₁` is integrable, then so is the restriction of `J` to every open set of
`M` inside `G '' (O₁ ∩ G.source)`. -/
theorem isIntegrable_restrictOpen_of_subset_image (G : PartialDiffeomorph IN I N M ∞)
    {J : SmoothAlmostComplexStructure I M} {K : SmoothAlmostComplexStructure IN N}
    (hJ : ∀ z ∈ G.source, ∀ v : TangentSpace IN z,
      mfderiv IN I G z (K z v) = J (G z) (mfderiv IN I G z v))
    {O₁ : Opens N} (hK : (K.restrictOpen O₁).IsIntegrable) {O : Opens M}
    (hO : (O : Set M) ⊆ G '' (O₁ ∩ G.source)) :
    (J.restrictOpen O).IsIntegrable := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine J.isIntegrable_restrictOpen_of_forall_exists_partialDiffeomorph (G := EN)
    fun y hy ↦ ?_
  obtain ⟨z, ⟨hzO, hzG⟩, rfl⟩ := hO hy
  obtain ⟨ψ, J₀, hzψ, -, hψ⟩ := hK.exists_partialDiffeomorph_of_restrictOpen hzO
  -- The chart `ψ ∘ G⁻¹`, in which `J` is `J₀`.
  refine ⟨G.symm.trans ψ, J₀, ?_, fun w hw u ↦ ?_⟩
  · rw [PartialDiffeomorph.trans_source]
    exact ⟨G.map_source hzG, by simpa [G.left_inv hzG] using hzψ⟩
  rw [PartialDiffeomorph.trans_source] at hw
  obtain ⟨hwG, hwψ⟩ := hw
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ G.source, G x = w := ⟨G.symm w, G.map_target hwG, G.right_inv hwG⟩
  have hxψ : x ∈ ψ.source := by simpa [G.left_inv hx] using hwψ
  obtain ⟨v, rfl⟩ := (G.isInvertible_mfderiv hn hx).surjective u
  rw [← hJ x hx, G.mfderiv_symm_trans_apply_mfderiv_apply ψ hn hx hxψ,
    G.mfderiv_symm_trans_apply_mfderiv_apply ψ hn hx hxψ]
  exact hψ x hxψ v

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
  set J' := glue hU hagree
  have hoff : ∀ y ∉ G '' Z₁, ∀ v : TangentSpace I y, J' y v = J y v := fun y hy v ↦ by
    rw [glue_apply hU hagree false y hy]
    simp [U]
  have hpush : ∀ z ∈ G.source, ∀ v : TangentSpace IN z,
      mfderiv IN I G z (K z v) = J' (G z) (mfderiv IN I G z v) := fun z hz v ↦ by
    rw [glue_apply hU hagree true (G z) (G.map_source hz),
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
  · exact isIntegrable_restrictOpen_of_subset_image G hpush hKO subset_rfl

end TauCeti.SmoothAlmostComplexStructure

end
