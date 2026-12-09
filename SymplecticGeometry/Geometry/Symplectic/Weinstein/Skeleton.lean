/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.IntegralCurve.ForwardComplete
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Completion
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Flow
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.StableManifold
public import TauCeti.Geometry.Manifold.IntegralCurve.Interior
import SymplecticGeometry.Geometry.Manifold.Morse.TrappedOrbit
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Lift
import SymplecticGeometry.Geometry.Symplectic.Liouville.Domain
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Linearization

/-!
# The skeleton of a Weinstein domain

Let `(W, σ, Y, f)` be a compact Weinstein domain with top level `c`, `Ŵ` the completion of its
Liouville domain, with Liouville field `Ŷ`, and `F` a function on `Ŵ` as in
`SymplecticGeometry.IsWeinsteinDomain.exists_isWeinsteinStructure_completion`, which makes `Ŵ` a
Weinstein manifold with flow `φ`. Write `Y'` for the restriction of `Y` to the interior of `W`
(Tau Ceti's `ModelWithCorners.restrictInterior`) and `j` for the inclusion of the interior in `Ŵ`.

The skeleton of `W`, `SymplecticGeometry.skeleton`, is the set of interior points from which an
integral curve of `Y'` on `[0, ∞)` starts, the forward-complete set
(`SymplecticGeometry.forwardCompleteSet`) of `Y'`; it is defined for any vector field on any
manifold with boundary. This file identifies these points with those of the interior whose forward
orbit under `φ` stays in `{F < c}`, and identifies the curves with the orbits.

The inclusion `j` carries `Y'` to `Ŷ`, so a curve `Γ` in the interior is an integral curve of
`Y'` exactly when `j ∘ Γ` is one of `Ŷ`, and the image under `j` of an integral curve of `Y'` on
`[0, ∞)` is, at times `t ≥ 0`, the orbit under the flow of `Ŷ` of `j (Γ 0)`
(`SymplecticGeometry.IsStrongFilling.isMIntegralCurveOn_toCompletion_comp_iff` and
`SymplecticGeometry.IsStrongFilling.flowOf_completionField_toCompletion_eq`, in
`SymplecticGeometry.Geometry.Symplectic.Liouville.Domain`). That flow is `φ`
(`SymplecticGeometry.IsWeinsteinStructure.flowOf_eq_flow`), and the orbit stays in `{F < c}`,
since `F < c` on the image of the interior
(`SymplecticGeometry.IsWeinsteinDomain.lt_of_mem_interior_completion`). Conversely, the points
of `Ŵ` where `F < c` are images of interior points
(`SymplecticGeometry.IsWeinsteinDomain.mem_range_toCompletion_comp_subtypeVal_of_lt`), since
`F ≥ c` on the end, and an orbit that stays there lifts to an integral curve of `Y'`.

When the critical points of the restriction `f'` of `f` to the interior are nondegenerate, this
gives the skeleton as a union of isotropic discs. The critical points of `F` are the images
under `j` of those of `f'`, with the same nondegeneracy and Morse indices, and lie below `c`
(`SymplecticGeometry.IsWeinsteinDomain.criticalPoints_completion_eq_image` and its companions in
`SymplecticGeometry.Geometry.Symplectic.Weinstein.Completion`). A forward orbit from the skeleton
stays in the compact sublevel `{F ≤ c}`, the image of `W`, so it lies in the stable set of one of
them (`SymplecticGeometry.exists_mem_stableSet_of_forall_flow_apply_mem`). Conversely the stable
set of a critical point `j p` lies in `{F ≤ F (j p)} ⊆ {F < c}`
(`SymplecticGeometry.IsWeinsteinStructure.apply_le_of_mem_stableSet`). That stable set is a union
of isotropic embedded discs in `Ŵ`
(`SymplecticGeometry.IsWeinsteinStructure.exists_isSmoothEmbedding_iUnion_range_eq_stableSet`);
their ranges lie where `F < c`, inside the image of the interior, and `j` is a smooth embedding
(`SymplecticGeometry.IsStrongFilling.isSmoothEmbedding_toCompletion_comp_subtypeVal`), so they
lift to smooth embeddings into the interior (`Manifold.IsSmoothEmbedding.of_comp`), which pull `σ`
back to zero since the form of `Ŵ` restricts to `σ` on `W`
(`SymplecticGeometry.IsStrongFilling.mpullback_toCompletion_completionForm`).

`SymplecticGeometry.Geometry.Symplectic.Liouville.Skeleton` is about another set: the flow-out
of the boundary of `W` in its completion, the complement of the points whose forward orbit stays
in `W`.

## Main definitions

* `SymplecticGeometry.skeleton I V`: the points of the interior of a manifold `M` with boundary,
  with model `I`, from which an integral curve on `[0, ∞)` of the restriction of the vector field
  `V` to the interior starts.

## Main results

* `SymplecticGeometry.IsWeinsteinDomain.mem_skeleton_iff_forall_flow_lt`: an interior point `x`
  is in the skeleton of `Y` exactly when `F (φ_t (j x)) < c` for all `t ≥ 0`.
* `SymplecticGeometry.IsWeinsteinDomain.exists_isSmoothEmbedding_iUnion_range_eq_skeleton`: if the
  critical points of `f'` are nondegenerate, they are finitely many, and the skeleton is the union
  of the ranges of countably many smooth embeddings of Euclidean spaces into the interior through
  them, each pulling `σ` back to zero, of dimension at most half that of `W`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Lemma 11.13 (a), the isotropy of the stable manifolds of a Weinstein structure
-/

public section

open Set Function TauCeti Manifold
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

section Skeleton

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

/-- The skeleton of a vector field `V` on a manifold `M` with boundary, with model `I`: the set of
points `x` of the interior of `M` from which an integral curve `γ` on `[0, ∞)` of the restriction
of `V` to the interior starts, with `γ 0 = x`: the forward-complete set (`forwardCompleteSet`)
of that restriction. -/
noncomputable def skeleton (V : (x : M) → TangentSpace I x) : Set (I.interior M) :=
  forwardCompleteSet 𝓘(ℝ, E) (I.restrictInterior V)

theorem skeleton_def (V : (x : M) → TangentSpace I x) :
    skeleton I V = forwardCompleteSet 𝓘(ℝ, E) (I.restrictInterior V) :=
  (rfl)

variable {I} in
theorem mem_skeleton_iff {V : (x : M) → TangentSpace I x} {x : I.interior M} :
    x ∈ skeleton I V ↔
      ∃ γ : ℝ → I.interior M, γ 0 = x ∧ IsMIntegralCurveOn γ (I.restrictInterior V) (Ici 0) := by
  rw [skeleton_def, mem_forwardCompleteSet_iff]

end Skeleton

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace ((𝓡∂ (n + 1)).boundary W)]

variable {σ : SmoothTwoForm (𝓡∂ (n + 1)) W} {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x}

namespace IsWeinsteinDomain

variable [CompactSpace W] {f : W → ℝ} {c ε δ : ℝ}

/-- **Forward orbits of the interior of a Weinstein domain.** Let `(W, σ, Y, f)` be a compact
Weinstein domain with top level `c`, and `F` a function on its completion as in
`exists_isWeinsteinStructure_completion`: `F` makes the completion a Weinstein structure, with
flow `φ`, is `f` on `W` away from the image of `(-δ, 0] × ∂W` under the collar map, is
`c + ε (eˢ − 1)` on the end `s ≥ 0` for some `ε ≥ 0`, and has `dF(Ŷ) > 0` on the image of
`(-2δ, ∞) × ∂W` under the end map, where `2δ` is less than the width of the collar. Then a
point `x` of the interior of `W` is the initial point of an integral curve on `[0, ∞)` of the
restriction of `Y` to the interior, that is, lies in the skeleton of `Y`, exactly when `F < c`
along the forward orbit under `φ` of its image in the completion. -/
theorem mem_skeleton_iff_forall_flow_lt (hW : IsWeinsteinDomain σ Y f c) (hε : 0 ≤ ε)
    (hδ : 2 * δ < hW.isStrongFilling.collarWidth) {F : hW.isStrongFilling.Completion → ℝ}
    (hŴ : IsWeinsteinStructure hW.isStrongFilling.completionForm
      hW.isStrongFilling.completionField F)
    (hFf : ∀ p ∉ hW.isStrongFilling.collarFlow '' (Ioc (-δ) 0 ×ˢ univ),
      F (hW.isStrongFilling.toCompletion p) = f p)
    (hFend : ∀ s ≥ 0, ∀ x, F (hW.isStrongFilling.completionEnd (s, x)) = c + ε * (Real.exp s - 1))
    (hFpos : ∀ z ∈ hW.isStrongFilling.completionEnd '' (Ioi (-(2 * δ)) ×ˢ univ),
      0 < mvfderiv (𝓡 (n + 1)) F z (hW.isStrongFilling.completionField z))
    (x : (𝓡∂ (n + 1)).interior W) :
    x ∈ skeleton (𝓡∂ (n + 1)) Y ↔
      ∀ t ≥ 0, F (hŴ.flow t (hW.isStrongFilling.toCompletion x)) < c := by
  set h := hW.isStrongFilling
  set j : (𝓡∂ (n + 1)).interior W → h.Completion := h.toCompletion ∘ Subtype.val
  rw [mem_skeleton_iff]
  refine ⟨fun ⟨γ, hγ0, hγ⟩ t ht ↦ ?_, fun hlt ↦ ?_⟩
  · rw [← hγ0, ← hŴ.flowOf_eq_flow, h.flowOf_completionField_toCompletion_eq hγ ht]
    exact hW.lt_of_mem_interior_completion hδ hFf (hW.apply_completionEnd_zero_of_eq hFend) hFpos
      (γ t).property
  -- The orbit stays where `F < c`, so in the image of the interior: lift it there.
  have hmem (t : ℝ) (ht : 0 ≤ t) : hŴ.flow t (j x) ∈ range j :=
    hW.mem_range_toCompletion_comp_subtypeVal_of_lt hε hFend (hlt t ht)
  have : Nonempty ((𝓡∂ (n + 1)).interior W) := ⟨x⟩
  refine ⟨fun t ↦ invFun j (hŴ.flow (max t 0) (j x)), ?_, ?_⟩
  · dsimp only
    rw [max_self, hŴ.flow.map_zero_apply]
    exact leftInverse_invFun (h.injective_toCompletion.comp Subtype.val_injective) x
  · have heq : EqOn (fun t ↦ hŴ.flow t (j x))
        (j ∘ fun t ↦ invFun j (hŴ.flow (max t 0) (j x))) (Ici 0) := fun t ht ↦ by
      dsimp only [comp_apply]
      rw [max_eq_left (mem_Ici.1 ht)]
      exact (invFun_eq (hmem t ht)).symm
    exact h.isMIntegralCurveOn_toCompletion_comp_iff.1
      (((hŴ.isMIntegralCurve_flow (j x)).isMIntegralCurveOn _).congr heq.symm)

/-- **The skeleton of a Weinstein domain is a union of isotropic discs.** Let `(W, σ, Y, f)` be a
compact Weinstein domain with top level `c`, and suppose that every critical point of the
restriction `f'` of `f` to the interior of `W` is nondegenerate. Then `f'` has finitely many
critical points, and for each of them, `p`, of Morse index `m p`, there is a sequence of smooth
embeddings `d p j` of `EuclideanSpace ℝ (Fin (m p))` into the interior of `W`, with `d p j 0 = p`,
each pulling back to zero the restriction of `σ` to the interior, such that `2 * m p ≤ n + 1` and
the skeleton of `Y` (`skeleton`), the set of interior points from which an integral curve on
`[0, ∞)` of the restriction of `Y` to the interior starts, is the union of the ranges of all the
`d p j`. -/
theorem exists_isSmoothEmbedding_iUnion_range_eq_skeleton (hW : IsWeinsteinDomain σ Y f c)
    (hnd : ∀ p ∈ criticalPoints (𝓡 (n + 1)) fun x : (𝓡∂ (n + 1)).interior W ↦ f x,
      IsManifoldNondegenerateCriticalPoint (𝓡 (n + 1))
        (fun x : (𝓡∂ (n + 1)).interior W ↦ f x) p) :
    (criticalPoints (𝓡 (n + 1)) fun x : (𝓡∂ (n + 1)).interior W ↦ f x).Finite ∧
      ∃ (d : ∀ p : criticalPoints (𝓡 (n + 1)) (fun x : (𝓡∂ (n + 1)).interior W ↦ f x), ℕ →
          EuclideanSpace ℝ (Fin (manifoldMorseIndex (𝓡 (n + 1))
            (fun x : (𝓡∂ (n + 1)).interior W ↦ f x) p)) → (𝓡∂ (n + 1)).interior W)
        (hd : ∀ (p : criticalPoints (𝓡 (n + 1)) fun x : (𝓡∂ (n + 1)).interior W ↦ f x) j,
          IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (manifoldMorseIndex (𝓡 (n + 1))
            (fun x : (𝓡∂ (n + 1)).interior W ↦ f x) p))) (𝓡 (n + 1)) ∞ (d p j)),
        (∀ p : criticalPoints (𝓡 (n + 1)) (fun x : (𝓡∂ (n + 1)).interior W ↦ f x),
          2 * manifoldMorseIndex (𝓡 (n + 1)) (fun x : (𝓡∂ (n + 1)).interior W ↦ f x) p ≤ n + 1) ∧
        (∀ p j, d p j 0 = p) ∧
        (∀ p j, SmoothForm.mpullback (d p j) (hd p j).contMDiff
          (SmoothForm.mpullback Subtype.val (𝓡∂ (n + 1)).contMDiff_subtypeVal_interior σ) = 0) ∧
        skeleton (𝓡∂ (n + 1)) Y = ⋃ p, ⋃ j, range (d p j) := by
  set h := hW.isStrongFilling
  set f' : (𝓡∂ (n + 1)).interior W → ℝ := fun x ↦ f x
  set C := criticalPoints (𝓡 (n + 1)) f'
  obtain ⟨ε, hε, δ, hδ0, hδ, F, hŴ, hFf, hFend, hFpos⟩ := hW.exists_isWeinsteinStructure_completion
  set j : (𝓡∂ (n + 1)).interior W → h.Completion := h.toCompletion ∘ Subtype.val
  -- The inclusion of the interior in the completion is a smooth embedding.
  have hj : IsSmoothEmbedding (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ j :=
    h.isSmoothEmbedding_toCompletion_comp_subtypeVal
  have hjinj : Injective j := hj.isEmbedding.injective
  -- The critical points of `F` are those of `f'`, nondegenerate with the same indices.
  have hnd' (p : C) : IsManifoldNondegenerateCriticalPoint (𝓡 (n + 1)) F (h.toCompletion p) :=
    (hW.isManifoldNondegenerateCriticalPoint_completion_iff hδ0 hδ hFf hFpos p).2 (hnd p p.property)
  have hidx (p : C) : manifoldMorseIndex (𝓡 (n + 1)) F (h.toCompletion p) =
      manifoldMorseIndex (𝓡 (n + 1)) f' p :=
    hW.manifoldMorseIndex_completion hδ0 hδ hFf hFpos p.property
  -- The stable set of the image of a critical point lies where `F < c`.
  have hlt (p : C) {z : h.Completion} (hz : z ∈ hŴ.flow.stableSet (h.toCompletion p)) :
      F z < c :=
    (hŴ.apply_le_of_mem_stableSet hz).trans_lt <|
      hW.criticalPoints_completion_subset_preimage_Iio hδ0 hδ hFf hFpos (hnd' p).mem_criticalPoints
  -- The discs of the stable sets in the completion.
  have hdisc (p : C) : ∃ (e : ℕ → EuclideanSpace ℝ (Fin (manifoldMorseIndex (𝓡 (n + 1)) f' p)) →
        h.Completion) (he : ∀ k, IsSmoothEmbedding
          𝓘(ℝ, EuclideanSpace ℝ (Fin (manifoldMorseIndex (𝓡 (n + 1)) f' p))) (𝓡 (n + 1)) ∞ (e k)),
      (∀ k, e k 0 = h.toCompletion p) ∧
        (∀ k, SmoothForm.mpullback (e k) (he k).contMDiff h.completionForm = 0) ∧
        ⋃ k, range (e k) = hŴ.flow.stableSet (h.toCompletion p) := by
    rw [← hidx p]
    exact hŴ.exists_isSmoothEmbedding_iUnion_range_eq_stableSet (hnd' p)
  choose e he he0 heσ heU using hdisc
  have hrange (p : C) (k : ℕ) (v) : e p k v ∈ hŴ.flow.stableSet (h.toCompletion p) :=
    heU p ▸ mem_iUnion_of_mem k (mem_range_self v)
  -- Read the discs back in the interior. The `show` keeps `j` in the statements of `hd`.
  choose d hd using fun p k v ↦ show e p k v ∈ range j from
    hW.mem_range_toCompletion_comp_subtypeVal_of_lt hε.le hFend (hlt p (hrange p k v))
  have hde (p : C) (k : ℕ) : j ∘ d p k = e p k :=
    funext (hd p k)
  have hdemb (p : C) (k : ℕ) : IsSmoothEmbedding
      𝓘(ℝ, EuclideanSpace ℝ (Fin (manifoldMorseIndex (𝓡 (n + 1)) f' p))) (𝓡 (n + 1)) ∞ (d p k) :=
    hj.of_comp (by simp) (by rw [hde]; exact he p k)
  refine ⟨hW.finite_criticalPoints_interior, d, hdemb, fun p ↦ ?_, fun p k ↦ hjinj ?_,
    fun p k ↦ ?_, ?_⟩
  · have := hŴ.two_mul_manifoldMorseIndex_le (hnd' p)
    rwa [hidx, finrank_euclideanSpace_fin] at this
  · rw [hd, he0]
    rfl
  · calc SmoothForm.mpullback (d p k) (hdemb p k).contMDiff
          (SmoothForm.mpullback Subtype.val (𝓡∂ (n + 1)).contMDiff_subtypeVal_interior σ)
        _ = SmoothForm.mpullback (d p k) (hdemb p k).contMDiff
          (SmoothForm.mpullback Subtype.val (𝓡∂ (n + 1)).contMDiff_subtypeVal_interior
            (SmoothForm.mpullback h.toCompletion h.contMDiff_toCompletion h.completionForm)) := by
          rw [h.mpullback_toCompletion_completionForm]
        _ = 0 := by
          rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback]
          convert heσ p k using 3
          exact hde p k
  · ext x
    rw [hW.mem_skeleton_iff_forall_flow_lt hε.le hδ hŴ hFf hFend hFpos x,
      mem_iUnion₂]
    refine ⟨fun hx ↦ ?_, fun ⟨p, k, v, hv⟩ t _ ↦ hlt p ?_⟩
    · -- The forward orbit stays in the compact `{F ≤ c}`, so it tends to a critical point.
      have hK : IsCompact (F ⁻¹' Iic c) := by
        rw [hW.preimage_Iic_completion_eq_range hε hδ hFf hFend hFpos]
        exact isCompact_range h.contMDiff_toCompletion.continuous
      obtain ⟨q, ⟨hq, -⟩, hxq⟩ := exists_mem_stableSet_of_forall_flow_apply_mem
        hŴ.isMIntegralCurve_flow hK
        (fun y _ ↦ hŴ.isGeneralizedMorse.contMDiff.mdifferentiableAt (by simp))
        (fun y _ ↦ hŴ.isGradientLike.isGradientLikeAt y)
        ((hW.finite_criticalPoints_completion hδ0 hδ hFf hFpos).subset inter_subset_left)
        fun t ht ↦ (hx t ht).le
      rw [hW.criticalPoints_completion_eq_image hδ0 hδ hFf hFpos] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      rw [← heU ⟨p, hp⟩, mem_iUnion] at hxq
      obtain ⟨k, v, hv⟩ := hxq
      exact ⟨⟨p, hp⟩, k, v, hjinj ((hd _ k v).trans hv)⟩
    · rw [Flow.apply_mem_stableSet_iff, ← hv]
      have := hrange p k v
      rwa [← hd p k v] at this

end IsWeinsteinDomain

end SymplecticGeometry

end
