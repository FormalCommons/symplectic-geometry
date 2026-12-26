/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.OrientationSheaf
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.RelativeHomology

/-!
# A relative class giving the germs of a section of the orientation sheaf

Let `M` be a Hausdorff `(n + 1)`-manifold with boundary, `k` a ring, `s` a section of the
orientation sheaf `orientationSheaf k M I` over an open set `U`, and `K ⊆ U` compact. This file
gives a class `α ∈ H_(n+1)(M, (M ∖ K) ∪ ∂M; k)` whose image in `H_(n+1)(M, M ∖ x; k)` is the germ
of `s` at `x`, read through `orientationSheafStalkIsoOfMemInterior`, for every point `x` of the
interior of `M` that lies in `K`
(`SymplecticGeometry.exists_singularHomology_eq_germ_orientationSheaf`).

The class comes from the relative cone at `N = ∂M`. The orientation sheaf is the sheaf of the
K-sheaf `K ↦ H⁰(cone(C_(n + 1 - •)(N, N ∖ K) ⟶ C_(n + 1 - •)(M, M ∖ K)))`
(`SymplecticGeometry.orientationSheafRelativeConeIso`), so `s` has a component on `K` in the
cohomology of the cone at `K`. Its image under
`SymplecticGeometry.relativeConeHomologyZeroToRelHomology` is `α`, and the germs of `s` at the
interior points of `K` are the restrictions of that component to the points, which
`SymplecticGeometry.relativeConeHomologyZeroToRelHomology_comp_singularHomologyMap` computes.

For `M` charted on the half-space `{x | 0 ≤ f x}` of a nonzero functional `f`, with the model
`f.halfSpaceModelWithCorners hf`, the compact set can be taken to be a neighbourhood of a given
point `z ∈ U` inside a given neighbourhood of `z`
(`SymplecticGeometry.exists_isCompact_singularHomology_eq_germ_orientationSheaf`). With
`P = (M ∖ K) ∪ ∂M` and `Q = M ∖ K`, the hypotheses `hs`, `hP` and `hQ` of
`SymplecticGeometry.orientationSheafBoundaryMap_germ_eq_of_singularHomologyδOfSubset` then hold
at a boundary point `z`: this is the reading of the boundary map of orientation sheaves through
the triple `(M, (M ∖ K) ∪ ∂M, M ∖ K)` that Pardon uses to define it.

## Main results

* `SymplecticGeometry.exists_singularHomology_eq_germ_orientationSheaf`: for a compact `K ⊆ U`,
  a class of `H_(n+1)(M, (M ∖ K) ∪ ∂M; k)` that gives the germs of `s` at the interior points of
  `K`.
* `SymplecticGeometry.exists_isCompact_singularHomology_eq_germ_orientationSheaf`: its form for
  the half-space model, with `K` a compact neighbourhood of a point inside a neighbourhood of it.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition A.6.2 (the orientation sheaf of a manifold
  with boundary and its boundary map, through the connecting map of the pair `(M, ∂M)`, on a
  compact `K` that of the triple `(M, (M ∖ K) ∪ ∂M, M ∖ K)`).
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace Set TauCeti
open scoped Manifold Topology

universe w

namespace SymplecticGeometry

section EuclideanHalfSpace

variable {n : ℕ} {M : Type w} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  (k : Type w) [Ring k]

/-- **A relative class giving the germs of a section of the orientation sheaf.** Let `M` be a
Hausdorff `(n + 1)`-manifold with boundary, `I` a model on a space of dimension `n + 1` that gives
`M` the interior of `𝓡∂ (n + 1)`, `s` a section of `orientationSheaf k M I` over an open `U`, and
`K ⊆ U` compact. There is a class `α ∈ H_(n+1)(M, (M ∖ K) ∪ ∂M; k)` whose image in
`H_(n+1)(M, M ∖ x; k)` is the germ of `s` at `x`, read through
`orientationSheafStalkIsoOfMemInterior`, for every point `x` of the interior of `M` outside
`(M ∖ K) ∪ ∂M`, that is, in `K`. -/
theorem exists_singularHomology_eq_germ_orientationSheaf (hE : Module.finrank ℝ E = n + 1)
    (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) {U : Opens M}
    (s : (orientationSheaf k M I).presheaf.obj (op U)) {K : Set M} (hK : IsCompact K)
    (hKU : K ⊆ U) :
    ∃ α : ↑((TopPair.ofSubset (X := TopCat.of M) (Kᶜ ∪ (𝓡∂ (n + 1)).boundary M)).singularHomology
        (ModuleCat.of k k) (n + 1)),
      ∀ (x : I.interior M) (hxU : x.val ∈ U) (hxP : x.val ∉ Kᶜ ∪ (𝓡∂ (n + 1)).boundary M),
        ((orientationSheaf k M I).presheaf.germ U x.val hxU ≫
          (orientationSheafStalkIsoOfMemInterior k M I x).hom ≫
          eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x.val} : Set M)) hE)) s =
        TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) (subset_compl_singleton_iff.2 hxP))
          (ModuleCat.of k k) (n + 1) α := by
  have hN := isTameBoundarySubset_boundary (n := n) M
  let KC : Compacts M := ⟨K, hK⟩
  refine ⟨relativeConeHomologyZeroToRelHomology (ModuleCat.of k k) ((𝓡∂ (n + 1)).boundary M)
      (Compacts.coeOrderHom (TopCat.of M)) n KC
      ((eqToHom (congrArg (fun P ↦ P.obj (op U))
          (relativeConeHomologyZeroSheaf_presheaf (ModuleCat.of k k) hN)) ≫
        (relativeConeHomologyZeroKSheaf (ModuleCat.of k k) hN).obj.kRestrict U KC hKU ≫
        eqToHom (congrArg (fun P ↦ P.obj (op KC))
          (relativeConeHomologyZeroKSheaf_obj (ModuleCat.of k k) hN)))
        ((orientationSheafRelativeConeIso k hE hI).hom.hom.app (op U) s)), fun x hxU hxP ↦ ?_⟩
  have hxK : x.val ∈ K := by
    by_contra h
    exact hxP (Or.inl h)
  have hxN : x.val ∉ (𝓡∂ (n + 1)).boundary M := fun h ↦ hxP (Or.inr h)
  have hLK : ({x.val} : Compacts M) ≤ KC := Compacts.singleton_le_iff.2 hxK
  have hL : Disjoint ((𝓡∂ (n + 1)).boundary M)
      (Compacts.coeOrderHom (TopCat.of M) ({x.val} : Compacts M)) := by
    rw [Compacts.coeOrderHom_singleton]
    exact disjoint_singleton_right.2 hxN
  have key := relativeConeHomologyZeroToRelHomology_comp_singularHomologyMap
    (ModuleCat.of k k) n hLK hL
  have hG := orientationSheafRelativeConeIso_hom_app_comp_germ k hE hI U x hxU
  rw [relativeConeHomologyZeroIsoOfNotMem_hom _ _ _ hL,
    germ_relativeConeHomologyZeroSheafStalkIso_hom_assoc,
    ← (relativeConeHomologyZeroKSheaf (ModuleCat.of k k) hN).obj.kRestrict_map_assoc U
      (homOfLE hLK).op hKU,
    Functor.congr_hom (relativeConeHomologyZeroKSheaf_obj _ hN) (homOfLE hLK).op] at hG
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hG
  suffices h : (orientationSheafRelativeConeIso k hE hI).hom.hom.app (op U) ≫
      eqToHom (congrArg (fun P ↦ P.obj (op U))
        (relativeConeHomologyZeroSheaf_presheaf (ModuleCat.of k k) hN)) ≫
      (relativeConeHomologyZeroKSheaf (ModuleCat.of k k) hN).obj.kRestrict U KC hKU ≫
      eqToHom (congrArg (fun P ↦ P.obj (op KC))
        (relativeConeHomologyZeroKSheaf_obj (ModuleCat.of k k) hN)) ≫
      relativeConeHomologyZeroToRelHomology (ModuleCat.of k k) ((𝓡∂ (n + 1)).boundary M)
        (Compacts.coeOrderHom (TopCat.of M)) n KC ≫
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) (subset_compl_singleton_iff.2 hxP))
        (ModuleCat.of k k) (n + 1) =
      (orientationSheaf k M I).presheaf.germ U x.val hxU ≫
        (orientationSheafStalkIsoOfMemInterior k M I x).hom ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x.val} : Set M)) hE) from
    (ConcreteCategory.congr_hom h s).symm
  rw [← hG]
  refine whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _ ?_)))
  -- changing the target of the inclusion of pairs along `coeOrderHom {x} = {x}`
  have hmap : ∀ (S : Set M) (hS : S = {x.val}) (h : Kᶜ ∪ (𝓡∂ (n + 1)).boundary M ⊆ Sᶜ),
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) h)
          (ModuleCat.of k k) (n + 1) ≫
          eqToHom (congrArg (fun s ↦ localHomology (ModuleCat.of k k) s (n + 1)) hS) =
        TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) (subset_compl_singleton_iff.2 hxP))
          (ModuleCat.of k k) (n + 1) := by
    rintro _ rfl _
    exact Category.comp_id _
  rw [← hmap _ (Compacts.coeOrderHom_singleton x.val)
    (union_subset (compl_subset_compl.2 hLK) hL.subset_compl_right)]
  -- `key`, whose restriction map of the cone is that of `relativeConeKPresheafOf _ ⋙
  -- homologyFunctor _ _ 0` by the definition of `Functor.comp`, with its support map written on
  -- `TopCat.of M`
  exact (Category.assoc _ _ _).symm.trans ((key =≫ _).trans (Category.assoc _ _ _))

end EuclideanHalfSpace

section HalfSpace

variable {n : ℕ} (k : Type w) [Ring k] {M : Type w} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : StrongDual ℝ E} (hf : f ≠ 0) [ChartedSpace {x : E | 0 ≤ f x} M]

/-- **A relative class giving the germs of a section of the orientation sheaf near a point.** Let
`M` be a Hausdorff space charted on the half-space `{x | 0 ≤ f x}` of a nonzero functional `f` on
a space of dimension `n + 1`, with the model `I = f.halfSpaceModelWithCorners hf`, `s` a section
of `orientationSheaf k M I` over an open `U`, `z ∈ U` and `W` a neighbourhood of `z`. There are a
compact neighbourhood `K ⊆ U ∩ W` of `z` and a class `α ∈ H_(n+1)(M, (M ∖ K) ∪ ∂M; k)` whose image
in `H_(n+1)(M, M ∖ x; k)` is the germ of `s` at `x`, read through
`orientationSheafStalkIsoOfMemInterior`, for every point `x` of the interior of `M` outside
`(M ∖ K) ∪ ∂M`, that is, in `K`.

For `z ∈ ∂M`, `P = (M ∖ K) ∪ ∂M` and `Q = M ∖ K`, this gives the hypotheses `hs`, `hP` and `hQ`
of `orientationSheafBoundaryMap_germ_eq_of_singularHomologyδOfSubset`. -/
theorem exists_isCompact_singularHomology_eq_germ_orientationSheaf
    (hn : Module.finrank ℝ E = n + 1) {U : Opens M}
    (s : (orientationSheaf k M (f.halfSpaceModelWithCorners hf)).presheaf.obj (op U))
    {z : M} (hz : z ∈ U) {W : Set M} (hW : W ∈ 𝓝 z) :
    ∃ K : Set M, IsCompact K ∧ K ∈ 𝓝 z ∧ K ⊆ U ∧ K ⊆ W ∧
      ∃ α : ↑((TopPair.ofSubset (X := TopCat.of M)
          (Kᶜ ∪ (f.halfSpaceModelWithCorners hf).boundary M)).singularHomology
          (ModuleCat.of k k) (n + 1)),
        ∀ (x : (f.halfSpaceModelWithCorners hf).interior M) (hxU : x.val ∈ U)
          (hxP : x.val ∉ Kᶜ ∪ (f.halfSpaceModelWithCorners hf).boundary M),
          ((orientationSheaf k M (f.halfSpaceModelWithCorners hf)).presheaf.germ U x.val hxU ≫
            (orientationSheafStalkIsoOfMemInterior k M _ x).hom ≫
            eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x.val} : Set M)) hn)) s =
          TopPair.singularHomologyMap
            (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) (subset_compl_singleton_iff.2 hxP))
            (ModuleCat.of k k) (n + 1) α := by
  let := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf hn M
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  obtain ⟨K, hKz, hKUW, hK⟩ := local_compact_nhds (Filter.inter_mem (U.isOpen.mem_nhds hz) hW)
  rw [← ContinuousLinearMap.boundary_euclideanHalfSpaceChartedSpace hf hn M]
  exact ⟨K, hK, hKz, fun y hy ↦ (hKUW hy).1, fun y hy ↦ (hKUW hy).2,
    exists_singularHomology_eq_germ_orientationSheaf k hn
      (ContinuousLinearMap.interiorOpens_euclideanHalfSpaceChartedSpace hf hn M).symm s hK
      (fun y hy ↦ (hKUW hy).1)⟩

end HalfSpace

end SymplecticGeometry

end
