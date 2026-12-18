/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.HomotopyKSheaf
import TauCeti.Topology.Sheaves.KSheaf.ShortExact

/-!
# The relative cone K-presheaf

Let `X` be a closed subset and `N` any subset of a space `M`. On the one-point compactification
`OnePoint X`, a compact set `K` meets `M` in the subset `K ∩ X`, the image in `M` of its trace on
`X` (`SymplecticGeometry.relativeConeSupport`), which takes closed values. For an integer `p`,
the relative singular chains `C_(p - •)(N, N ∖ K)` and `C_(p - •)(M, M ∖ K)` are K-presheaves
on `OnePoint X` (Tau Ceti's `TauCeti.localChainKPresheaf`), and the inclusion of `N` in `M`
induces a morphism between them (`SymplecticGeometry.relativeConeInclusion`). Its objectwise
mapping cone is the *relative cone K-presheaf* (`SymplecticGeometry.relativeConeKPresheaf`), whose
term in degree `k` on `K` is `C_(p - 1 - k)(N, N ∖ K) ⊕ C_(p - k)(M, M ∖ K)`.

For an `(n + 1)`-dimensional manifold `M` with boundary, `N` a subset of its boundary and
`p = n + 1`, this is the complex of Pardon's relative Poincaré–Lefschetz duality
[Pardon2016, Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4)]. Its homotopy K-sheaf axioms need
nothing of the manifold, so this file states them for any Hausdorff space `M`
(`SymplecticGeometry.isHomotopyKSheaf_relativeConeKPresheaf`): both K-presheaves of relative
chains are homotopy K-sheaves by Pardon's Lemma A.6.3 (Lemma A.6.2 in arXiv:1309.2370v4), Tau
Ceti's `TauCeti.isHomotopyKSheaf_localChainKPresheaf`, and mapping cones of homotopy K-sheaves are
homotopy K-sheaves (`TopCat.KPresheaf.isHomotopyKSheaf_mappingConeFunctor`, Pardon's Lemma
A.2.11). The construction and this argument follow Tau Ceti's absolute partial virtual complexes,
the mapping cone of the chains on the boundary of a deformation space
(`TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualComplex` and
`TauCeti.ImplicitAtlasWithBoundary.isHomotopyKSheaf_absolutePartialVirtualComplex`), with a closed
subset of a space in place of an implicit atlas.

## Main definitions

* `SymplecticGeometry.relativeConeSupport X`: the monotone map `K ↦ K ∩ X` from the compact
  subsets of `OnePoint X` to the subsets of `M`.
* `SymplecticGeometry.relativeConeInclusion R X N p`: the morphism
  `C_(p - •)(N, N ∖ K) ⟶ C_(p - •)(M, M ∖ K)` of K-presheaves on `OnePoint X` induced by the
  inclusion of `N`.
* `SymplecticGeometry.relativeConeKPresheaf R X N p`: its mapping cone.

## Main results

* `SymplecticGeometry.isHomotopyKSheaf_relativeConeKPresheaf`: for `X` closed in a Hausdorff
  space, the relative cone K-presheaf is a homotopy K-sheaf.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemmas A.2.11, A.6.3 and A.6.4 (Lemmas A.2.11, A.6.2
  and A.6.3 in arXiv:1309.2370v4).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set TopologicalSpace HomologicalComplex TauCeti

universe w v u

namespace SymplecticGeometry

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {M : Type w} [TopologicalSpace M] (X : Set M) (N : Set M) (p : ℤ)

/-- The subset `K ∩ X` of `M` of a compact subset `K` of the one-point compactification
`OnePoint X` of a subset `X` of `M`: the image in `M` of the points of `X` that lie in `K`. -/
def relativeConeSupport : Compacts (OnePoint X) →o Set M :=
  ⟨fun K ↦ (↑) '' (((↑) : X → OnePoint X) ⁻¹' K), fun _ _ h ↦ image_mono (preimage_mono h)⟩

variable {X} in
lemma relativeConeSupport_apply (K : Compacts (OnePoint X)) :
    relativeConeSupport X K = (↑) '' (((↑) : X → OnePoint X) ⁻¹' K) :=
  (rfl)

variable {X} in
@[simp]
lemma mem_relativeConeSupport {K : Compacts (OnePoint X)} {x : M} :
    x ∈ relativeConeSupport X K ↔ ∃ hx : x ∈ X, ((⟨x, hx⟩ : X) : OnePoint X) ∈ K := by
  rw [relativeConeSupport_apply]
  simp

/-- The subset `N ∩ K ∩ X` of `N`, for a compact subset `K` of `OnePoint X`: the preimage of
`relativeConeSupport X K` in `N`. -/
def relativeConeSupportOf : Compacts (OnePoint X) →o Set N :=
  ⟨fun K ↦ (↑) ⁻¹' relativeConeSupport X K, fun _ _ h ↦ preimage_mono
    ((relativeConeSupport X).monotone h)⟩

variable {X N} in
@[simp]
lemma relativeConeSupportOf_apply (K : Compacts (OnePoint X)) :
    relativeConeSupportOf X N K = (↑) ⁻¹' relativeConeSupport X K :=
  (rfl)

/-- The morphism of pairs `(N, N ∖ (K ∩ X)) ⟶ (M, M ∖ (K ∩ X))` given by the inclusion of `N`. -/
abbrev relativeConeInclusionPair (K : Compacts (OnePoint X)) :
    TopPair.ofSubset ((relativeConeSupportOf X N K)ᶜ : Set (TopCat.of N)) ⟶
      TopPair.ofSubset ((relativeConeSupport X K)ᶜ : Set (TopCat.of M)) :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) fun _ h ↦ by
    rwa [relativeConeSupportOf_apply] at h

/-- The morphism `C_(p - •)(N, N ∖ K) ⟶ C_(p - •)(M, M ∖ K)` of K-presheaves on `OnePoint X`
induced by the inclusion of `N` in `M`, where `K` stands for the subset `K ∩ X` of `M`. -/
def relativeConeInclusion :
    localChainKPresheaf (X := TopCat.of (OnePoint X)) R (relativeConeSupportOf X N) p ⟶
      localChainKPresheaf (X := TopCat.of (OnePoint X)) R (relativeConeSupport X) p where
  app K := extendMap (TopPair.singularChainComplexMap
    (relativeConeInclusionPair X N K.unop) R) _
  naturality K L h := by
    rw [localChainKPresheaf_map, localChainKPresheaf_map, localChainRestriction_def,
      localChainRestriction_def]
    refine (extendMap_comp ..).symm.trans (Eq.trans ?_ (extendMap_comp ..))
    rw [← TopPair.singularChainComplexMap_comp, ← TopPair.singularChainComplexMap_comp]
    exact congrArg (fun f ↦ extendMap (TopPair.singularChainComplexMap f R) _)
      (TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ rfl)

lemma relativeConeInclusion_app (K : (Compacts (TopCat.of (OnePoint X)))ᵒᵖ) :
    (relativeConeInclusion R X N p).app K =
      extendMap (TopPair.singularChainComplexMap (relativeConeInclusionPair X N K.unop) R) _ :=
  (rfl)

/-- The relative cone K-presheaf on the one-point compactification of `X ⊆ M`, for `N ⊆ M`: on a
compact set `K`, the mapping cone of the map `C_(p - •)(N, N ∖ K) ⟶ C_(p - •)(M, M ∖ K)` induced
by the inclusion of `N`, where `K` stands for the subset `K ∩ X` of `M`. Its term in degree `k`
is `C_(p - 1 - k)(N, N ∖ K) ⊕ C_(p - k)(M, M ∖ K)`. -/
-- The body is exposed so that the values are definitionally mapping cones: the statement of
-- `relativeConeKPresheaf_map`, a map between values, typechecks only then.
@[expose]
def relativeConeKPresheaf : TopCat.KPresheaf (CochainComplex A ℤ) (TopCat.of (OnePoint X)) :=
  NatTrans.mappingConeFunctor (relativeConeInclusion R X N p)

lemma relativeConeKPresheaf_obj (K : (Compacts (TopCat.of (OnePoint X)))ᵒᵖ) :
    (relativeConeKPresheaf R X N p).obj K =
      CochainComplex.mappingCone ((relativeConeInclusion R X N p).app K) :=
  (rfl)

lemma relativeConeKPresheaf_map {K L : (Compacts (TopCat.of (OnePoint X)))ᵒᵖ} (h : K ⟶ L) :
    (relativeConeKPresheaf R X N p).map h =
      CochainComplex.mappingCone.map _ _
        ((localChainKPresheaf (X := TopCat.of (OnePoint X)) R (relativeConeSupportOf X N) p).map h)
        ((localChainKPresheaf (X := TopCat.of (OnePoint X)) R (relativeConeSupport X) p).map h)
        ((relativeConeInclusion R X N p).naturality h).symm :=
  (rfl)

/-! ### The homotopy K-sheaf axioms -/

section Homotopy

variable {X}

@[simp]
lemma relativeConeSupport_bot : relativeConeSupport X ⊥ = ∅ := by
  rw [relativeConeSupport_apply, Compacts.coe_bot, preimage_empty, image_empty]

@[simp]
lemma relativeConeSupport_sup (K L : Compacts (OnePoint X)) :
    relativeConeSupport X (K ⊔ L) = relativeConeSupport X K ∪ relativeConeSupport X L := by
  rw [relativeConeSupport_apply, relativeConeSupport_apply, relativeConeSupport_apply,
    Compacts.coe_sup, preimage_union, image_union]

variable [WeaklyLocallyCompactSpace X] [T2Space X]

@[simp]
lemma relativeConeSupport_inf (K L : Compacts (OnePoint X)) :
    relativeConeSupport X (K ⊓ L) = relativeConeSupport X K ∩ relativeConeSupport X L := by
  rw [relativeConeSupport_apply, relativeConeSupport_apply, relativeConeSupport_apply,
    Compacts.coe_inf, preimage_inter, image_inter Subtype.val_injective]

/-- The values of `relativeConeSupport` are closed when `X` is. -/
lemma isClosed_relativeConeSupport (hX : IsClosed X) (K : Compacts (OnePoint X)) :
    IsClosed (relativeConeSupport X K) :=
  hX.isClosedMap_subtypeVal _ (K.isCompact.isClosed.preimage OnePoint.continuous_coe)

/-- A compact subset of `M` disjoint from `K ∩ X` is disjoint from `L ∩ X` for some compact
neighbourhood `L` of `K` in `OnePoint X`, when `X` is closed. -/
lemma exists_mem_compactNhds_disjoint_relativeConeSupport (hX : IsClosed X)
    (K : Compacts (OnePoint X)) {T : Set M} (hT : IsCompact T)
    (hTK : Disjoint T (relativeConeSupport X K)) :
    ∃ L ∈ K.compactNhds, Disjoint T (relativeConeSupport X L) := by
  have hT' : IsCompact (((↑) : X → OnePoint X) '' ((↑) ⁻¹' T)) :=
    (hX.isClosedEmbedding_subtypeVal.isCompact_preimage hT).image OnePoint.continuous_coe
  obtain ⟨L, hL, hLT⟩ := K.exists_mem_compactNhds_disjoint hT'.isClosed <|
    Set.disjoint_left.2 fun _ hK ⟨y, hy, hyx⟩ ↦ Set.disjoint_left.1 hTK hy <| by
      rw [relativeConeSupport_apply]
      exact ⟨y, by rwa [mem_preimage, hyx], rfl⟩
  refine ⟨L, hL, Set.disjoint_left.2 fun x hx hxL ↦ ?_⟩
  rw [relativeConeSupport_apply] at hxL
  obtain ⟨y, hyL, rfl⟩ := hxL
  exact Set.disjoint_left.1 hLT hyL ⟨y, hx, rfl⟩

/-- `K ↦ C_(p - •)(M, M ∖ (K ∩ X))` is a homotopy K-sheaf on `OnePoint X` for `X` closed. -/
theorem isHomotopyKSheaf_localChainKPresheaf_relativeConeSupport (hX : IsClosed X) :
    TopCat.KPresheaf.IsHomotopyKSheaf
      (localChainKPresheaf (X := TopCat.of (OnePoint X)) R (relativeConeSupport X) p) :=
  isHomotopyKSheaf_localChainKPresheaf R _ p relativeConeSupport_bot
    (fun K L ↦ (relativeConeSupport_sup K L).subset)
    (fun K L ↦ (relativeConeSupport_inf K L).symm.subset) (isClosed_relativeConeSupport hX)
    fun K _ hT hTK ↦ exists_mem_compactNhds_disjoint_relativeConeSupport hX K hT hTK

/-- `K ↦ C_(p - •)(N, N ∖ (K ∩ X))` is a homotopy K-sheaf on `OnePoint X` for `X` closed. -/
theorem isHomotopyKSheaf_localChainKPresheaf_relativeConeSupportOf (hX : IsClosed X) :
    TopCat.KPresheaf.IsHomotopyKSheaf
      (localChainKPresheaf (X := TopCat.of (OnePoint X)) R (relativeConeSupportOf X N) p) :=
  isHomotopyKSheaf_localChainKPresheaf R _ p (by simp) (fun K L ↦ by simp [preimage_union])
    (fun K L ↦ by simp [preimage_inter])
    (fun K ↦ (isClosed_relativeConeSupport hX K).preimage continuous_subtypeVal)
    fun K T hT hTK ↦
      have hTK' : Disjoint (Subtype.val '' T) (relativeConeSupport X K) :=
        Set.disjoint_left.2 fun _ ⟨y, hy, hyx⟩ hxK ↦ Set.disjoint_left.1 hTK hy (by simp [hyx, hxK])
      let ⟨L, hL, hTL⟩ := exists_mem_compactNhds_disjoint_relativeConeSupport hX K
        (hT.image continuous_subtypeVal) hTK'
      ⟨L, hL, Set.disjoint_left.2 fun y hy hyL ↦ Set.disjoint_left.1 hTL ⟨y, hy, rfl⟩ hyL⟩

/-- **The relative cone K-presheaf is a homotopy K-sheaf.** For a closed subset `X` of a space
`M`, with `X` Hausdorff and weakly locally compact, and any `N ⊆ M`, the K-presheaf on
`OnePoint X` that sends `K` to the mapping cone of `C_(p - •)(N, N ∖ K) ⟶ C_(p - •)(M, M ∖ K)`,
with `K` standing for `K ∩ X`, satisfies Pardon's homotopy K-sheaf axioms (Definition A.2.5 of
[Pardon2016]), when filtered colimits exist and are exact in the category of coefficients. -/
theorem isHomotopyKSheaf_relativeConeKPresheaf [HasFilteredColimitsOfSize.{w, w} A]
    [AB5OfSize.{w, w} A] (hX : IsClosed X) :
    (relativeConeKPresheaf R X N p).IsHomotopyKSheaf :=
  TopCat.KPresheaf.isHomotopyKSheaf_mappingConeFunctor _
    (isHomotopyKSheaf_localChainKPresheaf_relativeConeSupportOf R N p hX)
    (isHomotopyKSheaf_localChainKPresheaf_relativeConeSupport R p hX)

end Homotopy

end SymplecticGeometry

end
