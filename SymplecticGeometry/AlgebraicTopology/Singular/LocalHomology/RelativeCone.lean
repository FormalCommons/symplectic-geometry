/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ChainMap
import TauCeti.Topology.Sheaves.KSheaf.ShortExact

/-!
# The relative cone K-presheaf

Let `X` be a closed subset and `N` any subset of a space `M`. On the one-point compactification
`OnePoint X`, a compact set `K` meets `M` in the subset `K ∩ X`, the image in `M` of its trace on
`X` (`SymplecticGeometry.relativeConeSupport`), which takes closed values. For an integer `p`,
the relative singular chains `C_(p - •)(N, N ∖ K)` and `C_(p - •)(M, M ∖ K)` are K-presheaves
on `OnePoint X` (Tau Ceti's `TauCeti.localChainKPresheaf`), and the inclusion of `N` in `M`
induces a morphism between them (`SymplecticGeometry.relativeConeInclusion`, an instance of
`TauCeti.localChainKPresheafMap`). Its objectwise
mapping cone is the *relative cone K-presheaf* (`SymplecticGeometry.relativeConeKPresheaf`), whose
term in degree `k` on `K` is `C_(p - 1 - k)(N, N ∖ K) ⊕ C_(p - k)(M, M ∖ K)`.

For an `(n + 1)`-dimensional manifold `M` with boundary, `N` a subset of its boundary and
`p = n + 1`, this is the complex of Pardon's relative Poincaré–Lefschetz duality
[Pardon2016, Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4)]. Its homotopy K-sheaf axioms need
nothing of the manifold, so this file states them for any space `M` and any closed `X ⊆ M` that
is Hausdorff and weakly locally compact, when filtered colimits of coefficients exist and are
exact (`SymplecticGeometry.isHomotopyKSheaf_relativeConeKPresheaf`): both
K-presheaves of relative chains are homotopy K-sheaves by Pardon's Lemma A.6.3 (Lemma A.6.2 in
arXiv:1309.2370v4), Tau Ceti's `TauCeti.isHomotopyKSheaf_localChainKPresheaf`, and mapping cones
of homotopy K-sheaves are homotopy K-sheaves
(`TopCat.KPresheaf.isHomotopyKSheaf_mappingConeFunctor`, Pardon's Lemma A.2.11). The construction
and this argument follow Tau Ceti's absolute partial virtual complexes, the mapping cone of the
chains on the boundary of a deformation space
(`TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualComplex` and
`TauCeti.ImplicitAtlasWithBoundary.isHomotopyKSheaf_absolutePartialVirtualComplex`), with a closed
subset of a space in place of an implicit atlas. In the same way,
`SymplecticGeometry.isClosed_relativeConeSupport` and
`SymplecticGeometry.exists_mem_compactNhds_disjoint_relativeConeSupport` follow
`TauCeti.ImplicitAtlas.Core.isClosed_deformationSupport` and
`TauCeti.ImplicitAtlas.Core.exists_mem_compactNhds_disjoint_deformationSupport`, and
`SymplecticGeometry.isHomotopyKSheaf_localChainKPresheaf_relativeConeSupportOf` follows
`TauCeti.ImplicitAtlasWithBoundary.isHomotopyKSheaf_boundaryPartialComplex`.

## Main definitions

* `SymplecticGeometry.relativeConeSupport X`: the monotone map `K ↦ K ∩ X` from the compact
  subsets of `OnePoint X` to the subsets of `M`.
* `SymplecticGeometry.relativeConeInclusion R X N p`: the morphism
  `C_(p - •)(N, N ∖ K) ⟶ C_(p - •)(M, M ∖ K)` of K-presheaves on `OnePoint X` induced by the
  inclusion of `N`.
* `SymplecticGeometry.relativeConeKPresheaf R X N p`: its mapping cone.

## Main results

* `SymplecticGeometry.isHomotopyKSheaf_relativeConeKPresheaf`: for `X` closed in `M`, Hausdorff
  and weakly locally compact, with filtered colimits of coefficients that exist and are exact, the
  relative cone K-presheaf is a homotopy K-sheaf.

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

/-- The preimage of `K ∩ X` under the inclusion of `N` in `M` lies in `relativeConeSupportOf`. -/
lemma subtypeVal_preimage_relativeConeSupport_subset (K : Compacts (OnePoint X)) :
    ContinuousMap.subtypeVal N ⁻¹' relativeConeSupport X K ⊆ relativeConeSupportOf X N K :=
  fun x hx ↦ by rwa [relativeConeSupportOf_apply, mem_preimage, ← ContinuousMap.subtypeVal_apply]

/-- The morphism `C_(p - •)(N, N ∖ K) ⟶ C_(p - •)(M, M ∖ K)` of K-presheaves on `OnePoint X`
induced by the inclusion of `N` in `M`, where `K` stands for the subset `K ∩ X` of `M`. -/
def relativeConeInclusion :
    localChainKPresheaf (X := TopCat.of (OnePoint X)) R (relativeConeSupportOf X N) p ⟶
      localChainKPresheaf (X := TopCat.of (OnePoint X)) R (relativeConeSupport X) p :=
  localChainKPresheafMap R (ContinuousMap.subtypeVal N)
    (subtypeVal_preimage_relativeConeSupport_subset X N) p

lemma relativeConeInclusion_def :
    relativeConeInclusion R X N p = localChainKPresheafMap R (ContinuousMap.subtypeVal N)
      (subtypeVal_preimage_relativeConeSupport_subset X N) p :=
  (rfl)

@[simp]
lemma relativeConeInclusion_app (K : (Compacts (TopCat.of (OnePoint X)))ᵒᵖ) :
    (relativeConeInclusion R X N p).app K =
      extendMap (localChainMap R (ContinuousMap.subtypeVal N)
        (subtypeVal_preimage_relativeConeSupport_subset X N K.unop)) _ := by
  rw [relativeConeInclusion_def, localChainKPresheafMap_app]

/-- The relative cone K-presheaf on the one-point compactification of `X ⊆ M`, for `N ⊆ M`: on a
compact set `K`, the mapping cone of the map `C_(p - •)(N, N ∖ K) ⟶ C_(p - •)(M, M ∖ K)` induced
by the inclusion of `N`, where `K` stands for the subset `K ∩ X` of `M`. Its term in degree `k`
is `C_(p - 1 - k)(N, N ∖ K) ⊕ C_(p - k)(M, M ∖ K)`. -/
-- The body is exposed so that the values are definitionally mapping cones: the statement of
-- `relativeConeKPresheaf_map`, a map between values, typechecks only then.
@[expose]
def relativeConeKPresheaf : TopCat.KPresheaf (CochainComplex A ℤ) (TopCat.of (OnePoint X)) :=
  NatTrans.mappingConeFunctor (relativeConeInclusion R X N p)

lemma relativeConeKPresheaf_def :
    relativeConeKPresheaf R X N p = NatTrans.mappingConeFunctor (relativeConeInclusion R X N p) :=
  (rfl)

@[simp]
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
  rw [relativeConeSupport_apply] at hTK
  obtain ⟨L, hL, hLT⟩ := K.exists_mem_compactNhds_disjoint hT'.isClosed
    (disjoint_image_right.2 (disjoint_image_left.1 hTK.symm))
  refine ⟨L, hL, ?_⟩
  rw [relativeConeSupport_apply]
  exact (disjoint_image_left.2 (disjoint_image_right.1 hLT)).symm

/-- `K ↦ C_(p - •)(M, M ∖ (K ∩ X))` is a homotopy K-sheaf on `OnePoint X` for `X` closed,
Hausdorff and weakly locally compact. -/
theorem isHomotopyKSheaf_localChainKPresheaf_relativeConeSupport (hX : IsClosed X) :
    TopCat.KPresheaf.IsHomotopyKSheaf
      (localChainKPresheaf (X := TopCat.of (OnePoint X)) R (relativeConeSupport X) p) :=
  isHomotopyKSheaf_localChainKPresheaf R _ p relativeConeSupport_bot
    (fun K L ↦ (relativeConeSupport_sup K L).subset)
    (fun K L ↦ (relativeConeSupport_inf K L).symm.subset) (isClosed_relativeConeSupport hX)
    fun K _ hT hTK ↦ exists_mem_compactNhds_disjoint_relativeConeSupport hX K hT hTK

/-- `K ↦ C_(p - •)(N, N ∖ (K ∩ X))` is a homotopy K-sheaf on `OnePoint X` for `X` closed,
Hausdorff and weakly locally compact. -/
theorem isHomotopyKSheaf_localChainKPresheaf_relativeConeSupportOf (hX : IsClosed X) :
    TopCat.KPresheaf.IsHomotopyKSheaf
      (localChainKPresheaf (X := TopCat.of (OnePoint X)) R (relativeConeSupportOf X N) p) :=
  isHomotopyKSheaf_localChainKPresheaf R _ p (by simp) (fun K L ↦ by simp [preimage_union])
    (fun K L ↦ by simp [preimage_inter])
    (fun K ↦ (isClosed_relativeConeSupport hX K).preimage continuous_subtypeVal)
    fun K T hT hTK ↦
      let ⟨L, hL, hTL⟩ := exists_mem_compactNhds_disjoint_relativeConeSupport hX K
        (hT.image continuous_subtypeVal) (disjoint_image_left.2 hTK)
      ⟨L, hL, disjoint_image_left.1 hTL⟩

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
