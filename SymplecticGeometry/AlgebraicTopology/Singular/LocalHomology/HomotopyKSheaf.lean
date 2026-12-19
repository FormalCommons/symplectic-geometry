/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.HomotopyKSheaf

/-!
# Local chain K-presheaves along pairs and along preimages and images of supports

Tau Ceti's `TauCeti.localChainKPresheaf R Z p` sends a compact set `K` to the relative singular
chains `C_(p - •)(M, M ∖ Z K)`, and `TauCeti.isHomotopyKSheaf_localChainKPresheaf` says that it is
a homotopy K-sheaf under conditions on `Z`. This file makes both easier to apply to families of
pairs that are not literally of the form `(M, M ∖ Z K)`.

* `TauCeti.complPairDiagramChainsIso`: the relative chains of Tau Ceti's pairs
  `TauCeti.complPairDiagram` along `Z`, extended to cochain degrees `p - •`, are the local chain
  K-presheaf.
* `TauCeti.isoComplPairDiagramOfHomeomorph`: a diagram of pairs whose ambient spaces are
  identified with `N` by homeomorphisms that carry the subspaces onto the complements of sets
  `W j`, compatibly with the maps of the diagram, is isomorphic to `complPairDiagram` along `W`.
* `TauCeti.isHomotopyKSheaf_localChainKPresheaf_of_preimage`: the conditions of
  `TauCeti.isHomotopyKSheaf_localChainKPresheaf` pass from `Z` to its preimages `f ⁻¹' Z K` under
  a continuous map `f`.
* `TauCeti.isHomotopyKSheaf_localChainKPresheaf_of_image`: they pass from `W` to its images
  `q '' W K` under a proper map `q`, when each `W K` is the full preimage of its image.

The comparison `TauCeti.complPairDiagramChainsIso` rewrites the singular chain functor through
`TopPair.toSSetPair` and compares componentwise by identities, as in the proof of Tau Ceti's
`TauCeti.localChainKPresheaf.isColimitCoconeOfCompacts`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Lemma A.6.3][Pardon2016]
-/

public section

noncomputable section

open CategoryTheory Opposite Set TopologicalSpace

universe w v u

namespace TauCeti

variable {M N P : Type w} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

/-! ### Comparison with diagrams of pairs -/

section Pairs

variable {J : Type*} [Category J] {W : J → Set N} (hW : ∀ ⦃i j⦄, (i ⟶ j) → W j ⊆ W i)

/-- A diagram `F` of pairs is isomorphic to the pairs `(N, N ∖ W j)` of `complPairDiagram`, given
homeomorphisms `e j` of the ambient spaces of `F` with `N` that carry the subspaces onto the
complements of the sets `W j` and commute with the maps of `F`. -/
def isoComplPairDiagramOfHomeomorph (F : J ⥤ TopPair.{w})
    (e : ∀ j, (F.obj j).fst ≃ₜ TopCat.of N)
    (he : ∀ j x, x ∈ range (F.obj j).map ↔ e j x ∈ (W j)ᶜ)
    (hnat : ∀ ⦃i j⦄ (f : i ⟶ j) x, e j (TopPair.Hom.fst (F.map f) x) = e i x) :
    F ≅ complPairDiagram hW :=
  have hc j y : TopPair.Hom.fst
      (TopPair.isoOfSubsetRange (F.obj j) ≪≫ TopPair.ofSubsetIso (e j) (he j)).hom y = e j y := by
    rw [Iso.trans_hom, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
      TopPair.isoOfSubsetRange_hom_fst_apply, TopPair.ofSubsetIso_hom]
    exact TopPair.ofSubsetMap_fst_apply _ _ y
  have hd ⦃i j⦄ (f : i ⟶ j) y : TopPair.Hom.fst ((complPairDiagram hW).map f) y = y := by
    rw [complPairDiagram_map]
    exact TopPair.ofSubsetMap_fst_apply _ _ y
  NatIso.ofComponents
    (fun j ↦ TopPair.isoOfSubsetRange (F.obj j) ≪≫ TopPair.ofSubsetIso (e j) (he j))
    fun f ↦ TopPair.hom_ext_of_fst _ (ConcreteCategory.hom_ext _ _ fun x ↦ by
      refine (hc _ _).trans ((hnat f x).trans ?_)
      rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
      exact ((hd f _).trans (hc _ x)).symm)

end Pairs

variable {A : Type u} [Category.{v} A] [Limits.HasCoproducts.{w} A] [Abelian A] (R : A)
  {X : TopCat.{w}}

/-- The relative singular chains of the pairs `(M, M ∖ Z K)` of `complPairDiagram`, extended to
cochain degrees `p - •`, are the local chain K-presheaf `localChainKPresheaf R Z p`. -/
def complPairDiagramChainsIso (Z : Compacts X →o Set M) (p : ℤ) :
    complPairDiagram (K := fun K : (Compacts X)ᵒᵖ ↦ Z K.unop)
        (fun _ _ h ↦ Z.monotone (leOfHom h.unop)) ⋙
      (TopPair.singularChainComplexFunctor A).obj R ⋙
        (ComplexShape.embeddingUpIntLE p).extendFunctor A ≅ localChainKPresheaf R Z p := by
  -- `TopPair.singularChainComplexFunctor` is a `def`; through `toSSetPair` its values and maps
  -- are those of `localChainKPresheaf` by definition, as in Tau Ceti's
  -- `TauCeti.localChainKPresheaf.isColimitCoconeOfCompacts`
  rw [TopPair.singularChainComplexFunctor_obj_eq_toSSetPair_comp]
  exact NatIso.ofComponents (fun _ ↦ Iso.refl _) fun h ↦
    (Category.comp_id _).trans ((congrArg (HomologicalComplex.extendMap · _)
      (localChainRestriction_def _ _).symm).trans (Category.id_comp _).symm)

/-! ### Preimages and images of supports -/

section Supports

variable {Z : Compacts X →o Set M} {W : Compacts X →o Set N}

/-- The compact-neighbourhood condition of `isHomotopyKSheaf_localChainKPresheaf` passes from `Z`
to its preimages `W K = f ⁻¹' Z K` under a continuous map `f`. -/
lemma exists_mem_compactNhds_disjoint_of_preimage {f : N → M} (hf : Continuous f)
    (hW : ∀ K, W K = f ⁻¹' Z K)
    (hnhds : ∀ (K : Compacts X) (T : Set M), IsCompact T → Disjoint T (Z K) →
      ∃ L ∈ K.compactNhds, Disjoint T (Z L))
    (K : Compacts X) (T : Set N) (hT : IsCompact T) (hTK : Disjoint T (W K)) :
    ∃ L ∈ K.compactNhds, Disjoint T (W L) := by
  obtain ⟨L, hL, hLT⟩ := hnhds K (f '' T) (hT.image hf)
    (disjoint_left.2 fun _ ⟨x, hx, hxe⟩ hz ↦
      disjoint_left.1 hTK hx (by rw [hW, mem_preimage, hxe]; exact hz))
  exact ⟨L, hL, disjoint_left.2 fun x hx hz ↦
    disjoint_left.1 hLT (mem_image_of_mem _ hx) (by rwa [hW, mem_preimage] at hz)⟩

/-- The compact-neighbourhood condition of `isHomotopyKSheaf_localChainKPresheaf` passes from `W`
to its images `V K = q '' W K` under a proper map `q`. -/
lemma exists_mem_compactNhds_disjoint_of_image {q : N → P} (hq : IsProperMap q)
    {V : Compacts X →o Set P} (hV : ∀ K, V K = q '' W K)
    (hnhds : ∀ (K : Compacts X) (T : Set N), IsCompact T → Disjoint T (W K) →
      ∃ L ∈ K.compactNhds, Disjoint T (W L))
    (K : Compacts X) (T : Set P) (hT : IsCompact T) (hTK : Disjoint T (V K)) :
    ∃ L ∈ K.compactNhds, Disjoint T (V L) := by
  obtain ⟨L, hL, hLT⟩ := hnhds K _ (hq.isCompact_preimage hT)
    (disjoint_left.2 fun x hx hxK ↦ disjoint_left.1 hTK hx (by rw [hV]; exact ⟨x, hxK, rfl⟩))
  refine ⟨L, hL, disjoint_left.2 fun y hy hyL ↦ ?_⟩
  rw [hV] at hyL
  obtain ⟨x, hx, rfl⟩ := hyL
  exact disjoint_left.1 hLT hy hx

variable [T2Space X] (p : ℤ)

/-- **Local chains along preimages form a homotopy K-sheaf.** If `Z` satisfies the conditions of
`isHomotopyKSheaf_localChainKPresheaf` and `f : N → M` is continuous, then the local chains
`K ↦ C_(p - •)(N, N ∖ f ⁻¹' Z K)` form a homotopy K-sheaf. -/
theorem isHomotopyKSheaf_localChainKPresheaf_of_preimage {f : N → M} (hf : Continuous f)
    (hW : ∀ K, W K = f ⁻¹' Z K) (hbot : Z ⊥ = ∅)
    (hsup : ∀ K L, Z (K ⊔ L) ⊆ Z K ∪ Z L) (hinf : ∀ K L, Z K ∩ Z L ⊆ Z (K ⊓ L))
    (hclosed : ∀ K, IsClosed (Z K))
    (hnhds : ∀ (K : Compacts X) (T : Set M), IsCompact T → Disjoint T (Z K) →
      ∃ L ∈ K.compactNhds, Disjoint T (Z L)) :
    (localChainKPresheaf R W p).IsHomotopyKSheaf := by
  refine isHomotopyKSheaf_localChainKPresheaf R W p (by rw [hW, hbot, preimage_empty])
    (fun K L ↦ ?_) (fun K L ↦ ?_) (fun K ↦ ?_) (exists_mem_compactNhds_disjoint_of_preimage hf hW
      hnhds)
  · rw [hW, hW, hW, ← preimage_union]
    exact preimage_mono (hsup K L)
  · rw [hW, hW, hW, ← preimage_inter]
    exact preimage_mono (hinf K L)
  · rw [hW]
    exact (hclosed K).preimage hf

/-- **Local chains along proper images form a homotopy K-sheaf.** If `W` satisfies the conditions
of `isHomotopyKSheaf_localChainKPresheaf`, `q : N → P` is proper, and each `W K` is the full
preimage of its image, then the local chains `K ↦ C_(p - •)(P, P ∖ q '' W K)` form a homotopy
K-sheaf. -/
theorem isHomotopyKSheaf_localChainKPresheaf_of_image {q : N → P} (hq : IsProperMap q)
    {V : Compacts X →o Set P} (hV : ∀ K, V K = q '' W K) (hsat : ∀ K, q ⁻¹' (q '' W K) ⊆ W K)
    (hbot : W ⊥ = ∅) (hsup : ∀ K L, W (K ⊔ L) ⊆ W K ∪ W L)
    (hinf : ∀ K L, W K ∩ W L ⊆ W (K ⊓ L)) (hclosed : ∀ K, IsClosed (W K))
    (hnhds : ∀ (K : Compacts X) (T : Set N), IsCompact T → Disjoint T (W K) →
      ∃ L ∈ K.compactNhds, Disjoint T (W L)) :
    (localChainKPresheaf R V p).IsHomotopyKSheaf := by
  refine isHomotopyKSheaf_localChainKPresheaf R V p (by rw [hV, hbot, image_empty])
    (fun K L ↦ ?_) (fun K L ↦ ?_) (fun K ↦ ?_) (exists_mem_compactNhds_disjoint_of_image hq hV
      hnhds)
  · rw [hV, hV, hV, ← image_union]
    exact image_mono (hsup K L)
  · rw [hV, hV, hV]
    rintro _ ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, hinf K L ⟨hx, hsat L hy⟩, rfl⟩
  · rw [hV]
    exact hq.isClosedMap _ (hclosed K)

end Supports

end TauCeti
