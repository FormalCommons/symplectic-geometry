/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.Triple
public import TauCeti.AlgebraicTopology.Singular.IntervalGenerator
import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.Connecting
import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePoint

/-!
# The connecting morphism on a local cross product with a path class

Let `x` be a point of a space `M` and `y` a point of a space `N`. The complement of `(x, y)` in
`M × N` contains `(M ∖ {x}) × N`, which gives the triple
`(M × N, M × N ∖ {(x, y)}, (M ∖ {x}) × N)` (`TauCeti.TopTriple.ofSubset`). This file computes its
connecting morphism `H_{k+1}(M × N, M × N ∖ {(x, y)}) ⟶ H_k(M × N ∖ {(x, y)}, (M ∖ {x}) × N)` on
the cross product `a × [τ]` (`SymplecticGeometry.localHomologyCrossAt`) of a local class
`a ∈ H_k(M, M ∖ {x})` with the class `[τ] ∈ H_1(N, N ∖ {y})` of a path `τ` whose endpoints avoid
`y` (the image of Tau Ceti's `TauCeti.cubeRelClass` under `TauCeti.pathPairHom τ`): it is
`(-1) ^ k • (j_{τ 1 *} a - j_{τ 0 *} a)`, where `j_t : (M, M ∖ {x}) ⟶
(M × N ∖ {(x, y)}, (M ∖ {x}) × N)` is the slice `m ↦ (m, t)` (`SymplecticGeometry.slicePairHom`).

The proof reads the local cross product as the cross product of the pairs `(M, M ∖ {x})` and
`(N, N ∖ {y})` (`SymplecticGeometry.localHomologyCrossAt_eq`), whose target pair
`(M × N, (M ∖ {x}) × N ∪ M × (N ∖ {y}))` is the same pair, so that the triple above is the
identity image of `TopPair.prodUnionTripleFst`. The connecting morphism of that triple on a cross
product of pairs is `(-1) ^ k` times the cross product with the boundary in the second factor
(`TopCat.singularHomologyCrossRelPair_comp_singularHomologyδ_comp_singularHomologyπ`); the boundary
of a path class is the difference of the classes of its endpoints
(`TauCeti.cubeRelClass_singularHomologyMap_pathPairHom_singularHomologyδ`); and the relative cross
product with the class of a point is the slice at that point
(`TopCat.singularHomologyCrossRel_singularHomology₀Section_one_uliftTensorSelfIso`).

## Main definitions

* `SymplecticGeometry.slicePairHom`: the slice `m ↦ (m, t)`, as a map of pairs
  `(M, M ∖ {x}) ⟶ (M × N ∖ {(x, y)}, (M ∖ {x}) × N)`.

## Main results

* `SymplecticGeometry.singularHomologyδOfSubset_localHomologyCrossAt_pathPairHom`: the connecting
  morphism of the triple on `a × [τ]`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.B, the relative cross product and its boundary formula.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Set Topology unitInterval
open TopCat (mapsTo_preimage_fst_compl_union_preimage_snd_compl)

namespace Set

variable {α β : Type*}

/-- The points whose first coordinate differs from `x` differ from `(x, y)`. -/
theorem preimage_fst_compl_singleton_subset_compl_singleton (x : α) (y : β) :
    Prod.fst ⁻¹' ({x}ᶜ : Set α) ⊆ ({(x, y)}ᶜ : Set (α × β)) :=
  fun _ hp h ↦ hp (congrArg Prod.fst h)

end Set

namespace SymplecticGeometry

open TauCeti

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]

/-- **The slice at `t`.** For points `x ∈ M`, `y ∈ N` and `t ≠ y`, the map of pairs
`(M, M ∖ {x}) ⟶ (M × N ∖ {(x, y)}, (M ∖ {x}) × N)`, `m ↦ (m, t)`, into the inner pair of the
triple `(M × N, M × N ∖ {(x, y)}, (M ∖ {x}) × N)`. -/
def slicePairHom (x : M) (y : N) (t : N) (ht : t ≠ y) :
    TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M)) ⟶
      TopTriple.innerPair.obj (TopTriple.ofSubset (X := TopCat.of (M × N))
        (A := {(x, y)}ᶜ) (B := Prod.fst ⁻¹' {x}ᶜ)
        (preimage_fst_compl_singleton_subset_compl_singleton x y)) :=
  TopPair.ofHom (TopCat.ofHom ⟨fun m ↦ ⟨(m, t), fun h ↦ ht (congrArg Prod.snd h)⟩, by fun_prop⟩)
    (TopCat.ofHom ⟨fun m ↦ ⟨(m.val, t), m.property⟩, by fun_prop⟩) (by ext; rfl)

/-- The slice at `t` sends `m` to `(m, t)`. -/
@[simp]
theorem slicePairHom_fst_apply (x : M) (y : N) (t : N) (ht : t ≠ y) (m : M) :
    (TopPair.Hom.fst (slicePairHom x y t ht) m).val = ((m, t) : M × N) :=
  (rfl)

/-- The triple `(M × N, (M ∖ {x}) × N ∪ M × (N ∖ {y}), (M ∖ {x}) × N)` of
`TopPair.prodUnionTripleFst` maps to `(M × N, M × N ∖ {(x, y)}, (M ∖ {x}) × N)` by the identity
of `M × N`. -/
private def prodUnionTripleFstHom (x : M) (y : N) :
    TopPair.prodUnionTripleFst ({x}ᶜ : Set (TopCat.of M)) ({y}ᶜ : Set (TopCat.of N)) ⟶
      TopTriple.ofSubset (X := TopCat.of (M × N))
        (A := {(x, y)}ᶜ) (B := Prod.fst ⁻¹' {x}ᶜ)
        (preimage_fst_compl_singleton_subset_compl_singleton x y) :=
  TopTriple.homMk
    (TopCat.ofHom ⟨fun p ↦ ⟨(TopCat.tensorObjIsoProd M N).hom p.val, by
      rw [mem_preimage, TopCat.tensorObjIsoProd_hom_apply]; exact p.property⟩, by fun_prop⟩)
    (TopCat.ofHom ⟨fun p ↦ ⟨(TopCat.tensorObjIsoProd M N).hom p.val,
      mapsTo_preimage_fst_compl_union_preimage_snd_compl x y p.property⟩, by fun_prop⟩)
    (TopCat.tensorObjIsoProd M N).hom (by ext; rfl) (by ext; rfl)

/-- **The connecting morphism on a local cross product with a path class.** For points `x ∈ M`
and `y ∈ N`, a class `a ∈ H_k(M, M ∖ {x})` and a path `τ` of `N` whose endpoints differ from `y`,
with class `[τ] ∈ H_1(N, N ∖ {y})`, the connecting morphism of the triple
`(M × N, M × N ∖ {(x, y)}, (M ∖ {x}) × N)` sends the local cross product `a × [τ]` to
`(-1) ^ k • (j_{τ 1 *} a - j_{τ 0 *} a)`, where `j_t` is the slice `m ↦ (m, t)`
(`SymplecticGeometry.slicePairHom`). -/
theorem singularHomologyδOfSubset_localHomologyCrossAt_pathPairHom (x : M) (y : N) (k : ℕ)
    (τ : C(I, N)) (h₀ : τ 0 ≠ y) (h₁ : τ 1 ≠ y)
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) k) :
    TopTriple.singularHomologyδOfSubset (ModuleCat.of ℤ (ULift.{0} ℤ))
        (X := TopCat.of (M × N)) (A := {(x, y)}ᶜ) (B := Prod.fst ⁻¹' {x}ᶜ)
        (preimage_fst_compl_singleton_subset_compl_singleton x y) (k + 1) k rfl
      (localHomologyCrossAt x y k 1 (k + 1) rfl (a ⊗ₜ
        TopPair.singularHomologyMap (pathPairHom (X := TopCat.of N) (B := {y}ᶜ) τ
            (mem_compl_singleton_iff.2 h₀) (mem_compl_singleton_iff.2 h₁))
          (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 (cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) 1))) =
      (-1 : ℤ) ^ k •
        (TopPair.singularHomologyMap (slicePairHom x y (τ 1) h₁)
            (ModuleCat.of ℤ (ULift.{0} ℤ)) k a -
          TopPair.singularHomologyMap (slicePairHom x y (τ 0) h₀)
            (ModuleCat.of ℤ (ULift.{0} ℤ)) k a) := by
  -- the class `[τ] ∈ H_1(N, N ∖ {y})`
  obtain ⟨b, hbdef⟩ : ∃ b, b = TopPair.singularHomologyMap (pathPairHom (X := TopCat.of N)
      (B := {y}ᶜ) τ (mem_compl_singleton_iff.2 h₀) (mem_compl_singleton_iff.2 h₁))
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 (cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) 1) := ⟨_, rfl⟩
  rw [← hbdef]
  -- Write `a × [τ]` as the cross product of the pairs, moved to the triple of `M × N ∖ {(x, y)}`
  -- by the map of triples `prodUnionTripleFstHom`, and move the connecting morphism past it and
  -- past the change of coefficients.
  have hι : TopPair.ofSubsetMap _ (mapsTo_preimage_fst_compl_union_preimage_snd_compl x y) =
      TopTriple.outerPair.map (prodUnionTripleFstHom x y) :=
    TopPair.hom_ext_of_fst _ ((TopPair.ofSubsetMap_fst _ _).trans rfl)
  have hcross := ConcreteCategory.congr_hom (localHomologyCrossAt_eq x y k 1 (k + 1) rfl) (a ⊗ₜ b)
  simp only [ConcreteCategory.comp_apply, hι] at hcross
  have hnat := ConcreteCategory.congr_hom (TopTriple.singularHomologyδ_naturality
    (prodUnionTripleFstHom x y) (ModuleCat.of ℤ (ULift.{0} ℤ)) (k + 1) k rfl)
  simp only [ConcreteCategory.comp_apply] at hnat
  rw [hcross]
  -- `erw`: the connecting morphism is written with `TopTriple.singularHomologyδOfSubset` in the
  -- goal and with `TopTriple.singularHomologyδ` in `hnat`, and the source of the coefficient map
  -- as `TopPair.ofSubset` and as the outer pair of the triple; they agree only up to unfolding.
  erw [← hnat, ← TopTriple.singularHomologyδ_coefficient_naturality_apply]
  -- The connecting morphism on the cross product of the pairs, with `δ [τ] = [τ 1] - [τ 0]`.
  have hδ := TopCat.singularHomologyCrossRelPair_comp_singularHomologyδ_comp_singularHomologyπ
    (TopCat.of M) (TopCat.of N) ({x}ᶜ : Set (TopCat.of M)) ({y}ᶜ : Set (TopCat.of N))
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ)) k 1 (k + 1) rfl (q' := 0)
    (n' := k) rfl rfl
  rw [← TopTriple.singularHomologyδOfSubset_eq_comp_singularHomologyπ] at hδ
  replace hδ := ConcreteCategory.congr_hom hδ (a ⊗ₜ b)
  have hb := ConcreteCategory.congr_hom
    (cubeRelClass_singularHomologyMap_pathPairHom_singularHomologyδ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (X := TopCat.of N) (B := {y}ᶜ) τ
      (mem_compl_singleton_iff.2 h₀) (mem_compl_singleton_iff.2 h₁)) 1
  simp only [ConcreteCategory.comp_apply, ← hbdef] at hb
  -- Morphisms of `ModuleCat ℤ` act on elements additively in the morphism.
  have hsmul {A B : ModuleCat.{0} ℤ} (F : A ⟶ B) (n : ℤ) (v : A) : (n • F) v = n • F v := rfl
  have hsub {A B : ModuleCat.{0} ℤ} (F G : A ⟶ B) (v : A) : (F - G) v = F v - G v := rfl
  replace hb := hb.trans (hsub _ _ 1)
  rw [hsmul] at hδ
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply, hb,
    TensorProduct.tmul_sub, map_sub] at hδ
  -- `erw`: the homology of `N ∖ {y}` is written as that of the subspace of the pair in `hδ` and
  -- through `singularHomologyFunctor` in the goal.
  erw [hδ]
  -- The relative cross product with the class of the point `t`, followed by the maps of pairs, is
  -- the slice at `t`.
  have hpt (t : N) (ht : t ≠ y) :
      TopPair.singularHomologyMap (TopTriple.innerPair.map (prodUnionTripleFstHom x y))
        (ModuleCat.of ℤ (ULift.{0} ℤ)) k
        (TopPair.singularHomologyCoefficientMap (ModuleCat.uliftTensorSelfIso ℤ).hom
          (TopTriple.innerPair.obj (TopPair.prodUnionTripleFst ({x}ᶜ : Set (TopCat.of M))
            ({y}ᶜ : Set (TopCat.of N)))) k
          (TopPair.singularHomologyMap
            (TopPair.prodExcisionFst ({x}ᶜ : Set (TopCat.of M)) ({y}ᶜ : Set (TopCat.of N)))
            (ModuleCat.of ℤ (ULift.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ)) k
            (TopCat.singularHomologyCrossRel (TopCat.of M)
              (TopPair.ofSubset ({y}ᶜ : Set (TopCat.of N))).snd ({x}ᶜ : Set (TopCat.of M))
              (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ)) k 0 k (add_zero k)
              (a ⊗ₜ singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ))
                (X := (TopPair.ofSubset ({y}ᶜ : Set (TopCat.of N))).snd)
                ⟨t, mem_compl_singleton_iff.2 ht⟩ 1)))) =
        TopPair.singularHomologyMap (slicePairHom x y t ht) (ModuleCat.of ℤ (ULift.{0} ℤ)) k a := by
    have hc := ConcreteCategory.congr_hom
      (TopPair.singularHomologyMap_singularHomologyCoefficientMap
        (ModuleCat.uliftTensorSelfIso ℤ).hom
        (TopPair.prodExcisionFst ({x}ᶜ : Set (TopCat.of M)) ({y}ᶜ : Set (TopCat.of N))) k)
    simp only [ConcreteCategory.comp_apply] at hc
    -- Term-mode steps, not `rw`: the pair of the coefficient map is written as the inner pair of
    -- the triple in the goal and as `TopPair.ofSubset` in `hc`.
    refine (congrArg (fun v ↦ TopPair.singularHomologyMap
      (TopTriple.innerPair.map (prodUnionTripleFstHom x y)) (ModuleCat.of ℤ (ULift.{0} ℤ)) k v)
      (hc _)).trans ?_
    refine (congrArg (fun v ↦ TopPair.singularHomologyMap
      (TopTriple.innerPair.map (prodUnionTripleFstHom x y)) (ModuleCat.of ℤ (ULift.{0} ℤ)) k
        (TopPair.singularHomologyMap
          (TopPair.prodExcisionFst ({x}ᶜ : Set (TopCat.of M)) ({y}ᶜ : Set (TopCat.of N)))
          (ModuleCat.of ℤ (ULift.{0} ℤ)) k v))
      (TopCat.singularHomologyCrossRel_singularHomology₀Section_one_uliftTensorSelfIso
        _ _ _ k _ a)).trans ?_
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp]
    congr 3
    refine TopPair.hom_ext_of_fst _ ?_
    simp only [TopPair.Hom.fst_comp]
    ext m
    apply Subtype.ext
    refine (TopCat.tensorObjIsoProd_hom_apply M N _).trans (Prod.ext ?_ ?_)
    all_goals
      have hl := TopCat.lift_apply (f := 𝟙 (TopCat.of M))
        (g := TopCat.ofHom (ContinuousMap.const M (⟨t, mem_compl_singleton_iff.2 ht⟩ :
          (TopPair.ofSubset ({y}ᶜ : Set (TopCat.of N))).snd))) (x := m)
      -- `erw`: the ambient maps are applied through `TopCat.Hom.hom'` in the goal and through
      -- `ConcreteCategory.hom` in these lemmas.
      erw [TopPair.prodExcisionFst_fst_apply, TopPair.ofSubsetMap_fst_apply, hl]
      rfl
  rw [map_zsmul, map_zsmul, map_sub, map_sub]
  exact congrArg _ (congrArg₂ (· - ·) (hpt _ h₁) (hpt _ h₀))

end SymplecticGeometry
