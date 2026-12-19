/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.Triple
public import SymplecticGeometry.Data.Set.Prod
public import TauCeti.AlgebraicTopology.Singular.IntervalGenerator
import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.Connecting
import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePoint
import SymplecticGeometry.Topology.Category.TopTriple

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
image of `TopPair.prodUnionTripleFst` under the identity of `M × N`
(`SymplecticGeometry.prodUnionTripleFstHom`). The connecting morphism of that triple on the cross
product of `a` with a path class is `(-1) ^ k` times the difference of the cross products with the
classes of its endpoints
(`TopCat.singularHomologyδOfSubset_singularHomologyCrossRelPair_pathPairHom`), and the relative
cross product with the class of a point is the slice at that point
(`SymplecticGeometry.singularHomologyMap_prodUnionTripleFstHom_singularHomologyCrossRel`, from
`TopCat.singularHomologyCrossRel_singularHomology₀Section_one_uliftTensorSelfIso`).

## Main definitions

* `SymplecticGeometry.slicePairHom`: the slice `m ↦ (m, t)`, as a map of pairs
  `(M, M ∖ {x}) ⟶ (M × N ∖ {(x, y)}, (M ∖ {x}) × N)`.
* `SymplecticGeometry.prodUnionTripleFstHom`: the map of triples from `TopPair.prodUnionTripleFst`
  to `(M × N, M × N ∖ {(x, y)}, (M ∖ {x}) × N)` given by the identity of `M × N`.

## Main results

* `SymplecticGeometry.ofSubsetMap_comp_prodExcisionFst_comp_map_prodUnionTripleFstHom`: the slice
  into the product with `N ∖ {y}`, followed by the inclusions, is `SymplecticGeometry.slicePairHom`.
* `SymplecticGeometry.singularHomologyMap_prodUnionTripleFstHom_singularHomologyCrossRel`: the
  cross product with the class of a point, carried to the inner pair, is the slice.
* `SymplecticGeometry.singularHomologyδOfSubset_localHomologyCrossAt_pathPairHom`: the connecting
  morphism of the triple on `a × [τ]`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B, the relative cross
  product and its boundary formula.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Set Topology unitInterval
open TopCat (mapsTo_preimage_fst_compl_union_preimage_snd_compl)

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
  TopTriple.ofSubsetInnerPairMap _ (TopCat.ofHom ⟨fun m ↦ (m, t), by fun_prop⟩)
    (fun _ h ↦ ht (congrArg Prod.snd h)) (fun _ hm ↦ hm)

/-- The slice at `t` sends `m` to `(m, t)`. -/
theorem slicePairHom_fst_apply (x : M) (y : N) (t : N) (ht : t ≠ y) (m : M) :
    (TopPair.Hom.fst (slicePairHom x y t ht) m).val = ((m, t) : M × N) := by
  rw [slicePairHom]
  exact TopTriple.ofSubsetInnerPairMap_fst_apply _ _ _ _ _

/-- The triple `(M × N, (M ∖ {x}) × N ∪ M × (N ∖ {y}), (M ∖ {x}) × N)` of
`TopPair.prodUnionTripleFst` maps to `(M × N, M × N ∖ {(x, y)}, (M ∖ {x}) × N)` by the identity
of `M × N`. -/
def prodUnionTripleFstHom (x : M) (y : N) :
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

/-- On the ambient spaces, `SymplecticGeometry.prodUnionTripleFstHom` is the identification
`TopCat.tensorObjIsoProd` of `M ⊗ N` with `M × N`. -/
@[simp]
theorem homFst_prodUnionTripleFstHom (x : M) (y : N) :
    TopTriple.homFst (prodUnionTripleFstHom x y) = (TopCat.tensorObjIsoProd M N).hom :=
  (rfl)

/-- On the middle spaces, `SymplecticGeometry.prodUnionTripleFstHom` sends a point to itself,
read in `M × N`. -/
theorem homSnd_prodUnionTripleFstHom_apply_coe (x : M) (y : N)
    (p : (TopPair.prodUnionTripleFst ({x}ᶜ : Set (TopCat.of M))
      ({y}ᶜ : Set (TopCat.of N))).snd) :
    (TopTriple.homSnd (prodUnionTripleFstHom x y) p).val =
      (TopCat.tensorObjIsoProd M N).hom p.val :=
  (rfl)

/-- The slice `m ↦ (m, t)` of `M` into `M × (N ∖ {y})`, followed by the inclusion of pairs
`TopPair.prodExcisionFst` and the map of triples `SymplecticGeometry.prodUnionTripleFstHom` on
inner pairs, is the slice `SymplecticGeometry.slicePairHom` at `t`. -/
theorem ofSubsetMap_comp_prodExcisionFst_comp_map_prodUnionTripleFstHom (x : M) (y : N) (t : N)
    (ht : t ≠ y) :
    TopPair.ofSubsetMap (lift (𝟙 (TopCat.of M)) (TopCat.ofHom (ContinuousMap.const M
          (⟨t, mem_compl_singleton_iff.2 ht⟩ : (TopPair.ofSubset ({y}ᶜ : Set (TopCat.of N))).snd))))
        (fun _ h ↦ h) ≫
      TopPair.prodExcisionFst ({x}ᶜ : Set (TopCat.of M)) ({y}ᶜ : Set (TopCat.of N)) ≫
        TopTriple.innerPair.map (prodUnionTripleFstHom x y) =
      slicePairHom x y t ht := by
  refine TopPair.hom_ext_of_fst _ ?_
  simp only [TopPair.Hom.fst_comp]
  ext m
  rw [← Subtype.coe_inj, slicePairHom_fst_apply]
  refine (TopCat.tensorObjIsoProd_hom_apply M N _).trans (Prod.ext ?_ ?_)
  all_goals
    have hl := TopCat.lift_apply (f := 𝟙 (TopCat.of M))
      (g := TopCat.ofHom (ContinuousMap.const M (⟨t, mem_compl_singleton_iff.2 ht⟩ :
        (TopPair.ofSubset ({y}ᶜ : Set (TopCat.of N))).snd))) (x := m)
    -- `erw`: the ambient maps are applied through `TopCat.Hom.hom'` in the goal and through
    -- `ConcreteCategory.hom` in these lemmas.
    erw [TopPair.prodExcisionFst_fst_apply, TopPair.ofSubsetMap_fst_apply, hl]
    rfl

/-- The relative cross product of `a ∈ H_k(M, M ∖ {x})` with the class of a point `t ≠ y` of
`N ∖ {y}`, carried to `H_k(M × N ∖ {(x, y)}, (M ∖ {x}) × N)` by `TopPair.prodExcisionFst`, the
product `ULift ℤ ⊗ ULift ℤ ≅ ULift ℤ` and `SymplecticGeometry.prodUnionTripleFstHom`, is the image
of `a` under the slice `SymplecticGeometry.slicePairHom` at `t`. -/
theorem singularHomologyMap_prodUnionTripleFstHom_singularHomologyCrossRel (x : M) (y : N)
    (t : N) (ht : t ≠ y) (k : ℕ)
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) k) :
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
  exact congrArg (fun f ↦ TopPair.singularHomologyMap f (ModuleCat.of ℤ (ULift.{0} ℤ)) k a)
    (ofSubsetMap_comp_prodExcisionFst_comp_map_prodUnionTripleFstHom x y t ht)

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
  -- Write `a × [τ]` as the cross product of the pairs, moved to the triple of `M × N ∖ {(x, y)}`
  -- by the map of triples `prodUnionTripleFstHom`, and move the connecting morphism past the
  -- change of coefficients and past that map.
  have hι : TopPair.ofSubsetMap _ (mapsTo_preimage_fst_compl_union_preimage_snd_compl x y) =
      TopTriple.outerPair.map (prodUnionTripleFstHom x y) :=
    TopPair.hom_ext_of_fst _ ((TopPair.ofSubsetMap_fst _ _).trans
      (homFst_prodUnionTripleFstHom x y).symm)
  have hcross := ConcreteCategory.congr_hom (localHomologyCrossAt_eq x y k 1 (k + 1) rfl)
    (a ⊗ₜ TopPair.singularHomologyMap (pathPairHom (X := TopCat.of N) (B := {y}ᶜ) τ
      (mem_compl_singleton_iff.2 h₀) (mem_compl_singleton_iff.2 h₁))
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 (cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) 1))
  simp only [ConcreteCategory.comp_apply, hι] at hcross
  have hnat := ConcreteCategory.congr_hom (TopTriple.singularHomologyδ_naturality
    (prodUnionTripleFstHom x y) (ModuleCat.of ℤ (ULift.{0} ℤ)) (k + 1) k rfl)
  simp only [ConcreteCategory.comp_apply] at hnat
  rw [hcross]
  -- Term-mode steps, not `rw`: the connecting morphisms are written with
  -- `TopTriple.singularHomologyδOfSubset` in the goal and with `TopTriple.singularHomologyδ` in
  -- `hnat`, and the map of triples on outer pairs is unfolded by `simp` in `hcross`.
  refine (hnat _).symm.trans ?_
  refine (congrArg (fun v ↦ TopPair.singularHomologyMap
    (TopTriple.innerPair.map (prodUnionTripleFstHom x y)) (ModuleCat.of ℤ (ULift.{0} ℤ)) k v)
    (TopTriple.singularHomologyδOfSubset_coefficient_naturality_apply
      _ (ModuleCat.uliftTensorSelfIso ℤ).hom (k + 1) k rfl _).symm).trans ?_
  rw [TopCat.singularHomologyδOfSubset_singularHomologyCrossRelPair_pathPairHom, map_zsmul,
    map_zsmul, map_sub, map_sub]
  -- Term-mode step, not `rw`: the inner pair of the triple is unfolded in the goal.
  exact congrArg _ (congrArg₂ (· - ·)
    (singularHomologyMap_prodUnionTripleFstHom_singularHomologyCrossRel x y _ h₁ k a)
    (singularHomologyMap_prodUnionTripleFstHom_singularHomologyCrossRel x y _ h₀ k a))

end SymplecticGeometry
