/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.Triple
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.Connecting
import all SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.FundamentalClass
import all SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.Triple

/-!
# The collar segment triple on a local cross product with the depth direction

Let `c : D × [0, 1) → X` be a collar of a subset `D` of a space `X`, `z ∈ D`, `p = c (z, 1 / 2)`
and `σ = c ({z} × [0, 1 / 2])` (`TauCeti.IsCollar.collarSegment`). This file computes the
connecting morphism of the triple `(X, X ∖ {p}, X ∖ σ)` (`TauCeti.IsCollar.collarSegmentTriple`)
on the image under `c` of a local cross product `a × [τ]`
(`SymplecticGeometry.localHomologyCrossAt`), where `a ∈ H_k(D, D ∖ {z})` and `[τ]` is the class
in `H_1([0, 1), [0, 1) ∖ {1 / 2})` of a path `τ` of depths with `τ 0 < 1 / 2 < τ 1`: it is
`(-1) ^ (k + 1) • ψ_* a`, where `ψ : (D, D ∖ {z}) ⟶ (X ∖ {p}, X ∖ σ)` is the inclusion
`TauCeti.IsCollar.collarSegmentTripleInnerMap`.

The collar is a map of triples from `(D × [0, 1), D × [0, 1) ∖ {(z, 1 / 2)}, (D ∖ {z}) × [0, 1))`
to `(X, X ∖ {p}, X ∖ σ)` (`TauCeti.IsCollar.prodCollarSegmentTripleHom`). By naturality of the
connecting morphism and the computation in the product
(`SymplecticGeometry.singularHomologyδOfSubset_localHomologyCrossAt_pathPairHom`), the class is
`(-1) ^ k` times the difference of the images of `a` under the slices `m ↦ c (m, τ 1)` and
`m ↦ c (m, τ 0)`. The first slice lies in `X ∖ σ`, so it induces zero; the second, like `ψ`, factors
through the inclusion `m ↦ (m, τ 0)` of `(D, D ∖ {z})` into the model pair
`(D × [0, 1 / 2), (D ∖ {z}) × [0, 1 / 2))` (`TauCeti.CollarModel.toLowerAt`), which induces the
same map on homology at every depth below `1 / 2`.

The generator of the depth direction is the path class `[τ]`, as in
`TauCeti.SmoothCollar.localHomologyMap_localHomologyCross_pathPairHom`. Tau Ceti's local
orientation of the depth coordinate is `-[τ]`
(`TauCeti.coe_localOrientationOfCoordinate_eq_neg_pathPairHom`), so with that generator the sign
is `(-1) ^ k`. For `k = 0` the sign `-1` is that of Tau Ceti's degree-zero computation
`TauCeti.IsCollar.cubeRelClass_pathPairHom_localHomologySuccIso_hom`.

## Main definitions

* `TauCeti.CollarModel.toLowerAt`: the inclusion `m ↦ (m, t)` of `(B, B ∖ {b})` into the model
  pair `TauCeti.CollarModel.lowerPair b`, at a depth `t < 1 / 2`.
* `TauCeti.IsCollar.prodCollarSegmentTripleHom`: the collar as a map of triples.
* `TauCeti.IsCollar.collarSlicePairHom`: the slice `m ↦ c (m, t)` at a depth `t ≠ 1 / 2`, as a
  map of pairs into the inner pair of the triple.

## Main results

* `TauCeti.CollarModel.singularHomologyMap_toLowerAt`: on homology, `TauCeti.CollarModel.toLowerAt`
  does not depend on the depth.
* `TauCeti.IsCollar.singularHomologyMap_collarSlicePairHom_of_gt`: the slice at a depth above
  `1 / 2` induces zero.
* `TauCeti.IsCollar.singularHomologyMap_collarSlicePairHom_of_lt`: the slice at a depth below
  `1 / 2` induces the same map as `ψ`.
* `TauCeti.IsCollar.singularHomologyδOfSubset_collarSegmentTriple_localHomologyCrossAt`: the
  connecting morphism of the triple on `c_* (a × [τ])` is `(-1) ^ (k + 1) • ψ_* a`.

## Implementation notes

`TauCeti.IsCollar.prodCollarSegmentTripleHom` adapts `TauCeti.CollarModel.collarTripleMap` to
another inner set. `TauCeti.CollarModel.toLowerAt` generalizes `TauCeti.CollarModel.toLower` to
any depth below `1 / 2`, and `TauCeti.CollarModel.singularHomologyMap_toLowerAt` reduces to the
depth `0` through `TauCeti.CollarModel.toLower_comp_fromLower` and the instance
`TauCeti.CollarModel.isIso_singularHomologyMap_toLower`. The file imports the bodies of the
definitions of `Boundary/FundamentalClass.lean` and `Boundary/Triple.lean` (`import all`), so that
the slices of the collar can be compared with `TauCeti.CollarModel.collarTripleMap` and the inner
pair of `TauCeti.CollarModel.spaceTriple` with that of `TauCeti.IsCollar.collarSegmentTriple`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 2.1, the long exact
  sequence of a triple and homotopy invariance, and Section 3.B, the boundary formula for the
  cross product.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology unitInterval TensorProduct
open SymplecticGeometry

universe w v u

namespace TauCeti

namespace CollarModel

variable {B : Type w} [TopologicalSpace B] (b : B)

/-- The inclusion `m ↦ (m, t)` of `(B, B ∖ {b})` into `TauCeti.CollarModel.lowerPair b`, at a
depth `t < 1 / 2`. -/
def toLowerAt (t : Ico (0 : ℝ) 1) (ht : (t : ℝ) < 1 / 2) :
    TopPair.ofSubset ({b}ᶜ : Set (TopCat.of B)) ⟶ lowerPair b :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun m ↦ ⟨(m, t), ht⟩, (continuous_id.prodMk continuous_const).subtype_mk _⟩)
    (TopCat.ofHom ⟨fun m ↦ ⟨(m.val, t), ht, fun h ↦ m.property h.1⟩,
      (continuous_subtypeVal.prodMk continuous_const).subtype_mk _⟩) rfl

/-- The first component of `TauCeti.CollarModel.toLowerAt b t ht` is `m ↦ (m, t)`. -/
lemma toLowerAt_fst (t : Ico (0 : ℝ) 1) (ht : (t : ℝ) < 1 / 2) :
    TopPair.Hom.fst (toLowerAt b t ht) =
      TopCat.ofHom ⟨fun m ↦ ⟨(m, t), ht⟩, (continuous_id.prodMk continuous_const).subtype_mk _⟩ :=
  (rfl)

/-- The inclusion at depth `t` followed by the projection is the identity of `(B, B ∖ {b})`. -/
lemma toLowerAt_comp_fromLower (t : Ico (0 : ℝ) 1) (ht : (t : ℝ) < 1 / 2) :
    toLowerAt b t ht ≫ fromLower b = 𝟙 _ :=
  TopPair.hom_ext_of_fst _ rfl

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- The inclusions `m ↦ (m, t)` and `m ↦ (m, 0)` of `(B, B ∖ {b})` into
`TauCeti.CollarModel.lowerPair b` induce the same map on singular homology. -/
lemma singularHomologyMap_toLowerAt (t : Ico (0 : ℝ) 1) (ht : (t : ℝ) < 1 / 2) (k : ℕ) :
    TopPair.singularHomologyMap (toLowerAt b t ht) R k =
      TopPair.singularHomologyMap (toLower b) R k := by
  have h : ∀ f : TopPair.ofSubset ({b}ᶜ : Set (TopCat.of B)) ⟶ lowerPair b,
      f ≫ fromLower b = 𝟙 _ →
        TopPair.singularHomologyMap f R k ≫ TopPair.singularHomologyMap (fromLower b) R k =
          𝟙 _ := fun f hf ↦ by
    rw [← TopPair.singularHomologyMap_comp, hf, TopPair.singularHomologyMap_id]
  have h₀ := h _ (toLower_comp_fromLower b)
  have h₁ := h _ (toLowerAt_comp_fromLower b t ht)
  rw [IsIso.eq_inv_of_hom_inv_id h₀] at h₁
  calc TopPair.singularHomologyMap (toLowerAt b t ht) R k
      = TopPair.singularHomologyMap (toLowerAt b t ht) R k ≫
          inv (TopPair.singularHomologyMap (toLower b) R k) ≫
            TopPair.singularHomologyMap (toLower b) R k := by simp
    _ = TopPair.singularHomologyMap (toLower b) R k := by
      rw [← Category.assoc, h₁, Category.id_comp]

end CollarModel

namespace IsCollar

section Collar

variable {X : Type w} [TopologicalSpace X] {D : Set X} {c : D × Ico (0 : ℝ) 1 → X}
  (hc : IsCollar (Subtype.val : D → X) c) (z : D)
include hc

/-- The collar `c` as a map of triples from
`(D × [0, 1), D × [0, 1) ∖ {(z, 1 / 2)}, (D ∖ {z}) × [0, 1))` to the segment triple
`(X, X ∖ {c (z, 1 / 2)}, X ∖ c ({z} × [0, 1 / 2]))`. -/
def prodCollarSegmentTripleHom :
    TopTriple.ofSubset (X := TopCat.of (D × Ico (0 : ℝ) 1))
        (A := {(z, CollarModel.half)}ᶜ) (B := Prod.fst ⁻¹' {z}ᶜ)
        (preimage_fst_compl_singleton_subset_compl_singleton z CollarModel.half) ⟶
      collarSegmentTriple c z :=
  TopTriple.homMk
    (TopCat.ofHom ⟨fun q ↦ ⟨c q.val, fun h ↦
      q.property ((apply_mem_collarSegment_iff hc z).1 h).1⟩, by
        have := hc.isOpenEmbedding.continuous; fun_prop⟩)
    (TopCat.ofHom ⟨fun q ↦ ⟨c q.val, fun h ↦ q.property (hc.isOpenEmbedding.injective h)⟩, by
        have := hc.isOpenEmbedding.continuous; fun_prop⟩)
    (TopCat.ofHom ⟨c, hc.isOpenEmbedding.continuous⟩) rfl rfl

/-- On outer pairs, `TauCeti.IsCollar.prodCollarSegmentTripleHom` is the map of pairs
`(D × [0, 1), D × [0, 1) ∖ {(z, 1 / 2)}) ⟶ (X, X ∖ {c (z, 1 / 2)})` given by `c`. -/
lemma outerPair_map_prodCollarSegmentTripleHom :
    TopTriple.outerPair.map (prodCollarSegmentTripleHom hc z) =
      TopPair.ofSubsetMap (X := TopCat.of (D × Ico (0 : ℝ) 1)) (Y := TopCat.of X)
        (B := ({(z, CollarModel.half)}ᶜ : Set (D × Ico (0 : ℝ) 1)))
        (B' := {c (z, CollarModel.half)}ᶜ)
        (TopCat.ofHom ⟨c, hc.isOpenEmbedding.continuous⟩)
        (fun _ hq h ↦ hq (hc.isOpenEmbedding.injective h)) :=
  TopPair.hom_ext_of_fst _ (TopPair.ofSubsetMap_fst _ _).symm

/-- The slice `m ↦ c (m, t)` of a collar at a depth `t ≠ 1 / 2`, as a map of pairs
`(D, D ∖ {z}) ⟶ (X ∖ {c (z, 1 / 2)}, X ∖ c ({z} × [0, 1 / 2]))` into the inner pair of
`TauCeti.IsCollar.collarSegmentTriple`. -/
def collarSlicePairHom (t : Ico (0 : ℝ) 1) (ht : (t : ℝ) ≠ 1 / 2) :
    TopPair.ofSubset ({z}ᶜ : Set (TopCat.of D)) ⟶
      TopTriple.innerPair.obj (collarSegmentTriple c z) :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun m : D ↦ (⟨c (m, t), hc.apply_ne_apply_half z ht⟩ :
      ↥({c (z, CollarModel.half)}ᶜ : Set X)), by
        have := hc.isOpenEmbedding.continuous; fun_prop⟩)
    (TopCat.ofHom ⟨fun m : ↥({z}ᶜ : Set D) ↦ (⟨c (m.val, t), fun h ↦
      m.property ((apply_mem_collarSegment_iff hc z).1 h).1⟩ : ↥(collarSegment c z)ᶜ), by
        have := hc.isOpenEmbedding.continuous; fun_prop⟩) rfl

/-- The slice `TauCeti.IsCollar.collarSlicePairHom` at `t` sends `m` to `c (m, t)`. -/
@[simp]
lemma collarSlicePairHom_fst_apply (t : Ico (0 : ℝ) 1) (ht : (t : ℝ) ≠ 1 / 2) (m : D) :
    (TopPair.Hom.fst (collarSlicePairHom hc z t ht) m).val = c (m, t) :=
  (rfl)

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- The slice `m ↦ c (m, t)` at a depth `t > 1 / 2` lies in `X ∖ c ({z} × [0, 1 / 2])`, so as a
map of pairs `(D, D ∖ {z}) ⟶ (X ∖ {c (z, 1 / 2)}, X ∖ c ({z} × [0, 1 / 2]))` it induces zero on
singular homology. -/
lemma singularHomologyMap_collarSlicePairHom_of_gt (t : Ico (0 : ℝ) 1) (ht : 1 / 2 < (t : ℝ))
    (k : ℕ) :
    TopPair.singularHomologyMap (collarSlicePairHom hc z t ht.ne') R k = 0 :=
  TopPair.singularHomologyMap_eq_zero_of_fac _ R
    (TopCat.ofHom ⟨fun m : D ↦ (⟨c (m, t), fun h ↦
      ht.not_ge ((apply_mem_collarSegment_iff hc z).1 h).2⟩ : ↥(collarSegment c z)ᶜ), by
        have := hc.isOpenEmbedding.continuous; fun_prop⟩)
    rfl k

/-- The slice `m ↦ c (m, t)` at a depth `t < 1 / 2` induces the same map on singular homology as
the inclusion `TauCeti.IsCollar.collarSegmentTripleInnerMap`. -/
lemma singularHomologyMap_collarSlicePairHom_of_lt (t : Ico (0 : ℝ) 1) (ht : (t : ℝ) < 1 / 2)
    (k : ℕ) :
    TopPair.singularHomologyMap (collarSlicePairHom hc z t ht.ne) R k =
      TopPair.singularHomologyMap (collarSegmentTripleInnerMap hc z) R k := by
  -- The first components agree pointwise by definition, once `lowerPairMap_fst` exposes the
  -- inclusion that `TopPair.ofInclusionMap` hides.
  have e₁ : collarSlicePairHom hc z t ht.ne = CollarModel.toLowerAt z t ht ≫
      CollarModel.lowerPairMap z ≫ TopTriple.innerPair.map (CollarModel.collarTripleMap hc z) :=
    TopPair.hom_ext_of_fst _ (by
      rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, CollarModel.lowerPairMap_fst]; rfl)
  have e₀ : collarSegmentTripleInnerMap hc z = CollarModel.toLower z ≫
      CollarModel.lowerPairMap z ≫ TopTriple.innerPair.map (CollarModel.collarTripleMap hc z) :=
    TopPair.hom_ext_of_fst _ (by
      rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, CollarModel.lowerPairMap_fst]
      ext w
      exact Subtype.ext (hc.apply_zero w).symm)
  have h := congrArg (· ≫ TopPair.singularHomologyMap (CollarModel.lowerPairMap z ≫
    TopTriple.innerPair.map (CollarModel.collarTripleMap hc z)) R k)
      (CollarModel.singularHomologyMap_toLowerAt z R t ht k)
  simp only [← TopPair.singularHomologyMap_comp] at h
  -- `exact` and not `rw`: the composites land in the inner pair of `CollarModel.spaceTriple z`,
  -- which is that of `collarSegmentTriple c z` only after unfolding `collarSegment`.
  rw [e₁, e₀]
  exact h

end Collar

section Slice

variable {X : Type} [TopologicalSpace X] {D : Set X} {c : D × Ico (0 : ℝ) 1 → X}
  (hc : IsCollar (Subtype.val : D → X) c) (z : D)
include hc

/-- The slice `m ↦ (m, t)` of the product (`SymplecticGeometry.slicePairHom`), followed by the
collar, is the slice `TauCeti.IsCollar.collarSlicePairHom` of the collar at `t`. -/
lemma slicePairHom_comp_innerPair_map_prodCollarSegmentTripleHom (t : Ico (0 : ℝ) 1)
    (ht : (t : ℝ) ≠ 1 / 2) :
    slicePairHom z CollarModel.half t
        (fun h ↦ ht ((congrArg Subtype.val h).trans CollarModel.coe_half)) ≫
      TopTriple.innerPair.map (prodCollarSegmentTripleHom hc z) =
      collarSlicePairHom hc z t ht := by
  refine TopPair.hom_ext_of_fst _ ?_
  ext m
  exact Subtype.ext (congrArg c (slicePairHom_fst_apply z CollarModel.half t _ m))

/-- **The segment triple on a local cross product with the depth direction.** Let `c` be a
collar of `D ⊆ X` and `z ∈ D`. For `a ∈ H_k(D, D ∖ {z})` and a path `τ` in `[0, 1)` with
`τ 0 < 1 / 2 < τ 1`, whose class in `H_1([0, 1), [0, 1) ∖ {1 / 2})` is `[τ]`, the connecting
morphism of the triple `(X, X ∖ {c (z, 1 / 2)}, X ∖ c ({z} × [0, 1 / 2]))` sends the image under
`c` of the local cross product `a × [τ]` to `(-1) ^ (k + 1) • ψ_* a`, where `ψ` is the inclusion
`TauCeti.IsCollar.collarSegmentTripleInnerMap`. -/
theorem singularHomologyδOfSubset_collarSegmentTriple_localHomologyCrossAt (k : ℕ)
    (τ : C(I, Ico (0 : ℝ) 1)) (h₀ : (τ 0 : ℝ) < 1 / 2) (h₁ : 1 / 2 < (τ 1 : ℝ))
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({z} : Set D) k) :
    TopTriple.singularHomologyδOfSubset (ModuleCat.of ℤ (ULift.{0} ℤ))
        (compl_collarSegment_subset c z) (k + 1) k rfl
      (TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (X := TopCat.of (D × Ico (0 : ℝ) 1)) (Y := TopCat.of X)
          (B := ({(z, CollarModel.half)}ᶜ : Set (D × Ico (0 : ℝ) 1)))
          (B' := {c (z, CollarModel.half)}ᶜ)
          (TopCat.ofHom ⟨c, hc.isOpenEmbedding.continuous⟩)
          (fun _ hq h ↦ hq (hc.isOpenEmbedding.injective h)))
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (k + 1)
        (localHomologyCrossAt z CollarModel.half k 1 (k + 1) rfl (a ⊗ₜ
          TopPair.singularHomologyMap (pathPairHom (X := TopCat.of (Ico (0 : ℝ) 1))
              (B := {CollarModel.half}ᶜ) τ
              (mem_compl_singleton_iff.2
                fun h ↦ h₀.ne ((congrArg Subtype.val h).trans CollarModel.coe_half))
              (mem_compl_singleton_iff.2
                fun h ↦ h₁.ne' ((congrArg Subtype.val h).trans CollarModel.coe_half)))
            (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 (cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) 1)))) =
      (-1 : ℤ) ^ (k + 1) •
        TopPair.singularHomologyMap (collarSegmentTripleInnerMap hc z)
          (ModuleCat.of ℤ (ULift.{0} ℤ)) k a := by
  have ht₀ : (τ 0 : ℝ) ≠ 1 / 2 := h₀.ne
  have ht₁ : (τ 1 : ℝ) ≠ 1 / 2 := h₁.ne'
  have hnat := ConcreteCategory.congr_hom (TopTriple.singularHomologyδ_naturality
    (prodCollarSegmentTripleHom hc z) (ModuleCat.of ℤ (ULift.{0} ℤ)) (k + 1) k rfl)
  simp only [ConcreteCategory.comp_apply] at hnat
  rw [← outerPair_map_prodCollarSegmentTripleHom]
  -- Term-mode steps, not `rw`: the connecting morphisms are written with
  -- `TopTriple.singularHomologyδOfSubset` in the goal and with `TopTriple.singularHomologyδ` in
  -- `hnat`.
  refine (hnat _).symm.trans ?_
  refine (congrArg (fun v ↦ TopPair.singularHomologyMap
    (TopTriple.innerPair.map (prodCollarSegmentTripleHom hc z)) (ModuleCat.of ℤ (ULift.{0} ℤ)) k v)
    (singularHomologyδOfSubset_localHomologyCrossAt_pathPairHom z CollarModel.half k τ
      (fun h ↦ ht₀ ((congrArg Subtype.val h).trans CollarModel.coe_half))
      (fun h ↦ ht₁ ((congrArg Subtype.val h).trans CollarModel.coe_half)) a)).trans ?_
  have e₁ := ConcreteCategory.congr_hom
    ((congrArg (TopPair.singularHomologyMap · (ModuleCat.of ℤ (ULift.{0} ℤ)) k)
      (slicePairHom_comp_innerPair_map_prodCollarSegmentTripleHom hc z (τ 1) ht₁)).trans
      (singularHomologyMap_collarSlicePairHom_of_gt hc z (ModuleCat.of ℤ (ULift.{0} ℤ)) (τ 1) h₁
        k)) a
  have e₀ := ConcreteCategory.congr_hom
    ((congrArg (TopPair.singularHomologyMap · (ModuleCat.of ℤ (ULift.{0} ℤ)) k)
      (slicePairHom_comp_innerPair_map_prodCollarSegmentTripleHom hc z (τ 0) ht₀)).trans
      (singularHomologyMap_collarSlicePairHom_of_lt hc z (ModuleCat.of ℤ (ULift.{0} ℤ)) (τ 0) h₀
        k)) a
  rw [TopPair.singularHomologyMap_comp, ConcreteCategory.comp_apply] at e₁ e₀
  simp only [map_zsmul, map_sub, e₁, e₀, ModuleCat.hom_zero, LinearMap.zero_apply, zero_sub,
    pow_succ, mul_neg_one]
  simp

end Slice

end IsCollar

end TauCeti

end
