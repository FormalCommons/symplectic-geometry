/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Data.Set.Function
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.Triple
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.Connecting
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.Point
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.PointClass
import TauCeti.Algebra.Category.ModuleCat.Monoidal.TensorMk
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Path

/-!
# The collar suspension of a local cross product with the depth direction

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
`m ↦ c (m, τ 0)` (`TauCeti.IsCollar.collarSlicePairHom`). By
`TauCeti.IsCollar.singularHomologyMap_collarSlicePairHom_of_gt` and
`TauCeti.IsCollar.singularHomologyMap_collarSlicePairHom_of_lt` of `Boundary/Triple.lean`, the
first slice induces zero and the second induces the same map as `ψ`.

When `D = ∂X = X ∖ S` is the complement of a subset, the connecting morphism of `(X, ∂X)` at `z`,
read through `ψ`, is that of the triple
(`TauCeti.IsCollar.singularHomologyδ_comp_singularHomologyπ_comp_collarSegmentTripleInnerMap`).
Since `ψ` induces isomorphisms, a class `γ ∈ H_{k+1}(X, ∂X)` whose image in the local homology at
`p` is `c_* (a × [τ])` has boundary with image `(-1) ^ (k + 1) • a` in the local homology of `∂X`
at `z`. By Tau Ceti's `TauCeti.IsCollar.singularHomologyδ_comp_singularHomologyπ`, this is also
the value of Tau Ceti's collar suspension `TauCeti.IsCollar.localHomologySuccIso` on
`c_* (a × [τ])`. In positive degree the suspension is computed here only on images of such
classes `γ`: outside its own file Tau Ceti describes it through that lemma, which concerns
restrictions of classes of `H_{k+1}(X, ∂X)`, and through its degree-zero computation below.

The generator of the depth direction is the path class `[τ]`, as in
`TauCeti.SmoothCollar.localHomologyMap_localHomologyCross_pathPairHom`. Tau Ceti's local
orientation of the depth coordinate is `-[τ]`
(`TauCeti.coe_localOrientationOfCoordinate_eq_neg_pathPairHom`), so with that generator the sign
is `(-1) ^ k`. For `k = 0` and `a` the class of the point `z`, the cross product with the class
of a point (`SymplecticGeometry.localHomologyCrossAt_localHomologyPointClass_tmul`) makes
`c_* (a × [τ])` the class of the path `t ↦ c (z, τ t)`
(`TauCeti.IsCollar.localHomologyPointClass_comp_collarCrossDepthClass`). Tau Ceti's degree-zero
computation `TauCeti.IsCollar.cubeRelClass_pathPairHom_localHomologySuccIso_hom` then gives the
value `-a` of the suspension on it, the sign `(-1) ^ (0 + 1)` of the formula above, for every
collar and without a class `γ`. Since the class of `z` generates `H₀(D, D ∖ {z})`
(`TauCeti.epi_localHomologyPointClass_singleton`) and `a ↦ c_* (a × [τ])` is a morphism of
`ℤ`-modules, cancelling that epimorphism shows that the suspension sends `c_* (a × [τ])` to `-a`
for every `a` of degree zero.

## Main definitions

* `TauCeti.IsCollar.prodCollarSegmentTripleHom`: the collar as a map of triples.
* `TauCeti.IsCollar.depthPath`: a path `τ` of depths with `τ 0 < 1 / 2 < τ 1`, from `1 / 4` to
  `3 / 4`.
* `TauCeti.IsCollar.collarCrossDepthClass`: the morphism `a ↦ c_* (a × [τ])`.

## Main results

* `TauCeti.IsCollar.slicePairHom_comp_innerPair_map_prodCollarSegmentTripleHom`: the slice of the
  product followed by the collar is the slice of the collar.
* `TauCeti.IsCollar.singularHomologyδOfSubset_collarSegmentTriple_collarCrossDepthClass`: the
  connecting morphism of the triple on `c_* (a × [τ])` is `(-1) ^ (k + 1) • ψ_* a`.
* `TauCeti.IsCollar.singularHomologyToLocalHomology_singularHomologyδ_of_eq_collarCrossDepthClass`:
  if `γ ∈ H_{k+1}(X, ∂X)` restricts at `p` to `c_* (a × [τ])`, then `∂γ` has image
  `(-1) ^ (k + 1) • a` at `z`.
* `TauCeti.IsCollar.localHomologySuccIso_hom_collarCrossDepthClass`: under the same hypothesis, the
  collar suspension sends `c_* (a × [τ])` to `(-1) ^ (k + 1) • a`.
* `TauCeti.IsCollar.collarCrossDepthClass_comp_localHomologySuccIso_hom_zero`: in degree zero, the
  morphism `a ↦ c_* (a × [τ])` followed by the collar suspension is `-𝟙`.
* `TauCeti.IsCollar.localHomologySuccIso_hom_collarCrossDepthClass_zero`: in degree zero, the
  collar suspension sends `c_* (a × [τ])` to `-a` for every `a`, with no hypothesis on a class
  `γ`.

## Implementation notes

`TauCeti.IsCollar.prodCollarSegmentTripleHom` adapts `TauCeti.CollarModel.collarTripleMap` to
another inner set.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1, the long exact
  sequence of a triple, and Section 3.B, the boundary formula for the cross product.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Set Topology unitInterval TensorProduct
open SymplecticGeometry

universe w v u

namespace TauCeti

namespace IsCollar

section Collar

variable {X : Type w} [TopologicalSpace X] {D : Set X} {c : D × Ico (0 : ℝ) 1 → X}
  (hc : IsCollar (Subtype.val : D → X) c) (z : D)
include hc

/-- The collar `c` as a map of triples from
`(D × [0, 1), D × [0, 1) ∖ {(z, 1 / 2)}, (D ∖ {z}) × [0, 1))` to the segment triple
`(X, X ∖ {c (z, 1 / 2)}, X ∖ c ({z} × [0, 1 / 2]))`: the map of triples
`TopTriple.ofSubsetMap` given by `c`. -/
def prodCollarSegmentTripleHom :
    TopTriple.ofSubset (X := TopCat.of (D × Ico (0 : ℝ) 1))
        (A := {(z, CollarModel.half)}ᶜ) (B := Prod.fst ⁻¹' {z}ᶜ)
        (preimage_fst_compl_singleton_subset_compl_singleton z CollarModel.half) ⟶
      collarSegmentTriple c z :=
  TopTriple.ofSubsetMap _ _ (TopCat.ofHom ⟨c, hc.isOpenEmbedding.continuous⟩)
    (by intro _ hq h; exact hq (hc.isOpenEmbedding.injective h))
    (by intro _ hq h; exact hq ((apply_mem_collarSegment_iff hc z).1 h).1)

/-- `TauCeti.IsCollar.prodCollarSegmentTripleHom` is `TopTriple.ofSubsetMap` of `c`. -/
lemma prodCollarSegmentTripleHom_def :
    prodCollarSegmentTripleHom hc z =
      TopTriple.ofSubsetMap _ _ (TopCat.ofHom ⟨c, hc.isOpenEmbedding.continuous⟩)
        (by intro _ hq h; exact hq (hc.isOpenEmbedding.injective h))
        (by intro _ hq h; exact hq ((apply_mem_collarSegment_iff hc z).1 h).1) :=
  (rfl)

end Collar

section DepthPath

/-- A path of depths in the collar coordinate `[0, 1)` that crosses `1 / 2`: the affine path
`t ↦ 1 / 4 + t / 2` from `1 / 4` to `3 / 4`. It is a path `τ` with `τ 0 < 1 / 2 < τ 1`, as
`TauCeti.IsCollar.collarCrossDepthClass` asks for. -/
def depthPath : C(I, Ico (0 : ℝ) 1) where
  toFun t := ⟨1 / 4 + (t : ℝ) / 2, by
    constructor <;> linarith [unitInterval.nonneg t, unitInterval.le_one t]⟩
  continuous_toFun := by fun_prop

/-- The depth of `TauCeti.IsCollar.depthPath` at time `t` is `1 / 4 + t / 2`. -/
@[simp]
lemma coe_depthPath_apply (t : I) : (depthPath t : ℝ) = 1 / 4 + (t : ℝ) / 2 :=
  (rfl)

/-- `TauCeti.IsCollar.depthPath` starts below `1 / 2`. -/
lemma coe_depthPath_zero_lt : (depthPath 0 : ℝ) < 1 / 2 := by
  norm_num

/-- `TauCeti.IsCollar.depthPath` ends above `1 / 2`. -/
lemma lt_coe_depthPath_one : 1 / 2 < (depthPath 1 : ℝ) := by
  norm_num

end DepthPath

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
  apply Subtype.ext
  rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply, prodCollarSegmentTripleHom_def,
    TopTriple.innerPair_map_ofSubsetMap_fst_apply]
  exact (congrArg c (slicePairHom_fst_apply z CollarModel.half t _ m)).trans
    (collarSlicePairHom_fst_apply hc z t ht m).symm

/-- The map `a ↦ c_* (a × [τ])` from `H_k(D, D ∖ {z})` to `H_{k+1}(X, X ∖ {c (z, 1 / 2)})`: the
image under the collar `c` of the local cross product (`SymplecticGeometry.localHomologyCrossAt`)
of `a` with the class `[τ]` in `H_1([0, 1), [0, 1) ∖ {1 / 2})` of a path `τ` of depths with
`τ 0 < 1 / 2 < τ 1`. -/
def collarCrossDepthClass (k : ℕ) (τ : C(I, Ico (0 : ℝ) 1)) (h₀ : (τ 0 : ℝ) < 1 / 2)
    (h₁ : 1 / 2 < (τ 1 : ℝ)) :
    localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({z} : Set D) k ⟶
      localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
        ({c (z, CollarModel.half)} : Set X) (k + 1) :=
  (ρ_ _).inv ≫ _ ◁ ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ
      ((TopPair.ofSubset ({CollarModel.half}ᶜ : Set (TopCat.of (Ico (0 : ℝ) 1)))).singularHomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 : ModuleCat.{0} ℤ)
      (TopPair.singularHomologyMap (pathPairHom (X := TopCat.of (Ico (0 : ℝ) 1))
          (B := {CollarModel.half}ᶜ) τ
          (mem_compl_singleton_iff.2
            fun h ↦ h₀.ne ((congrArg Subtype.val h).trans CollarModel.coe_half))
          (mem_compl_singleton_iff.2
            fun h ↦ h₁.ne' ((congrArg Subtype.val h).trans CollarModel.coe_half)))
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 (cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) 1))) ≫
    localHomologyCrossAt z CollarModel.half k 1 (k + 1) rfl ≫
    TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (X := TopCat.of (D × Ico (0 : ℝ) 1)) (Y := TopCat.of X)
        (B := ({(z, CollarModel.half)}ᶜ : Set (D × Ico (0 : ℝ) 1)))
        (B' := {c (z, CollarModel.half)}ᶜ)
        (TopCat.ofHom ⟨c, hc.isOpenEmbedding.continuous⟩)
        (hc.isOpenEmbedding.injective.mapsTo_compl_singleton _))
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (k + 1)

lemma collarCrossDepthClass_def (k : ℕ) (τ : C(I, Ico (0 : ℝ) 1)) (h₀ : (τ 0 : ℝ) < 1 / 2)
    (h₁ : 1 / 2 < (τ 1 : ℝ)) :
    hc.collarCrossDepthClass z k τ h₀ h₁ =
      (ρ_ _).inv ≫ _ ◁ ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ
          (TopPair.singularHomology
            (TopPair.ofSubset ({CollarModel.half}ᶜ : Set (TopCat.of (Ico (0 : ℝ) 1))))
            (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 : ModuleCat.{0} ℤ)
          (TopPair.singularHomologyMap (pathPairHom (X := TopCat.of (Ico (0 : ℝ) 1))
              (B := {CollarModel.half}ᶜ) τ
              (mem_compl_singleton_iff.2
                fun h ↦ h₀.ne ((congrArg Subtype.val h).trans CollarModel.coe_half))
              (mem_compl_singleton_iff.2
                fun h ↦ h₁.ne' ((congrArg Subtype.val h).trans CollarModel.coe_half)))
            (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 (cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) 1))) ≫
        localHomologyCrossAt z CollarModel.half k 1 (k + 1) rfl ≫
        TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (X := TopCat.of (D × Ico (0 : ℝ) 1)) (Y := TopCat.of X)
            (B := ({(z, CollarModel.half)}ᶜ : Set (D × Ico (0 : ℝ) 1)))
            (B' := {c (z, CollarModel.half)}ᶜ)
            (TopCat.ofHom ⟨c, hc.isOpenEmbedding.continuous⟩)
            (hc.isOpenEmbedding.injective.mapsTo_compl_singleton _))
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (k + 1) :=
  (rfl)

/-- `TauCeti.IsCollar.collarCrossDepthClass` sends `a` to the image under the collar of the local
cross product `a × [τ]`. -/
lemma collarCrossDepthClass_apply (k : ℕ) (τ : C(I, Ico (0 : ℝ) 1)) (h₀ : (τ 0 : ℝ) < 1 / 2)
    (h₁ : 1 / 2 < (τ 1 : ℝ))
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({z} : Set D) k) :
    hc.collarCrossDepthClass z k τ h₀ h₁ a =
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (X := TopCat.of (D × Ico (0 : ℝ) 1)) (Y := TopCat.of X)
          (B := ({(z, CollarModel.half)}ᶜ : Set (D × Ico (0 : ℝ) 1)))
          (B' := {c (z, CollarModel.half)}ᶜ)
          (TopCat.ofHom ⟨c, hc.isOpenEmbedding.continuous⟩)
          (hc.isOpenEmbedding.injective.mapsTo_compl_singleton _))
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (k + 1)
        (localHomologyCrossAt z CollarModel.half k 1 (k + 1) rfl (a ⊗ₜ
          TopPair.singularHomologyMap (pathPairHom (X := TopCat.of (Ico (0 : ℝ) 1))
              (B := {CollarModel.half}ᶜ) τ
              (mem_compl_singleton_iff.2
                fun h ↦ h₀.ne ((congrArg Subtype.val h).trans CollarModel.coe_half))
              (mem_compl_singleton_iff.2
                fun h ↦ h₁.ne' ((congrArg Subtype.val h).trans CollarModel.coe_half)))
            (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 (cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) 1))) := by
  rw [collarCrossDepthClass_def, ← Category.assoc, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, ModuleCat.rightUnitor_inv_whiskerLeft_toSpanSingleton_apply]

/-- In degree zero, `TauCeti.IsCollar.collarCrossDepthClass` sends the class of the point `z` in
`H₀(D, D ∖ {z})` to the class in `H₁(X, X ∖ {c (z, 1 / 2)})` of the path `t ↦ c (z, τ t)` up the
collar, as an equation of morphisms out of the coefficients `ℤ`. -/
@[reassoc]
theorem localHomologyPointClass_comp_collarCrossDepthClass (τ : C(I, Ico (0 : ℝ) 1))
    (h₀ : (τ 0 : ℝ) < 1 / 2) (h₁ : 1 / 2 < (τ 1 : ℝ)) :
    localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ({z} : Set D) z ≫
        hc.collarCrossDepthClass z 0 τ h₀ h₁ =
      cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ≫ TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of X) (B := {c (z, CollarModel.half)}ᶜ)
          ⟨fun t ↦ c (z, τ t), hc.isOpenEmbedding.continuous.comp (by fun_prop)⟩
          (hc.apply_ne_apply_half z h₀.ne) (hc.apply_ne_apply_half z h₁.ne'))
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 := by
  ext ⟨n⟩
  rw [show (ULift.up n : ULift.{0} ℤ) = n • 1 from ULift.ext (by simp), map_zsmul, map_zsmul,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, collarCrossDepthClass_apply,
    localHomologyCrossAt_localHomologyPointClass_tmul, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply]
  exact congrArg (n • ·) (ConcreteCategory.congr_hom
    ((singularHomologyMap_pathPairHom_localHomologyMap_assoc ..).trans
      ((TopPair.singularHomologyMap_comp ..).symm.trans
        (congrArg (TopPair.singularHomologyMap · _ 1) (pathPairHom_comp_ofSubsetMap ..)))) _)

/-- **The segment triple on a local cross product with the depth direction.** Let `c` be a
collar of `D ⊆ X` and `z ∈ D`. For `a ∈ H_k(D, D ∖ {z})` and a path `τ` in `[0, 1)` with
`τ 0 < 1 / 2 < τ 1`, whose class in `H_1([0, 1), [0, 1) ∖ {1 / 2})` is `[τ]`, the connecting
morphism of the triple `(X, X ∖ {c (z, 1 / 2)}, X ∖ c ({z} × [0, 1 / 2]))` sends the image under
`c` of the local cross product `a × [τ]` to `(-1) ^ (k + 1) • ψ_* a`, where `ψ` is the inclusion
`TauCeti.IsCollar.collarSegmentTripleInnerMap`. -/
theorem singularHomologyδOfSubset_collarSegmentTriple_collarCrossDepthClass (k : ℕ)
    (τ : C(I, Ico (0 : ℝ) 1)) (h₀ : (τ 0 : ℝ) < 1 / 2) (h₁ : 1 / 2 < (τ 1 : ℝ))
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({z} : Set D) k) :
    TopTriple.singularHomologyδOfSubset (ModuleCat.of ℤ (ULift.{0} ℤ))
        (compl_collarSegment_subset c z) (k + 1) k rfl
      (hc.collarCrossDepthClass z k τ h₀ h₁ a) =
      (-1 : ℤ) ^ (k + 1) •
        TopPair.singularHomologyMap (collarSegmentTripleInnerMap hc z)
          (ModuleCat.of ℤ (ULift.{0} ℤ)) k a := by
  have ht₀ : (τ 0 : ℝ) ≠ 1 / 2 := h₀.ne
  have ht₁ : (τ 1 : ℝ) ≠ 1 / 2 := h₁.ne'
  have hsq := TopTriple.singularHomologyδ_naturality
    (prodCollarSegmentTripleHom hc z) (ModuleCat.of ℤ (ULift.{0} ℤ)) (k + 1) k rfl
  rw [prodCollarSegmentTripleHom_def, TopTriple.outerPair_map_ofSubsetMap] at hsq
  have hnat := ConcreteCategory.congr_hom hsq
  simp only [ConcreteCategory.comp_apply] at hnat
  rw [collarCrossDepthClass_apply]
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

section Complement

variable {X : Type} [TopologicalSpace X] [T2Space X] {S : Set X} {c : ↥Sᶜ × Ico (0 : ℝ) 1 → X}
  (hc : IsCollar (Subtype.val : ↥Sᶜ → X) c) (z : ↥Sᶜ)
include hc

/-- **The local image of a boundary at a collared point, on a cross product with the depth
direction.** Let `c` be a collar of the complement `∂X = X ∖ S` of a subset of a Hausdorff space,
and `z ∈ ∂X`. Let
`a ∈ H_k(∂X, ∂X ∖ {z})` and `τ` a path in `[0, 1)` with `τ 0 < 1 / 2 < τ 1`. If the image of
`γ ∈ H_{k+1}(X, ∂X)` in the local homology of `X` at `c (z, 1 / 2)` is the image under `c` of the
local cross product `a × [τ]`, then the image of the boundary `∂γ ∈ H_k(∂X)` in the local
homology of `∂X` at `z` is `(-1) ^ (k + 1) • a`. -/
theorem singularHomologyToLocalHomology_singularHomologyδ_of_eq_collarCrossDepthClass (k : ℕ)
    (τ : C(I, Ico (0 : ℝ) 1)) (h₀ : (τ 0 : ℝ) < 1 / 2) (h₁ : 1 / 2 < (τ 1 : ℝ))
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({z} : Set ↥Sᶜ) k)
    (γ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) S (k + 1))
    (hγ : localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_subset_iff.2 (notMem_compl_iff.1 (hc.apply_half_notMem z))) (k + 1) γ =
      hc.collarCrossDepthClass z k τ h₀ h₁ a) :
    singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) z k
        ((TopPair.ofSubset (X := TopCat.of X) Sᶜ).singularHomologyδ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (k + 1) k rfl γ) =
      (-1 : ℤ) ^ (k + 1) • a := by
  have hψ := ConcreteCategory.congr_hom
    (singularHomologyδ_comp_singularHomologyπ_comp_collarSegmentTripleInnerMap
      (ModuleCat.of ℤ (ULift.{0} ℤ)) hc z k) γ
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hψ
  rw [hγ,
    singularHomologyδOfSubset_collarSegmentTriple_collarCrossDepthClass hc z k τ h₀ h₁ a,
    ← map_zsmul] at hψ
  refine (singularHomologyToLocalHomology_eq_singularHomologyπ _ z _).trans ?_
  exact ((ModuleCat.mono_iff_injective _).1 inferInstance) hψ

/-- **The collar suspension on a cross product with the depth direction.** Let `c` be a collar of
the complement `∂X = X ∖ S` of a subset of a Hausdorff space, and `z ∈ ∂X`. Let
`a ∈ H_k(∂X, ∂X ∖ {z})` and `τ` a path in `[0, 1)` with `τ 0 < 1 / 2 < τ 1`. If the image under
`c` of the local cross product `a × [τ]` is the restriction to the local homology at
`c (z, 1 / 2)` of some `γ ∈ H_{k+1}(X, ∂X)`, then the collar suspension
`TauCeti.IsCollar.localHomologySuccIso` sends it to `(-1) ^ (k + 1) • a`. -/
theorem localHomologySuccIso_hom_collarCrossDepthClass (k : ℕ)
    (τ : C(I, Ico (0 : ℝ) 1)) (h₀ : (τ 0 : ℝ) < 1 / 2) (h₁ : 1 / 2 < (τ 1 : ℝ))
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({z} : Set ↥Sᶜ) k)
    (γ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) S (k + 1))
    (hγ : localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_subset_iff.2 (notMem_compl_iff.1 (hc.apply_half_notMem z))) (k + 1) γ =
      hc.collarCrossDepthClass z k τ h₀ h₁ a) :
    (hc.localHomologySuccIso (ModuleCat.of ℤ (ULift.{0} ℤ)) z k).hom
        (hc.collarCrossDepthClass z k τ h₀ h₁ a) =
      (-1 : ℤ) ^ (k + 1) • a := by
  rw [← hγ, ← singularHomologyToLocalHomology_singularHomologyδ]
  exact singularHomologyToLocalHomology_singularHomologyδ_of_eq_collarCrossDepthClass hc z k τ h₀
    h₁ a γ hγ

/-- **The collar suspension in degree zero, as morphisms.** Let `c` be a collar of the complement
`∂X = X ∖ S` of a subset of a Hausdorff space, `z ∈ ∂X` and `τ` a path in `[0, 1)` with
`τ 0 < 1 / 2 < τ 1`. The morphism `a ↦ c_* (a × [τ])` out of `H₀(∂X, ∂X ∖ {z})`, followed by the
collar suspension `TauCeti.IsCollar.localHomologySuccIso`, is `-𝟙`. -/
theorem collarCrossDepthClass_comp_localHomologySuccIso_hom_zero
    (τ : C(I, Ico (0 : ℝ) 1)) (h₀ : (τ 0 : ℝ) < 1 / 2) (h₁ : 1 / 2 < (τ 1 : ℝ)) :
    hc.collarCrossDepthClass z 0 τ h₀ h₁ ≫
      (hc.localHomologySuccIso (ModuleCat.of ℤ (ULift.{0} ℤ)) z 0).hom = -𝟙 _ := by
  -- The class of the point `z` generates `H₀(∂X, ∂X ∖ {z})`, and the collar suspension sends the
  -- class of the path up the collar to minus it.
  rw [← cancel_epi (localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ({z} : Set ↥Sᶜ) z),
    Preadditive.comp_neg, Category.comp_id,
    localHomologyPointClass_comp_collarCrossDepthClass_assoc,
    hc.cubeRelClass_pathPairHom_localHomologySuccIso_hom (ModuleCat.of ℤ (ULift.{0} ℤ)) z τ h₀ h₁]

/-- **The collar suspension in degree zero.** Let `c` be a collar of the complement
`∂X = X ∖ S` of a subset of a Hausdorff space, `z ∈ ∂X` and `τ` a path in `[0, 1)` with
`τ 0 < 1 / 2 < τ 1`. For every `a ∈ H₀(∂X, ∂X ∖ {z})`, the collar suspension
`TauCeti.IsCollar.localHomologySuccIso` sends the image under `c` of the local cross product
`a × [τ]` to `-a`. This is the case `k = 0` of
`TauCeti.IsCollar.localHomologySuccIso_hom_collarCrossDepthClass`, where `(-1) ^ (0 + 1) = -1`,
without its hypothesis on a class of `H₁(X, ∂X)`. -/
theorem localHomologySuccIso_hom_collarCrossDepthClass_zero
    (τ : C(I, Ico (0 : ℝ) 1)) (h₀ : (τ 0 : ℝ) < 1 / 2) (h₁ : 1 / 2 < (τ 1 : ℝ))
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({z} : Set ↥Sᶜ) 0) :
    (hc.localHomologySuccIso (ModuleCat.of ℤ (ULift.{0} ℤ)) z 0).hom
        (hc.collarCrossDepthClass z 0 τ h₀ h₁ a) = -a := by
  simpa using ConcreteCategory.congr_hom
    (hc.collarCrossDepthClass_comp_localHomologySuccIso_hom_zero z τ h₀ h₁) a

end Complement

end IsCollar

end TauCeti

end
