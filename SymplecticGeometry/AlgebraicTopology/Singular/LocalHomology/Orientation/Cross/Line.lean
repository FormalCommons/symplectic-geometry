/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePair
public import SymplecticGeometry.Topology.Category.TopCat.Monoidal
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cross
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.DualLine
import SymplecticGeometry.AlgebraicTopology.Singular.PairMap

/-!
# The cross product with the orientation line of a vector space, at any point

Let `k` be a commutative ring, `F` a finite-dimensional real normed space of dimension `b`, with
integral orientation line `o_F` (`TauCeti.orientationModule`), and `y` a point of a space `Y`.
This file builds the `k`-linear map

`(k ⊗ o_F) ⊗ Hₐ(Y, Y ∖ {y}; k) → H_(b + a)(F × Y, F × Y ∖ {(0, y)}; k)`

(`SymplecticGeometry.orientationLineCross`), in every degree `a`. The factor `F` comes first,
both in the tensor product and in the product of spaces. The map identifies `k ⊗ o_F` with
`H_b(F, F ∖ {0}; k)` through Tau Ceti's `TauCeti.baseChangeOrientationModuleLocalHomologyEquiv`,
and then takes the cross product of local homology at `0` and `y` with coefficients in `k`
(`SymplecticGeometry.localHomologyLinearCross`). That is the cross product of the pairs
`(F, F ∖ {0})` and `(Y, Y ∖ {y})` (`TopCat.singularHomologyCrossRelPair`), followed by the
multiplication of the coefficients `k ⊗ k → k` (the left unitor) and by the identification of
the subspace `(F ∖ {0}) × Y ∪ F × (Y ∖ {y})` of the product with the complement of `(0, y)`
(`TopPair.prodComplSingletonIso`).

When `Y` is `T₁`, the map is bijective (`SymplecticGeometry.bijective_orientationLineCross`), and
so is a linear equivalence (`SymplecticGeometry.orientationLineCrossEquiv`). This rests on a
statement for any point `x` of a `T₁` space with a chart to a finite-dimensional real normed space
of dimension `r` and any open subset `B` of a space `Y`: the cross product of pairs
`H_r(M, M ∖ {x}; k) ⊗ H_q(Y, B; k) → H_(r+q)(M × Y, (M ∖ {x}) × Y ∪ M × B; k ⊗ k)` is bijective
(`SymplecticGeometry.bijective_singularHomologyCrossRelPair_complSingleton`). Its proof adapts
that of Tau Ceti's `TauCeti.bijective_singularHomologyComplZeroPairCross`, which treats the
origins of two spaces: the local homology of `M` at `x` is a single copy of `k`, in degree `r`, so
the cross product of chain complexes with a generator is bijective
(`TauCeti.bijective_homologyCross_tmul_singularChainComplex_complSingleton`), and the shuffle map
of the product of pairs is a quasi-isomorphism because both subspaces are open
(`TopCat.quasiIso_shufflePair_of_isOpen`).

The map is natural in `Y`: for a continuous map `g : Y → Y'` with `g ⁻¹' {y'} ⊆ {y}`, the map of
local homology induced by `id × g` after the cross product at `y` is the cross product at `y'`
after the map induced by `g` (`SymplecticGeometry.localHomologyMap_comp_orientationLineCross`).
For the inclusion of a subspace `U` of `Y` containing `y`, this says that the cross product
commutes with the maps of local homology induced by the inclusions `U → Y` and `F × U → F × Y`
(`SymplecticGeometry.localHomologyMap_subtypeVal_comp_orientationLineCross`); when `U` is open,
these maps are the excision isomorphisms.

## Main definitions

* `TopPair.prodComplSingletonIso`: the pair `(X × Y, (X ∖ {x}) × Y ∪ X × (Y ∖ {y}))` is the pair
  `(X × Y, X × Y ∖ {(x, y)})`.
* `SymplecticGeometry.localHomologyLinearCross`: the cross product of local homology at points,
  with coefficients in `k`, `Hₚ(X, X ∖ {x}; k) ⊗ H_q(Y, Y ∖ {y}; k) ⟶
  H_(p+q)(X × Y, X × Y ∖ {(x, y)}; k)`; it is natural in maps of both factors
  (`SymplecticGeometry.localHomologyMap_tensorHom_localHomologyMap_localHomologyLinearCross`).
* `SymplecticGeometry.orientationLineCross`: the cross product with the orientation line of `F`.
* `SymplecticGeometry.orientationLineCrossEquiv`: the same map, as a linear equivalence, for a
  `T₁` space `Y`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3 (local homology) and
  Section 3.B (the relative cross product and the Künneth formula).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Section 4.1 (orientation
  lines) and Definition A.6.2 (the orientation sheaf).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Set Topology Module
open TopCat (mapsTo_preimage_fst_compl_union_preimage_snd_compl
  mapsTo_compl_singleton_preimage_fst_compl_union_preimage_snd_compl)
open scoped TensorProduct

universe w

namespace ContinuousMap

variable {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
  [TopologicalSpace Y']

/-- The map `f × g` keeps the preimage of `(x', y')` inside `{(x, y)}` when `f` and `g` keep the
preimages of `x'` and `y'` inside `{x}` and `{y}`. -/
theorem preimage_prodMap_singleton_subset {f : C(X, X')} {g : C(Y, Y')} {x : X} {x' : X'} {y : Y}
    {y' : Y'} (hf : f ⁻¹' {x'} ⊆ {x}) (hg : g ⁻¹' {y'} ⊆ {y}) :
    f.prodMap g ⁻¹' {(x', y')} ⊆ {(x, y)} := by
  rintro ⟨a, b⟩ hab
  simp only [mem_preimage, prodMap_apply, Prod.map, mem_singleton_iff,
    Prod.mk.injEq] at hab
  exact Prod.ext (hf hab.1) (hg hab.2)

end ContinuousMap

namespace TopPair

variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- The pair `(X × Y, (X ∖ {x}) × Y ∪ X × (Y ∖ {y}))`, the product of the pairs `(X, X ∖ {x})`
and `(Y, Y ∖ {y})`, is the pair `(X × Y, X × Y ∖ {(x, y)})`, through
`TopCat.tensorObjIsoProd X Y`. -/
def prodComplSingletonIso (x : X) (y : Y) :
    ofSubset (CartesianMonoidalCategory.fst (TopCat.of X) (TopCat.of Y) ⁻¹'
        ({x}ᶜ : Set (TopCat.of X)) ∪
        CartesianMonoidalCategory.snd (TopCat.of X) (TopCat.of Y) ⁻¹'
          ({y}ᶜ : Set (TopCat.of Y))) ≅
      ofSubset ({(x, y)}ᶜ : Set (TopCat.of (X × Y))) where
  hom := ofSubsetMap _ (mapsTo_preimage_fst_compl_union_preimage_snd_compl x y)
  inv := ofSubsetMap _ (mapsTo_compl_singleton_preimage_fst_compl_union_preimage_snd_compl x y)
  hom_inv_id :=
    (ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ (fun _ h ↦ h) (Iso.hom_inv_id _)).trans
      (ofSubsetMap_id _)
  inv_hom_id :=
    (ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ (fun _ h ↦ h) (Iso.inv_hom_id _)).trans
      (ofSubsetMap_id _)

/-- The isomorphism `TopPair.prodComplSingletonIso` is the map of pairs of
`TopCat.tensorObjIsoProd X Y`. -/
theorem prodComplSingletonIso_hom (x : X) (y : Y) :
    (prodComplSingletonIso x y).hom =
      ofSubsetMap _ (mapsTo_preimage_fst_compl_union_preimage_snd_compl x y) :=
  (rfl)

end TopPair

namespace SymplecticGeometry

open TauCeti

section Bijective

variable {k : Type w} [CommRing k] {M : Type w} [TopologicalSpace M] [T1Space M] {E : Type w}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The cross product of pairs with the local homology of a point with a chart is bijective.**
Let `x` be a point of a `T₁` space `M` with a chart to a real normed space of finite dimension
`r`, and let `B` be an open subset of a space `Y`. Then the cross product of pairs
`H_r(M, M ∖ {x}; k) ⊗ H_q(Y, B; k) → H_(r+q)(M × Y, (M ∖ {x}) × Y ∪ M × B; k ⊗ k)` is a
bijection. -/
theorem bijective_singularHomologyCrossRelPair_complSingleton (φ : OpenPartialHomeomorph M E)
    {x : M} (hx : x ∈ φ.source) (Y : TopCat.{w}) {B : Set Y} (hB : IsOpen B) {r : ℕ}
    (hr : finrank ℝ E = r) (q n : ℕ) (hn : r + q = n) :
    Function.Bijective (TopCat.singularHomologyCrossRelPair (TopCat.of M) Y {x}ᶜ B
      (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k)) r q n hn).hom := by
  obtain ⟨o, ho⟩ := exists_span_singularHomology_complSingleton_eq_top (k := k) φ hx hr
  have := TopCat.quasiIso_shufflePair_of_isOpen (TopCat.of M) Y (A := {x}ᶜ) (B := B)
    (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k)) isClosed_singleton.isOpen_compl hB
  have hshuffle := (quasiIsoAt_iff_isIso_homologyMap
    (TopCat.shufflePair (TopCat.of M) Y {x}ᶜ B (𝟙_ (ModuleCat.{w} k))
      (𝟙_ (ModuleCat.{w} k))) n).1 inferInstance
  -- The cross product with the generator `o` is a bijection from `H_q(Y, B; k)`.
  have hcomp : Function.Bijective ((TopCat.singularHomologyCrossRelPair (TopCat.of M) Y {x}ᶜ B
      (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k)) r q n hn).hom ∘
        TensorProduct.mk k _ _ o) := by
    simp only [TopCat.singularHomologyCrossRelPair_def]
    exact ((ConcreteCategory.isIso_iff_bijective _).1 hshuffle).comp
      (bijective_homologyCross_tmul_singularChainComplex_complSingleton φ hx _ hr ho q n hn)
  -- Tensoring with the generator `o` of a copy of `k` is bijective.
  let e := LinearEquiv.ofBijective _
    (bijective_toSpanSingleton_singularHomology_complSingleton (k := k) φ hx hr ho)
  have hmk : ⇑(TensorProduct.mk k _ _ o) =
      ⇑((TensorProduct.lid k _).symm.trans (TensorProduct.congr e (LinearEquiv.refl k
        ((TopPair.ofSubset B).singularHomology (C := ModuleCat.{w} k) (𝟙_ _) q)))) := by
    funext y
    simp [e]
  rw [hmk] at hcomp
  exact (Function.Bijective.of_comp_iff _ (LinearEquiv.bijective _)).1 hcomp

end Bijective

section Cross

variable (k : Type w) [CommRing k] {X Y X' Y' : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace X'] [TopologicalSpace Y']

/-- **The cross product of local homology with coefficients in a commutative ring `k`**,
`Hₚ(X, X ∖ {x}; k) ⊗ H_q(Y, Y ∖ {y}; k) ⟶ H_(p+q)(X × Y, X × Y ∖ {(x, y)}; k)`: the cross product
of the pairs `(X, X ∖ {x})` and `(Y, Y ∖ {y})`, followed by the multiplication `k ⊗ k → k` of the
coefficients (the left unitor) and by the identification of the product of the pairs with
`(X × Y, X × Y ∖ {(x, y)})`. -/
def localHomologyLinearCross (x : X) (y : Y) (p q : ℕ) :
    localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({x} : Set X) p ⊗
        localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({y} : Set Y) q ⟶
      localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({(x, y)} : Set (X × Y)) (p + q) :=
  TopCat.singularHomologyCrossRelPair (TopCat.of X) (TopCat.of Y) {x}ᶜ {y}ᶜ
      (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k)) p q _ rfl ≫
    TopPair.singularHomologyCoefficientMap (λ_ (𝟙_ (ModuleCat.{w} k))).hom _ _ ≫
    TopPair.singularHomologyMap (TopPair.prodComplSingletonIso x y).hom _ _

/-- The cross product of local homology with coefficients in `k` is the cross product of the pairs,
followed by the multiplication of the coefficients and the identification of the pairs. -/
theorem localHomologyLinearCross_def (x : X) (y : Y) (p q : ℕ) :
    localHomologyLinearCross k x y p q =
      TopCat.singularHomologyCrossRelPair (TopCat.of X) (TopCat.of Y) {x}ᶜ {y}ᶜ
          (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k)) p q _ rfl ≫
        TopPair.singularHomologyCoefficientMap (λ_ (𝟙_ (ModuleCat.{w} k))).hom _ _ ≫
        TopPair.singularHomologyMap (TopPair.prodComplSingletonIso x y).hom _ _ :=
  (rfl)

/-- **Naturality of the cross product of local homology** in maps `f : X → X'` and
`g : Y → Y'` with `f ⁻¹' {x'} ⊆ {x}` and `g ⁻¹' {y'} ⊆ {y}`: `f_* a × g_* b = (f × g)_* (a × b)`. -/
@[reassoc]
theorem localHomologyMap_tensorHom_localHomologyMap_localHomologyLinearCross (f : C(X, X'))
    (g : C(Y, Y')) {x : X} {x' : X'} {y : Y} {y' : Y'} (hf : f ⁻¹' {x'} ⊆ {x})
    (hg : g ⁻¹' {y'} ⊆ {y}) (p q : ℕ) :
    (localHomologyMap (ModuleCat.of k k) f hf p ⊗ₘ localHomologyMap (ModuleCat.of k k) g hg q) ≫
        localHomologyLinearCross k x' y' p q =
      localHomologyLinearCross k x y p q ≫ localHomologyMap (ModuleCat.of k k) (f.prodMap g)
        (ContinuousMap.preimage_prodMap_singleton_subset hf hg) (p + q) := by
  simp only [localHomologyLinearCross_def, localHomologyMap_def]
  refine (TopCat.singularHomologyCrossRelPair_naturality_assoc (TopCat.of X) (TopCat.of Y) {x}ᶜ
    {y}ᶜ (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k)) p q _ rfl (TopCat.ofHom f) _
    (TopCat.ofHom g) _ _).trans ?_
  rw [TopPair.singularHomologyMap_singularHomologyCoefficientMap_assoc, Category.assoc,
    Category.assoc, ← TopPair.singularHomologyMap_comp]
  congr 2
  -- The coefficients of `localHomologyMap` are written `ModuleCat.of k k`, those of the cross
  -- product `𝟙_ (ModuleCat k)`: the same module, so the composite is taken by `refine`.
  refine (congrArg (TopPair.singularHomologyMap · (𝟙_ (ModuleCat.{w} k)) (p + q)) ?_).trans
    (TopPair.singularHomologyMap_comp _ _ _ _)
  rw [TopPair.prodComplSingletonIso_hom, TopPair.prodComplSingletonIso_hom]
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _
    (TopCat.tensorObjIsoProd_hom_comp_ofHom_prodMap f g).symm

end Cross

variable (k : Type w) [CommRing k] (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {Y : Type w} [TopologicalSpace Y]

/-- **The cross product with the orientation line of `F`**, at a point `y` of a space `Y`:
the `k`-linear map `(k ⊗ o_F) ⊗ Hₐ(Y, Y ∖ {y}; k) → H_(b + a)(F × Y, F × Y ∖ {(0, y)}; k)`,
`b = dim F`. It sends `u ⊗ β` to the cross product
(`SymplecticGeometry.localHomologyLinearCross`) of the class of `H_b(F, F ∖ {0}; k)` that
corresponds to `u` (`TauCeti.baseChangeOrientationModuleLocalHomologyEquiv`) with `β`. The factor
`F` comes first, in the tensor product and in the product of spaces. -/
def orientationLineCross (y : Y) (a : ℕ) :
    (k ⊗[ℤ] orientationModule F) ⊗[k]
        localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({y} : Set Y) a →ₗ[k]
      localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({((0 : F), y)} : Set (F × Y))
        (finrank ℝ F + a) :=
  (localHomologyLinearCross k (0 : F) y (finrank ℝ F) a).hom ∘ₗ
    TensorProduct.map (baseChangeOrientationModuleLocalHomologyEquiv k F).toLinearMap
      LinearMap.id

/-- The cross product with the orientation line sends `u ⊗ β` to the cross product of the class
corresponding to `u` with `β`. -/
theorem orientationLineCross_tmul (y : Y) (a : ℕ) (u : k ⊗[ℤ] orientationModule F)
    (β : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({y} : Set Y) a) :
    orientationLineCross k F y a (u ⊗ₜ β) =
      localHomologyLinearCross k (0 : F) y (finrank ℝ F) a
        (baseChangeOrientationModuleLocalHomologyEquiv k F u ⊗ₜ β) :=
  (rfl)

/-- **The cross product with the orientation line is bijective**, for a `T₁` space `Y`, at every
point and in every degree. -/
theorem bijective_orientationLineCross [T1Space Y] (y : Y) (a : ℕ) :
    Function.Bijective (orientationLineCross k F y a) := by
  have hcross := bijective_singularHomologyCrossRelPair_complSingleton (k := k)
    (OpenPartialHomeomorph.refl F) (Set.mem_univ (0 : F)) (TopCat.of Y)
    (isClosed_singleton (x := y)).isOpen_compl rfl a _ rfl
  let eU : (TopPair.ofSubset (fst (TopCat.of F) (TopCat.of Y) ⁻¹' ({0}ᶜ : Set (TopCat.of F)) ∪
      snd (TopCat.of F) (TopCat.of Y) ⁻¹' ({y}ᶜ : Set (TopCat.of Y)))).singularHomology
        (𝟙_ (ModuleCat.{w} k) ⊗ 𝟙_ (ModuleCat.{w} k)) (finrank ℝ F + a) ≅
      (TopPair.ofSubset (fst (TopCat.of F) (TopCat.of Y) ⁻¹' ({0}ᶜ : Set (TopCat.of F)) ∪
      snd (TopCat.of F) (TopCat.of Y) ⁻¹' ({y}ᶜ : Set (TopCat.of Y)))).singularHomology
        (𝟙_ (ModuleCat.{w} k)) (finrank ℝ F + a) :=
    { hom := TopPair.singularHomologyCoefficientMap (λ_ (𝟙_ (ModuleCat.{w} k))).hom _ _
      inv := TopPair.singularHomologyCoefficientMap (λ_ (𝟙_ (ModuleCat.{w} k))).inv _ _ }
  have hpair := (TopPair.singularHomologyMapIso (𝟙_ (ModuleCat.{w} k))
    (TopPair.prodComplSingletonIso (0 : F) y) (finrank ℝ F + a)).toLinearEquiv.bijective
  exact (hpair.comp (eU.toLinearEquiv.bijective.comp hcross)).comp (TensorProduct.congr
    (baseChangeOrientationModuleLocalHomologyEquiv k F) (LinearEquiv.refl k _)).bijective

/-- **The cross product with the orientation line**, as a linear equivalence
`(k ⊗ o_F) ⊗ Hₐ(Y, Y ∖ {y}; k) ≃ H_(b + a)(F × Y, F × Y ∖ {(0, y)}; k)`, `b = dim F`, for a `T₁`
space `Y`: the map `SymplecticGeometry.orientationLineCross`, which is bijective by
`SymplecticGeometry.bijective_orientationLineCross`. -/
def orientationLineCrossEquiv [T1Space Y] (y : Y) (a : ℕ) :
    (k ⊗[ℤ] orientationModule F) ⊗[k]
        localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({y} : Set Y) a ≃ₗ[k]
      localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({((0 : F), y)} : Set (F × Y))
        (finrank ℝ F + a) :=
  LinearEquiv.ofBijective _ (bijective_orientationLineCross k F y a)

/-- The linear equivalence `SymplecticGeometry.orientationLineCrossEquiv` is the map
`SymplecticGeometry.orientationLineCross`. -/
@[simp]
theorem coe_orientationLineCrossEquiv [T1Space Y] (y : Y) (a : ℕ) :
    ⇑(orientationLineCrossEquiv k F y a) = orientationLineCross k F y a :=
  (rfl)

/-- **Naturality of the cross product with the orientation line in `Y`.** For a continuous map
`g : Y → Y'` with `g ⁻¹' {y'} ⊆ {y}`, the map of local homology induced by `id × g` after the
cross product at `y` is the cross product at `y'` after the map of local homology induced by `g`
on the second factor. -/
theorem localHomologyMap_comp_orientationLineCross {Y' : Type w} [TopologicalSpace Y']
    (g : C(Y, Y')) {y : Y} {y' : Y'} (hg : g ⁻¹' {y'} ⊆ {y}) (a : ℕ) :
    (localHomologyMap (ModuleCat.of k k) ((ContinuousMap.id F).prodMap g)
        (ContinuousMap.preimage_prodMap_singleton_subset (x := (0 : F)) (fun _ h ↦ h) hg)
        (finrank ℝ F + a)).hom ∘ₗ orientationLineCross k F y a =
      orientationLineCross k F y' a ∘ₗ
        (localHomologyMap (ModuleCat.of k k) g hg a).hom.lTensor _ := by
  have h0 : localHomologyMap (ModuleCat.of k k) (ContinuousMap.id F) (S := {(0 : F)})
      (T := {(0 : F)}) (fun _ h ↦ h) (finrank ℝ F) = 𝟙 _ :=
    localHomologyMap_eq_id _ rfl _ _
  have nat := localHomologyMap_tensorHom_localHomologyMap_localHomologyLinearCross k
    (ContinuousMap.id F) g (x := 0) (x' := 0) (fun _ h ↦ h) hg (finrank ℝ F) a
  rw [h0, id_tensorHom] at nat
  refine TensorProduct.ext' fun u β ↦ ?_
  have key := ConcreteCategory.congr_hom nat
    (baseChangeOrientationModuleLocalHomologyEquiv k F u ⊗ₜ β)
  simpa [orientationLineCross_tmul] using key.symm

/-- **The cross product with the orientation line commutes with restriction to a subspace.** For
a subspace `U` of `Y` and a point `y ∈ U`, the maps of local homology induced by the inclusions
`U → Y` and `F × U → F × Y` carry the cross product at `y` in `U` to the cross product at `y` in
`Y`. When `U` is open, both maps are the excision isomorphisms. -/
theorem localHomologyMap_subtypeVal_comp_orientationLineCross (U : Set Y) (y : U) (a : ℕ) :
    (localHomologyMap (ModuleCat.of k k) ((ContinuousMap.id F).prodMap (ContinuousMap.subtypeVal U))
        (ContinuousMap.preimage_prodMap_singleton_subset (x := (0 : F)) (fun _ h ↦ h)
          (y := y) (y' := (y : Y)) fun _ h ↦ Subtype.ext (Set.mem_singleton_iff.1 h))
        (finrank ℝ F + a)).hom ∘ₗ orientationLineCross k F y a =
      orientationLineCross k F (y : Y) a ∘ₗ
        (localHomologyMap (ModuleCat.of k k) (ContinuousMap.subtypeVal U) (S := {y})
          (T := {(y : Y)}) (fun _ h ↦ Subtype.ext (Set.mem_singleton_iff.1 h)) a).hom.lTensor _ :=
  localHomologyMap_comp_orientationLineCross k F _ _ a

end SymplecticGeometry
