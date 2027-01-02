/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.CycleCross
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Basic
public import SymplecticGeometry.Algebra.Homology.HomotopyCategory.MappingCone
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.KSheaf

/-!
# The cross product with a relative cycle on relative cone K-presheaves

Let `c` be a relative cycle of degree `b` of a pair `(X, X ∖ T)`, with coefficients `R₀`, and
`μ : R₀ ⊗ R ⟶ R` a map of coefficients, as in
`SymplecticGeometry/AlgebraicTopology/Singular/LocalHomology/CycleCross.lean`. Let `N` be any
subset of a space `M`, `Z` a monotone map from the compact subsets of a space `W` to the subsets
of `M`, and `p : ℤ`. The relative cone K-presheaf `SymplecticGeometry.relativeConeKPresheafOf R N
Z p` is the mapping cone of the map `C_(p - •)(N, N ∖ Z K) ⟶ C_(p - •)(M, M ∖ Z K)` induced by
the inclusion. This file maps it, by the cross product with `c`, to the relative cone K-presheaf
of `X × N = univ ×ˢ N ⊆ X × M` along `K ↦ T × Z K` in degree `b + p`
(`SymplecticGeometry.relativeConeKPresheafOfCycleCross`):

* on the term of `M`, it is the cross product
  `SymplecticGeometry.localChainKPresheafCycleCross` of
  `C_(p - •)(M, M ∖ Z K)` into `C_(b + p - •)(X × M, X × M ∖ T × Z K)`;
* on the term of `N`, it is the cross product of `C_(p - •)(N, N ∖ Z K)` into the relative chains
  of `X × N`, followed by the map induced by `X × N ≅ univ ×ˢ N`
  (`SymplecticGeometry.relativeConeSupportOfCycleCross`).

The two commute with the inclusions of `N` and of `univ ×ˢ N` by the naturality of the cross
product, `SymplecticGeometry.localChainKPresheafMap_comp_localChainKPresheafCycleCross`, and the
map of cones is the library's `CategoryTheory.NatTrans.mappingConeFunctorMap` of that square.

**Signs.** As in `SymplecticGeometry.localChainKPresheafCycleCross`, a chain `x` of degree `n`
goes to `(-1)^(b n) μ_*(c × x)`, and each of the two cross products is a map of cochain complexes
with no shift of the target. In the cone, the term of `N` in cochain degree `k` is the chains of
degree `p - 1 - k`, and the map there is the cross product with the sign `(-1)^(b (p - 1 - k))`
of that chain degree (`SymplecticGeometry.relativeConeKPresheafOfCycleCross_app_f_fst_v`). The
cone's target thus needs no shift and no twist of the inclusion: the sign is carried by the two
cross products, and `mappingCone.map` of a square of cochain maps is a cochain map.

**Homologous cycles.** For relative cycles `c = c' + ∂h`, the homotopies
`SymplecticGeometry.localChainKPresheafCycleCrossHomotopy` between the cross products with `c` and
with `c'` on the terms of `N` and of `M` commute with the inclusions, by their naturality in maps
of spaces. Tau Ceti's `CochainComplex.mappingCone.mapHomotopy` turns them into a homotopy between
the two maps of cones at each `K` (`SymplecticGeometry.relativeConeKPresheafOfCycleCrossHomotopy`),
so the two agree on cohomology in every degree, and in particular on `H⁰`.

Nothing here uses a manifold structure; for a manifold `M` with boundary, the boundary case is
`N = ∂M`.

## Main definitions

* `SymplecticGeometry.relativeConeKPresheafOfCycleCross`: the cross product with `c` as a morphism
  of relative cone K-presheaves.
* `SymplecticGeometry.relativeConeKPresheafOfCycleCrossHomotopy`: for homologous relative cycles,
  a homotopy between the components at `K` of the two cross products on relative cones.
* `SymplecticGeometry.localHomologyProdSubtypeToSubtypeProdIso`: the isomorphism of local homology
  that `X × N → univ ×ˢ N` induces, from the support `T × (N ∩ Z K)` to `T × Z K`.

## Main results

* `SymplecticGeometry.relativeConeKPresheafOfCycleCross_add`,
  `SymplecticGeometry.relativeConeKPresheafOfCycleCross_zsmul`: it is additive in the cycle `c`.
* `SymplecticGeometry.whiskerRight_relativeConeKPresheafOfCycleCross_homologyFunctor_eq`: on
  cohomology in any degree, `H⁰` included, it depends only on the homology class of `c`.
* `SymplecticGeometry.mappingConeInr_comp_relativeConeKPresheafOfCycleCross`: on the term of `M`
  it is the cross product of the chains of `M`.
* `SymplecticGeometry.relativeConeKPresheafOfCycleCross_app_f_fst_v`: on the shifted term of `N`
  it is the cross product of the chains of `N`.
* `SymplecticGeometry.isIso_localHomologyMap_prodSubtypeToSubtypeProd`: the map of local homology
  that `X × N → univ ×ˢ N` induces, from the support `T × (N ∩ Z K)` to `T × Z K`, is an
  isomorphism. `SymplecticGeometry.localHomologyProdSubtypeToSubtypeProdNatIso` collects these maps
  into an isomorphism of K-presheaves, natural in `K`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B, the relative cross
  product.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4), for
  the relative cone.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TauCeti TopologicalSpace

universe u

namespace SymplecticGeometry

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCoproducts.{u} C]
  [∀ (T : C) (J : Type u), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type u), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  {X M : Type u} [TopologicalSpace X] [TopologicalSpace M]
  {R₀ R : C} (μ : R₀ ⊗ R ⟶ R) {T : Set X} {b : ℕ} (c : 𝟙_ C ⟶ (localChainComplex R₀ T).X b)
  (hc : ∀ j, c ≫ (localChainComplex R₀ T).d b j = 0)
  (N : Set M) {W : TopCat.{u}} (Z : Compacts W →o Set M) (p : ℤ)

/-- The map `X × N → univ ×ˢ N` onto the subset `univ ×ˢ N` of `X × M`. -/
def prodSubtypeToSubtypeProd : C(X × N, (Set.univ ×ˢ N : Set (X × M))) :=
  ((ContinuousMap.id X).prodMap (ContinuousMap.subtypeVal N)).codRestrict _
    fun x ↦ Set.mk_mem_prod (Set.mem_univ _) x.2.property

variable {N} in
@[simp]
lemma coe_prodSubtypeToSubtypeProd_apply (x : X × N) :
    (prodSubtypeToSubtypeProd (X := X) N x : X × M) = (x.1, (x.2 : M)) :=
  ContinuousMap.coe_codRestrict_apply ..

/-- The map `X × N → univ ×ˢ N`, followed by the inclusion of `univ ×ˢ N` in `X × M`, is
`id × (N ↪ M)`. -/
lemma subtypeVal_comp_prodSubtypeToSubtypeProd :
    (ContinuousMap.subtypeVal _).comp (prodSubtypeToSubtypeProd (X := X) N) =
      (ContinuousMap.id X).prodMap (ContinuousMap.subtypeVal N) :=
  ContinuousMap.subtypeVal_comp_codRestrict ..

/-- The map `X × N → univ ×ˢ N` is a homeomorphism: it is Mathlib's
`Homeomorph.Set.prod univ N`, inverted and preceded by `X ≃ₜ univ`. -/
lemma isHomeomorph_prodSubtypeToSubtypeProd :
    IsHomeomorph (prodSubtypeToSubtypeProd (X := X) N) := by
  convert (((Homeomorph.Set.univ X).symm.prodCongr (Homeomorph.refl N)).trans
    (Homeomorph.Set.prod Set.univ N).symm).isHomeomorph
  ext x <;> simp

/-- The preimage of the support `T × Z K` of the cone of `univ ×ˢ N` under `X × N → univ ×ˢ N`
is `T × (N ∩ Z K)`. -/
lemma preimage_relativeConeSupportOf_prodSupportOf (K : Compacts W) :
    prodSubtypeToSubtypeProd (X := X) N ⁻¹'
        relativeConeSupportOf (Set.univ ×ˢ N) (prodSupportOf T Z) K =
      prodSupportOf T (relativeConeSupportOf N Z) K := by
  ext x
  simp [Set.mem_prod]

/-- The preimage of the support `T × Z K` of the cone of `univ ×ˢ N` under `X × N → univ ×ˢ N`
lies in `T × (N ∩ Z K)`. -/
lemma preimage_relativeConeSupportOf_prodSupportOf_subset (K : Compacts W) :
    prodSubtypeToSubtypeProd (X := X) N ⁻¹'
        relativeConeSupportOf (Set.univ ×ˢ N) (prodSupportOf T Z) K ⊆
      prodSupportOf T (relativeConeSupportOf N Z) K :=
  (preimage_relativeConeSupportOf_prodSupportOf N Z K).subset

/-- The map `H_j(X × N, X × N ∖ T × (N ∩ Z K)) ⟶ H_j(univ ×ˢ N, univ ×ˢ N ∖ T × Z K)` of local
homology induced by the homeomorphism `X × N → univ ×ˢ N` is an isomorphism. -/
theorem isIso_localHomologyMap_prodSubtypeToSubtypeProd {A : Type*} [Category* A] [Abelian A]
    [HasCoproducts.{u} A] (S : A) (K : Compacts W) (j : ℕ) :
    IsIso (localHomologyMap S (prodSubtypeToSubtypeProd (X := X) N)
      (preimage_relativeConeSupportOf_prodSupportOf_subset (T := T) N Z K) j) := by
  have h := preimage_relativeConeSupportOf_prodSupportOf (X := X) (T := T) N Z K
  exact isIso_localHomologyMap_of_isHomeomorph S (isHomeomorph_prodSubtypeToSubtypeProd N)
    h.subset (h ▸ Set.image_preimage_subset _ _) j

/-- The isomorphism `H_j(X × N, X × N ∖ T × (N ∩ Z K)) ≅ H_j(univ ×ˢ N, univ ×ˢ N ∖ T × Z K)` of
local homology induced by the homeomorphism `X × N → univ ×ˢ N`. -/
def localHomologyProdSubtypeToSubtypeProdIso {A : Type*} [Category* A] [Abelian A]
    [HasCoproducts.{u} A] (S : A) (K : Compacts W) (j : ℕ) :
    localHomology S (prodSupportOf T (relativeConeSupportOf N Z) K) j ≅
      localHomology S (relativeConeSupportOf (Set.univ ×ˢ N) (prodSupportOf T Z) K) j :=
  have h := preimage_relativeConeSupportOf_prodSupportOf (X := X) (T := T) N Z K
  localHomologyIsoOfIsHomeomorph S (isHomeomorph_prodSubtypeToSubtypeProd N) h.subset
    (h ▸ Set.image_preimage_subset _ _) j

@[simp]
lemma localHomologyProdSubtypeToSubtypeProdIso_hom {A : Type*} [Category* A] [Abelian A]
    [HasCoproducts.{u} A] (S : A) (K : Compacts W) (j : ℕ) :
    (localHomologyProdSubtypeToSubtypeProdIso (X := X) (T := T) N Z S K j).hom =
      localHomologyMap S (prodSubtypeToSubtypeProd (X := X) N)
        (preimage_relativeConeSupportOf_prodSupportOf_subset (T := T) N Z K) j :=
  localHomologyIsoOfIsHomeomorph_hom _ _ _ _ _

/-- The cross product with `c` on the term of `N` of the relative cone: the morphism from the
K-presheaf `K ↦ C_(p - •)(N, N ∖ Z K)` to the K-presheaf of the relative chains of `univ ×ˢ N`
along `K ↦ T × Z K` in degree `b + p`. It is `SymplecticGeometry.localChainKPresheafCycleCross`
into the relative chains of `X × N`, followed by the map that `X × N → univ ×ˢ N` induces. -/
def relativeConeSupportOfCycleCross :
    localChainKPresheaf R (relativeConeSupportOf N Z) p ⟶
      localChainKPresheaf R (relativeConeSupportOf (Set.univ ×ˢ N) (prodSupportOf T Z)) (b + p) :=
  localChainKPresheafCycleCross μ c hc (relativeConeSupportOf N Z) p ≫
    localChainKPresheafMap R (prodSubtypeToSubtypeProd N)
      (preimage_relativeConeSupportOf_prodSupportOf_subset N Z) (b + p)

lemma relativeConeSupportOfCycleCross_def :
    relativeConeSupportOfCycleCross μ c hc N Z p =
      localChainKPresheafCycleCross μ c hc (relativeConeSupportOf N Z) p ≫
        localChainKPresheafMap R (prodSubtypeToSubtypeProd N)
          (preimage_relativeConeSupportOf_prodSupportOf_subset N Z) (b + p) :=
  (rfl)

/-- **The map `X × N → univ ×ˢ N` on local homology, as an isomorphism of K-presheaves.** The
isomorphism, natural in the compact set `K`,
`H_j(X × N, X × N ∖ T × (N ∩ Z K)) ≅ H_j(univ ×ˢ N, univ ×ˢ N ∖ T × Z K)`, whose component at
`K` is `SymplecticGeometry.localHomologyProdSubtypeToSubtypeProdIso`, the map of local homology
induced by the homeomorphism `X × N → univ ×ˢ N`
(`SymplecticGeometry.localHomologyProdSubtypeToSubtypeProdNatIso_hom_app`). -/
def localHomologyProdSubtypeToSubtypeProdNatIso {A : Type*} [Category* A] [Abelian A]
    [HasCoproducts.{u} A] (S : A) (T : Set X) (j : ℕ) :
    (prodSupportOf T (relativeConeSupportOf N Z)).monotone.functor.op ⋙
        localHomologyFunctor S (X × N) j ≅
      (relativeConeSupportOf (Set.univ ×ˢ N) (prodSupportOf T Z)).monotone.functor.op ⋙
        localHomologyFunctor S (Set.univ ×ˢ N : Set (X × M)) j :=
  NatIso.ofComponents
    (fun K ↦ localHomologyProdSubtypeToSubtypeProdIso (T := T) N Z S K.unop j)
    fun f ↦ by
      rw [Functor.comp_map, Functor.comp_map, localHomologyFunctor_map, localHomologyFunctor_map,
        localHomologyProdSubtypeToSubtypeProdIso_hom, localHomologyProdSubtypeToSubtypeProdIso_hom]
      -- The maps of both functors are restrictions of local homology.
      exact (localHomologyRestriction_comp_localHomologyMap S _ _ _ j).trans
        (localHomologyMap_comp_localHomologyRestriction S _ _ _ j).symm

-- Not `@[simp]`: the two sides are typed once as values of the K-presheaves at `K` and once as
-- local homology groups, as for `localHomologyKPresheafPushforwardIso_hom_app`.
theorem localHomologyProdSubtypeToSubtypeProdNatIso_hom_app {A : Type*} [Category* A] [Abelian A]
    [HasCoproducts.{u} A] (S : A) (T : Set X) (j : ℕ) (K : (Compacts W)ᵒᵖ) :
    (localHomologyProdSubtypeToSubtypeProdNatIso N Z S T j).hom.app K =
      localHomologyMap S (prodSubtypeToSubtypeProd N)
        (preimage_relativeConeSupportOf_prodSupportOf_subset (T := T) N Z K.unop) j :=
  localHomologyProdSubtypeToSubtypeProdIso_hom _ _ _ _ _

theorem localHomologyProdSubtypeToSubtypeProdNatIso_inv_app {A : Type*} [Category* A] [Abelian A]
    [HasCoproducts.{u} A] (S : A) (T : Set X) (j : ℕ) (K : (Compacts W)ᵒᵖ) :
    (localHomologyProdSubtypeToSubtypeProdNatIso N Z S T j).inv.app K =
      (localHomologyProdSubtypeToSubtypeProdIso (T := T) N Z S K.unop j).inv :=
  (rfl)

/-- The cross product on the term of `N` of the relative cone is additive in the cycle. -/
lemma relativeConeSupportOfCycleCross_add (c' : 𝟙_ C ⟶ (localChainComplex R₀ T).X b)
    (hc' : ∀ j, c' ≫ (localChainComplex R₀ T).d b j = 0) :
    relativeConeSupportOfCycleCross μ (c + c')
        (fun j ↦ by rw [Preadditive.add_comp, hc, hc', add_zero]) N Z p =
      relativeConeSupportOfCycleCross μ c hc N Z p +
        relativeConeSupportOfCycleCross μ c' hc' N Z p := by
  rw [relativeConeSupportOfCycleCross_def, relativeConeSupportOfCycleCross_def,
    relativeConeSupportOfCycleCross_def, localChainKPresheafCycleCross_add μ c hc c' hc',
    Preadditive.add_comp]

/-- The cross product on the term of `N` of the relative cone commutes with integer multiples of
the cycle. -/
lemma relativeConeSupportOfCycleCross_zsmul (m : ℤ) :
    relativeConeSupportOfCycleCross μ (m • c)
        (fun j ↦ by rw [Preadditive.zsmul_comp, hc, smul_zero]) N Z p =
      m • relativeConeSupportOfCycleCross μ c hc N Z p := by
  rw [relativeConeSupportOfCycleCross_def, relativeConeSupportOfCycleCross_def,
    localChainKPresheafCycleCross_zsmul μ c hc m, Preadditive.zsmul_comp]

/-- The cross products with `c` on the terms of `N` and of `M` commute with the inclusions of
`N` in `M` and of `univ ×ˢ N` in `X × M`. -/
@[reassoc]
theorem relativeConeInclusion_comp_localChainKPresheafCycleCross :
    relativeConeInclusion R N Z p ≫ localChainKPresheafCycleCross μ c hc Z p =
      relativeConeSupportOfCycleCross μ c hc N Z p ≫
        relativeConeInclusion R (Set.univ ×ˢ N) (prodSupportOf T Z) (b + p) := by
  rw [relativeConeInclusion_def, localChainKPresheafMap_comp_localChainKPresheafCycleCross,
    relativeConeSupportOfCycleCross_def, Category.assoc, relativeConeInclusion_def,
    localChainKPresheafMap_comp]
  congr 2
  exact (subtypeVal_comp_prodSubtypeToSubtypeProd N).symm

/-- **The cross product with a relative cycle, on relative cones.** For a relative cycle `c` of
degree `b` of `(X, X ∖ T)`, a subset `N ⊆ M`, a monotone map `Z` from the compact subsets of `W`
to the subsets of `M`, and `p : ℤ`, the morphism from the relative cone K-presheaf of `N ⊆ M`
along `Z` in degree `p` to that of `univ ×ˢ N ⊆ X × M` along `K ↦ T × Z K` in degree `b + p`,
induced on the mapping cones by the cross products with `c` on the term of `N`
(`SymplecticGeometry.relativeConeSupportOfCycleCross`) and on the term of `M`
(`SymplecticGeometry.localChainKPresheafCycleCross`). -/
def relativeConeKPresheafOfCycleCross :
    relativeConeKPresheafOf R N Z p ⟶
      relativeConeKPresheafOf R (Set.univ ×ˢ N) (prodSupportOf T Z) (b + p) :=
  NatTrans.mappingConeFunctorMap (relativeConeSupportOfCycleCross μ c hc N Z p)
    (localChainKPresheafCycleCross μ c hc Z p)
    (relativeConeInclusion_comp_localChainKPresheafCycleCross μ c hc N Z p)

lemma relativeConeKPresheafOfCycleCross_def :
    relativeConeKPresheafOfCycleCross μ c hc N Z p =
      NatTrans.mappingConeFunctorMap (relativeConeSupportOfCycleCross μ c hc N Z p)
        (localChainKPresheafCycleCross μ c hc Z p)
        (relativeConeInclusion_comp_localChainKPresheafCycleCross μ c hc N Z p) :=
  (rfl)

/-- **The cross product with a relative cycle on relative cones is additive in the cycle**: for
the sum `c + c'` of two relative cycles it is the sum of the morphisms for `c` and for `c'`. -/
theorem relativeConeKPresheafOfCycleCross_add (c' : 𝟙_ C ⟶ (localChainComplex R₀ T).X b)
    (hc' : ∀ j, c' ≫ (localChainComplex R₀ T).d b j = 0) :
    relativeConeKPresheafOfCycleCross μ (c + c')
        (fun j ↦ by rw [Preadditive.add_comp, hc, hc', add_zero]) N Z p =
      relativeConeKPresheafOfCycleCross μ c hc N Z p +
        relativeConeKPresheafOfCycleCross μ c' hc' N Z p := by
  rw [relativeConeKPresheafOfCycleCross_def, relativeConeKPresheafOfCycleCross_def,
    relativeConeKPresheafOfCycleCross_def]
  simp only [relativeConeSupportOfCycleCross_add μ c hc N Z p c' hc',
    localChainKPresheafCycleCross_add μ c hc c' hc' Z p]
  exact NatTrans.mappingConeFunctorMap_add ..

/-- **The cross product with a relative cycle on relative cones commutes with integer multiples
of the cycle**: for `m • c` it is `m` times the morphism for `c`. -/
theorem relativeConeKPresheafOfCycleCross_zsmul (m : ℤ) :
    relativeConeKPresheafOfCycleCross μ (m • c)
        (fun j ↦ by rw [Preadditive.zsmul_comp, hc, smul_zero]) N Z p =
      m • relativeConeKPresheafOfCycleCross μ c hc N Z p := by
  rw [relativeConeKPresheafOfCycleCross_def, relativeConeKPresheafOfCycleCross_def]
  simp only [relativeConeSupportOfCycleCross_zsmul μ c hc N Z p m,
    localChainKPresheafCycleCross_zsmul μ c hc m Z p]
  exact NatTrans.mappingConeFunctorMap_zsmul ..

/-- On the term of `M`, the cross product on relative cones is the cross product of the relative
chains of `M`: it commutes with the inclusions of the targets in the cones. -/
@[simp]
theorem mappingConeInr_comp_relativeConeKPresheafOfCycleCross :
    NatTrans.mappingConeInr (relativeConeInclusion R N Z p) ≫
        relativeConeKPresheafOfCycleCross μ c hc N Z p =
      localChainKPresheafCycleCross μ c hc Z p ≫
        NatTrans.mappingConeInr (relativeConeInclusion R (Set.univ ×ˢ N) (prodSupportOf T Z)
          (b + p)) := by
  rw [relativeConeKPresheafOfCycleCross_def]
  exact NatTrans.mappingConeInr_comp_mappingConeFunctorMap ..

-- The codomain of `NatTrans.mappingConeInr` is the domain of
-- `relativeConeKPresheafOfCycleCross` only after unfolding `relativeConeKPresheafOf`, so
-- `Category.assoc` does not apply, and `reassoc` would leave this form left-associated, where
-- `simp` cannot use it on `f ≫ g ≫ h`. It is stated by hand.
@[simp]
theorem mappingConeInr_comp_relativeConeKPresheafOfCycleCross_assoc
    {G : TopCat.KPresheaf (CochainComplex C ℤ) W}
    (g : relativeConeKPresheafOf R (Set.univ ×ˢ N) (prodSupportOf T Z) (b + p) ⟶ G) :
    NatTrans.mappingConeInr (relativeConeInclusion R N Z p) ≫
        relativeConeKPresheafOfCycleCross μ c hc N Z p ≫ g =
      localChainKPresheafCycleCross μ c hc Z p ≫
        NatTrans.mappingConeInr (relativeConeInclusion R (Set.univ ×ˢ N) (prodSupportOf T Z)
          (b + p)) ≫ g :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ g) (mappingConeInr_comp_relativeConeKPresheafOfCycleCross ..)).trans
      (Category.assoc _ _ _))

/-- On the shifted term of `N`, the cross product on relative cones is the cross product of the
relative chains of `N`: in cochain degrees `k` and `k + 1`, it commutes with the projections of the
cones to the terms of `N` (`CochainComplex.mappingCone.fst`). In cochain degree `k + 1`, the term
of `N` holds the chains of degree `p - 1 - k`, where the cross product carries the sign
`(-1)^(b (p - 1 - k))` (`SymplecticGeometry.localChainKPresheafCycleCross_app_f`). -/
@[simp]
theorem relativeConeKPresheafOfCycleCross_app_f_fst_v (K : (Compacts W)ᵒᵖ) (k l : ℤ)
    (hkl : k + 1 = l) :
    ((relativeConeKPresheafOfCycleCross μ c hc N Z p).app K).f k ≫
        (CochainComplex.mappingCone.fst ((relativeConeInclusion R (Set.univ ×ˢ N)
          (prodSupportOf T Z) (b + p)).app K)).val.v k l hkl =
      (CochainComplex.mappingCone.fst ((relativeConeInclusion R N Z p).app K)).val.v k l hkl ≫
        ((relativeConeSupportOfCycleCross μ c hc N Z p).app K).f l := by
  rw [relativeConeKPresheafOfCycleCross_def]
  exact CochainComplex.mappingCone.map_f_fst_v _ _ _ _ (by
    simpa only [NatTrans.comp_app] using NatTrans.congr_app
      (relativeConeInclusion_comp_localChainKPresheafCycleCross μ c hc N Z p) K) k l hkl

-- The codomain of the first morphism is the domain of `CochainComplex.mappingCone.fst` only after
-- unfolding `relativeConeKPresheafOf`, so `Category.assoc` does not apply, and `reassoc` would
-- leave this form left-associated, where `simp` cannot use it on `f ≫ g ≫ h`. It is stated by
-- hand.
@[simp]
theorem relativeConeKPresheafOfCycleCross_app_f_fst_v_assoc (K : (Compacts W)ᵒᵖ) (k l : ℤ)
    (hkl : k + 1 = l) {X' : C}
    (g : ((localChainKPresheaf R (relativeConeSupportOf (Set.univ ×ˢ N) (prodSupportOf T Z))
      (b + p)).obj K).X l ⟶ X') :
    ((relativeConeKPresheafOfCycleCross μ c hc N Z p).app K).f k ≫
        (CochainComplex.mappingCone.fst ((relativeConeInclusion R (Set.univ ×ˢ N)
          (prodSupportOf T Z) (b + p)).app K)).val.v k l hkl ≫ g =
      (CochainComplex.mappingCone.fst ((relativeConeInclusion R N Z p).app K)).val.v k l hkl ≫
        ((relativeConeSupportOfCycleCross μ c hc N Z p).app K).f l ≫ g :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ g) (relativeConeKPresheafOfCycleCross_app_f_fst_v ..)).trans
      (Category.assoc _ _ _))

section Homotopy

variable {c} {c' : 𝟙_ C ⟶ (localChainComplex R₀ T).X b}
  (hc' : ∀ j, c' ≫ (localChainComplex R₀ T).d b j = 0)
  (h : 𝟙_ C ⟶ (localChainComplex R₀ T).X (b + 1))
  (hcc' : c = c' + h ≫ (localChainComplex R₀ T).d (b + 1) b)

/-- For relative cycles `c = c' + ∂h`, the homotopy between the components at `K` of the cross
products with `c` and with `c'` on the term of `N` of the relative cone:
`SymplecticGeometry.localChainKPresheafCycleCrossHomotopy` for the relative chains of `N`,
followed by the map that `X × N → univ ×ˢ N` induces. -/
def relativeConeSupportOfCycleCrossHomotopy (K : (Compacts W)ᵒᵖ) :
    Homotopy ((relativeConeSupportOfCycleCross μ c hc N Z p).app K)
      ((relativeConeSupportOfCycleCross μ c' hc' N Z p).app K) :=
  (localChainKPresheafCycleCrossHomotopy μ hc hc' h hcc' (relativeConeSupportOf N Z) p
    K).compRight ((localChainKPresheafMap R (prodSubtypeToSubtypeProd N)
      (preimage_relativeConeSupportOf_prodSupportOf_subset N Z) (b + p)).app K)

/-- The components of `SymplecticGeometry.relativeConeSupportOfCycleCrossHomotopy` are those of
`SymplecticGeometry.localChainKPresheafCycleCrossHomotopy` for the relative chains of `N`,
followed by the map that `X × N → univ ×ˢ N` induces. -/
lemma relativeConeSupportOfCycleCrossHomotopy_hom (K : (Compacts W)ᵒᵖ) (q q' : ℤ) :
    (relativeConeSupportOfCycleCrossHomotopy μ hc N Z p hc' h hcc' K).hom q q' =
      (localChainKPresheafCycleCrossHomotopy μ hc hc' h hcc' (relativeConeSupportOf N Z) p
        K).hom q q' ≫
        ((localChainKPresheafMap R (prodSubtypeToSubtypeProd N)
          (preimage_relativeConeSupportOf_prodSupportOf_subset N Z) (b + p)).app K).f q' :=
  (rfl)

/-- The homotopies between the cross products with homologous relative cycles on the terms of
`N` and of `M` commute with the inclusions of `N` in `M` and of `univ ×ˢ N` in `X × M`, as
`SymplecticGeometry.relativeConeInclusion_comp_localChainKPresheafCycleCross` says for the cross
products. -/
@[reassoc]
theorem relativeConeInclusion_app_f_comp_localChainKPresheafCycleCrossHomotopy_hom
    (K : (Compacts W)ᵒᵖ) (q q' : ℤ) :
    ((relativeConeInclusion R N Z p).app K).f q ≫
        (localChainKPresheafCycleCrossHomotopy μ hc hc' h hcc' Z p K).hom q q' =
      (relativeConeSupportOfCycleCrossHomotopy μ hc N Z p hc' h hcc' K).hom q q' ≫
        ((relativeConeInclusion R (Set.univ ×ˢ N) (prodSupportOf T Z) (b + p)).app K).f q' := by
  rw [relativeConeInclusion_def,
    localChainKPresheafMap_app_f_comp_localChainKPresheafCycleCrossHomotopy_hom,
    relativeConeSupportOfCycleCrossHomotopy_hom, Category.assoc, relativeConeInclusion_def,
    ← HomologicalComplex.comp_f, ← NatTrans.comp_app, localChainKPresheafMap_comp]
  congr 4
  exact (subtypeVal_comp_prodSubtypeToSubtypeProd N).symm

/-- **Homologous relative cycles give homotopic cross products on relative cones.** For relative
cycles `c` and `c'` of degree `b` of `(X, X ∖ T)` and `h : 𝟙_ C ⟶ C_(b+1)(X, X ∖ T; R₀)` with
`c = c' + ∂h`, and a compact set `K`, a homotopy between the components at `K` of
`SymplecticGeometry.relativeConeKPresheafOfCycleCross` for `c` and for `c'`. It is Tau Ceti's
`CochainComplex.mappingCone.mapHomotopy` of the homotopies on the term of `N`
(`SymplecticGeometry.relativeConeSupportOfCycleCrossHomotopy`) and on the term of `M`
(`SymplecticGeometry.localChainKPresheafCycleCrossHomotopy`). -/
def relativeConeKPresheafOfCycleCrossHomotopy (K : (Compacts W)ᵒᵖ) :
    Homotopy ((relativeConeKPresheafOfCycleCross μ c hc N Z p).app K)
      ((relativeConeKPresheafOfCycleCross μ c' hc' N Z p).app K) :=
  CochainComplex.mappingCone.mapHomotopy _ _ _ _
    (by
      simpa only [NatTrans.comp_app] using NatTrans.congr_app
        (relativeConeInclusion_comp_localChainKPresheafCycleCross μ c hc N Z p) K)
    (by
      simpa only [NatTrans.comp_app] using NatTrans.congr_app
        (relativeConeInclusion_comp_localChainKPresheafCycleCross μ c' hc' N Z p) K)
    (relativeConeSupportOfCycleCrossHomotopy μ hc N Z p hc' h hcc' K)
    (localChainKPresheafCycleCrossHomotopy μ hc hc' h hcc' Z p K)
    (relativeConeInclusion_app_f_comp_localChainKPresheafCycleCrossHomotopy_hom μ hc N Z p hc' h
      hcc' K)

include h hcc' in
/-- **The cross product with a relative cycle on the cohomology of relative cones depends only
on the class of the cycle.** For relative cycles `c` and `c'` of degree `b` of `(X, X ∖ T)` with
`c = c' + ∂h` for some `h : 𝟙_ C ⟶ C_(b+1)(X, X ∖ T; R₀)`, the morphisms of K-presheaves that
`SymplecticGeometry.relativeConeKPresheafOfCycleCross` for `c` and for `c'` induce on the
cohomology in any degree `n` are equal; `n = 0` is the case of `H⁰`. -/
theorem whiskerRight_relativeConeKPresheafOfCycleCross_homologyFunctor_eq (n : ℤ) :
    Functor.whiskerRight (relativeConeKPresheafOfCycleCross μ c hc N Z p)
        (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n) =
      Functor.whiskerRight (relativeConeKPresheafOfCycleCross μ c' hc' N Z p)
        (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n) := by
  ext K : 2
  simpa only [Functor.whiskerRight_app, HomologicalComplex.homologyFunctor_map] using
    (relativeConeKPresheafOfCycleCrossHomotopy μ hc N Z p hc' h hcc' K).homologyMap_eq n

end Homotopy

end SymplecticGeometry
