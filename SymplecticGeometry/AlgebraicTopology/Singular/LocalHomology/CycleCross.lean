/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Homology.Embedding.DescExtendHomotopy
public import SymplecticGeometry.Algebra.Homology.Embedding.Extend
public import SymplecticGeometry.Algebra.Homology.Embedding.HomEquiv
public import SymplecticGeometry.Algebra.Homology.Monoidal.CycleTensor
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ChainMap
public import SymplecticGeometry.Topology.Category.TopCat.Monoidal
public import SymplecticGeometry.Data.Set.Prod
public import TauCeti.AlgebraicTopology.Singular.EquivariantChains.Shuffle
import SymplecticGeometry.Algebra.Homology.Monoidal.DescTensor

/-!
# The cross product of relative chains with a relative cycle

Let `X` and `Y` be spaces, `T ⊆ X`, and let `c` be a relative cycle of degree `b` of
`(X, X ∖ T)` with coefficients `R₀` in a monoidal abelian category `C`, given as a morphism
`c : 𝟙_ C ⟶ C_b(X, X ∖ T; R₀)` that the differential kills. For a map of coefficients
`μ : R₀ ⊗ R ⟶ R` and a set `S ⊆ Y`, the cross product with `c`,

`C_n(Y, Y ∖ S; R) ⟶ C_(n+b)(X × Y, X × Y ∖ T × S; R)`,  `x ↦ (-1)^(b n) μ_*(c × x)`,

is a chain map into the relative chains of `X × Y` placed `b` degrees lower, that is, into their
restriction along Tau Ceti's `ComplexShape.embeddingDownAdd b`
(`SymplecticGeometry.localChainCycleCross`). Here `c × x` is Tau Ceti's shuffle map of the
product of the pairs `(X, X ∖ T)` and `(Y, Y ∖ S)` (`TopCat.shufflePair`), which lands in the
chains of `X × Y` relative to `(X ∖ T) × Y ∪ X × (Y ∖ S)`, the complement of `T × S`. Since `∂c`
vanishes, `∂(c × x) = (-1)^b c × ∂x`, and the sign `(-1)^(b n)` makes the components commute with
the differentials; this is the library's `ChainComplex.cycleTensor`, followed by the shuffle map.
With the coefficient map `μ` and the inclusion into the complement of `T × S`, the shuffle map
is Tau Ceti's `TopPair.shufflePairMap` (`SymplecticGeometry.localChainCross`), whose naturality
`TopPair.shufflePairMap_naturality` gives that of the cross product.

The chain map is natural in maps of the second pair
(`SymplecticGeometry.localChainMap_comp_localChainCycleCross`): for a continuous map
`j : Y → Y'` with `j ⁻¹' S' ⊆ S`, it commutes with `TauCeti.localChainMap R j` and with the chain
map induced by `id × j`. It is natural in maps of the first pair too, once the cycle is moved
along: for `f : X → X'` with `f ⁻¹' T' ⊆ T`, the image `f_* c` of `c` under
`TauCeti.localChainMap R₀ f` is a relative cycle of `(X', X' ∖ T')`
(`SymplecticGeometry.comp_localChainMap_f_comp_d`), and the cross product with `c` followed by the
chain map induced by `f × j` is `TauCeti.localChainMap R j` followed by the cross product with
`f_* c` (`SymplecticGeometry.localChainMap_comp_localChainCycleCross_prodMap`). This comes from
the naturality of the cross product of relative chains in maps of both pairs
(`SymplecticGeometry.tensorHom_localChainMap_comp_localChainCross`) and from
that of `ChainComplex.cycleTensor` in each factor. The restriction maps
`TauCeti.localChainRestriction` are the case of the identity of `Y`
(`SymplecticGeometry.localChainRestriction_comp_localChainCycleCross`). In degree `0` it lands
in the cycles of `X × Y`
(`SymplecticGeometry.localChainCycleCross_f_zero_comp_d`).

Homologous relative cycles give homotopic cross products: for `c = c' + ∂h`, the chain maps for
`c` and `c'` are homotopic through `x ↦ (-1)^(b n) μ_*(h × x)`
(`SymplecticGeometry.localChainCycleCrossHomotopy`), the library's
`ChainComplex.cycleTensorHomotopy` followed by the shuffle map. Its components commute with the
maps induced by `j` and `id × j`, as the chain maps do
(`SymplecticGeometry.localChainMap_f_comp_localChainCycleCrossHomotopy_hom`).

For a finite-dimensional real normed space `F` of dimension `b`, `T = {0}` and a relative cycle of
`(F, F ∖ {0})`, the target is the chains of `F × Y` relative to the complement of the image
`{0} × S` of `S` under the zero section, raised by the dimension of `F`.

**As a morphism of K-presheaves.** For a monotone map `Z` from the compact subsets of a space `W`
to the subsets of `Y`, and `p : ℤ`, these chain maps assemble into a morphism
`SymplecticGeometry.localChainKPresheafCycleCross` from Tau Ceti's K-presheaf of relative chains
`K ↦ C_(p - •)(Y, Y ∖ Z K; R)` (`TauCeti.localChainKPresheaf`) to the K-presheaf
`K ↦ C_(b + p - •)(X × Y, X × Y ∖ T × Z K; R)`, along the support map
`SymplecticGeometry.prodSupportOf T Z : K ↦ T ×ˢ Z K`. A chain of degree `n` sits in cochain
degree `p - n`, and its image, of degree `n + b`, in cochain degree `b + p - (n + b) = p - n`, so
each component is a map of cochain complexes with the sign `(-1)^(b n)` above and no shift of the
target (`SymplecticGeometry.localChainKPresheafCycleCross_app_f`). The component is built with the
library's `ComplexShape.Embedding.descExtend`, from the chain map above composed with
`HomologicalComplex.extendRestrictionIso`; the condition it needs in degree `0` is that the cross
product lands in the cycles there. The morphism is natural in maps of spaces
(`SymplecticGeometry.localChainKPresheafMap_comp_localChainKPresheafCycleCross`), with
`TauCeti.localChainKPresheafMap`, and in maps of both factors with the cycle moved along
(`SymplecticGeometry.localChainKPresheafMap_comp_localChainKPresheafCycleCross_prodMap`). For
`T = {0}` in `F` and `Z = Compacts.coeOrderHom`, its target
is the pullback along the zero section `TopCat.zeroSectionProd F Y` of the K-presheaf of relative
chains of `F × Y` (`SymplecticGeometry.pullback_obj_localChainKPresheaf_zeroSectionProd`).

For homologous relative cycles `c = c' + ∂h`, the components at each `K` of the two morphisms of
K-presheaves are homotopic (`SymplecticGeometry.localChainKPresheafCycleCrossHomotopy`). The
homotopy is `SymplecticGeometry.localChainCycleCrossHomotopy`, read in the cochain degrees, and
extended to the cochain complexes with the library's `ComplexShape.Embedding.descExtendHomotopy`:
it sends a chain `x` of degree `n`, in cochain degree `p - n`, to `(-1)^(b n) μ_*(h × x)`, of degree
`(n + 1) + b`, in cochain degree `p - n - 1`
(`SymplecticGeometry.localChainKPresheafCycleCrossHomotopy_hom`). Mathlib's `Homotopy.extend`
does not apply, since the target of a component is the extension of all the relative chains of
`X × Y` and not of their restriction. Its components commute with those of
`TauCeti.localChainKPresheafMap` for `j` and for `id × j`
(`SymplecticGeometry.localChainKPresheafMap_app_f_comp_localChainKPresheafCycleCrossHomotopy_hom`),
which is the compatibility that Tau Ceti's `CochainComplex.mappingCone.mapHomotopy` asks for.

## Main definitions

* `SymplecticGeometry.localChainCycleCross`: the cross product with a relative cycle of
  `(X, X ∖ T)`, as a chain map `C(Y, Y ∖ S; R) ⟶ C(X × Y, X × Y ∖ T × S; R)[b]`.
* `SymplecticGeometry.localChainCycleCrossHomotopy`: the homotopy between the cross products with
  two homologous relative cycles.
* `SymplecticGeometry.localChainKPresheafCycleCross`: the cross product with a relative cycle of
  `(X, X ∖ T)`, as a morphism of K-presheaves of relative chains.
* `SymplecticGeometry.localChainKPresheafCycleCrossHomotopy`: the homotopy between the components
  of the morphisms of K-presheaves for two homologous relative cycles.

## Main results

* `SymplecticGeometry.localChainCycleCross_f_comp_restrictionXIso_hom`: its component in each
  degree.
* `SymplecticGeometry.localChainCycleCross_f_zero_comp_d`: in degree `0` it lands in the cycles.
* `SymplecticGeometry.localChainCycleCross_add`, `SymplecticGeometry.localChainCycleCross_zsmul`:
  additivity in the cycle.
* `SymplecticGeometry.localChainMap_comp_localChainCycleCross`: naturality in maps of pairs.
* `SymplecticGeometry.localChainMap_comp_localChainCycleCross_prodMap`: naturality in maps of both
  pairs.
* `SymplecticGeometry.localChainCycleCrossHomotopy_hom_comp_restrictionXIso_hom`: the components
  of the homotopy between cross products with homologous relative cycles.
* `SymplecticGeometry.localChainMap_f_comp_localChainCycleCrossHomotopy_hom`: their naturality in
  maps of pairs.
* `SymplecticGeometry.localChainKPresheafCycleCross_app_f`: the components of the morphism of
  K-presheaves.
* `SymplecticGeometry.localChainKPresheafCycleCross_add`,
  `SymplecticGeometry.localChainKPresheafCycleCross_zsmul`: its additivity in the cycle.
* `SymplecticGeometry.localChainKPresheafMap_comp_localChainKPresheafCycleCross`: its naturality
  in maps of spaces.
* `SymplecticGeometry.localChainKPresheafMap_comp_localChainKPresheafCycleCross_prodMap`: its
  naturality in maps of both factors.
* `SymplecticGeometry.localChainKPresheafCycleCrossHomotopy_hom`: the components of the homotopy
  between the morphisms of K-presheaves for homologous relative cycles.
* `SymplecticGeometry.localChainKPresheafMap_app_f_comp_localChainKPresheafCycleCrossHomotopy_hom`:
  their naturality in maps of spaces.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B, the relative cross
  product and its boundary formula.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma A.6.3 (Lemma A.6.2 in arXiv:1309.2370v4), for
  the K-presheaves of relative chains.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex TauCeti TopologicalSpace

universe u

namespace SymplecticGeometry

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCoproducts.{u} C]
  [∀ (T : C) (J : Type u), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type u), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  {X X' Y Y' : Type u} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
  [TopologicalSpace Y']
  {R₀ R : C} (μ : R₀ ⊗ R ⟶ R) {T : Set X} {b : ℕ} (c : 𝟙_ C ⟶ (localChainComplex R₀ T).X b)
  (hc : ∀ j, c ≫ (localChainComplex R₀ T).d b j = 0)

/-- The cross product of relative chains `C(X, X ∖ T; R₀) ⊗ C(Y, Y ∖ S; R) ⟶
C(X × Y, X × Y ∖ T × S; R)`: Tau Ceti's `TopPair.shufflePairMap` for the map of coefficients `μ`,
followed by the inclusion of `(X ∖ T) × Y ∪ X × (Y ∖ S)` into the complement of `T × S`. -/
def localChainCross (T : Set X) (S : Set Y) :
    localChainComplex R₀ T ⊗ localChainComplex R S ⟶ localChainComplex R (T ×ˢ S) :=
  TopPair.shufflePairMap (X₁ := TopCat.of X) (X₂ := TopCat.of Y) Tᶜ Sᶜ μ
    (TopPair.ofSubsetMap (TopCat.tensorObjIsoProd X Y).hom
      (TopCat.mapsTo_preimage_fst_compl_union_preimage_snd_compl_prod T S))

lemma localChainCross_def (T : Set X) (S : Set Y) :
    localChainCross μ T S =
      TopPair.shufflePairMap (X₁ := TopCat.of X) (X₂ := TopCat.of Y) Tᶜ Sᶜ μ
        (TopPair.ofSubsetMap (TopCat.tensorObjIsoProd X Y).hom
          (TopCat.mapsTo_preimage_fst_compl_union_preimage_snd_compl_prod T S)) :=
  (rfl)

/-- **Naturality of the cross product of relative chains** in maps of both pairs: for
`f : X → X'` with `f ⁻¹' T' ⊆ T` and `j : Y → Y'` with `j ⁻¹' S' ⊆ S`,
`f_* c × j_* x = (f × j)_* (c × x)`. -/
@[reassoc]
lemma tensorHom_localChainMap_comp_localChainCross (f : C(X, X')) {T' : Set X'}
    (hf : f ⁻¹' T' ⊆ T) (j : C(Y, Y')) {S : Set Y} {S' : Set Y'} (h : j ⁻¹' S' ⊆ S) :
    (localChainMap R₀ f hf ⊗ₘ localChainMap R j h) ≫ localChainCross μ T' S' =
      localChainCross μ T S ≫
        localChainMap R (f.prodMap j) (Set.preimage_prodMap_prod_subset hf h) := by
  rw [localChainCross_def, localChainCross_def,
    localChainMap_def (j := f.prodMap j) (h := Set.preimage_prodMap_prod_subset hf h),
    localChainMap_def, localChainMap_def]
  -- `refine` against the goal runs out of heartbeats; elaborating the lemma first does not
  have key := TopPair.shufflePairMap_naturality (X₁ := TopCat.of X) (X₂ := TopCat.of Y)
    (S₁ := Tᶜ) (S₂ := Sᶜ) (S₁' := T'ᶜ) (S₂' := S'ᶜ) (TopCat.ofHom f) (fun _ hx hx' ↦ hx (hf hx'))
    (TopCat.ofHom j) (fun _ hy hy' ↦ hy (h hy')) μ
    (TopPair.ofSubsetMap (TopCat.tensorObjIsoProd X Y).hom
      (TopCat.mapsTo_preimage_fst_compl_union_preimage_snd_compl_prod T S))
    (TopPair.ofSubsetMap (TopCat.tensorObjIsoProd X' Y').hom
      (TopCat.mapsTo_preimage_fst_compl_union_preimage_snd_compl_prod T' S'))
    (TopPair.ofSubsetMap (X := TopCat.of (X × Y)) (Y := TopCat.of (X' × Y'))
      (TopCat.ofHom (f.prodMap j))
      (B := (T ×ˢ S)ᶜ) (B' := (T' ×ˢ S')ᶜ)
      ((Set.mapsTo_preimage _ _).mono_left (Set.compl_subset_compl.2
        (Set.preimage_prodMap_prod_subset hf h)))) ?_
  · exact key
  refine TopPair.hom_ext_of_fst _ ?_
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst,
    TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst, TopCat.tensorObjIsoProd_hom_eq_id,
    TopCat.tensorObjIsoProd_hom_eq_id]
  -- both sides are `(x, y) ↦ (f x, j y)` on `X × Y`
  exact TopCat.ext fun _ ↦ rfl

/-- **The cross product with a relative cycle**, as a chain map. For a relative cycle
`c : 𝟙_ C ⟶ C_b(X, X ∖ T; R₀)` of degree `b` and a map of coefficients `μ : R₀ ⊗ R ⟶ R`, the chain
map `C(Y, Y ∖ S; R) ⟶ C(X × Y, X × Y ∖ T × S; R)[b]`, `x ↦ (-1)^(b n) μ_*(c × x)` on chains of
degree `n`, into the restriction of the relative chains of `X × Y` along
`ComplexShape.embeddingDownAdd b`, whose chains of degree `n` are those of degree `n + b`. -/
def localChainCycleCross (S : Set Y) :
    localChainComplex R S ⟶
      (localChainComplex R (T ×ˢ S)).restriction (ComplexShape.embeddingDownAdd b) :=
  ChainComplex.cycleTensor _ _ c hc ≫ restrictionMap (localChainCross μ T S) _

lemma localChainCycleCross_def (S : Set Y) :
    localChainCycleCross μ c hc S =
      ChainComplex.cycleTensor _ _ c hc ≫ restrictionMap (localChainCross μ T S) _ :=
  (rfl)

/-- The component of `SymplecticGeometry.localChainCycleCross` in degree `n`, read in the chains
of degree `n + b`: `(-1)^(b n)` times the cross product with `c`. -/
lemma localChainCycleCross_f_comp_restrictionXIso_hom (S : Set Y) (n : ℕ) :
    (localChainCycleCross μ c hc S).f n ≫
        ((localChainComplex R (T ×ˢ S)).restrictionXIso _
          (ComplexShape.embeddingDownAdd_f b n)).hom =
      ((-1 : ℤ) ^ (b * n)) •
        ((λ_ _).inv ≫ (c ▷ _) ≫ ιTensorObj _ _ b n (n + b) (Nat.add_comm b n) ≫
          (localChainCross μ T S).f (n + b)) := by
  simp only [localChainCycleCross_def, comp_f,
    restrictionMap_f' _ _ (ComplexShape.embeddingDownAdd_f b n), Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  exact (ChainComplex.cycleTensor_f_comp_restrictionXIso_hom_assoc _ c hc n _).trans
    (by rw [Preadditive.zsmul_comp]; simp only [Category.assoc])

/-- In degree `0`, the cross product with the cycle `c` lands in the cycles of
`C(X × Y, X × Y ∖ T × S; R)`: its component, read in the chains of degree `b`, followed by the
differential, vanishes. -/
@[reassoc (attr := simp)]
lemma localChainCycleCross_f_zero_comp_d (S : Set Y) {i : ℕ}
    (h : (ComplexShape.embeddingDownAdd b).f 0 = i) (j : ℕ) :
    (localChainCycleCross μ c hc S).f 0 ≫
      ((localChainComplex R (T ×ˢ S)).restrictionXIso _ h).hom ≫
        (localChainComplex R (T ×ˢ S)).d i j = 0 := by
  rw [localChainCycleCross_def, comp_f, Category.assoc, restrictionMap_f' _ _ h, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc, Hom.comm]
  exact (ChainComplex.cycleTensor_f_zero_comp_d_assoc _ c hc h j _).trans zero_comp

/-- **The cross product with a relative cycle is additive in the cycle**: the cross product with
the sum `c + c'` of two relative cycles is the sum of the cross products with `c` and with
`c'`. -/
theorem localChainCycleCross_add (c' : 𝟙_ C ⟶ (localChainComplex R₀ T).X b)
    (hc' : ∀ j, c' ≫ (localChainComplex R₀ T).d b j = 0) (S : Set Y) :
    localChainCycleCross μ (c + c')
        (fun j ↦ by rw [Preadditive.add_comp, hc, hc', add_zero]) S =
      localChainCycleCross μ c hc S + localChainCycleCross μ c' hc' S := by
  rw [localChainCycleCross_def, localChainCycleCross_def, localChainCycleCross_def,
    ChainComplex.cycleTensor_add _ c hc c' hc', Preadditive.add_comp]

/-- **The cross product with a relative cycle commutes with integer multiples of the cycle**:
the cross product with `m • c` is `m` times the cross product with `c`. -/
theorem localChainCycleCross_zsmul (m : ℤ) (S : Set Y) :
    localChainCycleCross μ (m • c) (fun j ↦ by rw [Preadditive.zsmul_comp, hc, smul_zero]) S =
      m • localChainCycleCross μ c hc S := by
  rw [localChainCycleCross_def, localChainCycleCross_def, ChainComplex.cycleTensor_zsmul _ c hc m,
    Preadditive.zsmul_comp]

omit [MonoidalPreadditive C]
  [∀ (T : C) (J : Type u), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type u), PreservesColimitsOfShape (Discrete J) (tensorRight T)] in
include hc in
/-- The image `f_* c` of the relative cycle `c` of `(X, X ∖ T)` under the chain map induced by a
continuous map `f : X → X'` with `f ⁻¹' T' ⊆ T` is a relative cycle of `(X', X' ∖ T')`. -/
lemma comp_localChainMap_f_comp_d (f : C(X, X')) {T' : Set X'} (hf : f ⁻¹' T' ⊆ T) (j : ℕ) :
    (c ≫ (localChainMap R₀ f hf).f b) ≫ (localChainComplex R₀ T').d b j = 0 := by
  rw [Category.assoc, Hom.comm, reassoc_of% hc j, zero_comp]

/-- **Naturality of the cross product with a relative cycle** in maps of both pairs: for
continuous maps `f : X → X'` with `f ⁻¹' T' ⊆ T` and `j : Y → Y'` with `j ⁻¹' S' ⊆ S`, the cross
product with `c` followed by the chain map induced by `f × j` is the chain map induced by `j`
followed by the cross product with the relative cycle `f_* c` of `(X', X' ∖ T')`. -/
@[reassoc]
theorem localChainMap_comp_localChainCycleCross_prodMap (f : C(X, X')) {T' : Set X'}
    (hf : f ⁻¹' T' ⊆ T) (j : C(Y, Y')) {S : Set Y} {S' : Set Y'} (h : j ⁻¹' S' ⊆ S) :
    localChainMap R j h ≫ localChainCycleCross μ (c ≫ (localChainMap R₀ f hf).f b)
        (comp_localChainMap_f_comp_d c hc f hf) S' =
      localChainCycleCross μ c hc S ≫
        restrictionMap (localChainMap R (f.prodMap j) (Set.preimage_prodMap_prod_subset hf h))
          _ := by
  rw [localChainCycleCross_def, localChainCycleCross_def,
    ← ChainComplex.cycleTensor_comp_restrictionMap_tensorHom_id _ c hc]
  simp only [Category.assoc]
  rw [ChainComplex.cycleTensor_naturality_assoc, ← restrictionMap_comp, ← restrictionMap_comp,
    ← restrictionMap_comp, ← Category.assoc, id_tensorHom_comp_tensorHom_id]
  -- `HomologicalComplex.tensorHom` is `⊗ₘ` of Mathlib's monoidal structure on complexes
  exact congrArg (_ ≫ restrictionMap · _) (tensorHom_localChainMap_comp_localChainCross μ f hf j h)

/-- **Naturality of the cross product with a relative cycle** in maps of pairs: for a continuous
map `j : Y → Y'` and sets `S ⊆ Y`, `S' ⊆ Y'` with `j ⁻¹' S' ⊆ S`, the cross product with `c`
commutes with the chain maps `C(Y, Y ∖ S) ⟶ C(Y', Y' ∖ S')` and
`C(X × Y, X × Y ∖ T × S) ⟶ C(X × Y', X × Y' ∖ T × S')` induced by `j` and `id × j`. This is the
case `f = id` of `SymplecticGeometry.localChainMap_comp_localChainCycleCross_prodMap`. -/
@[reassoc]
theorem localChainMap_comp_localChainCycleCross (j : C(Y, Y')) {S : Set Y} {S' : Set Y'}
    (h : j ⁻¹' S' ⊆ S) :
    localChainMap R j h ≫ localChainCycleCross μ c hc S' =
      localChainCycleCross μ c hc S ≫
        restrictionMap (localChainMap R ((ContinuousMap.id X).prodMap j)
          (Set.preimage_prodMap_prod_subset Set.preimage_id.subset h)) _ := by
  have key := localChainMap_comp_localChainCycleCross_prodMap μ c hc (ContinuousMap.id X)
    Set.preimage_id.subset j h
  -- the cycle `id_* c` is `c`; it is rewritten together with the proof that it is a cycle
  have e : ∀ c' hc', c' = c →
      localChainCycleCross μ c' hc' S' = localChainCycleCross μ c hc S' := by
    rintro _ _ rfl; rfl
  exact (congrArg (localChainMap R j h ≫ ·) (e _ _ (comp_localChainMap_id_f R₀ _ c))).symm.trans key

/-- **The cross product with a relative cycle commutes with restriction**: for `S ⊆ S'`, it
commutes with the restriction maps `C(Y, Y ∖ S') ⟶ C(Y, Y ∖ S)` and
`C(X × Y, X × Y ∖ T × S') ⟶ C(X × Y, X × Y ∖ T × S)`. -/
@[reassoc]
theorem localChainRestriction_comp_localChainCycleCross {S S' : Set Y} (h : S ⊆ S') :
    localChainRestriction R h ≫ localChainCycleCross μ c hc S =
      localChainCycleCross μ c hc S' ≫
        restrictionMap (localChainRestriction R (Set.prod_mono subset_rfl h)) _ := by
  rw [← localChainMap_id R h, ← localChainMap_id R (Set.prod_mono subset_rfl h)]
  -- `(ContinuousMap.id X).prodMap (ContinuousMap.id Y)` is `ContinuousMap.id (X × Y)` up to the
  -- eta rule for pairs, which `rw` cannot see under the dependent proof of the restriction
  exact localChainMap_comp_localChainCycleCross μ c hc (ContinuousMap.id Y) h

section Homotopy

/-- **Homologous relative cycles give homotopic cross products.** For relative cycles `c` and `c'`
of degree `b` of `(X, X ∖ T)` and `h : 𝟙_ C ⟶ C_(b+1)(X, X ∖ T; R₀)` with `c = c' + ∂h`, the
homotopy between the cross products with `c` and with `c'` whose component on the chains of degree
`n` is `x ↦ (-1)^(b n) μ_*(h × x)`, of degree `(n + 1) + b`
(`SymplecticGeometry.localChainCycleCrossHomotopy_hom_comp_restrictionXIso_hom`). It is
`ChainComplex.cycleTensorHomotopy` followed by the cross product of relative chains. -/
def localChainCycleCrossHomotopy {c c' : 𝟙_ C ⟶ (localChainComplex R₀ T).X b}
    (hc : ∀ j, c ≫ (localChainComplex R₀ T).d b j = 0)
    (hc' : ∀ j, c' ≫ (localChainComplex R₀ T).d b j = 0)
    (h : 𝟙_ C ⟶ (localChainComplex R₀ T).X (b + 1))
    (hcc' : c = c' + h ≫ (localChainComplex R₀ T).d (b + 1) b) (S : Set Y) :
    Homotopy (localChainCycleCross μ c hc S) (localChainCycleCross μ c' hc' S) :=
  (ChainComplex.cycleTensorHomotopy _ _ hc hc' h hcc').compRight
    (restrictionMap (localChainCross μ T S) _)

variable {c} {c' : 𝟙_ C ⟶ (localChainComplex R₀ T).X b}
  (hc' : ∀ j, c' ≫ (localChainComplex R₀ T).d b j = 0)
  (h : 𝟙_ C ⟶ (localChainComplex R₀ T).X (b + 1))
  (hcc' : c = c' + h ≫ (localChainComplex R₀ T).d (b + 1) b)

/-- The components of `SymplecticGeometry.localChainCycleCrossHomotopy` are those of
`ChainComplex.cycleTensorHomotopy` followed by the cross product of relative chains. -/
lemma localChainCycleCrossHomotopy_hom (S : Set Y) (n m : ℕ) :
    (localChainCycleCrossHomotopy μ hc hc' h hcc' S).hom n m =
      (ChainComplex.cycleTensorHomotopy _ _ hc hc' h hcc').hom n m ≫
        (restrictionMap (localChainCross μ T S) _).f m :=
  (rfl)

/-- The component of `SymplecticGeometry.localChainCycleCrossHomotopy` from the chains of degree
`n`, read in the chains of degree `(n + 1) + b`: `(-1)^(b n)` times the cross product with `h`. -/
lemma localChainCycleCrossHomotopy_hom_comp_restrictionXIso_hom (S : Set Y) (n : ℕ) :
    (localChainCycleCrossHomotopy μ hc hc' h hcc' S).hom n (n + 1) ≫
        ((localChainComplex R (T ×ˢ S)).restrictionXIso _
          (ComplexShape.embeddingDownAdd_f b (n + 1))).hom =
      ((-1 : ℤ) ^ (b * n)) •
        ((λ_ _).inv ≫ (h ▷ _) ≫ ιTensorObj _ _ (b + 1) n (n + 1 + b) (by omega) ≫
          (localChainCross μ T S).f (n + 1 + b)) := by
  rw [localChainCycleCrossHomotopy_hom,
    restrictionMap_f' _ _ (ComplexShape.embeddingDownAdd_f b (n + 1))]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (ChainComplex.cycleTensorHomotopy_hom_comp_restrictionXIso_hom_assoc _ _ hc hc' h hcc' n
    _).trans
    (by rw [Preadditive.zsmul_comp]; simp only [Category.assoc])

/-- **Naturality of the homotopy between cross products with homologous relative cycles** in maps
of pairs: for a continuous map `j : Y → Y'` with `j ⁻¹' S' ⊆ S`, the components of
`SymplecticGeometry.localChainCycleCrossHomotopy` commute with the chain maps induced by `j` and
by `id × j`, as `SymplecticGeometry.localChainMap_comp_localChainCycleCross` says for the cross
products. -/
@[reassoc]
theorem localChainMap_f_comp_localChainCycleCrossHomotopy_hom (j : C(Y, Y')) {S : Set Y}
    {S' : Set Y'} (hj : j ⁻¹' S' ⊆ S) (n m : ℕ) :
    (localChainMap R j hj).f n ≫ (localChainCycleCrossHomotopy μ hc hc' h hcc' S').hom n m =
      (localChainCycleCrossHomotopy μ hc hc' h hcc' S).hom n m ≫
        (restrictionMap (localChainMap R ((ContinuousMap.id X).prodMap j)
          (Set.preimage_prodMap_prod_subset Set.preimage_id.subset hj)) _).f m := by
  rw [localChainCycleCrossHomotopy_hom, localChainCycleCrossHomotopy_hom,
    ChainComplex.cycleTensorHomotopy_naturality_assoc, Category.assoc, ← comp_f, ← comp_f,
    ← restrictionMap_comp, ← restrictionMap_comp]
  congr 3
  rw [← localChainMap_id_self R₀ Set.preimage_id.subset]
  exact tensorHom_localChainMap_comp_localChainCross μ (ContinuousMap.id X) _ j hj

end Homotopy

/-! ### The cross product with a relative cycle as a morphism of K-presheaves -/

section KPresheaf

variable {W : TopCat.{u}}

omit [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C] [HasCoproducts C]
  [∀ (T : C) (J : Type u), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type u), PreservesColimitsOfShape (Discrete J) (tensorRight T)] in
-- The body is exposed so that the terms of `localChainKPresheaf R (prodSupportOf T Z) q` are,
-- by definition, the extended relative chains of `X × Y` relative to the complement of
-- `T ×ˢ Z K`, which the target of `SymplecticGeometry.localChainCycleCross` gives.
/-- For a set `T ⊆ X` and a monotone map `Z` from the compact subsets of a space `W` to the subsets
of `Y`, the monotone map `K ↦ T ×ˢ Z K` to the subsets of `X × Y`. -/
@[expose]
def prodSupportOf (T : Set X) (Z : Compacts W →o Set Y) : Compacts W →o Set (X × Y) :=
  ⟨fun K ↦ T ×ˢ Z K, fun _ _ h ↦ Set.prod_mono subset_rfl (Z.monotone h)⟩

omit [TopologicalSpace X] [TopologicalSpace Y] in
@[simp]
lemma prodSupportOf_apply (T : Set X) (Z : Compacts W →o Set Y) (K : Compacts W) :
    prodSupportOf T Z K = T ×ˢ Z K :=
  (rfl)

/-- If `f ⁻¹' T' ⊆ T` and `j ⁻¹' Z' K ⊆ Z K` for every `K`, then `f × j` pulls `T' × Z' K` back
into `T × Z K`. -/
lemma preimage_prodMap_prodSupportOf_subset {f : C(X, X')} {T' : Set X'} (hf : f ⁻¹' T' ⊆ T)
    {j : C(Y, Y')} {Z : Compacts W →o Set Y} {Z' : Compacts W →o Set Y'}
    (hZ : ∀ K, j ⁻¹' Z' K ⊆ Z K) (K : Compacts W) :
    f.prodMap j ⁻¹' prodSupportOf T' Z' K ⊆ prodSupportOf T Z K :=
  Set.preimage_prodMap_prod_subset hf (hZ K)

omit [TopologicalSpace X] in
/-- The support map `K ↦ z(K)` on `Y`, the image of `K` under the zero section `z : y ↦ (0, y)`
of `F × Y`, is `K ↦ {0} ×ˢ K`. -/
lemma coeOrderHom_comp_map_zeroSectionProd (F : Type u) [Zero F] [TopologicalSpace F] :
    (Compacts.coeOrderHom (TopCat.of (F × Y))).comp
        ⟨Compacts.map (TopCat.zeroSectionProd F Y) (TopCat.zeroSectionProd F Y).hom.continuous,
          Compacts.map_mono _ _⟩ =
      prodSupportOf {(0 : F)} (Compacts.coeOrderHom (TopCat.of Y)) := by
  refine OrderHom.ext _ _ (funext fun K ↦ ?_)
  rw [OrderHom.comp_coe, Function.comp_apply, Compacts.coeOrderHom_apply, OrderHom.coe_mk,
    Compacts.coe_map, prodSupportOf_apply, Compacts.coeOrderHom_apply]
  exact TopCat.image_zeroSectionProd F (K : Set Y)

omit [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (T : C) (J : Type u), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type u), PreservesColimitsOfShape (Discrete J) (tensorRight T)] in
/-- For `T = {0}` in a space `F` and `Z = Compacts.coeOrderHom`, the K-presheaf of relative chains
along `K ↦ {0} ×ˢ K` on `Y` is the pullback along the zero section `y ↦ (0, y)` of the
K-presheaf `K ↦ C_(q - •)(F × Y, F × Y ∖ K)` on `F × Y`. -/
lemma pullback_obj_localChainKPresheaf_zeroSectionProd {A : Type*} [Category* A]
    [HasCoproducts.{u} A] [Abelian A] (R : A) (F : Type u) [Zero F] [TopologicalSpace F] (q : ℤ) :
    (TopCat.KPresheaf.pullback (TopCat.zeroSectionProd F Y)).obj
        (localChainKPresheaf R (Compacts.coeOrderHom (TopCat.of (F × Y))) q) =
      localChainKPresheaf R (prodSupportOf {(0 : F)} (Compacts.coeOrderHom (TopCat.of Y))) q := by
  rw [pullback_obj_localChainKPresheaf, coeOrderHom_comp_map_zeroSectionProd]

/-- The cross product with the relative cycle `c`, read as a chain map from `C(Y, Y ∖ S; R)` to
the restriction along `ComplexShape.embeddingUpIntLE p` of the relative chains
`C(X × Y, X × Y ∖ T × S; R)` placed in the cochain degrees `b + p - •`: its component in degree
`n` lands in cochain degree `b + p - (n + b) = p - n`. It is
`SymplecticGeometry.localChainCycleCross` followed by `HomologicalComplex.extendRestrictionIso`. -/
def localChainCycleCrossRestriction (S : Set Y) (p : ℤ) :
    localChainComplex R S ⟶
      ((localChainComplex R (T ×ˢ S)).extend (ComplexShape.embeddingUpIntLE (b + p))).restriction
        (ComplexShape.embeddingUpIntLE p) :=
  localChainCycleCross μ c hc S ≫
    (extendRestrictionIso (ComplexShape.embeddingUpIntLE_f_embeddingDownAdd_f b p) _).inv

lemma localChainCycleCrossRestriction_def (S : Set Y) (p : ℤ) :
    localChainCycleCrossRestriction μ c hc S p =
      localChainCycleCross μ c hc S ≫
        (extendRestrictionIso (ComplexShape.embeddingUpIntLE_f_embeddingDownAdd_f b p) _).inv :=
  (rfl)

/-- `SymplecticGeometry.localChainCycleCrossRestriction` extends to a chain map out of
`C(Y, Y ∖ S; R)` placed in the cochain degrees `p - •`: in degree `0` it lands in the cycles,
since `c` is a cycle. -/
lemma hasDesc_localChainCycleCrossRestriction (S : Set Y) (p : ℤ) :
    (ComplexShape.embeddingUpIntLE p).HasDesc (localChainCycleCrossRestriction μ c hc S p) := by
  rw [ComplexShape.Embedding.hasDesc_embeddingUpIntLE_iff]
  simp only [localChainCycleCrossRestriction_def, comp_f, extendRestrictionIso_inv_f,
    Category.assoc]
  obtain _ | m := b
  · -- for `b = 0` the target vanishes in cochain degree `p + 1`
    refine (isZero_extend_X _ _ _ fun i h ↦ ?_).eq_of_tgt _ _
    simp only [ComplexShape.embeddingUpIntLE_f, CharP.cast_eq_zero, zero_add] at h
    lia
  · have hm : (ComplexShape.embeddingUpIntLE ((m + 1 : ℕ) + p)).f m = p + 1 := by
      simp only [ComplexShape.embeddingUpIntLE_f]
      lia
    have h0 := localChainCycleCross_f_zero_comp_d μ c hc S rfl m
    simp only [restrictionXIso, eqToIso_refl, Iso.refl_hom, Iso.refl_inv, Category.id_comp] at h0 ⊢
    rw [extend_d_eq _ _ (ComplexShape.embeddingUpIntLE_f_embeddingDownAdd_f (m + 1) p 0) hm]
    simp [reassoc_of% h0]

/-- `SymplecticGeometry.localChainCycleCrossRestriction` is additive in the cycle. -/
lemma localChainCycleCrossRestriction_add (c' : 𝟙_ C ⟶ (localChainComplex R₀ T).X b)
    (hc' : ∀ j, c' ≫ (localChainComplex R₀ T).d b j = 0) (S : Set Y) (p : ℤ) :
    localChainCycleCrossRestriction μ (c + c')
        (fun j ↦ by rw [Preadditive.add_comp, hc, hc', add_zero]) S p =
      localChainCycleCrossRestriction μ c hc S p +
        localChainCycleCrossRestriction μ c' hc' S p := by
  rw [localChainCycleCrossRestriction_def, localChainCycleCrossRestriction_def,
    localChainCycleCrossRestriction_def, localChainCycleCross_add μ c hc c' hc',
    Preadditive.add_comp]

/-- `SymplecticGeometry.localChainCycleCrossRestriction` commutes with integer multiples of the
cycle. -/
lemma localChainCycleCrossRestriction_zsmul (m : ℤ) (S : Set Y) (p : ℤ) :
    localChainCycleCrossRestriction μ (m • c)
        (fun j ↦ by rw [Preadditive.zsmul_comp, hc, smul_zero]) S p =
      m • localChainCycleCrossRestriction μ c hc S p := by
  rw [localChainCycleCrossRestriction_def, localChainCycleCrossRestriction_def,
    localChainCycleCross_zsmul μ c hc m, Preadditive.zsmul_comp]

/-- `SymplecticGeometry.localChainCycleCrossRestriction` commutes with the restriction maps. -/
@[reassoc]
lemma localChainRestriction_comp_localChainCycleCrossRestriction {S S' : Set Y} (h : S ⊆ S')
    (p : ℤ) :
    localChainRestriction R h ≫ localChainCycleCrossRestriction μ c hc S p =
      localChainCycleCrossRestriction μ c hc S' p ≫
        restrictionMap (extendMap (localChainRestriction R (Set.prod_mono subset_rfl h)) _) _ := by
  rw [localChainCycleCrossRestriction_def, localChainCycleCrossRestriction_def,
    localChainRestriction_comp_localChainCycleCross_assoc, Category.assoc,
    restrictionMap_comp_extendRestrictionIso_inv]

/-- `SymplecticGeometry.localChainCycleCrossRestriction` is natural in maps of both pairs, with
the relative cycle `c` replaced by its image `f_* c`. -/
@[reassoc]
lemma localChainMap_comp_localChainCycleCrossRestriction_prodMap (f : C(X, X')) {T' : Set X'}
    (hf : f ⁻¹' T' ⊆ T) (j : C(Y, Y')) {S : Set Y} {S' : Set Y'} (h : j ⁻¹' S' ⊆ S) (p : ℤ) :
    localChainMap R j h ≫ localChainCycleCrossRestriction μ (c ≫ (localChainMap R₀ f hf).f b)
        (comp_localChainMap_f_comp_d c hc f hf) S' p =
      localChainCycleCrossRestriction μ c hc S p ≫
        restrictionMap (extendMap (localChainMap R (f.prodMap j)
          (Set.preimage_prodMap_prod_subset hf h)) _) _ := by
  rw [localChainCycleCrossRestriction_def, localChainCycleCrossRestriction_def,
    localChainMap_comp_localChainCycleCross_prodMap_assoc, Category.assoc,
    restrictionMap_comp_extendRestrictionIso_inv]

/-- `SymplecticGeometry.localChainCycleCrossRestriction` is natural in maps of pairs. This is the
case `f = id` of `SymplecticGeometry.localChainMap_comp_localChainCycleCrossRestriction_prodMap`. -/
@[reassoc]
lemma localChainMap_comp_localChainCycleCrossRestriction (j : C(Y, Y')) {S : Set Y} {S' : Set Y'}
    (h : j ⁻¹' S' ⊆ S) (p : ℤ) :
    localChainMap R j h ≫ localChainCycleCrossRestriction μ c hc S' p =
      localChainCycleCrossRestriction μ c hc S p ≫
        restrictionMap (extendMap (localChainMap R ((ContinuousMap.id X).prodMap j)
          (Set.preimage_prodMap_prod_subset Set.preimage_id.subset h)) _) _ := by
  have key := localChainMap_comp_localChainCycleCrossRestriction_prodMap μ c hc
    (ContinuousMap.id X) Set.preimage_id.subset j h p
  -- the cycle `id_* c` is `c`; it is rewritten together with the proof that it is a cycle
  have e : ∀ c' hc', c' = c →
      localChainCycleCrossRestriction μ c' hc' S' p =
        localChainCycleCrossRestriction μ c hc S' p := by
    rintro _ _ rfl; rfl
  exact (congrArg (localChainMap R j h ≫ ·) (e _ _ (comp_localChainMap_id_f R₀ _ c))).symm.trans key

/-- **The cross product with a relative cycle, as a morphism of K-presheaves.** For a relative
cycle `c` of degree `b` of `(X, X ∖ T)`, a monotone map `Z` from the compact subsets of `W` to
the subsets of `Y`, and `p : ℤ`, the morphism from the K-presheaf `K ↦ C_(p - •)(Y, Y ∖ Z K; R)`
to the K-presheaf `K ↦ C_(b + p - •)(X × Y, X × Y ∖ T × Z K; R)` whose component sends a chain
`x` of degree `n`, in cochain degree `p - n`, to `(-1)^(b n) μ_*(c × x)`, of degree `n + b`, in
the same cochain degree (`SymplecticGeometry.localChainKPresheafCycleCross_app_f`). The sign makes
each component a map of cochain complexes, with no shift of the target. -/
def localChainKPresheafCycleCross (Z : Compacts W →o Set Y) (p : ℤ) :
    localChainKPresheaf R Z p ⟶ localChainKPresheaf R (prodSupportOf T Z) (b + p) where
  app K := (ComplexShape.embeddingUpIntLE p).descExtend _
    (hasDesc_localChainCycleCrossRestriction μ c hc (Z K.unop) p)
  naturality K L h := by
    rw [localChainKPresheaf_map, localChainKPresheaf_map]
    refine (ComplexShape.Embedding.extendMap_comp_descExtend _ _ _ _).trans
      (Eq.trans ?_ (ComplexShape.Embedding.descExtend_comp _ _ _ _).symm)
    congr 1
    exact localChainRestriction_comp_localChainCycleCrossRestriction μ c hc _ p

-- Stated in the type of the right side, as `TauCeti.localChainKPresheafMap_app`: the left side's
-- type agrees with it only after unfolding `localChainKPresheaf`.
lemma localChainKPresheafCycleCross_app (Z : Compacts W →o Set Y) (p : ℤ) (K : (Compacts W)ᵒᵖ) :
    Eq (α := (localChainComplex R (Z K.unop)).extend (ComplexShape.embeddingUpIntLE p) ⟶
        (localChainComplex R (prodSupportOf T Z K.unop)).extend
          (ComplexShape.embeddingUpIntLE (b + p)))
      ((localChainKPresheafCycleCross μ c hc Z p).app K)
      ((ComplexShape.embeddingUpIntLE p).descExtend _
        (hasDesc_localChainCycleCrossRestriction μ c hc (Z K.unop) p)) :=
  (rfl)

/-- **The cross product with a relative cycle, as a morphism of K-presheaves, is additive in the
cycle**: for the sum `c + c'` of two relative cycles it is the sum of the morphisms for `c` and
for `c'`. -/
theorem localChainKPresheafCycleCross_add (c' : 𝟙_ C ⟶ (localChainComplex R₀ T).X b)
    (hc' : ∀ j, c' ≫ (localChainComplex R₀ T).d b j = 0) (Z : Compacts W →o Set Y)
    (p : ℤ) :
    localChainKPresheafCycleCross μ (c + c')
        (fun j ↦ by rw [Preadditive.add_comp, hc, hc', add_zero]) Z p =
      localChainKPresheafCycleCross μ c hc Z p + localChainKPresheafCycleCross μ c' hc' Z p := by
  ext K : 2
  rw [NatTrans.app_add, localChainKPresheafCycleCross_app, localChainKPresheafCycleCross_app,
    localChainKPresheafCycleCross_app]
  simp only [localChainCycleCrossRestriction_add μ c hc c' hc']
  exact ComplexShape.Embedding.descExtend_add ..

/-- **The cross product with a relative cycle, as a morphism of K-presheaves, commutes with
integer multiples of the cycle**: for `m • c` it is `m` times the morphism for `c`. -/
theorem localChainKPresheafCycleCross_zsmul (m : ℤ) (Z : Compacts W →o Set Y) (p : ℤ) :
    localChainKPresheafCycleCross μ (m • c)
        (fun j ↦ by rw [Preadditive.zsmul_comp, hc, smul_zero]) Z p =
      m • localChainKPresheafCycleCross μ c hc Z p := by
  ext K : 2
  rw [NatTrans.app_zsmul, localChainKPresheafCycleCross_app, localChainKPresheafCycleCross_app]
  simp only [localChainCycleCrossRestriction_zsmul μ c hc m]
  exact ComplexShape.Embedding.descExtend_zsmul ..

/-- A step of `SymplecticGeometry.localChainKPresheafCycleCross_app_f`: the component in cochain
degree `q = p - n`, through `SymplecticGeometry.localChainCycleCross`. -/
private lemma localChainKPresheafCycleCross_app_f_aux (Z : Compacts W →o Set Y) (p : ℤ)
    (K : (Compacts W)ᵒᵖ) {n m : ℕ} {q : ℤ} (hq : (ComplexShape.embeddingUpIntLE p).f n = q)
    (hm : (ComplexShape.embeddingDownAdd b).f n = m)
    (hq' : (ComplexShape.embeddingUpIntLE (b + p)).f m = q) :
    ((localChainKPresheafCycleCross μ c hc Z p).app K).f q =
      ((localChainComplex R (Z K.unop)).extendXIso _ hq).hom ≫
        (localChainCycleCross μ c hc (Z K.unop)).f n ≫
          ((localChainComplex R (T ×ˢ Z K.unop)).restrictionXIso _ hm).hom ≫
            ((localChainComplex R (T ×ˢ Z K.unop)).extendXIso _ hq').inv := by
  rw [localChainKPresheafCycleCross_app]
  refine (ComplexShape.Embedding.descExtend_f _ _ _ hq).trans ?_
  subst hq hm
  simp only [ComplexShape.embeddingUpIntLE_f, restriction_X, localChainCycleCrossRestriction_def,
    comp_f, extendRestrictionIso_inv_f, restrictionXIso, eqToIso_refl, Iso.refl_hom, Iso.refl_inv,
    Category.comp_id, Category.id_comp]
  -- the identity left is that of a term of the K-presheaf, whose object `simp` does not match
  -- with that of the composite, so `Category.comp_id` applies only by unification up to defeq
  exact congrArg _ (Category.comp_id _)

/-- The component of `SymplecticGeometry.localChainKPresheafCycleCross` in cochain degree
`q = p - n`, read through the identifications of the terms in that degree with the chains of
degree `n` of `(Y, Y ∖ Z K)` and of degree `n + b` of `(X × Y, X × Y ∖ T × Z K)`: `(-1)^(b n)`
times the cross product with `c`. -/
lemma localChainKPresheafCycleCross_app_f (Z : Compacts W →o Set Y) (p : ℤ) (K : (Compacts W)ᵒᵖ)
    {n : ℕ} {q : ℤ} (hq : (ComplexShape.embeddingUpIntLE p).f n = q)
    (hq' : (ComplexShape.embeddingUpIntLE (b + p)).f (n + b) = q) :
    ((localChainKPresheafCycleCross μ c hc Z p).app K).f q =
      ((localChainComplex R (Z K.unop)).extendXIso _ hq).hom ≫
        (((-1 : ℤ) ^ (b * n)) • ((λ_ _).inv ≫ (c ▷ _) ≫
          ιTensorObj _ _ b n (n + b) (Nat.add_comm b n) ≫
          (localChainCross μ T (Z K.unop)).f (n + b))) ≫
        ((localChainComplex R (T ×ˢ Z K.unop)).extendXIso _ hq').inv := by
  rw [localChainKPresheafCycleCross_app_f_aux μ c hc Z p K hq (ComplexShape.embeddingDownAdd_f b n)
    hq', reassoc_of% localChainCycleCross_f_comp_restrictionXIso_hom μ c hc]

/-- **Naturality of the cross product with a relative cycle, as a morphism of K-presheaves**, in
maps of both factors: for continuous maps `f : X → X'` with `f ⁻¹' T' ⊆ T` and `j : Y → Y'`, and
monotone maps `Z`, `Z'` with `j ⁻¹' Z' K ⊆ Z K` for every `K`, the cross product with `c` followed
by the morphism of K-presheaves of relative chains induced by `f × j` is the morphism induced by
`j` followed by the cross product with the relative cycle `f_* c` of `(X', X' ∖ T')`. -/
@[reassoc]
theorem localChainKPresheafMap_comp_localChainKPresheafCycleCross_prodMap (f : C(X, X'))
    {T' : Set X'} (hf : f ⁻¹' T' ⊆ T) (j : C(Y, Y')) {Z : Compacts W →o Set Y}
    {Z' : Compacts W →o Set Y'} (hZ : ∀ K, j ⁻¹' Z' K ⊆ Z K) (p : ℤ) :
    localChainKPresheafMap R j hZ p ≫
        localChainKPresheafCycleCross μ (c ≫ (localChainMap R₀ f hf).f b)
          (comp_localChainMap_f_comp_d c hc f hf) Z' p =
      localChainKPresheafCycleCross μ c hc Z p ≫
        localChainKPresheafMap R (f.prodMap j) (preimage_prodMap_prodSupportOf_subset hf hZ)
          (b + p) := by
  ext K : 2
  rw [NatTrans.comp_app, NatTrans.comp_app]
  refine (congrArg₂ (· ≫ ·) (localChainKPresheafMap_app R j hZ p K)
    (localChainKPresheafCycleCross_app μ _ _ Z' p K)).trans (Eq.trans ?_ (congrArg₂ (· ≫ ·)
      (localChainKPresheafCycleCross_app μ c hc Z p K)
      (localChainKPresheafMap_app R _ _ (b + p) K)).symm)
  refine (ComplexShape.Embedding.extendMap_comp_descExtend _ _ _ _).trans
    (Eq.trans ?_ (ComplexShape.Embedding.descExtend_comp _ _ _ _).symm)
  congr 1
  exact localChainMap_comp_localChainCycleCrossRestriction_prodMap μ c hc f hf j (hZ K.unop) p

/-- **Naturality of the cross product with a relative cycle, as a morphism of K-presheaves**, in
maps of spaces: for a continuous map `j : Y → Y'` and monotone maps `Z`, `Z'` with
`j ⁻¹' Z' K ⊆ Z K` for every `K`, it commutes with the morphisms of K-presheaves of relative chains
induced by `j` and by `id × j` (`TauCeti.localChainKPresheafMap`). This is the case `f = id` of
`SymplecticGeometry.localChainKPresheafMap_comp_localChainKPresheafCycleCross_prodMap`. -/
@[reassoc]
theorem localChainKPresheafMap_comp_localChainKPresheafCycleCross (j : C(Y, Y'))
    {Z : Compacts W →o Set Y} {Z' : Compacts W →o Set Y'} (hZ : ∀ K, j ⁻¹' Z' K ⊆ Z K) (p : ℤ) :
    localChainKPresheafMap R j hZ p ≫ localChainKPresheafCycleCross μ c hc Z' p =
      localChainKPresheafCycleCross μ c hc Z p ≫
        localChainKPresheafMap R ((ContinuousMap.id X).prodMap j)
          (fun K ↦ Set.preimage_prodMap_prod_subset Set.preimage_id.subset (hZ K)) (b + p) := by
  have key := localChainKPresheafMap_comp_localChainKPresheafCycleCross_prodMap μ c hc
    (ContinuousMap.id X) Set.preimage_id.subset j hZ p
  -- the cycle `id_* c` is `c`; it is rewritten together with the proof that it is a cycle
  have e : ∀ c' hc', c' = c →
      localChainKPresheafCycleCross μ c' hc' Z' p = localChainKPresheafCycleCross μ c hc Z' p := by
    rintro _ _ rfl; rfl
  exact (congrArg (localChainKPresheafMap R j hZ p ≫ ·)
    (e _ _ (comp_localChainMap_id_f R₀ _ c))).symm.trans key

section Homotopy

variable {c} {c' : 𝟙_ C ⟶ (localChainComplex R₀ T).X b}
  (hc' : ∀ j, c' ≫ (localChainComplex R₀ T).d b j = 0)
  (h : 𝟙_ C ⟶ (localChainComplex R₀ T).X (b + 1))
  (hcc' : c = c' + h ≫ (localChainComplex R₀ T).d (b + 1) b)

/-- The homotopy between `SymplecticGeometry.localChainCycleCrossRestriction` for homologous
relative cycles `c = c' + ∂h`: `SymplecticGeometry.localChainCycleCrossHomotopy` followed by
`HomologicalComplex.extendRestrictionIso`. -/
def localChainCycleCrossRestrictionHomotopy (S : Set Y) (p : ℤ) :
    Homotopy (localChainCycleCrossRestriction μ c hc S p)
      (localChainCycleCrossRestriction μ c' hc' S p) :=
  (localChainCycleCrossHomotopy μ hc hc' h hcc' S).compRight
    (extendRestrictionIso (ComplexShape.embeddingUpIntLE_f_embeddingDownAdd_f b p) _).inv

/-- The components of `SymplecticGeometry.localChainCycleCrossRestrictionHomotopy` are those of
`SymplecticGeometry.localChainCycleCrossHomotopy` followed by
`HomologicalComplex.extendRestrictionIso`. -/
lemma localChainCycleCrossRestrictionHomotopy_hom (S : Set Y) (p : ℤ) (n m : ℕ) :
    (localChainCycleCrossRestrictionHomotopy μ hc hc' h hcc' S p).hom n m =
      (localChainCycleCrossHomotopy μ hc hc' h hcc' S).hom n m ≫
        (extendRestrictionIso (ComplexShape.embeddingUpIntLE_f_embeddingDownAdd_f b p) _).inv.f m :=
  (rfl)

/-- The components of `SymplecticGeometry.localChainCycleCrossRestrictionHomotopy` commute with
the chain maps induced by a continuous map `j : Y → Y'` with `j ⁻¹' S' ⊆ S` and by `id × j`, as
`SymplecticGeometry.localChainMap_comp_localChainCycleCrossRestriction` says for the chain
maps. -/
@[reassoc]
lemma localChainMap_f_comp_localChainCycleCrossRestrictionHomotopy_hom (j : C(Y, Y')) {S : Set Y}
    {S' : Set Y'} (hj : j ⁻¹' S' ⊆ S) (p : ℤ) (n m : ℕ) :
    (localChainMap R j hj).f n ≫
        (localChainCycleCrossRestrictionHomotopy μ hc hc' h hcc' S' p).hom n m =
      (localChainCycleCrossRestrictionHomotopy μ hc hc' h hcc' S p).hom n m ≫
        (restrictionMap (extendMap (localChainMap R ((ContinuousMap.id X).prodMap j)
          (Set.preimage_prodMap_prod_subset Set.preimage_id.subset hj)) _) _).f m := by
  rw [localChainCycleCrossRestrictionHomotopy_hom, localChainCycleCrossRestrictionHomotopy_hom,
    localChainMap_f_comp_localChainCycleCrossHomotopy_hom_assoc, Category.assoc, ← comp_f,
    ← comp_f, restrictionMap_comp_extendRestrictionIso_inv]

/-- **Homologous relative cycles give homotopic cross products of K-presheaves of relative
chains.** For relative cycles `c` and `c'` of degree `b` of `(X, X ∖ T)` and
`h : 𝟙_ C ⟶ C_(b+1)(X, X ∖ T; R₀)` with `c = c' + ∂h`, and a compact set `K`, the homotopy between
the components at `K` of `SymplecticGeometry.localChainKPresheafCycleCross` for `c` and for `c'`
that sends a chain `x` of degree `n`, in cochain degree `p - n`, to `(-1)^(b n) μ_*(h × x)`, of
degree `(n + 1) + b`, in cochain degree `p - n - 1`
(`SymplecticGeometry.localChainKPresheafCycleCrossHomotopy_hom`), and vanishes on the cochain
degrees above `p`. It is `SymplecticGeometry.localChainCycleCrossRestrictionHomotopy`, extended
with `ComplexShape.Embedding.descExtendHomotopy`. -/
def localChainKPresheafCycleCrossHomotopy (Z : Compacts W →o Set Y) (p : ℤ)
    (K : (Compacts W)ᵒᵖ) :
    Homotopy ((localChainKPresheafCycleCross μ c hc Z p).app K)
      ((localChainKPresheafCycleCross μ c' hc' Z p).app K) :=
  (ComplexShape.embeddingUpIntLE p).descExtendHomotopy _ _
    (localChainCycleCrossRestrictionHomotopy μ hc hc' h hcc' (Z K.unop) p)

-- Stated in the type of the right side, as `SymplecticGeometry.localChainKPresheafCycleCross_app`:
-- the left side's type agrees with it only after unfolding `localChainKPresheaf`.
lemma localChainKPresheafCycleCrossHomotopy_hom_eq (Z : Compacts W →o Set Y) (p : ℤ)
    (K : (Compacts W)ᵒᵖ) (q q' : ℤ) :
    Eq (α := ((localChainComplex R (Z K.unop)).extend (ComplexShape.embeddingUpIntLE p)).X q ⟶
        ((localChainComplex R (T ×ˢ Z K.unop)).extend
          (ComplexShape.embeddingUpIntLE (b + p))).X q')
      ((localChainKPresheafCycleCrossHomotopy μ hc hc' h hcc' Z p K).hom q q')
      (((ComplexShape.embeddingUpIntLE p).descExtendHomotopy
        (hasDesc_localChainCycleCrossRestriction μ c hc (Z K.unop) p)
        (hasDesc_localChainCycleCrossRestriction μ c' hc' (Z K.unop) p)
        (localChainCycleCrossRestrictionHomotopy μ hc hc' h hcc' (Z K.unop) p)).hom q q') :=
  (rfl)

/-- A step of `SymplecticGeometry.localChainKPresheafCycleCrossHomotopy_hom`: the component from
cochain degree `q = p - n` to `q' = p - (n + 1)`, through
`SymplecticGeometry.localChainCycleCrossHomotopy`. -/
private lemma localChainKPresheafCycleCrossHomotopy_hom_aux (Z : Compacts W →o Set Y) (p : ℤ)
    (K : (Compacts W)ᵒᵖ) {n m : ℕ} {q q' : ℤ} (hq : (ComplexShape.embeddingUpIntLE p).f n = q)
    (hq'' : (ComplexShape.embeddingUpIntLE p).f (n + 1) = q')
    (hm : (ComplexShape.embeddingDownAdd b).f (n + 1) = m)
    (hq' : (ComplexShape.embeddingUpIntLE (b + p)).f m = q') :
    (localChainKPresheafCycleCrossHomotopy μ hc hc' h hcc' Z p K).hom q q' =
      ((localChainComplex R (Z K.unop)).extendXIso _ hq).hom ≫
        (localChainCycleCrossHomotopy μ hc hc' h hcc' (Z K.unop)).hom n (n + 1) ≫
          ((localChainComplex R (T ×ˢ Z K.unop)).restrictionXIso _ hm).hom ≫
            ((localChainComplex R (T ×ˢ Z K.unop)).extendXIso _ hq').inv := by
  refine (localChainKPresheafCycleCrossHomotopy_hom_eq μ hc hc' h hcc' Z p K q q').trans ?_
  rw [ComplexShape.Embedding.descExtendHomotopy_hom _ _ _ _ hq hq'',
    localChainCycleCrossRestrictionHomotopy_hom, extendRestrictionIso_inv_f]
  subst hq'' hm
  simp [restrictionXIso]

/-- The components of `SymplecticGeometry.localChainKPresheafCycleCrossHomotopy` between cochain
degrees `q = p - n` and `q' = p - (n + 1)`, read through the identifications of the terms in
those degrees with the chains of degree `n` of `(Y, Y ∖ Z K)` and of degree `(n + 1) + b` of
`(X × Y, X × Y ∖ T × Z K)`: `(-1)^(b n)` times the cross product with `h`. -/
lemma localChainKPresheafCycleCrossHomotopy_hom (Z : Compacts W →o Set Y) (p : ℤ)
    (K : (Compacts W)ᵒᵖ) {n : ℕ} {q q' : ℤ} (hq : (ComplexShape.embeddingUpIntLE p).f n = q)
    (hq' : (ComplexShape.embeddingUpIntLE (b + p)).f (n + 1 + b) = q') :
    (localChainKPresheafCycleCrossHomotopy μ hc hc' h hcc' Z p K).hom q q' =
      ((localChainComplex R (Z K.unop)).extendXIso _ hq).hom ≫
        (((-1 : ℤ) ^ (b * n)) • ((λ_ _).inv ≫ (h ▷ _) ≫
          ιTensorObj _ _ (b + 1) n (n + 1 + b) (by omega) ≫
          (localChainCross μ T (Z K.unop)).f (n + 1 + b))) ≫
        ((localChainComplex R (T ×ˢ Z K.unop)).extendXIso _ hq').inv := by
  have hq'' : (ComplexShape.embeddingUpIntLE p).f (n + 1) = q' := by
    rw [← hq']
    simp only [ComplexShape.embeddingUpIntLE_f]
    lia
  rw [localChainKPresheafCycleCrossHomotopy_hom_aux μ hc hc' h hcc' Z p K hq hq''
    (ComplexShape.embeddingDownAdd_f b (n + 1)) hq',
    reassoc_of% localChainCycleCrossHomotopy_hom_comp_restrictionXIso_hom μ hc hc' h hcc']

/-- **Naturality of the homotopy between cross products of K-presheaves with homologous relative
cycles** in maps of spaces: for a continuous map `j : Y → Y'` and monotone maps `Z`, `Z'` with
`j ⁻¹' Z' K ⊆ Z K` for every `K`, the components of
`SymplecticGeometry.localChainKPresheafCycleCrossHomotopy` commute with those of the morphisms of
K-presheaves of relative chains induced by `j` and by `id × j`, as
`SymplecticGeometry.localChainKPresheafMap_comp_localChainKPresheafCycleCross` says for the cross
products. -/
@[reassoc]
theorem localChainKPresheafMap_app_f_comp_localChainKPresheafCycleCrossHomotopy_hom (j : C(Y, Y'))
    {Z : Compacts W →o Set Y} {Z' : Compacts W →o Set Y'} (hZ : ∀ K, j ⁻¹' Z' K ⊆ Z K) (p : ℤ)
    (K : (Compacts W)ᵒᵖ) (q q' : ℤ) :
    ((localChainKPresheafMap R j hZ p).app K).f q ≫
        (localChainKPresheafCycleCrossHomotopy μ hc hc' h hcc' Z' p K).hom q q' =
      (localChainKPresheafCycleCrossHomotopy μ hc hc' h hcc' Z p K).hom q q' ≫
        ((localChainKPresheafMap R ((ContinuousMap.id X).prodMap j)
          (fun K ↦ Set.preimage_prodMap_prod_subset Set.preimage_id.subset (hZ K)) (b + p)).app
            K).f q' := by
  refine (congrArg (fun φ ↦ Hom.f φ q ≫
      (localChainKPresheafCycleCrossHomotopy μ hc hc' h hcc' Z' p K).hom q q')
    (localChainKPresheafMap_app R j hZ p K)).trans (Eq.trans ?_ (congrArg (fun φ ↦
      (localChainKPresheafCycleCrossHomotopy μ hc hc' h hcc' Z p K).hom q q' ≫ Hom.f φ q')
    (localChainKPresheafMap_app R _ _ (b + p) K)).symm)
  exact ComplexShape.Embedding.extendMap_f_comp_descExtendHomotopy_hom _ _ _ _ _ _ _ _ _
    (localChainMap_f_comp_localChainCycleCrossRestrictionHomotopy_hom μ hc hc' h hcc' j (hZ K.unop)
      p) q q'

end Homotopy

end KPresheaf

end SymplecticGeometry
