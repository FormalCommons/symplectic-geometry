/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Homology.Monoidal.CycleTensor
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ChainMap
public import SymplecticGeometry.Topology.Category.TopCat.Monoidal
public import SymplecticGeometry.Data.Set.Prod
public import TauCeti.AlgebraicTopology.Singular.EquivariantChains.Shuffle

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
map induced by `id × j`. The restriction maps `TauCeti.localChainRestriction` are the case of the
identity of `Y` (`SymplecticGeometry.localChainRestriction_comp_localChainCycleCross`). In degree
`0` it lands in the cycles of `X × Y`
(`SymplecticGeometry.localChainCycleCross_f_zero_comp_d`).

For a finite-dimensional real normed space `F` of dimension `b`, `T = {0}` and a relative cycle of
`(F, F ∖ {0})`, the target is the chains of `F × Y` relative to the complement of the image
`{0} × S` of `S` under the zero section, raised by the dimension of `F`.

## Main definitions

* `SymplecticGeometry.localChainCycleCross`: the cross product with a relative cycle of
  `(X, X ∖ T)`, as a chain map `C(Y, Y ∖ S; R) ⟶ C(X × Y, X × Y ∖ T × S; R)[b]`.

## Main results

* `SymplecticGeometry.localChainCycleCross_f_comp_restrictionXIso_hom`: its component in each
  degree.
* `SymplecticGeometry.localChainCycleCross_f_zero_comp_d`: in degree `0` it lands in the cycles.
* `SymplecticGeometry.localChainMap_comp_localChainCycleCross`: naturality in maps of pairs.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B, the relative cross
  product and its boundary formula.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex TauCeti

universe u

namespace SymplecticGeometry

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCoproducts.{u} C]
  [∀ (T : C) (J : Type u), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type u), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  {X Y Y' : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Y']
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

/-- **Naturality of the cross product of relative chains** in maps of the second pair: for
`j : Y → Y'` with `j ⁻¹' S' ⊆ S`, `c × j_* x = (id × j)_* (c × x)`. -/
@[reassoc]
lemma id_tensorHom_localChainMap_comp_localChainCross (j : C(Y, Y')) {S : Set Y} {S' : Set Y'}
    (h : j ⁻¹' S' ⊆ S) :
    (𝟙 (localChainComplex R₀ T) ⊗ₘ localChainMap R j h) ≫ localChainCross μ T S' =
      localChainCross μ T S ≫
        localChainMap R ((ContinuousMap.id X).prodMap j)
          (Set.preimage_prodMap_prod_subset Set.preimage_id.subset h) := by
  rw [localChainCross_def, localChainCross_def,
    localChainMap_def (j := (ContinuousMap.id X).prodMap j)
      (h := Set.preimage_prodMap_prod_subset Set.preimage_id.subset h),
    localChainMap_def, ← localChainRestriction_refl R₀ T, localChainRestriction_def]
  -- `refine` against the goal runs out of heartbeats; elaborating the lemma first does not
  have key := TopPair.shufflePairMap_naturality (X₁ := TopCat.of X) (X₂ := TopCat.of Y)
    (S₁ := Tᶜ) (S₂ := Sᶜ) (S₁' := Tᶜ) (S₂' := S'ᶜ) (𝟙 _) (Set.compl_subset_compl.2 subset_rfl)
    (TopCat.ofHom j) (fun _ hy hy' ↦ hy (h hy')) μ
    (TopPair.ofSubsetMap (TopCat.tensorObjIsoProd X Y).hom
      (TopCat.mapsTo_preimage_fst_compl_union_preimage_snd_compl_prod T S))
    (TopPair.ofSubsetMap (TopCat.tensorObjIsoProd X Y').hom
      (TopCat.mapsTo_preimage_fst_compl_union_preimage_snd_compl_prod T S'))
    (TopPair.ofSubsetMap (X := TopCat.of (X × Y)) (Y := TopCat.of (X × Y'))
      (TopCat.ofHom ((ContinuousMap.id X).prodMap j))
      ((Set.mapsTo_preimage _ _).mono_left (Set.compl_subset_compl.2
        (Set.preimage_prodMap_prod_subset Set.preimage_id.subset h)))) ?_
  · exact key
  refine TopPair.hom_ext_of_fst _ ?_
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst,
    TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst, TopCat.tensorObjIsoProd_hom_eq_id,
    TopCat.tensorObjIsoProd_hom_eq_id]
  -- both sides are `(x, y) ↦ (x, j y)` on `X × Y`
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

/-- **Naturality of the cross product with a relative cycle** in maps of pairs: for a continuous
map `j : Y → Y'` and sets `S ⊆ Y`, `S' ⊆ Y'` with `j ⁻¹' S' ⊆ S`, the cross product with `c`
commutes with the chain maps `C(Y, Y ∖ S) ⟶ C(Y', Y' ∖ S')` and
`C(X × Y, X × Y ∖ T × S) ⟶ C(X × Y', X × Y' ∖ T × S')` induced by `j` and `id × j`. -/
@[reassoc]
theorem localChainMap_comp_localChainCycleCross (j : C(Y, Y')) {S : Set Y} {S' : Set Y'}
    (h : j ⁻¹' S' ⊆ S) :
    localChainMap R j h ≫ localChainCycleCross μ c hc S' =
      localChainCycleCross μ c hc S ≫
        restrictionMap (localChainMap R ((ContinuousMap.id X).prodMap j)
          (Set.preimage_prodMap_prod_subset Set.preimage_id.subset h)) _ := by
  rw [localChainCycleCross_def, localChainCycleCross_def,
    ChainComplex.cycleTensor_naturality_assoc, ← restrictionMap_comp, Category.assoc,
    ← restrictionMap_comp]
  congr 2
  exact id_tensorHom_localChainMap_comp_localChainCross μ j h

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

end SymplecticGeometry
