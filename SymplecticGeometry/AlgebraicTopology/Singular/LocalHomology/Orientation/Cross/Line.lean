/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePair
public import SymplecticGeometry.Data.Set.Prod
public import SymplecticGeometry.Topology.Category.TopCat.Monoidal
public import SymplecticGeometry.Topology.Category.TopPair
public import SymplecticGeometry.Topology.ContinuousMap.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cross
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.DualLine
import SymplecticGeometry.AlgebraicTopology.Singular.PairMap
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Linear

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
(`SymplecticGeometry.localHomologyLinearCross`). This is defined as the cross product along the
sets `{0}` and `{y}` (`SymplecticGeometry.localHomologyLinearCrossProd`), restricted from
`{0} × {y}` to `{(0, y)}`, as `SymplecticGeometry.localHomologyCrossAt` is defined from Tau
Ceti's integral `TauCeti.localHomologyCross`. Unfolded, it is the cross product of the pairs
`(F, F ∖ {0})` and `(Y, Y ∖ {y})` (`TopCat.singularHomologyCrossRelPair`), followed by the
multiplication of the coefficients `k ⊗ k → k` (the left unitor) and by the identification of
the subspace `(F ∖ {0}) × Y ∪ F × (Y ∖ {y})` of the product with the complement of `(0, y)`
(`TopPair.prodComplSingletonIso`;
`SymplecticGeometry.localHomologyLinearCross_eq_comp_singularHomologyMap_prodComplSingletonIso`).

When `Y` is `T₁`, the map is bijective (`SymplecticGeometry.bijective_orientationLineCross`), and
so is a linear equivalence (`SymplecticGeometry.orientationLineCrossEquiv`). More generally, the
cross product of local homology with coefficients in `k` at a point of a `T₁` space with a chart
to a finite-dimensional real normed space and at any point of a `T₁` space is bijective
(`SymplecticGeometry.bijective_localHomologyLinearCross`). This rests on a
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
For a linear automorphism `L` of `F`, the map induced by `L × g` picks up the sign of `det L`
(`SymplecticGeometry.localHomologyMap_prodMap_comp_orientationLineCross`).
For the inclusion of a subspace `U` of `Y` containing `y`, this says that the cross product
commutes with the maps of local homology induced by the inclusions `U → Y` and `F × U → F × Y`
(`SymplecticGeometry.localHomologyMap_subtypeVal_comp_orientationLineCross`); when `Y` is `T₁`
and `U` is a neighbourhood of `y`, these maps are the excision isomorphisms
(`TauCeti.isIso_localHomologyMap_subtypeVal_of_mem_nhds` for `U → Y`, and
`TauCeti.isIso_localHomologyMap_singleton_of_isEmbedding` for `F × U → F × Y`).

## Main definitions

* `SymplecticGeometry.localHomologyLinearCrossProd`: the cross product of local homology along sets
  `S ⊆ X` and `T ⊆ Y`, with coefficients in `k`, `Hₚ(X, X ∖ S; k) ⊗ H_q(Y, Y ∖ T; k) ⟶
  H_(p+q)(X × Y, X × Y ∖ S × T; k)`, the analogue with coefficients in `k` of Tau Ceti's integral
  `TauCeti.localHomologyCross`; it is natural in maps of both factors
  (`SymplecticGeometry.localHomologyMap_tensorHom_localHomologyMap_localHomologyLinearCrossProd`)
  and commutes with restriction to smaller sets
  (`SymplecticGeometry.localHomologyLinearCrossProd_comp_localHomologyRestriction`).
* `SymplecticGeometry.localHomologyLinearCross`: the cross product of local homology at points,
  with coefficients in `k`, `Hₚ(X, X ∖ {x}; k) ⊗ H_q(Y, Y ∖ {y}; k) ⟶
  H_(p+q)(X × Y, X × Y ∖ {(x, y)}; k)`, the cross product along `{x}` and `{y}` restricted from
  `{x} × {y}` to `{(x, y)}`; restricted back, it is the cross product along `{x}` and `{y}`
  (`SymplecticGeometry.localHomologyLinearCross_comp_localHomologyRestriction`), and it is natural
  in maps of both factors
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
open scoped TensorProduct

universe w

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

/-- **The cross product of local homology along sets, with coefficients in `k`**,
`Hₚ(X, X ∖ S; k) ⊗ H_q(Y, Y ∖ T; k) ⟶ H_(p+q)(X × Y, X × Y ∖ S × T; k)`: the cross product of the
pairs `(X, X ∖ S)` and `(Y, Y ∖ T)`, followed by the multiplication `k ⊗ k → k` of the
coefficients (the left unitor) and by the inclusion of `(X ∖ S) × Y ∪ X × (Y ∖ T)` into the
complement of `S × T`. -/
def localHomologyLinearCrossProd (S : Set X) (T : Set Y) (p q : ℕ) :
    localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) S p ⊗
        localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) T q ⟶
      localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) (S ×ˢ T) (p + q) :=
  TopCat.singularHomologyCrossRelPair (TopCat.of X) (TopCat.of Y) Sᶜ Tᶜ
      (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k)) p q _ rfl ≫
    TopPair.singularHomologyCoefficientMap (λ_ (𝟙_ (ModuleCat.{w} k))).hom _ _ ≫
    TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.tensorObjIsoProd X Y).hom
      (TopCat.mapsTo_preimage_fst_compl_union_preimage_snd_compl_prod S T)) _ _

/-- The cross product of local homology along sets is the cross product of the pairs, followed by
the multiplication of the coefficients and the inclusion of pairs. -/
theorem localHomologyLinearCrossProd_def (S : Set X) (T : Set Y) (p q : ℕ) :
    localHomologyLinearCrossProd k S T p q =
      TopCat.singularHomologyCrossRelPair (TopCat.of X) (TopCat.of Y) Sᶜ Tᶜ
          (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k)) p q _ rfl ≫
        TopPair.singularHomologyCoefficientMap (λ_ (𝟙_ (ModuleCat.{w} k))).hom _ _ ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.tensorObjIsoProd X Y).hom
          (TopCat.mapsTo_preimage_fst_compl_union_preimage_snd_compl_prod S T)) _ _ :=
  (rfl)

/-- **Naturality of the cross product of local homology along sets** in maps `f : X → X'` and
`g : Y → Y'` with `f ⁻¹' S' ⊆ S` and `g ⁻¹' T' ⊆ T`: `f_* a × g_* b = (f × g)_* (a × b)`. -/
@[reassoc]
theorem localHomologyMap_tensorHom_localHomologyMap_localHomologyLinearCrossProd (f : C(X, X'))
    (g : C(Y, Y')) {S : Set X} {S' : Set X'} {T : Set Y} {T' : Set Y'} (hf : f ⁻¹' S' ⊆ S)
    (hg : g ⁻¹' T' ⊆ T) (p q : ℕ) :
    (localHomologyMap (ModuleCat.of k k) f hf p ⊗ₘ localHomologyMap (ModuleCat.of k k) g hg q) ≫
        localHomologyLinearCrossProd k S' T' p q =
      localHomologyLinearCrossProd k S T p q ≫ localHomologyMap (ModuleCat.of k k) (f.prodMap g)
        (Set.preimage_prodMap_prod_subset hf hg) (p + q) := by
  simp only [localHomologyLinearCrossProd_def]
  rw [localHomologyMap_def, localHomologyMap_def, localHomologyMap_def (j := f.prodMap g)
    (h := Set.preimage_prodMap_prod_subset hf hg)]
  refine (TopCat.singularHomologyCrossRelPair_naturality_assoc (TopCat.of X) (TopCat.of Y) Sᶜ
    Tᶜ (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k)) p q _ rfl (TopCat.ofHom f) _
    (TopCat.ofHom g) _ _).trans ?_
  rw [TopPair.singularHomologyMap_singularHomologyCoefficientMap_assoc, Category.assoc,
    Category.assoc, ← TopPair.singularHomologyMap_comp]
  congr 2
  -- The coefficients of `localHomologyMap` are written `ModuleCat.of k k`, those of the cross
  -- product `𝟙_ (ModuleCat k)`: the same module, so the composite is taken by `refine`.
  refine (congrArg (TopPair.singularHomologyMap · (𝟙_ (ModuleCat.{w} k)) (p + q)) ?_).trans
    (TopPair.singularHomologyMap_comp _ _ _ _)
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _
    (TopCat.tensorObjIsoProd_hom_comp_ofHom_prodMap f g).symm

/-- **The cross product of local homology along sets commutes with restriction**: for `S' ⊆ S`
and `T' ⊆ T`, restricting the cross product along `S × T` to `S' × T'` is the cross product of the
restrictions. -/
@[reassoc]
theorem localHomologyLinearCrossProd_comp_localHomologyRestriction {S S' : Set X} {T T' : Set Y}
    (hS : S' ⊆ S) (hT : T' ⊆ T) (p q : ℕ) :
    localHomologyLinearCrossProd k S T p q ≫
        localHomologyRestriction (ModuleCat.of k k) (Set.prod_mono hS hT) (p + q) =
      (localHomologyRestriction (ModuleCat.of k k) hS p ⊗ₘ
          localHomologyRestriction (ModuleCat.of k k) hT q) ≫
        localHomologyLinearCrossProd k S' T' p q := by
  simp only [localHomologyLinearCrossProd_def, localHomologyRestriction_def, Category.assoc]
  refine Eq.trans ?_ (TopCat.singularHomologyCrossRelPair_naturality_assoc (TopCat.of X)
    (TopCat.of Y) Sᶜ Tᶜ (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k)) p q _ rfl (𝟙 _)
    (compl_subset_compl.2 hS) (𝟙 _) (compl_subset_compl.2 hT) _).symm
  rw [TopPair.singularHomologyMap_singularHomologyCoefficientMap_assoc]
  congr 2
  -- The coefficients of `localHomologyRestriction` are written `ModuleCat.of k k`, those of the
  -- cross product `𝟙_ (ModuleCat k)`: the same module, so the composites are taken by `refine`.
  refine (TopPair.singularHomologyMap_comp _ _ _ _).symm.trans
    ((congrArg (TopPair.singularHomologyMap · (𝟙_ (ModuleCat.{w} k)) (p + q)) ?_).trans
      (TopPair.singularHomologyMap_comp _ _ _ _))
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _
    (by rw [Category.comp_id, id_tensorHom_id, Category.id_comp])

/-- **The cross product of local homology with coefficients in a commutative ring `k`**,
`Hₚ(X, X ∖ {x}; k) ⊗ H_q(Y, Y ∖ {y}; k) ⟶ H_(p+q)(X × Y, X × Y ∖ {(x, y)}; k)`: the cross product
of local homology along the sets `{x}` and `{y}`
(`SymplecticGeometry.localHomologyLinearCrossProd`), followed by the restriction from `{x} × {y}`
to the equal set `{(x, y)}`. -/
def localHomologyLinearCross (x : X) (y : Y) (p q : ℕ) :
    localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({x} : Set X) p ⊗
        localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({y} : Set Y) q ⟶
      localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({(x, y)} : Set (X × Y)) (p + q) :=
  localHomologyLinearCrossProd k {x} {y} p q ≫
    localHomologyRestriction (ModuleCat.of k k) Set.singleton_prod_singleton.ge (p + q)

/-- The cross product of local homology at points is the cross product along the sets `{x}` and
`{y}`, followed by the restriction from `{x} × {y}` to `{(x, y)}`. -/
theorem localHomologyLinearCross_def (x : X) (y : Y) (p q : ℕ) :
    localHomologyLinearCross k x y p q =
      localHomologyLinearCrossProd k {x} {y} p q ≫
        localHomologyRestriction (ModuleCat.of k k) Set.singleton_prod_singleton.ge (p + q) :=
  (rfl)

/-- At two points, the cross product of local homology along the sets `{x}` and `{y}` is the cross
product of local homology at `x` and `y`, followed by the restriction from `(x, y)` to
`{x} × {y}`. -/
theorem localHomologyLinearCross_comp_localHomologyRestriction (x : X) (y : Y) (p q : ℕ) :
    localHomologyLinearCross k x y p q ≫
        localHomologyRestriction (ModuleCat.of k k) Set.singleton_prod_singleton.subset (p + q) =
      localHomologyLinearCrossProd k {x} {y} p q := by
  rw [localHomologyLinearCross_def, Category.assoc, localHomologyRestriction_comp,
    localHomologyRestriction_refl, Category.comp_id]

/-- The cross product of local homology at points is the cross product of the pairs
`(X, X ∖ {x})` and `(Y, Y ∖ {y})`, followed by the multiplication `k ⊗ k → k` of the coefficients
and by the identification of the product of the pairs with `(X × Y, X × Y ∖ {(x, y)})`. -/
theorem localHomologyLinearCross_eq_comp_singularHomologyMap_prodComplSingletonIso (x : X) (y : Y)
    (p q : ℕ) :
    localHomologyLinearCross k x y p q =
      TopCat.singularHomologyCrossRelPair (TopCat.of X) (TopCat.of Y) {x}ᶜ {y}ᶜ
          (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k)) p q _ rfl ≫
        TopPair.singularHomologyCoefficientMap (λ_ (𝟙_ (ModuleCat.{w} k))).hom _ _ ≫
        TopPair.singularHomologyMap (TopPair.prodComplSingletonIso x y).hom _ _ := by
  rw [localHomologyLinearCross_def, localHomologyLinearCrossProd_def, localHomologyRestriction_def,
    Category.assoc, Category.assoc, TopPair.prodComplSingletonIso_hom]
  congr 2
  refine (TopPair.singularHomologyMap_comp _ _ _ _).symm.trans ?_
  exact congrArg (TopPair.singularHomologyMap · _ _)
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.comp_id _))

/-- **Naturality of the cross product of local homology** in maps `f : X → X'` and
`g : Y → Y'` with `f ⁻¹' {x'} ⊆ {x}` and `g ⁻¹' {y'} ⊆ {y}`: `f_* a × g_* b = (f × g)_* (a × b)`. -/
@[reassoc]
theorem localHomologyMap_tensorHom_localHomologyMap_localHomologyLinearCross (f : C(X, X'))
    (g : C(Y, Y')) {x : X} {x' : X'} {y : Y} {y' : Y'} (hf : f ⁻¹' {x'} ⊆ {x})
    (hg : g ⁻¹' {y'} ⊆ {y}) (p q : ℕ) :
    (localHomologyMap (ModuleCat.of k k) f hf p ⊗ₘ localHomologyMap (ModuleCat.of k k) g hg q) ≫
        localHomologyLinearCross k x' y' p q =
      localHomologyLinearCross k x y p q ≫ localHomologyMap (ModuleCat.of k k) (f.prodMap g)
        (Set.preimage_prodMap_singleton_subset hf hg) (p + q) := by
  rw [localHomologyLinearCross_def, localHomologyLinearCross_def,
    localHomologyMap_tensorHom_localHomologyMap_localHomologyLinearCrossProd_assoc, Category.assoc]
  -- Both composites are the map of local homology induced by `f × g`, from `{x} × {y}` to
  -- `{(x', y')}`.
  exact congrArg _ ((localHomologyMap_comp_localHomologyRestriction _ _ _ _ _).trans
    (localHomologyRestriction_comp_localHomologyMap _ _ _ _ _).symm)

/-- **The cross product of local homology with coefficients in `k` is bijective** at a point `x`
of a `T₁` space `X` with a chart to a finite-dimensional real normed space `E` and at any point
`y` of a `T₁` space `Y`, from degrees `dim E` and `a` to degree `dim E + a`. -/
theorem bijective_localHomologyLinearCross {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [T1Space X] [T1Space Y] (φ : OpenPartialHomeomorph X E) {x : X}
    (hx : x ∈ φ.source) (y : Y) (a : ℕ) :
    Function.Bijective (localHomologyLinearCross k x y (finrank ℝ E) a).hom := by
  have hcross := bijective_singularHomologyCrossRelPair_complSingleton (k := k) φ hx
    (TopCat.of Y) (isClosed_singleton (x := y)).isOpen_compl rfl a _ rfl
  -- The change of coefficients along the left unitor `k ⊗ k ≅ k` is an isomorphism.
  have hcoeff := (ConcreteCategory.isIso_iff_bijective _).1
    (Iso.isIso_hom
      { hom := TopPair.singularHomologyCoefficientMap (λ_ (𝟙_ (ModuleCat.{w} k))).hom
          (TopPair.ofSubset (fst (TopCat.of X) (TopCat.of Y) ⁻¹' ({x}ᶜ : Set (TopCat.of X)) ∪
            snd (TopCat.of X) (TopCat.of Y) ⁻¹' ({y}ᶜ : Set (TopCat.of Y)))) (finrank ℝ E + a)
        inv := TopPair.singularHomologyCoefficientMap (λ_ (𝟙_ (ModuleCat.{w} k))).inv _ _ })
  have hpair := (TopPair.singularHomologyMapIso (𝟙_ (ModuleCat.{w} k))
    (TopPair.prodComplSingletonIso x y) (finrank ℝ E + a)).toLinearEquiv.bijective
  rw [localHomologyLinearCross_eq_comp_singularHomologyMap_prodComplSingletonIso,
    ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.coe_comp, LinearMap.coe_comp]
  exact hpair.comp (hcoeff.comp hcross)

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
  rw [orientationLineCross, LinearMap.coe_comp, ← LinearEquiv.refl_toLinearMap,
    ← TensorProduct.toLinearMap_congr, LinearEquiv.coe_toLinearMap]
  exact (bijective_localHomologyLinearCross k (OpenPartialHomeomorph.refl F) (mem_univ 0) y a).comp
    (TensorProduct.congr (baseChangeOrientationModuleLocalHomologyEquiv k F)
      (LinearEquiv.refl k _)).bijective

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

/-- **Naturality of the cross product with the orientation line under `L × g`.** For a linear
automorphism `L` of `F` and a continuous map `g : Y → Y'` with `g⁻¹ {y'} ⊆ {y}`, the map of local
homology induced by `L × g : F × Y → F × Y'` carries the cross product with the orientation line at
`y` to the sign of `det L` times the cross product at `y'` after the map of `g` on the second
factor: `L` acts on `H_b(F, F ∖ {0}; k)` by the sign of its determinant
(`TauCeti.localHomologyMap_continuousLinearMap_eq_sign_det_smul`). -/
theorem localHomologyMap_prodMap_comp_orientationLineCross {Y' : Type w} [TopologicalSpace Y']
    (L : F ≃L[ℝ] F) (g : C(Y, Y')) {y : Y} {y' : Y'} (hg : g ⁻¹' {y'} ⊆ {y}) (a : ℕ) :
    (localHomologyMap (ModuleCat.of k k) ((ContinuousMap.ofClass (L : F →L[ℝ] F)).prodMap g)
        (Set.preimage_prodMap_singleton_subset (x := (0 : F))
          (fun _ hv ↦ L.injective (hv.trans (map_zero L).symm)) hg)
        (finrank ℝ F + a)).hom ∘ₗ orientationLineCross k F y a =
      (SignType.sign (L : F →L[ℝ] F).det : ℤ) •
        (orientationLineCross k F y' a ∘ₗ
          (localHomologyMap (ModuleCat.of k k) g hg a).hom.lTensor _) := by
  have hL0 : ContinuousMap.ofClass (L : F →L[ℝ] F) ⁻¹' {0} ⊆ {0} := fun v hv ↦
    L.injective ((mem_singleton_iff.1 hv).trans (map_zero L).symm)
  have h0 := localHomologyMap_continuousLinearMap_eq_sign_det_smul (ModuleCat.of k k)
    (L : F →L[ℝ] F) hL0 (finrank ℝ F)
  have nat := localHomologyMap_tensorHom_localHomologyMap_localHomologyLinearCross k
    (ContinuousMap.ofClass (L : F →L[ℝ] F)) g hL0 hg (finrank ℝ F) a
  rw [h0] at nat
  refine TensorProduct.ext' fun u β ↦ ?_
  have key := ConcreteCategory.congr_hom nat
    (baseChangeOrientationModuleLocalHomologyEquiv k F u ⊗ₜ β)
  simpa [orientationLineCross_tmul] using key.symm

/-- **Naturality of the cross product with the orientation line in `Y`.** For a continuous map
`g : Y → Y'` with `g ⁻¹' {y'} ⊆ {y}`, the map of local homology induced by `id × g` after the
cross product at `y` is the cross product at `y'` after the map of local homology induced by `g`
on the second factor. -/
theorem localHomologyMap_comp_orientationLineCross {Y' : Type w} [TopologicalSpace Y']
    (g : C(Y, Y')) {y : Y} {y' : Y'} (hg : g ⁻¹' {y'} ⊆ {y}) (a : ℕ) :
    (localHomologyMap (ModuleCat.of k k) ((ContinuousMap.id F).prodMap g)
        (Set.preimage_prodMap_singleton_subset (x := (0 : F)) (fun _ h ↦ h) hg)
        (finrank ℝ F + a)).hom ∘ₗ orientationLineCross k F y a =
      orientationLineCross k F y' a ∘ₗ
        (localHomologyMap (ModuleCat.of k k) g hg a).hom.lTensor _ := by
  have hj : (ContinuousMap.id F).prodMap g =
      (ContinuousMap.ofClass
        ((ContinuousLinearEquiv.refl ℝ F : F ≃L[ℝ] F) : F →L[ℝ] F)).prodMap g :=
    ContinuousMap.ext fun _ ↦ rfl
  refine (congrArg (fun f ↦ f.hom ∘ₗ orientationLineCross k F y a)
    (localHomologyMap_congr (ModuleCat.of k k) hj
      (Set.preimage_prodMap_singleton_subset (x := (0 : F)) (fun _ h ↦ h) hg)
      (finrank ℝ F + a))).trans ?_
  simpa [ContinuousLinearMap.det] using localHomologyMap_prodMap_comp_orientationLineCross k F
    (ContinuousLinearEquiv.refl ℝ F) g hg a

/-- **The cross product with the orientation line commutes with restriction to a subspace.** For
a subspace `U` of `Y` and a point `y ∈ U`, the maps of local homology induced by the inclusions
`U → Y` and `F × U → F × Y` carry the cross product at `y` in `U` to the cross product at `y` in
`Y`. When `Y` is `T₁` and `U` is a neighbourhood of `y`, both maps are the excision isomorphisms
(`TauCeti.isIso_localHomologyMap_subtypeVal_of_mem_nhds` and
`TauCeti.isIso_localHomologyMap_singleton_of_isEmbedding`). -/
theorem localHomologyMap_subtypeVal_comp_orientationLineCross (U : Set Y) (y : U) (a : ℕ) :
    (localHomologyMap (ModuleCat.of k k) ((ContinuousMap.id F).prodMap (ContinuousMap.subtypeVal U))
        (ContinuousMap.preimage_id_prodMap_subtypeVal_singleton_subset U 0 y)
        (finrank ℝ F + a)).hom ∘ₗ orientationLineCross k F y a =
      orientationLineCross k F (y : Y) a ∘ₗ
        (localHomologyMap (ModuleCat.of k k) (ContinuousMap.subtypeVal U)
          (ContinuousMap.preimage_subtypeVal_singleton U y).subset a).hom.lTensor _ :=
  localHomologyMap_comp_orientationLineCross k F _ _ a

end SymplecticGeometry
