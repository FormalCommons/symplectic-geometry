/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePair
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.CrossAt
public import SymplecticGeometry.Data.Set.Prod
public import SymplecticGeometry.Topology.Category.TopPair
public import SymplecticGeometry.Topology.ContinuousMap.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cross.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalHomeomorph
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.DualLine
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.DualLine
public import TauCeti.Topology.Homeomorph.Action
public import TauCeti.Topology.IsLocalHomeomorph.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import SymplecticGeometry.AlgebraicTopology.Singular.RelativeMapCoefficients
import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.Projective
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Restriction
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.OrientationModule
import TauCeti.AlgebraicTopology.Cohomology.Local.Basic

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
(`SymplecticGeometry.localHomologyLinearCross`). This is the cross product of local homology at
points `SymplecticGeometry.localHomologyMulCrossAt` for the unit `k`, multiplied by the left
unitor, just as the cross product along sets with coefficients in `k`
(`SymplecticGeometry.localHomologyLinearCrossProd`) is `SymplecticGeometry.localHomologyMulCross`
for the same data; each of their laws is the general one, read for this multiplication.
Unfolded, it is the cross product of the pairs
`(F, F ∖ {0})` and `(Y, Y ∖ {y})` (`TopCat.singularHomologyCrossRelPair`), followed by the
multiplication of the coefficients `k ⊗ k → k` (the left unitor) and by the identification of
the subspace `(F ∖ {0}) × Y ∪ F × (Y ∖ {y})` of the product with the complement of `(0, y)`
(`TopPair.prodComplSingletonIso`;
`SymplecticGeometry.localHomologyLinearCross_eq_comp_singularHomologyMap_prodComplSingletonIso`).

When `Y` is `T₁`, the map is bijective (`SymplecticGeometry.bijective_orientationLineCross`), and
so is a linear equivalence (`SymplecticGeometry.orientationLineCrossEquiv`). More generally, the
cross product of local homology with coefficients in `k` at a point of a `T₁` space with a chart
to a finite-dimensional real normed space and at any point of a `T₁` space is bijective
(`SymplecticGeometry.bijective_localHomologyLinearCross`). It is the case `T = {y}` of the
bijectivity of the cross product of local homology along `{x}` and any closed subset `T` of a
space (`SymplecticGeometry.bijective_localHomologyLinearCrossProd`), read through the restriction
from `(x, y)` to the equal set `{x} × {y}`. This rests on a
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

Below the chart dimension the local homology of the product along `{x} × T` vanishes:
`H_j(X × Y, X × Y ∖ {x} × T; k) = 0` for `j < dim E`
(`SymplecticGeometry.isZero_localHomology_singleton_prod_of_lt_finrank`). The local homology of
`X` at `x` is projective in every degree (`TauCeti.projective_singularHomology_complSingleton`),
and `{x}ᶜ` and `Tᶜ` are open, so the Künneth map of the pairs
(`TopCat.singularHomologyKunnethRelPair`) is an isomorphism
(`TopCat.isIso_singularHomologyKunnethRelPair_of_projective_left`); in degree `j` each of its
summands has a factor `Hₚ(X, X ∖ {x}; k)` with `p < dim E`, which is zero
(`TauCeti.isZero_singularHomology_complSingleton_of_ne`).

The map is natural in `Y`: for a continuous map `g : Y → Y'` with `g ⁻¹' {y'} ⊆ {y}`, the map of
local homology induced by `id × g` after the cross product at `y` is the cross product at `y'`
after the map induced by `g` (`SymplecticGeometry.localHomologyMap_comp_orientationLineCross`).
For the inclusion of a subspace `U` of `Y` containing `y`, this says that the cross product
commutes with the maps of local homology induced by the inclusions `U → Y` and `F × U → F × Y`
(`SymplecticGeometry.localHomologyMap_subtypeVal_comp_orientationLineCross`); when `Y` is `T₁`
and `U` is a neighbourhood of `y`, these maps are the excision isomorphisms
(`TauCeti.isIso_localHomologyMap_subtypeVal_of_mem_nhds` for `U → Y`, and
`TauCeti.isIso_localHomologyMap_singleton_of_isEmbedding` for `F × U → F × Y`).
For an open `U`, the inverses of these excision isomorphisms commute with the cross product too
(`SymplecticGeometry.localHomologyIsoOfIsOpenEmbedding_inv_orientationLineCross`), and the
naturality holds through a change of degree
(`SymplecticGeometry.eqToHom_localHomologyMap_prodMap_orientationLineCross`). For a local
homeomorphism `π : Y → Y'`, the local homology isomorphism of `id × π` carries the cross product
at `y` to the cross product at `π y` after the local homology isomorphism of `π`
(`SymplecticGeometry.localHomologyIsoOfIsLocalHomeomorph_prodMap_orientationLineCross`): on an
open neighbourhood of `y` where `π` is an open embedding, both are maps of local homology.

The cross product with orientation lines is associative
(`SymplecticGeometry.orientationLineCross_assoc`). Let `F₁` and `F₂` be finite-dimensional real
normed spaces. Take the cross product with the orientation line of `F₁ × F₂` of `u₁ × u₂`
(`TauCeti.baseChangeOrientationModuleCrossEquiv`) and `β`, and carry it along
`(F₁ × F₂) × Y ≃ₜ F₁ × (F₂ × Y)`: this gives the cross product with the orientation line of `F₁`
of `u₁` and of the cross product with that of `F₂` of `u₂` and `β`, with no sign. The proof rests
on two facts. First, the cross product of local homology at points is associative
(`SymplecticGeometry.localHomologyLinearCross_assoc`). Like the integral
`SymplecticGeometry.localHomologyCrossAt_assoc`, it is derived from
`SymplecticGeometry.localHomologyMulCrossAt_assoc`, since the cross product with coefficients in
`k` is the cross product at points for the unit `k` with the left unitor as its multiplication
(`SymplecticGeometry.localHomologyLinearCross_def`). Second, at two
origins the cross product of local homology is Tau Ceti's
`TauCeti.singularHomologyComplZeroPairCross`
followed by that multiplication
(`SymplecticGeometry.localHomologyLinearCross_zero_comp_eqToHom`), and this is how Tau Ceti
describes `u₁ × u₂`, in
`TauCeti.baseChangeOrientationModuleLocalHomologyEquiv_baseChangeOrientationModuleCrossEquiv_tmul`.

## Main definitions

* `SymplecticGeometry.localHomologyLinearCrossProd`: the cross product of local homology along sets
  `S ⊆ X` and `T ⊆ Y`, with coefficients in `k`, `Hₚ(X, X ∖ S; k) ⊗ H_q(Y, Y ∖ T; k) ⟶
  H_(p+q)(X × Y, X × Y ∖ S × T; k)`, the analogue with coefficients in `k` of Tau Ceti's integral
  `TauCeti.localHomologyCross`, defined as `SymplecticGeometry.localHomologyMulCross` for the unit
  `k` and the left unitor; it is natural in maps of both factors
  (`SymplecticGeometry.localHomologyMap_tensorHom_localHomologyMap_localHomologyLinearCrossProd`)
  and commutes with restriction to smaller sets
  (`SymplecticGeometry.localHomologyLinearCrossProd_comp_localHomologyRestriction`), both derived
  from the naturality of `SymplecticGeometry.localHomologyMulCross`. Changing the degree of its
  first factor commutes with it (`SymplecticGeometry.eqToHom_localHomologyLinearCrossProd_tmul`).
  It is the cross product of the pairs `(X, X ∖ S)` and `(Y, Y ∖ T)` followed by
  `SymplecticGeometry.singularHomologyProdComplIso`
  (`SymplecticGeometry.localHomologyLinearCrossProd_eq_comp_singularHomologyProdComplIso`).
* `SymplecticGeometry.singularHomologyProdComplIso`: the homology of the product pair
  `(X × Y, (X ∖ S) × Y ∪ X × (Y ∖ T))` with coefficients `k ⊗ k` is local homology along `S × T`
  with coefficients `k`, through `TopPair.prodComplIso` and the left unitor `k ⊗ k ≅ k`.
* `SymplecticGeometry.localHomologyLinearCross`: the cross product of local homology at points,
  with coefficients in `k`, `Hₚ(X, X ∖ {x}; k) ⊗ H_q(Y, Y ∖ {y}; k) ⟶
  H_(p+q)(X × Y, X × Y ∖ {(x, y)}; k)`, defined as `SymplecticGeometry.localHomologyMulCrossAt` for
  the unit `k` and the left unitor; restricted to `{x} × {y}`, it is the cross product along
  `{x}` and `{y}`
  (`SymplecticGeometry.localHomologyLinearCross_comp_localHomologyRestriction`), it is natural
  in maps of both factors
  (`SymplecticGeometry.localHomologyMap_tensorHom_localHomologyMap_localHomologyLinearCross`), and
  it is associative (`SymplecticGeometry.localHomologyLinearCross_assoc`). The cross product
  with the class of a point on the right is the map induced by the inclusion `x' ↦ (x', y)`
  (`SymplecticGeometry.localHomologyLinearCross_tmul_localHomologyPointClass`), and on the left,
  after `eqToHom` from degree `0 + q` to `q`, the map induced by `y' ↦ (x, y')`
  (`SymplecticGeometry.eqToHom_localHomologyLinearCross_localHomologyPointClass_tmul`); both are
  the laws of `SymplecticGeometry.localHomologyMulCrossAt` for a unit. The law on the left holds
  as well for a class in a degree that is zero only propositionally
  (`eqToHom_localHomologyLinearCross_tmul_of_eqToHom_eq_localHomologyPointClass`). Changing the
  degree of the first factor commutes with the cross product at points
  (`SymplecticGeometry.eqToHom_localHomologyLinearCross_tmul`).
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
      ⇑((TensorProduct.lid k _).symm.trans (e.rTensor
        ((TopPair.ofSubset B).singularHomology (C := ModuleCat.{w} k) (𝟙_ _) q))) := by
    funext y
    simp [e]
  rw [hmk] at hcomp
  exact (Function.Bijective.of_comp_iff _ (LinearEquiv.bijective _)).1 hcomp

end Bijective

section Cross

variable (k : Type w) [CommRing k] {X Y X' Y' : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace X'] [TopologicalSpace Y']

/-- **The cross product of local homology along sets, with coefficients in `k`**,
`Hₚ(X, X ∖ S; k) ⊗ H_q(Y, Y ∖ T; k) ⟶ H_(p+q)(X × Y, X × Y ∖ S × T; k)`: the cross product of
local homology along `S` and `T` (`SymplecticGeometry.localHomologyMulCross`) for the unit `k`,
whose coefficients are multiplied by the left unitor `k ⊗ k ≅ k`. -/
def localHomologyLinearCrossProd (S : Set X) (T : Set Y) (p q : ℕ) :
    localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) S p ⊗
        localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) T q ⟶
      localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) (S ×ˢ T) (p + q) :=
  localHomologyMulCross (λ_ (𝟙_ (ModuleCat.{w} k))).hom S T p q (p + q) rfl

/-- The cross product of local homology along sets with coefficients in `k` is the cross product
of local homology along sets for the unit `k`, multiplied by the left unitor. -/
theorem localHomologyLinearCrossProd_def (S : Set X) (T : Set Y) (p q : ℕ) :
    localHomologyLinearCrossProd k S T p q =
      localHomologyMulCross (λ_ (𝟙_ (ModuleCat.{w} k))).hom S T p q (p + q) rfl :=
  (rfl)

/-- **The homology of the product pair with coefficients `k ⊗ k` is local homology along
`S × T`**, `Hₙ(X × Y, (X ∖ S) × Y ∪ X × (Y ∖ T); k ⊗ k) ≅ Hₙ(X × Y, X × Y ∖ S × T; k)`: the
identification of the pairs (`TopPair.prodComplIso`), followed by the change of coefficients along
the left unitor `k ⊗ k ≅ k`. -/
def singularHomologyProdComplIso (S : Set X) (T : Set Y) (n : ℕ) :
    (TopPair.ofSubset (CartesianMonoidalCategory.fst (TopCat.of X) (TopCat.of Y) ⁻¹'
        (Sᶜ : Set (TopCat.of X)) ∪
        CartesianMonoidalCategory.snd (TopCat.of X) (TopCat.of Y) ⁻¹'
          (Tᶜ : Set (TopCat.of Y)))).singularHomology
        (𝟙_ (ModuleCat.{w} k) ⊗ 𝟙_ (ModuleCat.{w} k)) n ≅
      localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) (S ×ˢ T) n :=
  TopPair.singularHomologyMapIso _ (TopPair.prodComplIso S T) n ≪≫
    TopPair.singularHomologyCoefficientIso (λ_ (𝟙_ (ModuleCat.{w} k))) _ n

/-- The isomorphism `SymplecticGeometry.singularHomologyProdComplIso` is the map induced by
`TopCat.tensorObjIsoProd X Y` on the pairs, followed by the change of coefficients along the left
unitor `k ⊗ k ⟶ k`. -/
theorem singularHomologyProdComplIso_hom (S : Set X) (T : Set Y) (n : ℕ) :
    (singularHomologyProdComplIso k S T n).hom =
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.tensorObjIsoProd X Y).hom
          (TopCat.mapsTo_preimage_fst_compl_union_preimage_snd_compl_prod S T)) _ n ≫
        TopPair.singularHomologyCoefficientMap (λ_ (𝟙_ (ModuleCat.{w} k))).hom _ n := by
  rw [singularHomologyProdComplIso, Iso.trans_hom, TopPair.singularHomologyMapIso_hom,
    TopPair.singularHomologyCoefficientIso_hom, TopPair.prodComplIso_hom]

/-- The cross product of local homology along sets with coefficients in `k` is the cross product
of the pairs `(X, X ∖ S)` and `(Y, Y ∖ T)`, followed by the isomorphism
`SymplecticGeometry.singularHomologyProdComplIso` onto local homology along `S × T`. -/
theorem localHomologyLinearCrossProd_eq_comp_singularHomologyProdComplIso (S : Set X)
    (T : Set Y) (p q : ℕ) :
    localHomologyLinearCrossProd k S T p q =
      TopCat.singularHomologyCrossRelPair (TopCat.of X) (TopCat.of Y) Sᶜ Tᶜ
          (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k)) p q (p + q) rfl ≫
        (singularHomologyProdComplIso k S T (p + q)).hom := by
  rw [localHomologyLinearCrossProd_def, localHomologyMulCross_def,
    singularHomologyProdComplIso_hom]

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
  -- The coefficients of `localHomologyMap` are written `ModuleCat.of k k`, those of the cross
  -- product `𝟙_ (ModuleCat k)`: the same module, so `exact` closes it where `rw` does not.
  exact localHomologyMap_tensorHom_localHomologyMap_localHomologyMulCross _ f g hf hg p q _ rfl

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
        localHomologyLinearCrossProd k S' T' p q :=
  localHomologyMulCross_comp_localHomologyRestriction _ hS hT p q _ rfl

/-- **The cross product of local homology along sets commutes with a change of degree in the
first factor**: for `p = p'`, carrying `a × b` from degree `p + q` to degree `p' + q` gives the
cross product of `a`, carried from degree `p` to degree `p'`, with `b`. -/
theorem eqToHom_localHomologyLinearCrossProd_tmul (S : Set X) (T : Set Y) {p p' : ℕ} (q : ℕ)
    (h : p = p') (a : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) S p)
    (b : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) T q) :
    (eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) (S ×ˢ T))
        (congrArg (· + q) h))).hom ((localHomologyLinearCrossProd k S T p q).hom (a ⊗ₜ b)) =
      (localHomologyLinearCrossProd k S T p' q).hom
        ((eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) S) h)).hom a ⊗ₜ
          b) := by
  subst h
  simp

/-- **The cross product of local homology with coefficients in a commutative ring `k`**,
`Hₚ(X, X ∖ {x}; k) ⊗ H_q(Y, Y ∖ {y}; k) ⟶ H_(p+q)(X × Y, X × Y ∖ {(x, y)}; k)`: the cross product
of local homology at points (`SymplecticGeometry.localHomologyMulCrossAt`) for the unit `k`,
whose coefficients are multiplied by the left unitor `k ⊗ k ≅ k`. -/
def localHomologyLinearCross (x : X) (y : Y) (p q : ℕ) :
    localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({x} : Set X) p ⊗
        localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({y} : Set Y) q ⟶
      localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({(x, y)} : Set (X × Y)) (p + q) :=
  localHomologyMulCrossAt (λ_ (𝟙_ (ModuleCat.{w} k))).hom x y p q (p + q) rfl

/-- The cross product of local homology at points with coefficients in `k` is the cross product
of local homology at points for the unit `k`, multiplied by the left unitor. -/
theorem localHomologyLinearCross_def (x : X) (y : Y) (p q : ℕ) :
    localHomologyLinearCross k x y p q =
      localHomologyMulCrossAt (λ_ (𝟙_ (ModuleCat.{w} k))).hom x y p q (p + q) rfl :=
  (rfl)

/-- **The cross product of local homology at points commutes with a change of degree in the first
factor**: for `p = p'`, carrying `a × b` from degree `p + q` to degree `p' + q` gives the cross
product of `a`, carried from degree `p` to degree `p'`, with `b`. -/
theorem eqToHom_localHomologyLinearCross_tmul (x : X) (y : Y) {p p' : ℕ} (q : ℕ) (h : p = p')
    (a : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({x} : Set X) p)
    (b : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({y} : Set Y) q) :
    (eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k)
        ({(x, y)} : Set (X × Y))) (congrArg (· + q) h))).hom
        ((localHomologyLinearCross k x y p q).hom (a ⊗ₜ b)) =
      (localHomologyLinearCross k x y p' q).hom
        ((eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k)
          ({x} : Set X)) h)).hom a ⊗ₜ b) := by
  subst h
  simp

/-- **The cross product with the class of a point, with coefficients in `k`.** For points `x` of
`X` and `y` of `Y` and a class `a` of `Hₚ(X, X ∖ {x}; k)`, the cross product of `a` with the class
of `y` in `H₀(Y, Y ∖ {y}; k)` is the image of `a` under the inclusion `X → X × Y`,
`x' ↦ (x', y)`. -/
theorem localHomologyLinearCross_tmul_localHomologyPointClass (x : X) (y : Y) (p : ℕ)
    (a : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({x} : Set X) p) :
    (localHomologyLinearCross k x y p 0).hom
        (a ⊗ₜ localHomologyPointClass (ModuleCat.of k k) ({y} : Set Y) y 1) =
      localHomologyMap (ModuleCat.of k k) ((ContinuousMap.id X).prodMk (ContinuousMap.const X y))
        (fun _ h ↦ congrArg Prod.fst (Set.mem_singleton_iff.1 h)) p a := by
  -- The multiplication `k ⊗ k → k` (the left unitor) has the unit `𝟙`: `𝟙_` is a monoid object.
  have h := ConcreteCategory.congr_hom (whiskerLeft_localHomologyPointClass_localHomologyMulCrossAt
    (λ_ (𝟙_ (ModuleCat.{w} k))).hom (𝟙 _) (MonObj.mul_one _) x y p) a
  rw [Category.id_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply] at h
  rw [localHomologyLinearCross_def]
  -- `h` is stated in degree `p`, the goal in degree `p + 0`, which reduces to `p`.
  exact h

/-- **The cross product with the class of a point on the left, with coefficients in `k`.** For
points `x` of `X` and `y` of `Y` and a class `b` of `H_q(Y, Y ∖ {y}; k)`, the cross product of
the class of `x` in `H₀(X, X ∖ {x}; k)` with `b`, carried from degree `0 + q` to degree `q` by
`eqToHom`, is the image of `b` under the inclusion `Y → X × Y`, `y' ↦ (x, y')`. -/
theorem eqToHom_localHomologyLinearCross_localHomologyPointClass_tmul (x : X) (y : Y) (q : ℕ)
    (b : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({y} : Set Y) q) :
    (eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k)
        ({(x, y)} : Set (X × Y))) (zero_add q))).hom
      ((localHomologyLinearCross k x y 0 q).hom
        (localHomologyPointClass (ModuleCat.of k k) ({x} : Set X) x 1 ⊗ₜ b)) =
      localHomologyMap (ModuleCat.of k k) ((ContinuousMap.const Y x).prodMk (ContinuousMap.id Y))
        (fun _ h ↦ congrArg Prod.snd (Set.mem_singleton_iff.1 h)) q b := by
  -- The multiplication `k ⊗ k → k` is commutative and has the unit `𝟙`.
  have h := ConcreteCategory.congr_hom (localHomologyPointClass_whiskerRight_localHomologyMulCrossAt
    (λ_ (𝟙_ (ModuleCat.{w} k))).hom (𝟙 _) (IsCommMonObj.mul_comm _) (MonObj.mul_one _) x y q) b
  rw [localHomologyMulCrossAt_eq_comp_eqToHom, Category.id_comp, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply] at h
  rw [localHomologyLinearCross_def]
  exact h

/-- **The cross product with a class of a point, in a degree that is zero.** Let `p = 0`, and let
`u` be a class of `Hₚ(X, X ∖ {x}; k)` that, carried to degree `0` by `eqToHom`, is the class of
`x` with coefficient `1`. Then for a class `b` of `H_q(Y, Y ∖ {y}; k)`, the cross product of `u`
with `b`, carried from degree `p + q` to degree `q`, is the image of `b` under the inclusion
`Y → X × Y`, `y' ↦ (x, y')`. This is
`SymplecticGeometry.eqToHom_localHomologyLinearCross_localHomologyPointClass_tmul` for a degree
`p` that is zero only propositionally, such as `finrank ℝ F` for a space `F` of dimension zero. -/
theorem eqToHom_localHomologyLinearCross_tmul_of_eqToHom_eq_localHomologyPointClass (x : X)
    (y : Y) {p q : ℕ} (hp : p = 0) (h : p + q = q)
    (u : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({x} : Set X) p)
    (hu : (eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k)
        ({x} : Set X)) hp)).hom u = localHomologyPointClass (ModuleCat.of k k) ({x} : Set X) x 1)
    (b : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({y} : Set Y) q) :
    (eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k)
        ({(x, y)} : Set (X × Y))) h)).hom ((localHomologyLinearCross k x y p q).hom (u ⊗ₜ b)) =
      localHomologyMap (ModuleCat.of k k) ((ContinuousMap.const Y x).prodMk (ContinuousMap.id Y))
        (fun _ h ↦ congrArg Prod.snd (Set.mem_singleton_iff.1 h)) q b := by
  subst hp
  rw [eqToHom_refl, ModuleCat.id_apply] at hu
  subst hu
  exact eqToHom_localHomologyLinearCross_localHomologyPointClass_tmul k x y q b

/-- At two points, the cross product of local homology along the sets `{x}` and `{y}` is the cross
product of local homology at `x` and `y`, followed by the restriction from `(x, y)` to
`{x} × {y}`. -/
theorem localHomologyLinearCross_comp_localHomologyRestriction (x : X) (y : Y) (p q : ℕ) :
    localHomologyLinearCross k x y p q ≫
        localHomologyRestriction (ModuleCat.of k k) Set.singleton_prod_singleton.subset (p + q) =
      localHomologyLinearCrossProd k {x} {y} p q :=
  -- The coefficients of `localHomologyRestriction` are written `ModuleCat.of k k`, those of the
  -- cross product `𝟙_ (ModuleCat k)`: the same module, so the term closes it where `rw` does not.
  localHomologyMulCrossAt_comp_localHomologyRestriction _ x y p q _ rfl

/-- The cross product of local homology at points is the cross product of the pairs
`(X, X ∖ {x})` and `(Y, Y ∖ {y})` with coefficients in `k`
(`TopCat.singularHomologyCrossRelPairLinear`), followed by the identification of the product of
the pairs with `(X × Y, X × Y ∖ {(x, y)})`. -/
theorem localHomologyLinearCross_eq_comp_singularHomologyMap_prodComplSingletonIso (x : X) (y : Y)
    (p q : ℕ) :
    localHomologyLinearCross k x y p q =
      TopCat.singularHomologyCrossRelPairLinear k (TopCat.of X) (TopCat.of Y) {x}ᶜ {y}ᶜ p q _ rfl ≫
        TopPair.singularHomologyMap (TopPair.prodComplSingletonIso x y).hom _ _ := by
  rw [localHomologyLinearCross_def,
    localHomologyMulCrossAt_eq_comp_singularHomologyMap_prodComplSingletonIso,
    TopPair.singularHomologyMap_singularHomologyCoefficientMap,
    TopCat.singularHomologyCrossRelPairLinear_def, Category.assoc]
  -- the cross product at points is written with the coefficients `𝟙_ (ModuleCat k)`,
  -- `TopCat.singularHomologyCrossRelPairLinear` with `ModuleCat.of k k`: the same module by
  -- definition
  rfl

/-- **Naturality of the cross product of local homology** in maps `f : X → X'` and
`g : Y → Y'` with `f ⁻¹' {x'} ⊆ {x}` and `g ⁻¹' {y'} ⊆ {y}`: `f_* a × g_* b = (f × g)_* (a × b)`. -/
@[reassoc]
theorem localHomologyMap_tensorHom_localHomologyMap_localHomologyLinearCross (f : C(X, X'))
    (g : C(Y, Y')) {x : X} {x' : X'} {y : Y} {y' : Y'} (hf : f ⁻¹' {x'} ⊆ {x})
    (hg : g ⁻¹' {y'} ⊆ {y}) (p q : ℕ) :
    (localHomologyMap (ModuleCat.of k k) f hf p ⊗ₘ localHomologyMap (ModuleCat.of k k) g hg q) ≫
        localHomologyLinearCross k x' y' p q =
      localHomologyLinearCross k x y p q ≫ localHomologyMap (ModuleCat.of k k) (f.prodMap g)
        (Set.preimage_prodMap_singleton_subset hf hg) (p + q) :=
  localHomologyMap_tensorHom_localHomologyMap_localHomologyMulCrossAt _ f g hf hg p q _ rfl

/-- **The cross product of local homology along a point with a chart and a closed set is
bijective.** Let `x` be a point of a `T₁` space `X` with a chart to a finite-dimensional real
normed space `E`, and `T` a closed subset of a space `Y`. Then the cross product of local homology
along `{x}` and `T` with coefficients in `k`,
`H_(dim E)(X, X ∖ {x}; k) ⊗ Hₐ(Y, Y ∖ T; k) → H_(dim E + a)(X × Y, X × Y ∖ {x} × T; k)`, is
bijective. -/
theorem bijective_localHomologyLinearCrossProd {E : Type w} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [T1Space X] (φ : OpenPartialHomeomorph X E) {x : X}
    (hx : x ∈ φ.source) {T : Set Y} (hT : IsClosed T) (a : ℕ) :
    Function.Bijective (localHomologyLinearCrossProd k {x} T (finrank ℝ E) a).hom := by
  have hcross := bijective_singularHomologyCrossRelPair_complSingleton (k := k) φ hx
    (TopCat.of Y) hT.isOpen_compl rfl a _ rfl
  rw [localHomologyLinearCrossProd_eq_comp_singularHomologyProdComplIso, ModuleCat.hom_comp,
    LinearMap.coe_comp]
  exact ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance).comp hcross

/-- **Local homology along a point with a chart times a closed set vanishes below the chart
dimension.** Let `x` be a point of a `T₁` space `X` with a chart to a finite-dimensional real
normed space `E`, and `T` a closed subset of a space `Y`. Then the local homology
`H_j(X × Y, X × Y ∖ {x} × T; k)` is zero for every `j < dim E`. -/
theorem isZero_localHomology_singleton_prod_of_lt_finrank {E : Type w} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [T1Space X] (φ : OpenPartialHomeomorph X E) {x : X}
    (hx : x ∈ φ.source) {T : Set Y} (hT : IsClosed T) {j : ℕ} (hj : j < finrank ℝ E) :
    IsZero (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({x} ×ˢ T) j) := by
  let R := 𝟙_ (ModuleCat.{w} k)
  -- The local homology of `X` at `x` is projective in every degree.
  have (p : ℕ) :
      Projective ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of X))).singularHomology R p) :=
    projective_singularHomology_complSingleton R φ hx p
  have := TopCat.isIso_singularHomologyKunnethRelPair_of_projective_left (TopCat.of X)
    (TopCat.of Y) {x}ᶜ Tᶜ R R (by
      rw [(TopCat.isOpen_subtypeVal_preimage_preimage_fst_union
          isClosed_singleton.isOpen_compl).interior_eq,
        (TopCat.isOpen_subtypeVal_preimage_preimage_snd_union hT.isOpen_compl).interior_eq]
      exact Set.eq_univ_of_forall fun z ↦ z.property) j
  -- Every summand `Hₚ(X, X ∖ {x}; k) ⊗ H_q(Y, Y ∖ T; k)` with `p + q = j` has `p < dim E`.
  have hpair := (GradedObject.Monoidal.isZero_tensorObj_of_isZero_left _ _ fun p q h ↦
    isZero_singularHomology_complSingleton_of_ne R φ hx rfl (by omega)).of_iso
      (asIso
        (TopCat.singularHomologyKunnethRelPair (TopCat.of X) (TopCat.of Y) {x}ᶜ Tᶜ R R j)).symm
  -- Pass to the complement of `{x} × T`, and change coefficients along the unitor `k ⊗ k ≅ k`.
  exact hpair.of_iso (singularHomologyProdComplIso k {x} T j).symm

/-- **The cross product of local homology with coefficients in `k` is bijective** at a point `x`
of a `T₁` space `X` with a chart to a finite-dimensional real normed space `E` and at any point
`y` of a `T₁` space `Y`, from degrees `dim E` and `a` to degree `dim E + a`. -/
theorem bijective_localHomologyLinearCross {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [T1Space X] [T1Space Y] (φ : OpenPartialHomeomorph X E) {x : X}
    (hx : x ∈ φ.source) (y : Y) (a : ℕ) :
    Function.Bijective (localHomologyLinearCross k x y (finrank ℝ E) a).hom := by
  have h := bijective_localHomologyLinearCrossProd k φ hx (isClosed_singleton (x := y)) a
  -- Restricting from `(x, y)` to the equal set `{x} × {y}` is bijective.
  have hr := (ConcreteCategory.isIso_iff_bijective _).1 (Iso.isIso_hom
    (localHomologyRestrictionIso (ModuleCat.of k k)
      (Set.singleton_prod_singleton (a := x) (b := y)) (finrank ℝ E + a)))
  rw [localHomologyRestrictionIso_hom] at hr
  rw [← localHomologyLinearCross_comp_localHomologyRestriction, ModuleCat.hom_comp,
    LinearMap.coe_comp] at h
  exact (Function.Bijective.of_comp_iff' hr _).1 h

section Assoc

variable {Z : Type w} [TopologicalSpace Z]

/-- **Associativity of the cross product of local homology with coefficients in `k`.** For
`a ∈ Hₚ(X, X ∖ {x}; k)`, `b ∈ H_q(Y, Y ∖ {y}; k)` and `c ∈ H_r(Z, Z ∖ {z}; k)`, the class
`(a × b) × c`, read in degree `p + (q + r)` and mapped by the homeomorphism
`(X × Y) × Z ≃ₜ X × (Y × Z)`, is `a × (b × c)`. The factors keep their order, so no sign
enters. -/
@[reassoc, elementwise]
theorem localHomologyLinearCross_assoc (x : X) (y : Y) (z : Z) (p q r : ℕ) :
    (localHomologyLinearCross k x y p q ▷
        localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({z} : Set Z) r) ≫
      localHomologyLinearCross k (x, y) z (p + q) r ≫
        eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k)
          ({((x, y), z)} : Set ((X × Y) × Z))) (Nat.add_assoc p q r)) ≫
        localHomologyMap (ModuleCat.of k k) (Homeomorph.prodAssoc X Y Z).toContinuousMap
          (Homeomorph.preimage_singleton_subset_of_apply_eq (y := (x, y, z)) rfl) (p + (q + r)) =
      (α_ _ _ _).hom ≫
        (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({x} : Set X) p ◁
          localHomologyLinearCross k y z q r) ≫
        localHomologyLinearCross k x (y, z) p (q + r) := by
  -- The multiplication `k ⊗ k → k` (the left unitor) is associative: `𝟙_` is a monoid object.
  have h := localHomologyMulCrossAt_assoc (λ_ _).hom (MonObj.mul_assoc (𝟙_ (ModuleCat.{w} k)))
    x y z p q r (p + q) (q + r) (p + (q + r)) rfl rfl (Nat.add_assoc p q r) rfl
  rw [localHomologyMulCrossAt_eq_comp_eqToHom _ (x, y) z] at h
  simp only [localHomologyLinearCross_def]
  -- `h` writes the coefficients `𝟙_ (ModuleCat k)`, the goal `ModuleCat.of k k`: the same module
  -- by definition, so `exact` closes it where `simpa` does not.
  exact h

end Assoc

/-- **The cross product of local homology at the origins is Tau Ceti's.** For spaces `E` and `F`
with points `0`, the cross product of local homology at `0` and `0` with coefficients in `k`,
read in degree `N = m + n`, is Tau Ceti's cross product of local homology at the origin
(`TauCeti.singularHomologyComplZeroPairCross`) followed by the multiplication `k ⊗ k → k` of the
coefficients. -/
@[reassoc]
theorem localHomologyLinearCross_zero_comp_eqToHom {E F : Type w} [TopologicalSpace E] [Zero E]
    [TopologicalSpace F] [Zero F] (m n N : ℕ) (h : m + n = N) :
    localHomologyLinearCross k (0 : E) (0 : F) m n ≫
        eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k)
          ({((0 : E), (0 : F))} : Set (E × F))) h) =
      singularHomologyComplZeroPairCross E F (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k))
          m n N h ≫
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (E × F)))).singularHomologyCoefficientMap
          (λ_ (𝟙_ (ModuleCat.{w} k))).hom N := by
  subst h
  rw [eqToHom_refl, Category.comp_id,
    localHomologyLinearCross_eq_comp_singularHomologyMap_prodComplSingletonIso,
    TopCat.singularHomologyCrossRelPairLinear_def]
  simp only [singularHomologyComplZeroPairCross_def, ← Category.assoc,
    ← TopCat.singularHomologyCrossRelPair_def, TopPair.singularHomologyMapIso_hom]
  simp only [complZeroProdPairIso_hom_eq_ofSubsetMap, TopPair.prodComplSingletonIso_hom,
    Category.assoc, TopPair.singularHomologyMap_singularHomologyCoefficientMap]
  -- Tau Ceti's cross product is written with the coefficients `𝟙_ (ModuleCat k)`,
  -- `TopCat.singularHomologyCrossRelPairLinear` with `ModuleCat.of k k`: the same module by
  -- definition
  rfl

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
    (baseChangeOrientationModuleLocalHomologyEquiv k F).toLinearMap.rTensor _

/-- The cross product with the orientation line sends `u ⊗ β` to the cross product of the class
corresponding to `u` with `β`. -/
theorem orientationLineCross_tmul (y : Y) (a : ℕ) (u : k ⊗[ℤ] orientationModule F)
    (β : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({y} : Set Y) a) :
    orientationLineCross k F y a (u ⊗ₜ β) =
      localHomologyLinearCross k (0 : F) y (finrank ℝ F) a
        (baseChangeOrientationModuleLocalHomologyEquiv k F u ⊗ₜ β) :=
  (rfl)

/-- **The cross product with the orientation line through a change of degree.** For equal degrees
`a = a'`, changing the degree of the second factor from `a` to `a'` and then taking the cross
product at `y` is taking it first and then changing the degree from `dim F + a` to
`dim F + a'`. -/
theorem orientationLineCross_lTensor_eqToHom (y : Y) {a a' : ℕ} (q : a = a')
    (z : (k ⊗[ℤ] orientationModule F) ⊗[k]
      localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({y} : Set Y) a) :
    orientationLineCross k F y a'
        ((eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k)
          ({y} : Set Y)) q)).hom.lTensor _ z) =
      (eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k)
        ({((0 : F), y)} : Set (F × Y))) (congrArg (finrank ℝ F + ·) q))).hom
        (orientationLineCross k F y a z) := by
  subst q
  simp

/-- **The cross product with the orientation line is bijective**, for a `T₁` space `Y`, at every
point and in every degree. -/
theorem bijective_orientationLineCross [T1Space Y] (y : Y) (a : ℕ) :
    Function.Bijective (orientationLineCross k F y a) := by
  rw [orientationLineCross, LinearMap.coe_comp, ← LinearEquiv.coe_rTensor,
    LinearEquiv.coe_toLinearMap]
  exact (bijective_localHomologyLinearCross k (OpenPartialHomeomorph.refl F) (mem_univ 0) y a).comp
    ((baseChangeOrientationModuleLocalHomologyEquiv k F).rTensor _).bijective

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
        (ContinuousMap.preimage_id_prodMap_singleton_subset _ 0 hg)
        (finrank ℝ F + a)).hom ∘ₗ orientationLineCross k F y a =
      orientationLineCross k F y' a ∘ₗ
        (localHomologyMap (ModuleCat.of k k) g hg a).hom.lTensor _ := by
  have nat := localHomologyMap_tensorHom_localHomologyMap_localHomologyLinearCross k
    (ContinuousMap.id F) g (x := (0 : F)) (fun _ h ↦ h) hg (finrank ℝ F) a
  rw [localHomologyMap_eq_id (ModuleCat.of k k) (S := {(0 : F)}) rfl (fun _ h ↦ h)] at nat
  refine TensorProduct.ext' fun u β ↦ ?_
  have key := ConcreteCategory.congr_hom nat
    (baseChangeOrientationModuleLocalHomologyEquiv k F u ⊗ₜ β)
  simpa [orientationLineCross_tmul] using key.symm

/-- **The cross product with the orientation line commutes with restriction to a subspace.** For
a subspace `U` of `Y` and a point `y ∈ U`, the maps of local homology induced by the inclusions
`U → Y` and `F × U → F × Y` carry the cross product at `y` in `U` to the cross product at `y` in
`Y`. When `Y` is `T₁` and `U` is a neighbourhood of `y`, both maps are the excision isomorphisms
(`TauCeti.isIso_localHomologyMap_subtypeVal_of_mem_nhds` and
`TauCeti.isIso_localHomologyMap_singleton_of_isEmbedding`). -/
theorem localHomologyMap_subtypeVal_comp_orientationLineCross (U : Set Y) (y : U) (a : ℕ) :
    (localHomologyMap (ModuleCat.of k k) ((ContinuousMap.id F).prodMap (ContinuousMap.subtypeVal U))
        (ContinuousMap.preimage_id_prodMap_singleton_subset _ 0
          (ContinuousMap.preimage_subtypeVal_singleton U y).le)
        (finrank ℝ F + a)).hom ∘ₗ orientationLineCross k F y a =
      orientationLineCross k F (y : Y) a ∘ₗ
        (localHomologyMap (ModuleCat.of k k) (ContinuousMap.subtypeVal U)
          (ContinuousMap.preimage_subtypeVal_singleton U y).subset a).hom.lTensor _ :=
  localHomologyMap_comp_orientationLineCross k F _ _ a

/-- **Excision commutes with the cross product with the orientation line.** For an open set
`V` of a `T₁` space `Y` and a point `p ∈ V`, the inverse of excision along `F × V ⊆ F × Y` sends
the cross product `u × v` at `p` in `Y` to the cross product of `u` with the inverse of excision
along `V ⊆ Y` of `v`. -/
theorem localHomologyIsoOfIsOpenEmbedding_inv_orientationLineCross [T1Space Y] {V : Set Y}
    (hV : IsOpen V) (p : V) (a : ℕ) (u : k ⊗[ℤ] orientationModule F)
    (v : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({(p : Y)} : Set Y) a) :
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
        (IsOpenEmbedding.id.prodMap hV.isOpenEmbedding_subtypeVal) ((0 : F), p)
        (finrank ℝ F + a)).inv.hom (orientationLineCross k F (p : Y) a (u ⊗ₜ v)) =
      orientationLineCross k F p a
        (u ⊗ₜ (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
          hV.isOpenEmbedding_subtypeVal p a).inv.hom v) := by
  have h1 := LinearMap.congr_fun (localHomologyMap_subtypeVal_comp_orientationLineCross k F V p a)
    (u ⊗ₜ[k] (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
      hV.isOpenEmbedding_subtypeVal p a).inv.hom v)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul,
    ← localHomologyIsoOfIsOpenEmbedding_hom_subtypeVal _ hV.isOpenEmbedding_subtypeVal,
    Iso.inv_hom_id_apply] at h1
  have hj : (ContinuousMap.id F).prodMap (ContinuousMap.subtypeVal V) =
      ⟨_, (IsOpenEmbedding.id.prodMap hV.isOpenEmbedding_subtypeVal (X := F)).continuous⟩ :=
    ContinuousMap.ext fun _ ↦ rfl
  rw [← h1, localHomologyMap_congr _ hj,
    ← localHomologyIsoOfIsOpenEmbedding_hom _
      (IsOpenEmbedding.id.prodMap hV.isOpenEmbedding_subtypeVal),
    Iso.hom_inv_id_apply]

/-- **The cross product with the orientation line under a local homeomorphism.** For a local
homeomorphism `π : Y → Y'` and a point `y`, the local homology isomorphism of `id × π` at `(0, y)`
carries the cross product `u × c` at `y` to the cross product at `π y` of `u` with the local
homology isomorphism of `π` applied to `c`. -/
theorem localHomologyIsoOfIsLocalHomeomorph_prodMap_orientationLineCross [T1Space Y]
    {Y' : Type w} [TopologicalSpace Y'] [T1Space Y'] {π : Y → Y'}
    (hπ : IsLocalHomeomorph π) (y : Y) (a : ℕ) (u : k ⊗[ℤ] orientationModule F)
    (c : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({y} : Set Y) a) :
    (localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k)
        (IsLocalHomeomorph.prodMap (f := (id : F → F)) IsOpenEmbedding.id.isLocalHomeomorph hπ)
        ((0 : F), y) (finrank ℝ F + a)).hom
        (orientationLineCross k F y a (u ⊗ₜ c)) =
      orientationLineCross k F (π y) a
        (u ⊗ₜ (localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hπ y a).hom c) := by
  -- an open neighbourhood `U` of `y` on which `π` is an open embedding
  obtain ⟨g, hyg, rfl⟩ := hπ y
  set U := g.source
  have hU : IsOpen U := g.open_source
  have hgU : IsOpenEmbedding (g ∘ (Subtype.val : U → Y)) := g.isOpenEmbedding_restrict
  let gU : C(U, Y') := ⟨g ∘ Subtype.val, hgU.continuous⟩
  have hidU : IsOpenEmbedding (Prod.map (id : F → F) g ∘ Prod.map id (Subtype.val : U → Y)) :=
    IsOpenEmbedding.id.prodMap hgU
  -- write `c` as the image of a class on `U` under excision
  obtain ⟨c₀, rfl⟩ : ∃ c₀, (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
      hU.isOpenEmbedding_subtypeVal ⟨y, hyg⟩ a).hom c₀ = c :=
    ⟨(localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
      hU.isOpenEmbedding_subtypeVal ⟨y, hyg⟩ a).inv c, Iso.inv_hom_id_apply _ _⟩
  have hprod := IsLocalHomeomorph.prodMap (f := (id : F → F))
    IsOpenEmbedding.id.isLocalHomeomorph hπ
  -- on `U` and on `F × U`, the local homology isomorphisms are maps of local homology
  have hC := ConcreteCategory.congr_hom
    (congrArg Iso.hom (localHomologyIsoOfIsOpenEmbedding_trans_localHomologyIsoOfIsLocalHomeomorph
      (ModuleCat.of k k) hπ hU.isOpenEmbedding_subtypeVal hgU ⟨y, hyg⟩ a)) c₀
  have hP : (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
        (IsOpenEmbedding.id.prodMap hU.isOpenEmbedding_subtypeVal) ((0 : F), (⟨y, hyg⟩ : U))
        (finrank ℝ F + a)).hom ≫
        (localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hprod
          ((0 : F), y) (finrank ℝ F + a)).hom =
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k) hidU ((0 : F), (⟨y, hyg⟩ : U))
        (finrank ℝ F + a)).hom :=
    congrArg Iso.hom (localHomologyIsoOfIsOpenEmbedding_trans_localHomologyIsoOfIsLocalHomeomorph
      (ModuleCat.of k k) hprod (IsOpenEmbedding.id.prodMap hU.isOpenEmbedding_subtypeVal) hidU
      ((0 : F), (⟨y, hyg⟩ : U)) (finrank ℝ F + a))
  have hP2 := ConcreteCategory.congr_hom hP
    (orientationLineCross k F (⟨y, hyg⟩ : U) a (u ⊗ₜ[k] c₀))
  simp only [Iso.trans_hom, ConcreteCategory.comp_apply] at hC hP2
  -- the cross product commutes with excision onto `U` and with the map of `g` on `U`
  have hex := localHomologyIsoOfIsOpenEmbedding_inv_orientationLineCross k F hU ⟨y, hyg⟩ a u
    ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
      hU.isOpenEmbedding_subtypeVal ⟨y, hyg⟩ a).hom c₀)
  rw [Iso.hom_inv_id_apply] at hex
  have e2 : (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k) hidU ((0 : F), (⟨y, hyg⟩ : U))
      (finrank ℝ F + a)).hom =
      localHomologyMap (ModuleCat.of k k) ((ContinuousMap.id F).prodMap gU)
        (ContinuousMap.preimage_id_prodMap_singleton_subset _ 0
          (fun _ hz ↦ hgU.injective hz)) (finrank ℝ F + a) :=
    localHomologyIsoOfIsOpenEmbedding_hom_continuousMap _ ((ContinuousMap.id F).prodMap gU) hidU _ _
  have e3 : (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k) hgU (⟨y, hyg⟩ : U) a).hom =
      localHomologyMap (ModuleCat.of k k) gU (S := {(⟨y, hyg⟩ : U)}) (T := {g y})
        (fun _ hz ↦ hgU.injective hz) a :=
    localHomologyIsoOfIsOpenEmbedding_hom_continuousMap _ gU hgU _ _
  have hmap := LinearMap.congr_fun (localHomologyMap_comp_orientationLineCross k F gU
    (y := (⟨y, hyg⟩ : U)) (y' := g y) (fun _ hz ↦ hgU.injective hz) a) (u ⊗ₜ[k] c₀)
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul] at hmap
  rw [← e2, ← e3] at hmap
  rw [← Iso.inv_hom_id_apply (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
      (IsOpenEmbedding.id.prodMap hU.isOpenEmbedding_subtypeVal) ((0 : F), (⟨y, hyg⟩ : U))
      (finrank ℝ F + a)) (orientationLineCross k F y a _), hex, hP2, hmap, hC]

/-- **Naturality of the cross product with the orientation line, through changes of degree.**
For a continuous map `g : Y → Y'` with `g ⁻¹' {y'} ⊆ {y}`, the map of local homology of
`id × g : F × Y → F × Y'` in a degree `d` equal to `dim F + a` sends the cross product `u × β` at
`y` to the cross product at `y'` of `u` with the image of `β` under `g`. -/
theorem eqToHom_localHomologyMap_prodMap_orientationLineCross {Y' : Type w}
    [TopologicalSpace Y'] (g : C(Y, Y')) {y : Y} {y' : Y'} (hg : g ⁻¹' {y'} ⊆ {y}) (a d : ℕ)
    (q : finrank ℝ F + a = d) (u : k ⊗[ℤ] orientationModule F)
    (β : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({y} : Set Y) a) :
    (eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k)
        ({((0 : F), y')} : Set (F × Y'))) q.symm)).hom
      ((localHomologyMap (ModuleCat.of k k) ((ContinuousMap.id F).prodMap g)
          (ContinuousMap.preimage_id_prodMap_singleton_subset _ 0 hg) d).hom
        ((eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k)
            ({((0 : F), y)} : Set (F × Y))) q)).hom
          (orientationLineCross k F y a (u ⊗ₜ β)))) =
      orientationLineCross k F y' a (u ⊗ₜ (localHomologyMap (ModuleCat.of k k) g hg a).hom β) := by
  subst q
  simp only [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply]
  exact LinearMap.congr_fun (localHomologyMap_comp_orientationLineCross k F g hg a) (u ⊗ₜ[k] β)

/-- **Associativity of the cross product with orientation lines.** For finite-dimensional real
normed spaces `F₁` and `F₂`, `u₁ ∈ k ⊗ o_F₁`, `u₂ ∈ k ⊗ o_F₂` and `β ∈ Hₐ(Y, Y ∖ {y}; k)`, take
the cross product with the orientation line of `F₁ × F₂` of the element `u₁ × u₂` of
`k ⊗ o_(F₁ × F₂)` (`TauCeti.baseChangeOrientationModuleCrossEquiv`) and `β`, read it in degree
`dim F₁ + d` for a degree `d` equal to `dim F₂ + a`, and map it by the homeomorphism
`(F₁ × F₂) × Y ≃ₜ F₁ × (F₂ × Y)`. The result is the cross product with the orientation line of
`F₁` of `u₁` and of the cross product with that of `F₂` of `u₂` and `β`, read in degree `d`. The
factors stay in the order `F₁`, `F₂`, `Y`, so no sign enters. -/
theorem orientationLineCross_assoc (F₁ F₂ : Type w) [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [FiniteDimensional ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    (y : Y) (a d : ℕ) (hd : finrank ℝ F₂ + a = d)
    (e : finrank ℝ (F₁ × F₂) + a = finrank ℝ F₁ + d) (u₁ : k ⊗[ℤ] orientationModule F₁)
    (u₂ : k ⊗[ℤ] orientationModule F₂)
    (β : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({y} : Set Y) a) :
    (localHomologyMap (ModuleCat.of k k) (Homeomorph.prodAssoc F₁ F₂ Y).toContinuousMap
        (Homeomorph.preimage_singleton_subset_of_apply_eq (y := ((0 : F₁), ((0 : F₂), y))) rfl)
        (finrank ℝ F₁ + d)).hom
      ((eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k)
          ({(((0 : F₁), (0 : F₂)), y)} : Set ((F₁ × F₂) × Y))) e)).hom
        (orientationLineCross k (F₁ × F₂) y a
          (baseChangeOrientationModuleCrossEquiv k F₁ F₂ (u₁ ⊗ₜ u₂) ⊗ₜ β))) =
      orientationLineCross k F₁ ((0 : F₂), y) d
        (u₁ ⊗ₜ (eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k)
            ({((0 : F₂), y)} : Set (F₂ × Y))) hd)).hom
          (orientationLineCross k F₂ y a (u₂ ⊗ₜ β))) := by
  subst hd
  simp only [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply]
  -- The class of `u₁ × u₂` is the cross product of the classes of `u₁` and `u₂`, read in any
  -- degree `N = dim F₁ + dim F₂` (Tau Ceti's description of it, in degree `dim (F₁ × F₂)`).
  have key : ∀ (N : ℕ) (hN : finrank ℝ F₁ + finrank ℝ F₂ = N)
      (e : N + a = finrank ℝ F₁ + (finrank ℝ F₂ + a)),
      (eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k)
          ({(((0 : F₁), (0 : F₂)), y)} : Set ((F₁ × F₂) × Y))) e)).hom
        (localHomologyLinearCross k ((0 : F₁), (0 : F₂)) y N a
          ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (F₁ × F₂)))).singularHomologyCoefficientMap
            (λ_ (𝟙_ (ModuleCat.{w} k))).hom N
            (singularHomologyComplZeroPairCross F₁ F₂ (𝟙_ (ModuleCat.{w} k))
              (𝟙_ (ModuleCat.{w} k)) (finrank ℝ F₁) (finrank ℝ F₂) N hN
              (baseChangeOrientationModuleLocalHomologyEquiv k F₁ u₁ ⊗ₜ
                baseChangeOrientationModuleLocalHomologyEquiv k F₂ u₂)) ⊗ₜ β)) =
      (eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k)
          ({(((0 : F₁), (0 : F₂)), y)} : Set ((F₁ × F₂) × Y))) (Nat.add_assoc _ _ a))).hom
        (localHomologyLinearCross k ((0 : F₁), (0 : F₂)) y _ a
          (localHomologyLinearCross k (0 : F₁) (0 : F₂) _ _
            (baseChangeOrientationModuleLocalHomologyEquiv k F₁ u₁ ⊗ₜ
              baseChangeOrientationModuleLocalHomologyEquiv k F₂ u₂) ⊗ₜ β)) := by
    rintro _ rfl e
    rw [← ConcreteCategory.comp_apply (singularHomologyComplZeroPairCross F₁ F₂ _ _ _ _ _ _),
      ← localHomologyLinearCross_zero_comp_eqToHom, eqToHom_refl, Category.comp_id]
  rw [orientationLineCross_tmul, orientationLineCross_tmul, orientationLineCross_tmul,
    baseChangeOrientationModuleLocalHomologyEquiv_baseChangeOrientationModuleCrossEquiv_tmul]
  have h := localHomologyLinearCross_assoc_apply k (0 : F₁) (0 : F₂) y _ _ a
    ((baseChangeOrientationModuleLocalHomologyEquiv k F₁ u₁ ⊗ₜ
      baseChangeOrientationModuleLocalHomologyEquiv k F₂ u₂) ⊗ₜ β)
  rw [ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.associator_hom_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply] at h
  exact (congrArg _ (key _ finrank_prod.symm (by rw [finrank_prod, Nat.add_assoc]))).trans h

end SymplecticGeometry
