/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.AffineSingularChain
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.RelativeStaircase
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Product.PolyhedronPair
public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePair
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.AffineShuffle
import TauCeti.Algebra.Homology.ModuleCat.Tensor

/-!
# The shuffle map of pairs on relative affine chains

Let `K` and `K'` be abstract simplicial complexes on linearly ordered types whose ordered product
has finitely many faces, let `L ≤ M` be families of faces of `K` and `L' ≤ M'` families of faces
of `K'`, each closed under nonempty subsets, and let `k` be a commutative ring. Write `|M|` for
the polyhedron of `M` in `|K|`, and `A ⊆ |M|`, `B ⊆ |M'|` for the polyhedra of `L` and `L'` read
in `|M|` and `|M'|`.

The relative affine chain map `TauCeti.relativeAffineSingularChainMap` sends a relative ordered
chain of `(M, L)` to a relative singular chain of the pair of polyhedra `(|M|, |L|)`; moved along
`TopPair.ofSubsetPreimageValIso`, it is a relative singular chain of `(|M|, A)`. The shuffle map
of the pairs `TopCat.shufflePair` sends two such chains to a relative chain of
`(|M| × |M'|, A × |M'| ∪ |M| × B)`, and
`AbstractSimplicialComplex.orderedProdLexPolyhedronPairIso` identifies that pair with the pair of
polyhedra of the staircase product, with lower part
`L.orderedProdLex M' ⊔ M.orderedProdLex L'`. With the unitor `k ⊗ k ≅ k` on coefficients, the
result is the relative affine chain of the relative staircase product
`TauCeti.OrderedSimplicialChain.relativeStaircaseProd` of the two relative chains
(`TauCeti.OrderedSimplicialChain.shufflePair_relativeAffineSingularChainMap`). This is the
relative form of `TauCeti.OrderedSimplicialChain.singularCrossProduct_affineSingularChainLinearMap`.

The proof passes to chains of the spaces through the quotient maps: on classes of supported
chains, the relative affine chain map is the class of the affine chain in the polyhedron
(`TauCeti.relativeOrderedSimplicialChainComplexπ_comp_relativeAffineSingularChainMap_comp_inv`),
and `TopCat.singularChainComplexπOfSubset_tensorHom_singularChainComplexπOfSubset_shufflePair`
writes the shuffle map of the pairs as the shuffle map followed by the quotient map. The change of
coefficients along the unitor commutes with the quotient map
(`TopPair.singularChainComplexπOfSubset_coefficient_naturality`), which turns the shuffle map into
Tau Ceti's cross product `TauCeti.singularCrossProduct`. What remains is the absolute statement
for the polyhedra `|M|` and `|M'|`, which follows from that for `|K|` and `|K'|` by the naturality
of the cross product, `TauCeti.singularCrossProduct_naturality`, along the inclusions of the
polyhedra, since these inclusions are injective on chains.

## Main results

* `TauCeti.relativeOrderedSimplicialChainComplexπ_comp_relativeAffineSingularChainMap_comp_inv`:
  the relative affine chain map, moved to the pair `(|M|, A)`, on classes of supported chains.
* `TauCeti.OrderedSimplicialChain.shufflePair_relativeAffineSingularChainMap`: the shuffle map of
  the pairs carries the relative affine chains of `x` and `y` to the relative affine chain of
  their relative staircase product.

## References

* [S. Eilenberg and J. A. Zilber, *On products of complexes*][EilenbergZilber1953],
  Amer. J. Math. 75 (1953).
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 3.B (the relative cross product).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe u

namespace TauCeti

open _root_.AbstractSimplicialComplex OrderedSimplicialChain

variable {ι : Type u} [LinearOrder ι] {K : _root_.AbstractSimplicialComplex ι} {k : Type u}
  [CommRing k] {M L : PreAbstractSimplicialComplex ι}

/-- The relative affine chain map of `(M, L)`, moved along `TopPair.ofSubsetPreimageValIso` to the
pair of the polyhedron of `M` and the preimage of the polyhedron of `L`, sends the class of a chain
supported on `M` to the class of its affine chain in the polyhedron of `M`. -/
@[reassoc]
theorem relativeOrderedSimplicialChainComplexπ_comp_relativeAffineSingularChainMap_comp_inv
    (h : L ≤ M) :
    relativeOrderedSimplicialChainComplexπ k M L ≫ relativeAffineSingularChainMap k h ≫
        TopPair.singularChainComplexMap (TopPair.ofSubsetPreimageValIso
          (X := TopCat.of (Realization K)) (realizationPolyhedron_mono h)).inv
          (ModuleCat.of k k) =
      affineSingularChainMapOn K k M ≫ TopPair.singularChainComplexπOfSubset (ModuleCat.of k k)
        (Subtype.val ⁻¹' realizationPolyhedron K L :
          Set (TopCat.of (realizationPolyhedron K M))) := by
  rw [relativeOrderedSimplicialChainComplexπ_comp_relativeAffineSingularChainMap_assoc]
  have := TopPair.singularChainComplexπFst_pair_naturality (ModuleCat.of k k)
    (TopPair.ofSubsetPreimageValIso (X := TopCat.of (Realization K))
      (realizationPolyhedron_mono h)).inv
  rw [TopPair.ofSubsetPreimageValIso_inv_fst, CategoryTheory.Functor.map_id] at this
  simp only [CategoryTheory.Functor.map_id, Category.id_comp] at this
  -- `this` has the quotient maps written with `TopPair.singularChainComplexπFst`, which is
  -- `TopPair.singularChainComplexπ` and `TopPair.singularChainComplexπOfSubset` by definition
  exact congrArg (affineSingularChainMapOn K k M ≫ ·) this.symm

/-- The elementwise form of
`relativeOrderedSimplicialChainComplexπ_comp_relativeAffineSingularChainMap_comp_inv`, on the class
of a chain supported on `M`. -/
private theorem relativeAffineSingularChainMap_comp_inv_f_mk (h : L ≤ M) {p : ℕ}
    (x : supportedOn K k M p) :
    ((relativeAffineSingularChainMap k h ≫ TopPair.singularChainComplexMap
        (TopPair.ofSubsetPreimageValIso (X := TopCat.of (Realization K))
          (realizationPolyhedron_mono h)).inv (ModuleCat.of k k)).f p).hom
        (Submodule.Quotient.mk x) =
      ((TopPair.singularChainComplexπOfSubset (ModuleCat.of k k)
        (Subtype.val ⁻¹' realizationPolyhedron K L :
          Set (TopCat.of (realizationPolyhedron K M)))).f p).hom
        (((affineSingularChainMapOn K k M).f p).hom x) := by
  have := congrArg (fun φ ↦ (φ.f p).hom x)
    (relativeOrderedSimplicialChainComplexπ_comp_relativeAffineSingularChainMap_comp_inv (k := k) h)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    relativeOrderedSimplicialChainComplexπ_f_apply] at this
  exact this

/-- The elementwise form of
`relativeOrderedSimplicialChainComplexπ_comp_relativeAffineSingularChainMap`, on the class of a
chain supported on `M`. -/
private theorem relativeAffineSingularChainMap_f_quotientMk (h : L ≤ M) {p : ℕ}
    (x : supportedOn K k M p) :
    ((relativeAffineSingularChainMap k h).f p).hom (Submodule.Quotient.mk x) =
      (((realizationPolyhedronPair K h).singularChainComplexπ (ModuleCat.of k k)).f p).hom
        (((affineSingularChainMapOn K k M).f p).hom x) := by
  have := congrArg (fun φ ↦ (φ.f p).hom x)
    (relativeOrderedSimplicialChainComplexπ_comp_relativeAffineSingularChainMap (R := k) h)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    relativeOrderedSimplicialChainComplexπ_f_apply] at this
  exact this

/-- The inclusion of the polyhedron of `M` into `|K|` carries the affine chain in the polyhedron of
a chain supported on `M` to its affine chain in `|K|`. -/
private theorem singularChains_map_subtypeVal_affineSingularChainMapOn {p : ℕ}
    (x : supportedOn K k M p) :
    (((singularChains k).map (TopCat.ofHom (ContinuousMap.subtypeVal
        (realizationPolyhedron K M)))).f p).hom (((affineSingularChainMapOn K k M).f p).hom x) =
      affineSingularChainLinearMap K k p x := by
  rw [affineSingularChainMapOn_f, ModuleCat.hom_ofHom]
  exact LinearMap.congr_fun (chainComplexMap_subtypeVal_comp_affineSingularChainLinearMapIn _) x

end TauCeti

namespace TauCeti.OrderedSimplicialChain

open _root_.AbstractSimplicialComplex TensorProduct
open _root_.PreAbstractSimplicialComplex (orderedProdLex_sup_orderedProdLex_le)

variable {α β : Type u} [LinearOrder α] [LinearOrder β] {K : _root_.AbstractSimplicialComplex α}
  {K' : _root_.AbstractSimplicialComplex β} {p q : ℕ} {k : Type u} [CommRing k]
  {M L : PreAbstractSimplicialComplex α} {M' L' : PreAbstractSimplicialComplex β}

/-- On ambient spaces, `orderedProdLexPolyhedronPairIso`, followed by the inclusion of the
polyhedron of the staircase product, is the product of the inclusions of the polyhedra followed by
`orderedProdLexRealizationTensorHom`. -/
private theorem orderedProdLexPolyhedronPairIso_hom_fst_comp_subtypeVal
    (hprod : (K.orderedProd K').faces.Finite) (h : L ≤ M) (h' : L' ≤ M') :
    TopPair.Hom.fst (K.orderedProdLexPolyhedronPairIso K' hprod h h').hom ≫
        TopCat.ofHom (ContinuousMap.subtypeVal _) =
      (TopCat.ofHom (ContinuousMap.subtypeVal (realizationPolyhedron K M)) ⊗ₘ
        TopCat.ofHom (ContinuousMap.subtypeVal (realizationPolyhedron K' M'))) ≫
        K.orderedProdLexRealizationTensorHom K' hprod := by
  refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom,
    ContinuousMap.subtypeVal_apply, coe_orderedProdLexPolyhedronPairIso_hom_fst_apply,
    orderedProdLexRealizationTensorHom_apply, TopCat.tensor_apply]
  simp only [ConcreteCategory.hom_ofHom, ContinuousMap.subtypeVal_apply]

/-- The **cross product of affine chains in polyhedra**: the cross product of the affine chains in
the polyhedra of `M` and `M'` of chains `x` and `y` supported on `M` and `M'`, carried to the
polyhedron of the staircase product by `orderedProdLexPolyhedronPairIso`, is the affine chain in
that polyhedron of their staircase product. -/
private theorem singularCrossProduct_affineSingularChainMapOn
    (hprod : (K.orderedProd K').faces.Finite) (h : L ≤ M) (h' : L' ≤ M')
    (x : supportedOn K k M p) (y : supportedOn K' k M' q) :
    ((singularCrossProduct k (TopCat.of (realizationPolyhedron K M))
          (TopCat.of (realizationPolyhedron K' M')) ≫
        (singularChains k).map
          (TopPair.Hom.fst (K.orderedProdLexPolyhedronPairIso K' hprod h h').hom)).f (p + q)).hom
      ((HomologicalComplex.ιTensorObj
          ((singularChains k).obj (TopCat.of (realizationPolyhedron K M)))
          ((singularChains k).obj (TopCat.of (realizationPolyhedron K' M'))) p q (p + q) rfl).hom
        (((affineSingularChainMapOn K k M).f p).hom x ⊗ₜ[k]
          ((affineSingularChainMapOn K' k M').f q).hom y)) =
    ((affineSingularChainMapOn (K.orderedProdLex K') k (M.orderedProdLex M')).f (p + q)).hom
      (staircaseProdOn k M M' x y) := by
  -- The inclusion of the polyhedron of the staircase product into its realization is injective
  -- on chains, and carries both sides to the absolute statement.
  have : Mono (TopCat.ofHom (ContinuousMap.subtypeVal
      (realizationPolyhedron (K.orderedProdLex K') (M.orderedProdLex M')))) :=
    (TopCat.mono_iff_injective _).mpr Subtype.val_injective
  refine (ModuleCat.mono_iff_injective (((singularChains k).map (TopCat.ofHom
    (ContinuousMap.subtypeVal _))).f (p + q))).mp inferInstance ?_
  rw [singularChains_map_subtypeVal_affineSingularChainMapOn, coe_staircaseProdOn_apply,
    ← singularCrossProduct_affineSingularChainLinearMap hprod,
    ← singularChains_map_subtypeVal_affineSingularChainMapOn,
    ← singularChains_map_subtypeVal_affineSingularChainMapOn]
  -- the chain modules of `singularChains k` are those of `affineSingularChainMapOn` only up to
  -- unfolding, so `rw` does not see the pure tensor
  erw [← HomologicalComplex.ι_tensorHom_apply ((singularChains k).map (TopCat.ofHom
    (ContinuousMap.subtypeVal (realizationPolyhedron K M)))) ((singularChains k).map (TopCat.ofHom
    (ContinuousMap.subtypeVal (realizationPolyhedron K' M'))))]
  have hmor : singularCrossProduct k (TopCat.of (realizationPolyhedron K M))
        (TopCat.of (realizationPolyhedron K' M')) ≫
        (singularChains k).map
          (TopPair.Hom.fst (K.orderedProdLexPolyhedronPairIso K' hprod h h').hom) ≫
        (singularChains k).map (TopCat.ofHom (ContinuousMap.subtypeVal _)) =
      ((singularChains k).map
          (TopCat.ofHom (ContinuousMap.subtypeVal (realizationPolyhedron K M))) ⊗ₘ
        (singularChains k).map (TopCat.ofHom (ContinuousMap.subtypeVal
          (realizationPolyhedron K' M')))) ≫
        singularCrossProduct k (TopCat.of (Realization K)) (TopCat.of (Realization K')) ≫
        (singularChains k).map (K.orderedProdLexRealizationTensorHom K' hprod) := by
    rw [← Functor.map_comp, orderedProdLexPolyhedronPairIso_hom_fst_comp_subtypeVal,
      Functor.map_comp, singularCrossProduct_naturality_assoc]
  have := congrArg (fun φ ↦ (φ.f (p + q)).hom ((HomologicalComplex.ιTensorObj
    ((singularChains k).obj (TopCat.of (realizationPolyhedron K M)))
    ((singularChains k).obj (TopCat.of (realizationPolyhedron K' M'))) p q (p + q) rfl).hom
    (((affineSingularChainMapOn K k M).f p).hom x ⊗ₜ[k]
      ((affineSingularChainMapOn K' k M').f q).hom y))) hmor
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at this
  exact this

/-- On the chains of the polyhedra of `M` and `M'`, the shuffle map of the pairs followed by the
unitor on coefficients and by `orderedProdLexPolyhedronPairIso` is the cross product, carried to
the polyhedron of the staircase product, followed by the quotient map of its pair. -/
private theorem singularChainComplexπOfSubset_tensorHom_shufflePair_comp
    (hprod : (K.orderedProd K').faces.Finite) (h : L ≤ M) (h' : L' ≤ M') :
    (TopPair.singularChainComplexπOfSubset (ModuleCat.of k k)
        (Subtype.val ⁻¹' realizationPolyhedron K L :
          Set (TopCat.of (realizationPolyhedron K M))) ⊗ₘ
      TopPair.singularChainComplexπOfSubset (ModuleCat.of k k)
        (Subtype.val ⁻¹' realizationPolyhedron K' L' :
          Set (TopCat.of (realizationPolyhedron K' M')))) ≫
      TopCat.shufflePair (TopCat.of (realizationPolyhedron K M))
          (TopCat.of (realizationPolyhedron K' M'))
          (Subtype.val ⁻¹' realizationPolyhedron K L) (Subtype.val ⁻¹' realizationPolyhedron K' L')
          (ModuleCat.of k k) (ModuleCat.of k k) ≫
        ((SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map (λ_ (𝟙_ (ModuleCat.{u} k))).hom).app
          (TopPair.toSSetPair.obj (TopPair.ofSubset _)) ≫
        TopPair.singularChainComplexMap (K.orderedProdLexPolyhedronPairIso K' hprod h h').hom
          (ModuleCat.of k k) =
      (singularCrossProduct k (TopCat.of (realizationPolyhedron K M))
          (TopCat.of (realizationPolyhedron K' M')) ≫
        (singularChains k).map
          (TopPair.Hom.fst (K.orderedProdLexPolyhedronPairIso K' hprod h h').hom)) ≫
        TopPair.singularChainComplexπFst (ModuleCat.of k k) _ := by
  rw [
    TopCat.singularChainComplexπOfSubset_tensorHom_singularChainComplexπOfSubset_shufflePair_assoc,
    ← TopPair.singularChainComplexπOfSubset_coefficient_naturality_assoc]
  refine (congrArg (_ ≫ _ ≫ ·) (TopPair.singularChainComplexπFst_pair_naturality
    (ModuleCat.of k k) (K.orderedProdLexPolyhedronPairIso K' hprod h h').hom).symm).trans ?_
  rw [singularCrossProduct_def]
  -- the two sides differ by associativity, and by `ModuleCat.of k k` against `𝟙_ (ModuleCat k)`
  -- and `(singularChains k).map` against `SSet.chainComplexMap`, which agree by unfolding
  exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm

/-- **The shuffle map of pairs on relative affine chains.** Let `x` be a relative ordered `p`-chain
of `(M, L)` and `y` a relative ordered `q`-chain of `(M', L')`, with `L ≤ M` and `L' ≤ M'`. Their
relative affine chains, moved along `TopPair.ofSubsetPreimageValIso` to the pairs of subsets
`(|M|, A)` and `(|M'|, B)`, for `A` and `B` the preimages of the polyhedra of `L` and `L'` in those
of `M` and `M'`, are sent by the shuffle map of the pairs `TopCat.shufflePair`, followed
by the unitor `k ⊗ k ≅ k` on coefficients and by `orderedProdLexPolyhedronPairIso`, to the relative
affine chain of the relative staircase product `relativeStaircaseProd k M L M' L' x y` in the pair
of polyhedra of the staircase product. This is the relative form of
`singularCrossProduct_affineSingularChainLinearMap`. -/
theorem shufflePair_relativeAffineSingularChainMap (hprod : (K.orderedProd K').faces.Finite)
    (h : L ≤ M) (h' : L' ≤ M') (x : RelativeOrderedSimplicialChain K k M L p)
    (y : RelativeOrderedSimplicialChain K' k M' L' q) :
    ((TopCat.shufflePair (TopCat.of (realizationPolyhedron K M))
          (TopCat.of (realizationPolyhedron K' M'))
          (Subtype.val ⁻¹' realizationPolyhedron K L) (Subtype.val ⁻¹' realizationPolyhedron K' L')
          (ModuleCat.of k k) (ModuleCat.of k k) ≫
        ((SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map (λ_ (𝟙_ (ModuleCat.{u} k))).hom).app
          (TopPair.toSSetPair.obj (TopPair.ofSubset _)) ≫
        TopPair.singularChainComplexMap (K.orderedProdLexPolyhedronPairIso K' hprod h h').hom
          (ModuleCat.of k k)).f (p + q)).hom
      ((HomologicalComplex.ιTensorObj
          ((TopPair.ofSubset (Subtype.val ⁻¹' realizationPolyhedron K L :
            Set (TopCat.of (realizationPolyhedron K M)))).singularChainComplex (ModuleCat.of k k))
          ((TopPair.ofSubset (Subtype.val ⁻¹' realizationPolyhedron K' L' :
            Set (TopCat.of (realizationPolyhedron K' M')))).singularChainComplex
              (ModuleCat.of k k)) p q (p + q) rfl).hom
        (((relativeAffineSingularChainMap k h ≫ TopPair.singularChainComplexMap
            (TopPair.ofSubsetPreimageValIso (realizationPolyhedron_mono h)).inv
              (ModuleCat.of k k)).f p).hom x ⊗ₜ[k]
          ((relativeAffineSingularChainMap k h' ≫ TopPair.singularChainComplexMap
            (TopPair.ofSubsetPreimageValIso (realizationPolyhedron_mono h')).inv
              (ModuleCat.of k k)).f q).hom y)) =
    ((relativeAffineSingularChainMap k (orderedProdLex_sup_orderedProdLex_le h h')).f
        (p + q)).hom (relativeStaircaseProd k M L M' L' x y) := by
  induction x using Submodule.Quotient.induction_on with | H x =>
  induction y using Submodule.Quotient.induction_on with | H y =>
  rw [relativeAffineSingularChainMap_comp_inv_f_mk, relativeAffineSingularChainMap_comp_inv_f_mk,
    relativeStaircaseProd_mk, relativeAffineSingularChainMap_f_quotientMk]
  -- the chain modules of the pairs are those of `TopPair.singularChainComplexπOfSubset` only up
  -- to unfolding, so `rw` does not see the pure tensor
  erw [← HomologicalComplex.ι_tensorHom_apply]
  -- the composite applied to the summand is the composite of the maps applied in turn
  refine (congrArg (fun φ ↦ (φ.f (p + q)).hom ((HomologicalComplex.ιTensorObj
    ((singularChains k).obj (TopCat.of (realizationPolyhedron K M)))
    ((singularChains k).obj (TopCat.of (realizationPolyhedron K' M'))) p q (p + q) rfl).hom
    (((affineSingularChainMapOn K k M).f p).hom x ⊗ₜ[k]
      ((affineSingularChainMapOn K' k M').f q).hom y)))
    (singularChainComplexπOfSubset_tensorHom_shufflePair_comp hprod h h')).trans ?_
  exact congrArg ((((K.orderedProdLex K').realizationPolyhedronPair
    (orderedProdLex_sup_orderedProdLex_le h h')).singularChainComplexπ (ModuleCat.of k k)).f
      (p + q)).hom (singularCrossProduct_affineSingularChainMapOn hprod h h' x y)

end TauCeti.OrderedSimplicialChain

end
