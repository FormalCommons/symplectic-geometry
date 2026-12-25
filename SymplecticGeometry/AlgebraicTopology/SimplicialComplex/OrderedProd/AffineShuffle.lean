/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedChainFinset
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.AffineStaircase
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.StaircaseProd
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.LatticePath
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.CrossProduct
public import TauCeti.AlgebraicTopology.Singular.Shuffle
import SymplecticGeometry.Order.Extension.Linear

/-!
# The singular shuffle of two affine simplices

Let `K` and `L` be abstract simplicial complexes on linearly ordered types `α` and `β` whose
ordered product has finitely many faces, so that `orderedProdLexRealizationHomeomorph` identifies
the realization of `K.orderedProdLex L` with `|K| × |L|`. For a `p`-cell `σ` of `K` and a `q`-cell
`τ` of `L`, the Eilenberg–Mac Lane shuffle `TopCat.shuffle` of the affine singular simplices of
`σ` and `τ`, carried to the realization of `K.orderedProdLex L` by the inverse homeomorphism, is
the sum over the `(p, q)`-shuffles `c` of the affine singular simplices of the staircase cells
`σ.staircaseCell τ c`, each with the sign of `c.shufflePerm`. This holds for any coefficient
objects `R` and `S` in a preadditive monoidal category, as `TopCat.shuffle` is defined.

The ordered chain `σ.staircaseChain R τ` with these signed cells, with coefficients in a ring `R`,
has as function on finite sets of vertices, for `R = ℤ`, the signed staircase product
`SymplecticGeometry.staircaseProd` of the indicators of the vertex sets of `σ` and `τ`. So the
singular shuffle of two affine simplices is the affine chain of their signed staircase product.

The proof reads Tau Ceti's value of the shuffle on two singular simplices,
`TopCat.ιChainComplex_tensorHom_ιChainComplex_shuffle_f`, through the closed form of the shuffle
chain of `Δ[p] ⊗ Δ[q]` as a signed sum of lattice paths, `SSet.shuffleChain_eq_sum`. The image of
the lattice path of `c` is the singular simplex `w ↦ (σ (w.map f), τ (w.map g))`, with `f` and `g`
the two coordinates of the path, and
`RealizationCell.orderedProdLexRealizationHomeomorph_affineSimplexMap_staircaseCell`
identifies it with the affine simplex of the staircase cell. The shuffle lands in the singular
chains of the monoidal product `|K| ⊗ |L|` in `TopCat`, so the inverse homeomorphism is used as
a morphism `orderedProdLexRealizationTensorHom` out of it.

With coefficients in a commutative ring `k`, Tau Ceti's cross product
`TauCeti.singularCrossProduct` is the shuffle followed by the unitor `k ⊗ k ≅ k` on
coefficients. Extending bilinearly, the cross product of the affine singular chains of ordered
chains `x` of `K` and `y` of `L` is the affine singular chain of their staircase product
`TauCeti.OrderedSimplicialChain.staircaseProd k x y`, the bilinear map that sends two cells to
their staircase chain. With integer coefficients its function on finite sets is the signed
staircase product of those of `x` and `y`. The step that moves the unitor past the map of spaces
follows the proof of Tau Ceti's `TauCeti.singularCrossProduct_naturality`, and the evaluation at
`a ⊗ₜ b` that of `TauCeti.singularAugment_singularCrossProduct`.

The computation on single simplices adapts Tau Ceti's computation of the integral shuffle on the
staircase simplices of a cube, the private lemma `TauCeti.integralShuffleStep_simplex` of
`TauCeti/AlgebraicTopology/Singular/Cubical/Triangulation/Shuffle.lean`, with its steps
`TauCeti.classified_prism` and `TauCeti.shuffle_prism`, from the cube to the product of two
simplicial complexes: `toSSet_map_μ_latticePath` follows `classified_prism`,
`shuffle_affineSingularSimplex` follows `shuffle_prism`, and the step that moves the unitor on
coefficients follows `integralShuffleStep_simplex`.

## Main definitions and results

* `AbstractSimplicialComplex.RealizationCell.staircaseChain`: the signed sum of the staircase
  cells of `σ` and `τ`, an ordered `(p + q)`-chain of `K.orderedProdLex L` with coefficients in a
  ring `R`, with `affineSingularChainLinearMap_smul_staircaseChain` giving its affine chain.
* `AbstractSimplicialComplex.RealizationCell.toFinsetFinsupp_staircaseChain`: for `R = ℤ`, its
  function on finite sets is the signed staircase product of the indicators of the vertex sets.
* `AbstractSimplicialComplex.RealizationCell.shuffle_affineSingularSimplex`:
  the singular shuffle of the affine singular simplices of `σ` and `τ`, carried to the
  realization of `K.orderedProdLex L`, is the signed sum of the affine singular simplices of the
  staircase cells.
* `TauCeti.OrderedSimplicialChain.singularCrossProduct_affineSingularChainLinearMap_single_single`:
  the same with coefficients in `k`, for the cross product of the affine chains of `a` times `σ`
  and `b` times `τ`.
* `TauCeti.OrderedSimplicialChain.staircaseProd`: the staircase product of ordered chains, with
  `TauCeti.OrderedSimplicialChain.toFinsetFinsupp_staircaseProd` comparing it with the signed
  staircase product of functions on finite sets.
* `TauCeti.OrderedSimplicialChain.mapRange_staircaseProd`: a change of coefficients along a ring
  homomorphism commutes with the staircase product.
* `TauCeti.OrderedSimplicialChain.singularCrossProduct_affineSingularChainLinearMap`: the cross
  product of the affine chains of `x` and `y` is the affine chain of their staircase product.

## References

* [S. Eilenberg and J. A. Zilber, *On products of complexes*][EilenbergZilber1953],
  Amer. J. Math. 75 (1953).
* S. Eilenberg and S. Mac Lane, *On the groups `H(Π, n)`, I*, Ann. of Math. 58 (1953).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Finset TauCeti TauCeti.IntervalDiagram
open scoped Simplicial

universe v u w

namespace AbstractSimplicialComplex

variable {α β : Type u} [LinearOrder α] [LinearOrder β] (K : AbstractSimplicialComplex α)
  (L : AbstractSimplicialComplex β)

/-- The inverse of `orderedProdLexRealizationHomeomorph`, as a morphism of topological spaces
from the monoidal product `|K| ⊗ |L|` in `TopCat`, the target of the singular shuffle map, to
the realization of `K.orderedProdLex L`. -/
def orderedProdLexRealizationTensorHom (hprod : (K.orderedProd L).faces.Finite) :
    TopCat.of (Realization K) ⊗ TopCat.of (Realization L) ⟶
      TopCat.of (Realization (K.orderedProdLex L)) :=
  TopCat.ofHom (K.orderedProdLexRealizationHomeomorph L hprod).symm.toContinuousMap

/-- The morphism `orderedProdLexRealizationTensorHom` is the inverse of
`orderedProdLexRealizationHomeomorph`. -/
-- The coercion is stated at `C(_, Realization (K.orderedProdLex L))`, not at the carrier of
-- `TopCat.of (Realization (K.orderedProdLex L))`: `simp` reduces that carrier in the goal but
-- not in the keys of a lemma, so the plain form of this lemma would never be tried.
@[simp]
lemma orderedProdLexRealizationTensorHom_apply (hprod : (K.orderedProd L).faces.Finite)
    (z : ↑(TopCat.of (Realization K) ⊗ TopCat.of (Realization L))) :
    DFunLike.coe (F := C(↑(TopCat.of (Realization K) ⊗ TopCat.of (Realization L)),
      Realization (K.orderedProdLex L)))
      (ConcreteCategory.hom (K.orderedProdLexRealizationTensorHom L hprod)) z =
      (K.orderedProdLexRealizationHomeomorph L hprod).symm z :=
  (rfl)

end AbstractSimplicialComplex

namespace AbstractSimplicialComplex.RealizationCell

variable {α β : Type u} [LinearOrder α] [LinearOrder β] {K : AbstractSimplicialComplex α}
  {L : AbstractSimplicialComplex β} {p q : ℕ}

/-- The **staircase chain** of a `p`-cell `σ` of `K` and a `q`-cell `τ` of `L`, with
coefficients in a ring `R`: the ordered `(p + q)`-chain of `K.orderedProdLex L` that is the sum
over the `(p, q)`-shuffles `c` of the staircase cells `σ.staircaseCell τ c`, each with the sign of
`c.shufflePerm`. -/
def staircaseChain (σ : RealizationCell K p) (R : Type*) [Ring R] (τ : RealizationCell L q) :
    OrderedSimplicialChain (K.orderedProdLex L) R (p + q) :=
  ∑ c : {c : Finset (Fin (p + q)) // #c = p},
    Finsupp.single (σ.staircaseCell τ c.property)
      (((Equiv.Perm.sign c.val.shufflePerm : ℤˣ) : ℤ) : R)

lemma staircaseChain_def (σ : RealizationCell K p) (R : Type*) [Ring R]
    (τ : RealizationCell L q) :
    σ.staircaseChain R τ = ∑ c : {c : Finset (Fin (p + q)) // #c = p},
      Finsupp.single (σ.staircaseCell τ c.property)
        (((Equiv.Perm.sign c.val.shufflePerm : ℤˣ) : ℤ) : R) :=
  (rfl)

/-- Applying a ring homomorphism to the coefficients of the staircase chain of two cells gives
their staircase chain with the new coefficients: its coefficients are signs. -/
@[simp]
theorem mapRange_staircaseChain {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (σ : RealizationCell K p) (τ : RealizationCell L q) :
    Finsupp.mapRange f f.map_zero (σ.staircaseChain R τ) = σ.staircaseChain S τ := by
  rw [staircaseChain_def, staircaseChain_def, Finsupp.mapRange_finsetSum]
  simp only [Finsupp.mapRange_single, map_intCast]

/-- The affine singular chain of `a` times the staircase chain of `σ` and `τ` is the sum over
the `(p, q)`-shuffles `c` of the affine singular simplices of the staircase cells along `c`, with
coefficient `a`, each with the sign of `c.shufflePerm`. -/
theorem affineSingularChainLinearMap_smul_staircaseChain {R : Type u} [Ring R]
    (σ : RealizationCell K p) (τ : RealizationCell L q) (a : R) :
    affineSingularChainLinearMap (K.orderedProdLex L) R (p + q) (a • σ.staircaseChain R τ) =
      ∑ c : {c : Finset (Fin (p + q)) // #c = p},
        ((Equiv.Perm.sign c.val.shufflePerm : ℤˣ) : ℤ) •
          affineSingularChainLinearMap (K.orderedProdLex L) R (p + q)
            (Finsupp.single (σ.staircaseCell τ c.property) a) := by
  rw [staircaseChain_def, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← map_zsmul, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, zsmul_eq_mul,
    Int.cast_comm]

/-- The function on finite sets of vertices of the staircase chain of `σ` and `τ` is the signed
staircase product of the indicators of the vertex sets of `σ` and `τ`. -/
theorem toFinsetFinsupp_staircaseChain (σ : RealizationCell K p) (τ : RealizationCell L q) :
    OrderedSimplicialChain.toFinsetFinsupp ℤ (p + q) (σ.staircaseChain ℤ τ) =
      SymplecticGeometry.staircaseProd (Finsupp.single σ.val.val 1)
        (Finsupp.single τ.val.val 1) := by
  rw [SymplecticGeometry.staircaseProd_single_one_single_one,
    SymplecticGeometry.staircaseProdFinset_def,
    staircaseSum_eq σ.card_finsetCongr_linearExtensionEquiv
      τ.card_finsetCongr_linearExtensionEquiv, staircaseChain_def, map_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Int.cast_id, OrderedSimplicialChain.toFinsetFinsupp_single, staircaseCell_val_val,
    map_zsmul,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_single, Finsupp.smul_single, smul_eq_mul,
    mul_one]

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type v} [Category.{w} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [HasCoproducts.{u} C]
  [∀ (T : C) (J : Type u), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type u), PreservesColimitsOfShape (Discrete J) (tensorRight T)]

/-- The singular simplex of the lattice path of a `(p, q)`-shuffle `c` in the product of the
affine singular simplices of `σ` and `τ`, carried to the realization of `K.orderedProdLex L`, is
the affine singular simplex of the staircase cell of `σ` and `τ` along `c`. -/
theorem toSSet_map_μ_latticePath (hprod : (K.orderedProd L).faces.Finite)
    (σ : RealizationCell K p) (τ : RealizationCell L q) {c : Finset (Fin (p + q))}
    (hc : #c = p) :
    (TopCat.toSSet.map (K.orderedProdLexRealizationTensorHom L hprod)).app _
      ((Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of (Realization K))
          (TopCat.of (Realization L))).app _
        ((SSet.yonedaEquiv.symm σ.affineSingularSimplex ⊗ₘ
          SSet.yonedaEquiv.symm τ.affineSingularSimplex).app _
            (SSet.stdSimplex.latticePath c hc rfl))) =
      (σ.staircaseCell τ hc).affineSingularSimplex := by
  apply ((TopCat.of (Realization (K.orderedProdLex L))).toSSetObjEquiv _).injective
  ext w : 1
  rw [toSSetObjEquiv_affineSingularSimplex, TopCat.toSSetObjEquiv_toSSet_map_app,
    ContinuousMap.comp_apply]
  -- the point lies in the carrier of `|K| ⊗ |L|`, which is `|K| × |L|` only up to unfolding
  erw [Homeomorph.symm_apply_eq]
  rw [orderedProdLexRealizationHomeomorph_affineSimplexMap_staircaseCell]
  -- the simplex `(f ⊗ₘ g).app _ z` of the product is the pair `(f.app _ z.1, g.app _ z.2)`
  erw [TopCat.toSSetObjEquiv_μ_apply]
  -- each component of the pair is read as a simplex of `Sing |K|` or `Sing |L|` through the
  -- binary fan
  refine Prod.ext ?_ ?_ <;> dsimp only <;> erw [TopCat.toSSetObjEquiv_yonedaEquiv_symm_app] <;>
    rw [toSSetObjEquiv_affineSingularSimplex] <;> congr 2 <;> funext k <;>
    first
    | exact Fin.ext (SSet.stdSimplex.latticePath_fst_apply c hc rfl k)
    | exact Fin.ext (SSet.stdSimplex.latticePath_snd_apply c hc rfl k)

/-- The **singular shuffle of two affine simplices**: the Eilenberg–Mac Lane shuffle
`TopCat.shuffle` of the affine singular simplices of a `p`-cell `σ` of `K` and a `q`-cell `τ` of
`L`, carried to the realization of `K.orderedProdLex L` by the inverse of
`orderedProdLexRealizationHomeomorph`, is the sum over the `(p, q)`-shuffles `c` of the affine
singular simplices of the staircase cells of `σ` and `τ` along `c`, each with the sign of
`c.shufflePerm`. These are the cells of `σ.staircaseChain ℤ τ`, whose function on finite sets is the
signed staircase product of the vertex sets (`toFinsetFinsupp_staircaseChain`). -/
@[reassoc]
theorem shuffle_affineSingularSimplex (hprod : (K.orderedProd L).faces.Finite)
    (σ : RealizationCell K p) (τ : RealizationCell L q) (R S : C) :
    ((TopCat.toSSet.obj (TopCat.of (Realization K))).ιChainComplex σ.affineSingularSimplex ⊗ₘ
        (TopCat.toSSet.obj (TopCat.of (Realization L))).ιChainComplex
          τ.affineSingularSimplex) ≫
      HomologicalComplex.ιTensorObj _ _ p q (p + q) rfl ≫
        (TopCat.shuffle (TopCat.of (Realization K)) (TopCat.of (Realization L)) R S).f
          (p + q) ≫
          (SSet.chainComplexMap (TopCat.toSSet.map
            (K.orderedProdLexRealizationTensorHom L hprod)) (R ⊗ S)).f
            (p + q) =
      ∑ c : {c : Finset (Fin (p + q)) // #c = p},
        ((Equiv.Perm.sign c.val.shufflePerm : ℤˣ) : ℤ) •
          (TopCat.toSSet.obj (TopCat.of (Realization (K.orderedProdLex L)))).ιChainComplex
            (R := R ⊗ S) (σ.staircaseCell τ c.property).affineSingularSimplex := by
  rw [TopCat.ιChainComplex_tensorHom_ιChainComplex_shuffle_f_assoc, SSet.shuffleChain_eq_sum,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Preadditive.zsmul_comp, SSet.ι_chainComplexMap_f_assoc, SSet.ι_chainComplexMap_f,
    NatTrans.comp_app, ConcreteCategory.comp_apply, toSSet_map_μ_latticePath]

/-- The step of `singularCrossProduct_affineSingularChainLinearMap_single_single` on morphisms
out of `k ⊗ k`: the cross product of the affine singular simplices of `σ` and `τ`, carried to the
realization of `K.orderedProdLex L`, is the unitor on coefficients followed by the signed sum of
the affine singular simplices of the staircase cells. -/
private theorem singularCrossProduct_affineSingularSimplex {k : Type u} [CommRing k]
    (hprod : (K.orderedProd L).faces.Finite) (σ : RealizationCell K p) (τ : RealizationCell L q) :
    ((TopCat.toSSet.obj (TopCat.of (Realization K))).ιChainComplex
        (R := 𝟙_ (ModuleCat.{u} k)) σ.affineSingularSimplex ⊗ₘ
      (TopCat.toSSet.obj (TopCat.of (Realization L))).ιChainComplex
        (R := 𝟙_ (ModuleCat.{u} k)) τ.affineSingularSimplex) ≫
      HomologicalComplex.ιTensorObj ((singularChains k).obj (TopCat.of (Realization K)))
        ((singularChains k).obj (TopCat.of (Realization L))) p q (p + q) rfl ≫
      (singularCrossProduct k (TopCat.of (Realization K)) (TopCat.of (Realization L)) ≫
        (singularChains k).map (K.orderedProdLexRealizationTensorHom L hprod)).f (p + q) =
    (λ_ (𝟙_ (ModuleCat.{u} k))).hom ≫ ∑ c : {c : Finset (Fin (p + q)) // #c = p},
      ((Equiv.Perm.sign c.val.shufflePerm : ℤˣ) : ℤ) •
        (TopCat.toSSet.obj (TopCat.of (Realization (K.orderedProdLex L)))).ιChainComplex
          (R := 𝟙_ (ModuleCat.{u} k)) (σ.staircaseCell τ c.property).affineSingularSimplex := by
  have hmor := shuffle_affineSingularSimplex_assoc hprod σ τ (𝟙_ (ModuleCat.{u} k))
    (𝟙_ (ModuleCat.{u} k)) ((((AlgebraicTopology.singularChainComplexFunctor
      (ModuleCat.{u} k)).map (λ_ (𝟙_ (ModuleCat.{u} k))).hom).app _).f (p + q))
  have hnat := ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} k)).map
    (λ_ (𝟙_ (ModuleCat.{u} k))).hom).naturality (K.orderedProdLexRealizationTensorHom L hprod)
  have hcross : singularCrossProduct k (TopCat.of (Realization K))
        (TopCat.of (Realization L)) ≫
        (singularChains k).map (K.orderedProdLexRealizationTensorHom L hprod) =
      TopCat.shuffle (TopCat.of (Realization K)) (TopCat.of (Realization L))
          (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k)) ≫
        SSet.chainComplexMap (TopCat.toSSet.map
          (K.orderedProdLexRealizationTensorHom L hprod)) (𝟙_ (ModuleCat.{u} k) ⊗ 𝟙_ _) ≫
        ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} k)).map
          (λ_ (𝟙_ (ModuleCat.{u} k))).hom).app _ := by
    -- `singularCrossProduct` is the shuffle followed by the change of coefficients along the
    -- unitor, which commutes with the map of spaces
    rw [singularCrossProduct_def]
    exact (Category.assoc (TopCat.shuffle (TopCat.of (Realization K))
      (TopCat.of (Realization L)) (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k))) _ _).trans
        (congrArg (TopCat.shuffle (TopCat.of (Realization K)) (TopCat.of (Realization L))
          (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k)) ≫ ·) hnat.symm)
  -- `singularChains k` is the singular chain functor at `ModuleCat.of k k`, which is `𝟙_ _`
  -- only up to unfolding, so the composite and `hmor` match up to it
  rw [hcross, HomologicalComplex.comp_f]
  erw [HomologicalComplex.comp_f, hmor]
  simp only [Preadditive.comp_sum, Preadditive.comp_zsmul, singularChainComplexFunctor_map_app]
  refine (Preadditive.sum_comp _ _ _).trans (Finset.sum_congr rfl fun c _ ↦ ?_)
  refine (Preadditive.zsmul_comp _ _ _).trans ?_
  exact congrArg (_ • ·) (SSet.ιChainComplex_chainComplexFunctor_map_app_f _ _)

end AbstractSimplicialComplex.RealizationCell

namespace TauCeti.OrderedSimplicialChain

open _root_.AbstractSimplicialComplex TensorProduct

variable {α β : Type u} [LinearOrder α] [LinearOrder β] {K : _root_.AbstractSimplicialComplex α}
  {L : _root_.AbstractSimplicialComplex β} {p q : ℕ} (k : Type*) [CommRing k]

/-- The **staircase product of ordered chains** with coefficients in a commutative ring `k`: the
`k`-bilinear map from ordered `p`-chains of `K` and ordered `q`-chains of `L` to ordered
`(p + q)`-chains of `K.orderedProdLex L` that sends a `p`-cell `σ` and a `q`-cell `τ` to their
staircase chain `σ.staircaseChain k τ`. -/
def staircaseProd :
    OrderedSimplicialChain K k p →ₗ[k] OrderedSimplicialChain L k q →ₗ[k]
      OrderedSimplicialChain (K.orderedProdLex L) k (p + q) :=
  Finsupp.linearCombination k fun σ ↦ Finsupp.linearCombination k fun τ ↦ σ.staircaseChain k τ

lemma staircaseProd_def :
    (staircaseProd k : OrderedSimplicialChain K k p →ₗ[k] OrderedSimplicialChain L k q →ₗ[k]
      OrderedSimplicialChain (K.orderedProdLex L) k (p + q)) =
    Finsupp.linearCombination k fun σ ↦ Finsupp.linearCombination k fun τ ↦
      σ.staircaseChain k τ :=
  (rfl)

variable {k}

/-- The staircase product of `a` times a cell `σ` and `b` times a cell `τ` is `a * b` times the
staircase chain of `σ` and `τ`. -/
lemma staircaseProd_single_single (σ : RealizationCell K p) (τ : RealizationCell L q) (a b : k) :
    staircaseProd k (Finsupp.single σ a) (Finsupp.single τ b) = (a * b) • σ.staircaseChain k τ := by
  rw [staircaseProd_def, Finsupp.linearCombination_single, LinearMap.smul_apply,
    Finsupp.linearCombination_single, smul_smul, mul_comm]

/-- Applying a ring homomorphism to the coefficients commutes with the staircase product. -/
theorem mapRange_staircaseProd {k' : Type*} [CommRing k'] (f : k →+* k')
    (x : OrderedSimplicialChain K k p) (y : OrderedSimplicialChain L k q) :
    Finsupp.mapRange f f.map_zero (staircaseProd k x y) =
      staircaseProd k' (Finsupp.mapRange f f.map_zero x) (Finsupp.mapRange f f.map_zero y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' =>
    rw [map_add, LinearMap.add_apply, Finsupp.mapRange_add (map_add f), hx, hx',
      Finsupp.mapRange_add (map_add f), map_add, LinearMap.add_apply]
  | single σ a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' =>
      rw [map_add, Finsupp.mapRange_add (map_add f), hy, hy', Finsupp.mapRange_add (map_add f),
        map_add]
    | single τ b =>
      rw [staircaseProd_single_single, Finsupp.mapRange_single, Finsupp.mapRange_single,
        staircaseProd_single_single, ← map_mul, ← RealizationCell.mapRange_staircaseChain f]
      exact Finsupp.mapRange_smul' _ _ _ fun z ↦ by rw [smul_eq_mul, smul_eq_mul, map_mul]

/-- With integer coefficients, the function on finite sets of the staircase product of two
ordered chains is the signed staircase product `SymplecticGeometry.staircaseProd` of their
functions. -/
theorem toFinsetFinsupp_staircaseProd (x : OrderedSimplicialChain K ℤ p)
    (y : OrderedSimplicialChain L ℤ q) :
    toFinsetFinsupp ℤ (p + q) (staircaseProd ℤ x y) =
      SymplecticGeometry.staircaseProd (toFinsetFinsupp ℤ p x) (toFinsetFinsupp ℤ q y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | single σ a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | single τ b =>
      rw [staircaseProd_single_single, toFinsetFinsupp_single, toFinsetFinsupp_single,
        SymplecticGeometry.staircaseProd_single_single, map_zsmul,
        RealizationCell.toFinsetFinsupp_staircaseChain,
        SymplecticGeometry.staircaseProd_single_one_single_one]

/-- The **singular cross product of two affine simplices**: the cross product
`TauCeti.singularCrossProduct` of the affine singular chains of `a` times a `p`-cell `σ` of `K`
and `b` times a `q`-cell `τ` of `L`, carried to the realization of `K.orderedProdLex L` by the
inverse of `orderedProdLexRealizationHomeomorph`, is the sum over the `(p, q)`-shuffles `c` of the
affine singular chains of `a * b` times the staircase cells of `σ` and `τ` along `c`, each with the
sign of `c.shufflePerm`. -/
theorem singularCrossProduct_affineSingularChainLinearMap_single_single {k : Type u} [CommRing k]
    (hprod : (K.orderedProd L).faces.Finite) (σ : RealizationCell K p) (τ : RealizationCell L q)
    (a b : k) :
    ((singularCrossProduct k (TopCat.of (Realization K)) (TopCat.of (Realization L)) ≫
        (singularChains k).map (K.orderedProdLexRealizationTensorHom L hprod)).f (p + q)).hom
      ((HomologicalComplex.ιTensorObj ((singularChains k).obj (TopCat.of (Realization K)))
          ((singularChains k).obj (TopCat.of (Realization L))) p q (p + q) rfl).hom
        (affineSingularChainLinearMap K k p (Finsupp.single σ a) ⊗ₜ[k]
          affineSingularChainLinearMap L k q (Finsupp.single τ b))) =
      ∑ c : {c : Finset (Fin (p + q)) // #c = p},
        ((Equiv.Perm.sign c.val.shufflePerm : ℤˣ) : ℤ) •
          affineSingularChainLinearMap (K.orderedProdLex L) k (p + q)
            (Finsupp.single (σ.staircaseCell τ c.property) (a * b)) := by
  have hR : ((λ_ (𝟙_ (ModuleCat.{u} k))).hom ≫ ∑ c : {c : Finset (Fin (p + q)) // #c = p},
      ((Equiv.Perm.sign c.val.shufflePerm : ℤˣ) : ℤ) •
        (TopCat.toSSet.obj (TopCat.of (Realization (K.orderedProdLex L)))).ιChainComplex
          (R := 𝟙_ (ModuleCat.{u} k))
            (σ.staircaseCell τ c.property).affineSingularSimplex).hom (a ⊗ₜ[k] b) =
      ∑ c : {c : Finset (Fin (p + q)) // #c = p},
        ((Equiv.Perm.sign c.val.shufflePerm : ℤˣ) : ℤ) •
          ((TopCat.toSSet.obj (TopCat.of (Realization (K.orderedProdLex L)))).ιChainComplex
            (R := 𝟙_ (ModuleCat.{u} k))
              (σ.staircaseCell τ c.property).affineSingularSimplex).hom (a * b) := by
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
      ModuleCat.hom_sum, smul_eq_mul]
    simp only [LinearMap.sum_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply]
  simp only [affineSingularChainLinearMap_single]
  -- the left side is the morphism of the private step evaluated at `a ⊗ₜ b`; the step has the
  -- coefficient object `𝟙_ (ModuleCat k)` where the goal has `ModuleCat.of k k`, which agree
  -- only up to unfolding the monoidal unit, so no rewrite can match them
  exact (congrArg (fun φ ↦ φ.hom (a ⊗ₜ[k] b))
    (RealizationCell.singularCrossProduct_affineSingularSimplex hprod σ τ (k := k))).trans hR

/-- The **singular cross product of two affine chains**: the cross product
`TauCeti.singularCrossProduct` of the affine singular chains of an ordered `p`-chain `x` of `K`
and an ordered `q`-chain `y` of `L`, carried to the realization of `K.orderedProdLex L` by the
inverse of `orderedProdLexRealizationHomeomorph`, is the affine singular chain of their staircase
product `staircaseProd k x y`. With integer coefficients, the function on finite sets of that
chain is the signed staircase product of those of `x` and `y` (`toFinsetFinsupp_staircaseProd`).
-/
theorem singularCrossProduct_affineSingularChainLinearMap {k : Type u} [CommRing k]
    (hprod : (K.orderedProd L).faces.Finite) (x : OrderedSimplicialChain K k p)
    (y : OrderedSimplicialChain L k q) :
    ((singularCrossProduct k (TopCat.of (Realization K)) (TopCat.of (Realization L)) ≫
        (singularChains k).map (K.orderedProdLexRealizationTensorHom L hprod)).f (p + q)).hom
      ((HomologicalComplex.ιTensorObj ((singularChains k).obj (TopCat.of (Realization K)))
          ((singularChains k).obj (TopCat.of (Realization L))) p q (p + q) rfl).hom
        (affineSingularChainLinearMap K k p x ⊗ₜ[k] affineSingularChainLinearMap L k q y)) =
      affineSingularChainLinearMap (K.orderedProdLex L) k (p + q) (staircaseProd k x y) := by
  -- Both sides are `k`-bilinear in `x` and `y`, so it is enough to compare them on cells.
  have key : ((TensorProduct.mk k (((singularChains k).obj (TopCat.of (Realization K))).X p)
      (((singularChains k).obj (TopCat.of (Realization L))).X q)).compr₂
        (((singularCrossProduct k (TopCat.of (Realization K)) (TopCat.of (Realization L)) ≫
          (singularChains k).map (K.orderedProdLexRealizationTensorHom L hprod)).f (p + q)).hom ∘ₗ
          (HomologicalComplex.ιTensorObj ((singularChains k).obj (TopCat.of (Realization K)))
            ((singularChains k).obj (TopCat.of (Realization L))) p q (p + q) rfl).hom)).compl₁₂
        (affineSingularChainLinearMap K k p) (affineSingularChainLinearMap L k q) =
      (staircaseProd k).compr₂ (affineSingularChainLinearMap (K.orderedProdLex L) k (p + q)) := by
    refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring <| Finsupp.lhom_ext' fun τ ↦
      LinearMap.ext_ring ?_
    -- `LinearMap.compl₁₂_apply` and `LinearMap.compr₂_apply` do not rewrite this goal: the module
    -- structures on the carriers of the chain modules match the ones these lemmas expect only up
    -- to unfolding, so the composites of bilinear maps are unfolded at the two cells by `change`
    change ((singularCrossProduct k (TopCat.of (Realization K)) (TopCat.of (Realization L)) ≫
          (singularChains k).map (K.orderedProdLexRealizationTensorHom L hprod)).f (p + q)).hom
        ((HomologicalComplex.ιTensorObj ((singularChains k).obj (TopCat.of (Realization K)))
            ((singularChains k).obj (TopCat.of (Realization L))) p q (p + q) rfl).hom
          (affineSingularChainLinearMap K k p (Finsupp.single σ 1) ⊗ₜ[k]
            affineSingularChainLinearMap L k q (Finsupp.single τ 1))) =
      affineSingularChainLinearMap (K.orderedProdLex L) k (p + q)
        (staircaseProd k (Finsupp.single σ 1) (Finsupp.single τ 1))
    rw [singularCrossProduct_affineSingularChainLinearMap_single_single,
      staircaseProd_single_single,
      RealizationCell.affineSingularChainLinearMap_smul_staircaseChain]
  exact LinearMap.congr_fun₂ key x y

end TauCeti.OrderedSimplicialChain

end
