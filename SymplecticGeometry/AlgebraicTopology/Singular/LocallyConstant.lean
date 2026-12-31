/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Linear
public import Mathlib.Topology.LocallyConstant.Algebra
public import TauCeti.AlgebraicTopology.Singular.LocallyConstant
import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic

/-!
# Multiplication of singular chains by a locally constant ring-valued function

For a semiring `R`, an `R`-linear category `C` with coproducts, an object `M` of `C` and a
locally constant function `d : B → R` on a topological space `B`,
`TauCeti.singularChainLocallyConstantSmul M d` is the endomorphism of the singular chain
complex `(TopCat.toSSet.obj B).chainComplex M` that multiplies the summand of each singular
simplex `σ` by the value of `d` at a point of `σ`. The value does not depend on the point, since
a simplex is connected, and so the map commutes with the boundary.

Main results:

* `ιChainComplex_singularChainLocallyConstantSmul_f`: the action on the summand of a simplex;
* `singularChainLocallyConstantSmul_const`, `_zero`, `_one`, `_add`, `_neg`, `_sub`, `_mul`: a
  constant acts as scalar multiplication, and sums, negatives, differences and products of
  functions act as sums, negatives, differences and composites;
* `singularChainLocallyConstantSmul_naturality` and
  `chainComplexMap_comp_singularChainLocallyConstantSmul`: compatibility with the chain map of a
  continuous map, and the scalar on the image of a preconnected space;
* `singularChainLocallyConstantSmul_coefficient_naturality`: compatibility with a change of
  coefficients;
* `singularChainLocallyConstantSmul_map_natCast`: Tau Ceti's natural-number form
  `TauCeti.singularChainLocallyConstantNsmul` is the case of a function composed with `Nat.cast`.

The definition and the proofs adapt those of Tau Ceti's file
`TauCeti/AlgebraicTopology/Singular/LocallyConstant.lean`, from natural numbers to the scalars of
a linear category: `TauCeti.singularChainLocallyConstantNsmul`,
`TauCeti.ιChainComplex_singularChainLocallyConstantNsmul_f`,
`TauCeti.ιChainComplex_singularChainLocallyConstantNsmul_f_initial`,
`TauCeti.singularChainLocallyConstantNsmul_const`,
`TauCeti.singularChainLocallyConstantNsmul_naturality` and
`TauCeti.chainComplexMap_comp_singularChainLocallyConstantNsmul`. The declarations are in Tau
Ceti's namespace `TauCeti`, next to the natural-number form.
-/

public section

noncomputable section

open CategoryTheory Limits Simplicial
open TauCeti.TopCat

universe w v u u'

namespace TauCeti

variable {B Y : TopCat.{w}} {C : Type u} [Category.{v} C] [Preadditive C]
  [HasCoproducts.{w} C] {R : Type u'} [Semiring R] [Linear R C] (M : C)

/-- Multiplication of singular chains by a locally constant function `d : B → R`, with
coefficients in an object `M` of an `R`-linear category: the summand of a singular simplex is
multiplied by the value of `d` at its initial vertex (or at any of its points, by
`ιChainComplex_singularChainLocallyConstantSmul_f`). -/
def singularChainLocallyConstantSmul (d : LocallyConstant B R) :
    (TopCat.toSSet.obj B).chainComplex M ⟶ (TopCat.toSSet.obj B).chainComplex M where
  f _ := (TopCat.toSSet.obj B).chainComplexXDesc fun σ ↦
    d (simplexMap σ (SimplexCategory.toTopInitialVertex _)) •
      (TopCat.toSSet.obj B).ιChainComplex σ
  comm' := by
    rintro _ n rfl
    ext σ
    simp only [SSet.ιChainComplex_chainComplexXDesc_assoc, SSet.ιChainComplex_d_assoc,
      Linear.smul_comp, Preadditive.sum_comp, SSet.ιChainComplex_chainComplexXDesc,
      SSet.ιChainComplex_d, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_comm]
    congr 2
    simp only [SimplicialObject.δ, simplexMap_map, ContinuousMap.comp_apply]
    exact (d.comap (simplexMap σ)).apply_eq_of_preconnectedSpace _ _

/-- On the summand of a simplex `σ`, multiplication by `d` is multiplication by the value of `d`
at any point `x` of the simplex. -/
@[reassoc]
lemma ιChainComplex_singularChainLocallyConstantSmul_f
    (d : LocallyConstant B R) {n : ℕ} (σ : (TopCat.toSSet.obj B) _⦋n⦌)
    (x : SimplexCategory.toTop.{w}.obj ⦋n⦌) :
    (TopCat.toSSet.obj B).ιChainComplex σ ≫ (singularChainLocallyConstantSmul M d).f n =
      d (simplexMap σ x) • (TopCat.toSSet.obj B).ιChainComplex σ := by
  exact (SSet.ιChainComplex_chainComplexXDesc _ _ σ).trans
    (congrArg (fun a ↦ a • (TopCat.toSSet.obj B).ιChainComplex σ)
      ((d.comap (simplexMap σ)).apply_eq_of_preconnectedSpace _ x))

/-- On the summand of a simplex `σ`, multiplication by `d` is multiplication by the value of `d`
at the initial vertex of `σ`. -/
@[reassoc (attr := simp)]
lemma ιChainComplex_singularChainLocallyConstantSmul_f_initial
    (d : LocallyConstant B R) {n : ℕ} (σ : (TopCat.toSSet.obj B) _⦋n⦌) :
    (TopCat.toSSet.obj B).ιChainComplex σ ≫ (singularChainLocallyConstantSmul M d).f n =
      d (simplexMap σ (SimplexCategory.toTopInitialVertex _)) •
        (TopCat.toSSet.obj B).ιChainComplex σ :=
  ιChainComplex_singularChainLocallyConstantSmul_f M d σ _

/-- A constant function `r` acts as the scalar `r`. -/
@[simp]
lemma singularChainLocallyConstantSmul_const (r : R) :
    singularChainLocallyConstantSmul M (LocallyConstant.const B r) = r • 𝟙 _ := by
  ext n σ
  simp

@[simp]
lemma singularChainLocallyConstantSmul_zero :
    singularChainLocallyConstantSmul M (0 : LocallyConstant B R) = 0 := by
  ext n σ
  simp

@[simp]
lemma singularChainLocallyConstantSmul_one :
    singularChainLocallyConstantSmul M (1 : LocallyConstant B R) = 𝟙 _ := by
  ext n σ
  simp

@[simp]
lemma singularChainLocallyConstantSmul_add (d e : LocallyConstant B R) :
    singularChainLocallyConstantSmul M (d + e) =
      singularChainLocallyConstantSmul M d + singularChainLocallyConstantSmul M e := by
  ext n σ
  simp [add_smul]

@[simp]
lemma singularChainLocallyConstantSmul_neg {R : Type u'} [Ring R] [Linear R C]
    (d : LocallyConstant B R) :
    singularChainLocallyConstantSmul M (-d) = -singularChainLocallyConstantSmul M d := by
  ext n σ
  simp [neg_smul]

@[simp]
lemma singularChainLocallyConstantSmul_sub {R : Type u'} [Ring R] [Linear R C]
    (d e : LocallyConstant B R) :
    singularChainLocallyConstantSmul M (d - e) =
      singularChainLocallyConstantSmul M d - singularChainLocallyConstantSmul M e := by
  ext n σ
  simp [sub_smul]

/-- The product `d * e` acts as multiplication by `d` followed by multiplication by `e`; for a
commutative `R` the order does not matter, by `singularChainLocallyConstantSmul_comm`. -/
lemma singularChainLocallyConstantSmul_mul (d e : LocallyConstant B R) :
    singularChainLocallyConstantSmul M (d * e) =
      singularChainLocallyConstantSmul M d ≫ singularChainLocallyConstantSmul M e := by
  ext n σ
  simp [mul_smul]

/-- For a commutative `R`, multiplications by two locally constant functions commute. -/
lemma singularChainLocallyConstantSmul_comm {R : Type u'} [CommSemiring R] [Linear R C]
    (d e : LocallyConstant B R) :
    singularChainLocallyConstantSmul M d ≫ singularChainLocallyConstantSmul M e =
      singularChainLocallyConstantSmul M e ≫ singularChainLocallyConstantSmul M d := by
  rw [← singularChainLocallyConstantSmul_mul, ← singularChainLocallyConstantSmul_mul, mul_comm]

/-- Multiplication by `d` commutes with the chain map of `f : Y ⟶ B` once `d` is pulled back
to `Y`. -/
@[reassoc]
lemma singularChainLocallyConstantSmul_naturality (f : Y ⟶ B) (d : LocallyConstant B R) :
    singularChainLocallyConstantSmul M (d.comap f.hom) ≫
        SSet.chainComplexMap (TopCat.toSSet.map f) M =
      SSet.chainComplexMap (TopCat.toSSet.map f) M ≫ singularChainLocallyConstantSmul M d := by
  ext n σ
  simp [simplexMap_app]

/-- Multiplication by `d` commutes with the change of coefficients along a morphism
`φ : M ⟶ M'`. -/
@[reassoc]
lemma singularChainLocallyConstantSmul_coefficient_naturality {M M' : C} (φ : M ⟶ M')
    (d : LocallyConstant B R) :
    singularChainLocallyConstantSmul M d ≫
        ((SSet.chainComplexFunctor C).map φ).app (TopCat.toSSet.obj B) =
      ((SSet.chainComplexFunctor C).map φ).app (TopCat.toSSet.obj B) ≫
        singularChainLocallyConstantSmul M' d := by
  ext n σ
  simp [SSet.ιChainComplex_chainComplexFunctor_map_app_f_assoc,
    SSet.ιChainComplex_chainComplexFunctor_map_app_f]

/-- On the image of the chain map of `f : Y ⟶ B` from a preconnected space `Y`, multiplication
by `d` is multiplication by its value at the image of any point `y` of `Y`. -/
@[reassoc]
lemma chainComplexMap_comp_singularChainLocallyConstantSmul [PreconnectedSpace Y]
    (f : Y ⟶ B) (d : LocallyConstant B R) (y : Y) :
    SSet.chainComplexMap (TopCat.toSSet.map f) M ≫ singularChainLocallyConstantSmul M d =
      d (f y) • SSet.chainComplexMap (TopCat.toSSet.map f) M := by
  rw [← singularChainLocallyConstantSmul_naturality, (d.comap f.hom).eq_const y,
    singularChainLocallyConstantSmul_const, Linear.smul_comp, Category.id_comp,
    LocallyConstant.coe_comap_apply]

/-- Tau Ceti's multiplication by a natural-number-valued locally constant function `d` is
multiplication by `d` composed with `Nat.cast : ℕ → R`. -/
lemma singularChainLocallyConstantSmul_map_natCast (d : LocallyConstant B ℕ) :
    singularChainLocallyConstantSmul M (d.map (Nat.cast : ℕ → R)) =
      singularChainLocallyConstantNsmul M d := by
  ext n σ
  simp [Nat.cast_smul_eq_nsmul]

end TauCeti
