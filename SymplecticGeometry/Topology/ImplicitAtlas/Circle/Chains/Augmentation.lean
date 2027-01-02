/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Comparison
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Borel.SingularHomology
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Homology
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import SymplecticGeometry.AlgebraicTopology.Singular.ChainComplexFunctor
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# The augmentation of the chains of the orbit pair in degree `-1`

For a commutative ring `R` and a circle pair `P` with pair $(Y, Y')$, the complex
`(circleChains.baseChains R).obj P` holds the relative singular chains $C_j(B(Y), B(Y'); R)$ of
the Borel pair in cochain degree $-(j+1)$. So in degree $-1$ it holds the `0`-chains, and nothing
sits in degree $0$ (`circleChains.isZero_baseChains_obj_X`): every element of degree $-1$ is a
cycle.

When the subspace $Y'$ is empty, this file reads such an element in the singular homology
$H_0(B(Y); R)$ (`circleChains.baseChainsToHomology₀`): its class in the cohomology of degree $-1$,
then the component at `P` of `circleChains.baseChainsHomologyIso`, then the inverse of
`circleBorel.singularChainsHomologyIsoOfIsEmpty`. Followed by Mathlib's augmentation
`TopCat.singularHomology₀ε`, it gives the augmentation `circleChains.baseChainsAugmentation`, the
`R`-linear map to `R` that sends each `0`-simplex to `1`. The `0`-simplex at a point $b$ of $B(Y)$
is `circleChains.baseChainsPointClass R P b`; its class in $H_0(B(Y); R)$ is Tau Ceti's
`TauCeti.singularHomology₀Section` (`circleChains.baseChainsPointClass_comp_baseChainsToHomology₀`).
More generally, the class of any singular `0`-chain of $B(Y)$, sent to degree $-1$ through the
relative chains, is its homology class
(`singularChainComplexπ_f_comp_relChainsXZeroIsoBaseChainsX_hom_comp_baseChainsToHomology₀`),
and its augmentation is that of its homology class.

Two elements of degree $-1$ with the same image in $H_0(B(Y); R)$ differ by a boundary, the
image of the differential from degree $-2$. When $B(Y)$ is path connected, Tau Ceti's
`TauCeti.singularHomology₀_eq_smul_singularHomology₀Section` then shows that every element `x` of
degree $-1$ differs by a boundary from its augmentation times the class of any point.

Point classes and the augmentation are natural in morphisms of circle pairs `f : P ⟶ Q`. The map
of `baseChains R` in degree $-1$ sends the class of a point $b$ to that of its image under the map
of orbit spaces `circleBorel.baseSpaceMap f`, by Tau Ceti's naturality of the quotient map to
relative chains (`TopPair.ιChainComplex_singularChainComplexπ_f_singularChainComplexMap_f`). When
both subspaces are empty, it commutes with the maps to $H_0$, by the naturality of
`baseChainsHomologyIso` and of the inverse of `circleBorel.singularChainsHomologyIsoOfIsEmpty`
(`circleBorel.singularChainsHomologyIsoOfIsEmpty_inv_naturality`); so, by Tau Ceti's
`TauCeti.singularHomologyMap_singularHomology₀ε`, it commutes with the augmentations.

## Main definitions

* `SymplecticGeometry.circleChains.baseChainsToHomology₀`: the map from degree $-1$ to
  $H_0(B(Y); R)$, for `P` with empty subspace.
* `SymplecticGeometry.circleChains.baseChainsAugmentation`: the augmentation.
* `SymplecticGeometry.circleChains.relChainsXZeroIsoBaseChainsX`: the relative `0`-chains of the
  Borel pair, as `(baseChains R).obj P` in degree $-1$.
* `SymplecticGeometry.circleChains.relChainsXZeroNatIsoBaseChainsX`: the same, as a natural
  isomorphism of functors on circle pairs, from Mathlib's
  `ComplexShape.Embedding.extendFunctorCompEvalIso`.
* `SymplecticGeometry.circleChains.baseChainsPointClass`: the `0`-simplex at a point of $B(Y)$.

## Main results

* `SymplecticGeometry.circleChains.d_comp_baseChainsAugmentation`: the augmentation vanishes on
  the image of the differential from degree $-2$, with its element form
  `d_comp_baseChainsAugmentation_apply`.
* `SymplecticGeometry.circleChains.baseChainsPointClass_comp_baseChainsAugmentation`: it sends
  the class of a point to `1`, with its element form
  `baseChainsPointClass_comp_baseChainsAugmentation_apply`.
* `singularChainComplexπ_f_comp_relChainsXZeroIsoBaseChainsX_hom_comp_baseChainsAugmentation`:
  the augmentation of a `0`-chain of $B(Y)$ is that of its homology class; and
  `SymplecticGeometry.circleChains.baseChainsAugmentation_extendXIso_inv_extendMap_f`, the same
  for a `0`-chain read in a degree of an extension of the singular chains.
* `baseChainsAugmentation_extendXIso_inv_extendXIso_inv_singularChainComplexπ_f`: the same for a
  `0`-chain of $B(Y)$ sent to the relative chains and then through the isomorphisms of the two
  extensions.
* `SymplecticGeometry.circleChains.exists_d_eq_sub_smul_baseChainsPointClass`: when $B(Y)$ is path
  connected, `x - ε(x) • [b]` is a boundary for every `x` of degree $-1$ and every point `b`.
* `SymplecticGeometry.circleChains.baseChainsPointClass_comp_baseChains_map_f`: point classes are
  natural, with its element form `baseChainsPointClass_comp_baseChains_map_f_apply`.
* `SymplecticGeometry.circleChains.relChainsXZeroIsoBaseChainsX_hom_naturality`: the map of
  `baseChains R` in degree $-1$ is the map of relative `0`-chains of the Borel pairs.
* `SymplecticGeometry.circleChains.baseChains_map_f_comp_baseChainsToHomology₀` and
  `SymplecticGeometry.circleChains.baseChains_map_f_comp_baseChainsAugmentation`: the map to
  $H_0(B(Y); R)$ and the augmentation are natural, for circle pairs with empty subspaces.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1 (the augmentation
  of singular chains, and Proposition 2.7 on $H_0$ of a path-connected space).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits HomologicalComplex TauCeti AlgebraicTopology

namespace SymplecticGeometry.circleChains

open CirclePair circleBorel

variable (R : Type u) [CommRing R] (P : CirclePair.{u})

/-- The differential of `baseChains R` from cochain degree `-1` vanishes: its target, in degree
`0`, is zero. -/
theorem baseChains_obj_d_neg_one_zero : ((baseChains R).obj P).d (-1) 0 = 0 :=
  (isZero_baseChains_obj_X R P le_rfl).eq_of_tgt _ _

/-- The relative singular chains of the Borel pair, as `baseChains` writes them. -/
private abbrev relChains : ChainComplex (ModuleCat.{u} R) ℕ :=
  ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj (base.obj P)

/-- `(baseChains R).obj P`, written as the two extensions of `relChains R P`, so that `rw` and
`simp` can use the lemmas on extensions. -/
private abbrev extChains : CochainComplex (ModuleCat.{u} R) ℤ :=
  ((relChains R P).extend (ComplexShape.embeddingDownAdd (Module.finrank ℝ (ULift.{u} ℂ)))).extend
    (ComplexShape.embeddingUpIntLE 1)

private lemma embeddingUpIntLE_f_finrank :
    (ComplexShape.embeddingUpIntLE 1).f (0 + Module.finrank ℝ (ULift.{u} ℂ)) = -1 := by
  simp [ComplexShape.embeddingUpIntLE, ComplexShape.Embedding.mk']

/-- **The relative `0`-chains in degree `-1`, naturally.** The natural isomorphism from the
relative singular `0`-chains of the Borel pair to `baseChains R` in cochain degree `-1`: the
inverses of Mathlib's isomorphisms `ComplexShape.Embedding.extendFunctorCompEvalIso` of the two
extensions, whiskered by the functors that `baseChains R` applies before each. -/
def relChainsXZeroNatIsoBaseChainsX :
    base ⋙ (TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R) ⋙
        HomologicalComplex.eval _ _ 0 ≅
      baseChains R ⋙ HomologicalComplex.eval _ _ (-1) :=
  (Functor.isoWhiskerLeft (base ⋙ (TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj
      (ModuleCat.of R R) ⋙
        (ComplexShape.embeddingDownAdd (Module.finrank ℝ (ULift.{u} ℂ))).extendFunctor _)
      ((ComplexShape.embeddingUpIntLE 1).extendFunctorCompEvalIso _
        embeddingUpIntLE_f_finrank.{u}) ≪≫
    Functor.isoWhiskerLeft (base ⋙ (TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj
      (ModuleCat.of R R))
      ((ComplexShape.embeddingDownAdd (Module.finrank ℝ (ULift.{u} ℂ))).extendFunctorCompEvalIso
        _ (ComplexShape.embeddingDownAdd_f _ 0))).symm

/-- `relChainsXZeroNatIsoBaseChainsX` is the inverse of the composite of the two whiskered
isomorphisms `ComplexShape.Embedding.extendFunctorCompEvalIso`. -/
lemma relChainsXZeroNatIsoBaseChainsX_def :
    relChainsXZeroNatIsoBaseChainsX R =
      (Functor.isoWhiskerLeft
          (base ⋙ (TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj
            (ModuleCat.of R R) ⋙
              (ComplexShape.embeddingDownAdd (Module.finrank ℝ (ULift.{u} ℂ))).extendFunctor _)
          ((ComplexShape.embeddingUpIntLE 1).extendFunctorCompEvalIso _
            (i := 0 + Module.finrank ℝ (ULift.{u} ℂ))
            (by simp [ComplexShape.embeddingUpIntLE, ComplexShape.Embedding.mk'])) ≪≫
        Functor.isoWhiskerLeft
          (base ⋙ (TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R))
          ((ComplexShape.embeddingDownAdd
            (Module.finrank ℝ (ULift.{u} ℂ))).extendFunctorCompEvalIso
              _ (ComplexShape.embeddingDownAdd_f _ 0))).symm :=
  (rfl)

/-- **The relative `0`-chains in degree `-1`.** The isomorphism from the relative singular
`0`-chains $C_0(B(Y), B(Y'); R)$ of the Borel pair of `P` to `(baseChains R).obj P` in cochain
degree `-1`: the component at `P` of `relChainsXZeroNatIsoBaseChainsX`. -/
def relChainsXZeroIsoBaseChainsX :
    (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
      (base.obj P)).X 0 ≅ ((baseChains R).obj P).X (-1) :=
  (relChainsXZeroNatIsoBaseChainsX R).app P

/-- `relChainsXZeroIsoBaseChainsX R P` is the component at `P` of
`relChainsXZeroNatIsoBaseChainsX R`. -/
lemma relChainsXZeroIsoBaseChainsX_def :
    relChainsXZeroIsoBaseChainsX R P = (relChainsXZeroNatIsoBaseChainsX R).app P :=
  (rfl)

/-- The forward map of `relChainsXZeroIsoBaseChainsX` is the inverse of the isomorphism of the
extension along `ComplexShape.embeddingDownAdd 2` in degree `2`, then that of the extension along
`ComplexShape.embeddingUpIntLE 1` in degree `-1`, then the cast along `baseChains_obj`. -/
lemma relChainsXZeroIsoBaseChainsX_hom :
    (relChainsXZeroIsoBaseChainsX R P).hom =
      ((((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj
          (ModuleCat.of R R)).obj (base.obj P)).extendXIso
          (ComplexShape.embeddingDownAdd (Module.finrank ℝ (ULift.{u} ℂ)))
          (ComplexShape.embeddingDownAdd_f _ 0)).inv ≫
        (((((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj
          (ModuleCat.of R R)).obj (base.obj P)).extend (ComplexShape.embeddingDownAdd
          (Module.finrank ℝ (ULift.{u} ℂ)))).extendXIso
            (ComplexShape.embeddingUpIntLE 1) (i := 0 + Module.finrank ℝ (ULift.{u} ℂ))
            (by simp [ComplexShape.embeddingUpIntLE, ComplexShape.Embedding.mk'])).inv ≫
        eqToHom (congrArg (fun K => K.X (-1)) (baseChains_obj R P)).symm :=
  (rfl)

section IsEmpty

variable [IsEmpty (forget.obj P).snd]

/-- **The homology class of a `0`-chain of the orbit pair.** For a circle pair `P` with empty
subspace, every element of `(baseChains R).obj P` in cochain degree `-1`, a singular `0`-chain of
$B(Y)$, is a cycle; this is its class in the singular homology $H_0(B(Y); R)$: its class in the
cohomology of degree `-1`, read in $H_0(B(Y), \emptyset; R)$ by `baseChainsHomologyIso` and then
in $H_0(B(Y); R)$ through `circleBorel.singularChainsHomologyIsoOfIsEmpty`. -/
def baseChainsToHomology₀ :
    ((baseChains R).obj P).X (-1) ⟶
      ((singularHomologyFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)).obj (baseSpace P) :=
  (((baseChains R).obj P).iCyclesIso (-1) 0 (by simp) (baseChains_obj_d_neg_one_zero R P)).inv ≫
    ((baseChains R).obj P).homologyπ (-1) ≫
      ((baseChainsHomologyIso R 0).app P ≪≫
        eqToIso (TopPair.singularHomologyFunctor_obj (base.obj P) (ModuleCat.of R R) 0) ≪≫
          (singularChainsHomologyIsoOfIsEmpty R P 0).symm ≪≫ eqToIso (show
            ((singularChains R).obj (baseSpace P)).homology 0 =
              ((singularHomologyFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)).obj
                (baseSpace P) from rfl)).hom

/-- `baseChainsToHomology₀` takes the class in the cohomology of degree `-1`, then applies
`baseChainsHomologyIso` and the inverse of `circleBorel.singularChainsHomologyIsoOfIsEmpty`, and
ends with the cast from the homology of `singularChains R` to Mathlib's
`singularHomologyFunctor`. -/
lemma baseChainsToHomology₀_def :
    baseChainsToHomology₀ R P =
      (((baseChains R).obj P).iCyclesIso (-1) 0 (by simp)
          (baseChains_obj_d_neg_one_zero R P)).inv ≫
        ((baseChains R).obj P).homologyπ (-1) ≫
          ((baseChainsHomologyIso R 0).app P ≪≫
            eqToIso (TopPair.singularHomologyFunctor_obj (base.obj P) (ModuleCat.of R R) 0) ≪≫
              (singularChainsHomologyIsoOfIsEmpty R P 0).symm ≪≫ eqToIso (show
                ((singularChains R).obj (baseSpace P)).homology 0 =
                  ((singularHomologyFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)).obj
                    (baseSpace P) from rfl)).hom :=
  (rfl)

/-- **The augmentation of the `0`-chains of the orbit pair.** For a circle pair `P` with empty
subspace, the `R`-linear map from `(baseChains R).obj P` in cochain degree `-1`, the singular
`0`-chains of $B(Y)$, to `R` that sends each `0`-simplex to `1`
(`baseChainsPointClass_comp_baseChainsAugmentation_apply`): `baseChainsToHomology₀` followed by
Mathlib's augmentation `TopCat.singularHomology₀ε`. -/
def baseChainsAugmentation : ((baseChains R).obj P).X (-1) ⟶ ModuleCat.of R R :=
  baseChainsToHomology₀ R P ≫ (baseSpace P).singularHomology₀ε (ModuleCat.of R R)

/-- `baseChainsAugmentation` is `baseChainsToHomology₀` followed by the augmentation of
$H_0(B(Y); R)$. -/
lemma baseChainsAugmentation_def :
    baseChainsAugmentation R P =
      baseChainsToHomology₀ R P ≫ (baseSpace P).singularHomology₀ε (ModuleCat.of R R) :=
  (rfl)

end IsEmpty

/-- **The class of a point in the `0`-chains of the orbit pair.** For a point `b` of $B(Y)$, the
map `R ⟶ ((baseChains R).obj P).X (-1)` sending `r` to `r` times the singular `0`-simplex at `b`,
read in the relative chains of the Borel pair. -/
def baseChainsPointClass (b : baseSpace P) : ModuleCat.of R R ⟶ ((baseChains R).obj P).X (-1) :=
  SSet.ιChainComplex (X := (TopPair.toSSetPair.obj (base.obj P)).right)
      (TopCat.toSSetObj₀Equiv.symm b) ≫
    ((base.obj P).singularChainComplexπ (ModuleCat.of R R)).f 0 ≫
    (eqToHom (TopPair.singularChainComplexFunctor_obj_obj (base.obj P)
      (ModuleCat.of R R)).symm).f 0 ≫
    (relChainsXZeroIsoBaseChainsX R P).hom

/-- `baseChainsPointClass R P b` is the vertex `b` of the singular simplicial set of $B(Y)$, as a
`0`-chain with coefficients in `R`, sent to the relative chains of the Borel pair and then to
cochain degree `-1` by `relChainsXZeroIsoBaseChainsX`. -/
lemma baseChainsPointClass_def (b : baseSpace P) :
    baseChainsPointClass R P b =
      SSet.ιChainComplex (X := (TopPair.toSSetPair.obj (base.obj P)).right)
          (TopCat.toSSetObj₀Equiv.symm b) ≫
        ((base.obj P).singularChainComplexπ (ModuleCat.of R R)).f 0 ≫
        (eqToHom (TopPair.singularChainComplexFunctor_obj_obj (base.obj P)
          (ModuleCat.of R R)).symm).f 0 ≫
        (relChainsXZeroIsoBaseChainsX R P).hom :=
  (rfl)

/-- Transporting a degree-zero chain along an equation of chain complexes does not change its
homology class. -/
private lemma eqToHom_f_zero_cycles₀Iso_inv_homologyπ {A B : ChainComplex (ModuleCat.{u} R) ℕ}
    (h : A = B) (h' : B.homology 0 = A.homology 0) :
    (eqToHom h).f 0 ≫ B.cycles₀Iso.inv ≫ B.homologyπ 0 ≫ eqToHom h' =
      A.cycles₀Iso.inv ≫ A.homologyπ 0 := by
  subst h
  simp

/-- Transporting an element of degree `i` along an equation `K = L` of cochain complexes, at a
degree where both differentials out of `i` vanish, and then taking its homology class and applying
`φ`, is taking its homology class in `K` and applying the transport `φ'` of `φ`. -/
@[reassoc]
private lemma eqToHom_X_comp_iCyclesIso_inv_comp_homologyπ_comp
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (h : K = L) (i j : ℤ)
    (hij : (ComplexShape.up ℤ).next i = j) (hK : K.d i j = 0) (hL : L.d i j = 0)
    {Z : ModuleCat.{u} R} {φ : L.homology i ⟶ Z} {φ' : K.homology i ⟶ Z}
    (hφ : eqToHom (congrArg (fun M => M.homology i) h) ≫ φ = φ') :
    eqToHom (congrArg (fun M => M.X i) h) ≫ (L.iCyclesIso i j hij hL).inv ≫ L.homologyπ i ≫ φ =
      (K.iCyclesIso i j hij hK).inv ≫ K.homologyπ i ≫ φ' := by
  subst h hφ
  simp

variable {R P}

/-- `baseChainsToHomology₀` vanishes on the image of the differential from degree `-2`: every
element of degree `-1` is a cycle, and a boundary has zero homology class. -/
@[reassoc (attr := simp)]
theorem d_comp_baseChainsToHomology₀ [IsEmpty (forget.obj P).snd] :
    ((baseChains R).obj P).d (-2) (-1) ≫ baseChainsToHomology₀ R P = 0 := by
  rw [baseChainsToHomology₀_def, ← ((baseChains R).obj P).toCycles_i (-2) (-1), Category.assoc,
    iCyclesIso_hom_inv_id_assoc, toCycles_comp_homologyπ_assoc, zero_comp]

/-- **The augmentation vanishes on boundaries**: `baseChainsAugmentation` vanishes on the image of
the differential from degree `-2`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem d_comp_baseChainsAugmentation [IsEmpty (forget.obj P).snd] :
    ((baseChains R).obj P).d (-2) (-1) ≫ baseChainsAugmentation R P = 0 := by
  rw [baseChainsAugmentation_def, d_comp_baseChainsToHomology₀_assoc, zero_comp]

/-- `simp` uses the element form `d_comp_baseChainsAugmentation_apply`. -/
example [IsEmpty (forget.obj P).snd] (y : ((baseChains R).obj P).X (-2)) :
    baseChainsAugmentation R P (((baseChains R).obj P).d (-2) (-1) y) = 0 := by
  simp

/-- The class in $H_0(B(Y); R)$ of a singular `0`-chain of $B(Y)$, sent to the relative chains of
the Borel pair and then to degree `-1` by `relChainsXZeroIsoBaseChainsX`, is its homology class. -/
theorem singularChainComplexπ_f_comp_relChainsXZeroIsoBaseChainsX_hom_comp_baseChainsToHomology₀
    [IsEmpty (forget.obj P).snd] :
    ((base.obj P).singularChainComplexπ (ModuleCat.of R R)).f 0 ≫
      (eqToHom (TopPair.singularChainComplexFunctor_obj_obj (base.obj P)
        (ModuleCat.of R R)).symm).f 0 ≫
      (relChainsXZeroIsoBaseChainsX R P).hom ≫ baseChainsToHomology₀ R P =
    ((TopPair.toSSetPair.obj (base.obj P)).right.chainComplex
      (ModuleCat.of R R)).cycles₀Iso.inv ≫
      ((TopPair.toSSetPair.obj (base.obj P)).right.chainComplex
        (ModuleCat.of R R)).homologyπ 0 := by
  have hd : (extChains R P).d (-1) 0 = 0 := by
    have := baseChains_obj_d_neg_one_zero R P
    rwa [baseChains_obj] at this
  -- A `0`-chain, as a cycle of `extChains R P`: the chain, sent to the degree-zero cycles of the
  -- relative chains and then along the cycle isomorphisms of the two extensions.
  have hA : ((relChains R P).extendXIso
          (ComplexShape.embeddingDownAdd (Module.finrank ℝ (ULift.{u} ℂ)))
          (ComplexShape.embeddingDownAdd_f _ 0)).inv ≫
      (((relChains R P).extend (ComplexShape.embeddingDownAdd
          (Module.finrank ℝ (ULift.{u} ℂ)))).extendXIso
            (ComplexShape.embeddingUpIntLE 1) (embeddingUpIntLE_f_finrank.{u})).inv ≫
        ((extChains R P).iCyclesIso (-1) 0 (by simp) hd).inv =
      (relChains R P).cycles₀Iso.inv ≫
        ((relChains R P).extendCyclesIso
          (ComplexShape.embeddingDownAdd (Module.finrank ℝ (ULift.{u} ℂ)))
          (ComplexShape.embeddingDownAdd_f _ 0)).inv ≫
        (((relChains R P).extend (ComplexShape.embeddingDownAdd
          (Module.finrank ℝ (ULift.{u} ℂ)))).extendCyclesIso
            (ComplexShape.embeddingUpIntLE 1) (embeddingUpIntLE_f_finrank.{u})).inv := by
    refine (cancel_mono ((extChains R P).iCycles (-1))).1 ?_
    rw [Category.assoc, Category.assoc, iCyclesIso_inv_hom_id]
    simp
  have key : homologyMap ((base.obj P).singularChainComplexπ (ModuleCat.of R R)) 0 ≫
      (singularChainsHomologyIsoOfIsEmpty R P 0).inv = 𝟙 _ :=
    singularChainsHomologyπ_comp_singularChainsHomologyIsoOfIsEmpty_inv R P 0
  rw [relChainsXZeroIsoBaseChainsX_hom, baseChainsToHomology₀_def]
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Iso.app_hom, Category.assoc]
  -- `(baseChains R).obj P` is `extChains R P` by definition, so the cast between their homologies
  -- is the identity, and `baseChainsHomologyIso_hom_app` unfolds what follows it.
  rw [eqToHom_X_comp_iCyclesIso_inv_comp_homologyπ_comp_assoc R (baseChains_obj R P).symm (-1) 0
    (by simp) hd (baseChains_obj_d_neg_one_zero R P) ((congrArg (· ≫ _) (eqToHom_refl _ _)).trans
      ((Category.id_comp _).trans (baseChainsHomologyIso_hom_app R 0 P))), reassoc_of% hA]
  simp only [Category.assoc, homologyπ_extendHomologyIso_hom_assoc, Iso.inv_hom_id_assoc,
    eqToHom_trans_assoc]
  rw [reassoc_of% eqToHom_f_zero_cycles₀Iso_inv_homologyπ,
    ← ChainComplex.cycles₀Iso_inv_naturality_assoc, ← homologyπ_naturality_assoc, reassoc_of% key]
  -- The last cast is between two forms of the homology of $B(Y)$ that agree by definition, so
  -- the identities are removed by terms.
  exact congrArg _ ((congrArg _ ((Category.id_comp _).trans (eqToHom_refl _ _))).trans
    (Category.comp_id _))

/-- `singularChainComplexπ_f_comp_relChainsXZeroIsoBaseChainsX_hom_comp_baseChainsToHomology₀`
followed by a further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the target of `homologyπ 0` is spelled differently
-- from the source of `h`, so `Category.assoc` does not match the generated right side, which
-- keeps a composite `(_ ≫ _) ≫ h`.
theorem
  singularChainComplexπ_f_comp_relChainsXZeroIsoBaseChainsX_hom_comp_baseChainsToHomology₀_assoc
    [IsEmpty (forget.obj P).snd] {Z : ModuleCat.{u} R}
    (h : ((singularHomologyFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)).obj
      (baseSpace P) ⟶ Z) :
    ((base.obj P).singularChainComplexπ (ModuleCat.of R R)).f 0 ≫
      (eqToHom (TopPair.singularChainComplexFunctor_obj_obj (base.obj P)
        (ModuleCat.of R R)).symm).f 0 ≫
      (relChainsXZeroIsoBaseChainsX R P).hom ≫ baseChainsToHomology₀ R P ≫ h =
    ((TopPair.toSSetPair.obj (base.obj P)).right.chainComplex
      (ModuleCat.of R R)).cycles₀Iso.inv ≫
      ((TopPair.toSSetPair.obj (base.obj P)).right.chainComplex
        (ModuleCat.of R R)).homologyπ 0 ≫ h := by
  apply reassoc_of%
    @singularChainComplexπ_f_comp_relChainsXZeroIsoBaseChainsX_hom_comp_baseChainsToHomology₀

/-- The augmentation of a singular `0`-chain of $B(Y)$, sent to the relative chains of the Borel
pair and then to degree `-1` by `relChainsXZeroIsoBaseChainsX`, is the augmentation of its homology
class. -/
@[reassoc]
theorem singularChainComplexπ_f_comp_relChainsXZeroIsoBaseChainsX_hom_comp_baseChainsAugmentation
    [IsEmpty (forget.obj P).snd] :
    ((base.obj P).singularChainComplexπ (ModuleCat.of R R)).f 0 ≫
      (eqToHom (TopPair.singularChainComplexFunctor_obj_obj (base.obj P)
        (ModuleCat.of R R)).symm).f 0 ≫
      (relChainsXZeroIsoBaseChainsX R P).hom ≫ baseChainsAugmentation R P =
    ((TopPair.toSSetPair.obj (base.obj P)).right.chainComplex
      (ModuleCat.of R R)).cycles₀Iso.inv ≫
      ((TopPair.toSSetPair.obj (base.obj P)).right.chainComplex
        (ModuleCat.of R R)).homologyπ 0 ≫
        (TopPair.toSSetPair.obj (base.obj P)).right.homology₀ε (ModuleCat.of R R) := by
  rw [baseChainsAugmentation_def,
    singularChainComplexπ_f_comp_relChainsXZeroIsoBaseChainsX_hom_comp_baseChainsToHomology₀_assoc]
  -- Mathlib's `TopCat.singularHomology₀ε` is by definition `SSet.homology₀ε` of the singular
  -- simplicial set, and there is no lemma that says so.
  rfl

/-- The augmentation of a singular `0`-chain `y` of $B(Y)$, read in degree `m = 0 + 2` of the
extension of the singular chains along `ComplexShape.embeddingDownAdd 2` (the shift of
`baseChains`, written `Module.finrank ℝ (ULift ℂ)`), sent to the relative chains of the Borel pair
and then to `(baseChains R).obj P` in degree `-1`, is the augmentation of the homology class of
`y`. -/
theorem baseChainsAugmentation_extendXIso_inv_extendMap_f [IsEmpty (forget.obj P).snd]
    (m : ℕ) (hm : 0 + Module.finrank ℝ (ULift.{u} ℂ) = m)
    (h : (ComplexShape.embeddingUpIntLE 1).f m = -1)
    (y : (((TopCat.toSSet.obj (base.obj P).fst).chainComplex (ModuleCat.of R R)).extend
      (ComplexShape.embeddingDownAdd (Module.finrank ℝ (ULift.{u} ℂ)))).X m) :
    baseChainsAugmentation R P
      (((((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        (base.obj P)).extend (ComplexShape.embeddingDownAdd (Module.finrank ℝ (ULift.{u} ℂ)))
          |>.extendXIso (ComplexShape.embeddingUpIntLE 1) h).inv
        ((extendMap ((base.obj P).singularChainComplexπ (ModuleCat.of R R)) _ ≫
          extendMap (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm) _).f m y)) =
      (((TopCat.toSSet.obj (base.obj P).fst).chainComplex (ModuleCat.of R R)).cycles₀Iso.inv ≫
        ((TopCat.toSSet.obj (base.obj P).fst).chainComplex (ModuleCat.of R R)).homologyπ 0 ≫
          (TopCat.toSSet.obj (base.obj P).fst).homology₀ε (ModuleCat.of R R))
        ((((TopCat.toSSet.obj (base.obj P).fst).chainComplex (ModuleCat.of R R)).extendXIso
          _ ((ComplexShape.embeddingDownAdd_f _ 0).trans hm)).hom y) := by
  subst hm
  rw [comp_f, extendMap_f _ _ (ComplexShape.embeddingDownAdd_f _ 0),
    extendMap_f _ _ (ComplexShape.embeddingDownAdd_f _ 0)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have := ConcreteCategory.congr_hom
    (singularChainComplexπ_f_comp_relChainsXZeroIsoBaseChainsX_hom_comp_baseChainsAugmentation
      (R := R) (P := P)) ((((TopCat.toSSet.obj (base.obj P).fst).chainComplex
        (ModuleCat.of R R)).extendXIso _ (ComplexShape.embeddingDownAdd_f _ 0)).hom y)
  rw [relChainsXZeroIsoBaseChainsX_hom] at this
  -- The two sides differ in how they write the singular chains of $B(Y)$ and its homology, which
  -- agree by definition, and in a cast along `baseChains_obj`, which holds by `rfl`.
  exact this

/-- The augmentation of a singular `0`-chain `z` of $B(Y)$, sent to the relative chains of the
Borel pair, read in degree `m` of their extension along `ComplexShape.embeddingDownAdd 2` and then
in `(baseChains R).obj P` in degree `-1`, is the augmentation of the homology class of `z`. -/
theorem baseChainsAugmentation_extendXIso_inv_extendXIso_inv_singularChainComplexπ_f
    [IsEmpty (forget.obj P).snd] {m : ℕ}
    (hm : (ComplexShape.embeddingDownAdd (Module.finrank ℝ (ULift.{u} ℂ))).f 0 = m)
    (h : (ComplexShape.embeddingUpIntLE 1).f m = -1)
    (z : ((singularChains R).obj (base.obj P).fst).X 0) :
    baseChainsAugmentation R P
      (((((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        (base.obj P)).extend (ComplexShape.embeddingDownAdd (Module.finrank ℝ (ULift.{u} ℂ)))
          |>.extendXIso (ComplexShape.embeddingUpIntLE 1) h).inv
        (((((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
          (base.obj P)).extendXIso
            (ComplexShape.embeddingDownAdd (Module.finrank ℝ (ULift.{u} ℂ))) hm).inv
          ((eqToHom (TopPair.singularChainComplexFunctor_obj_obj (C := ModuleCat.{u} R)
              (base.obj P) (ModuleCat.of R R)).symm).f 0
            (((base.obj P).singularChainComplexπ (ModuleCat.of R R)).f 0 z)))) =
      (((TopCat.toSSet.obj (base.obj P).fst).chainComplex (ModuleCat.of R R)).cycles₀Iso.inv ≫
        ((TopCat.toSSet.obj (base.obj P).fst).chainComplex (ModuleCat.of R R)).homologyπ 0 ≫
          (TopCat.toSSet.obj (base.obj P).fst).homology₀ε (ModuleCat.of R R)) z := by
  have key := baseChainsAugmentation_extendXIso_inv_extendMap_f (R := R) (P := P) m
    ((ComplexShape.embeddingDownAdd_f _ 0).symm.trans hm) h
    ((((TopCat.toSSet.obj (base.obj P).fst).chainComplex (ModuleCat.of R R)).extendXIso
      (ComplexShape.embeddingDownAdd (Module.finrank ℝ (ULift.{u} ℂ))) hm).inv z)
  rw [comp_f, extendMap_f _ _ hm, extendMap_f _ _ hm, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc] at key
  -- The right side of `key` applies the isomorphism of the extension and then its inverse, with
  -- the equation of indices proved in two ways; `rw` does not match that pair.
  erw [Iso.inv_hom_id_apply] at key
  refine Eq.trans ?_ key
  congr 2
  exact (ConcreteCategory.congr_hom (Iso.inv_hom_id_assoc
    (((TopCat.toSSet.obj (base.obj P).fst).chainComplex (ModuleCat.of R R)).extendXIso
      (ComplexShape.embeddingDownAdd (Module.finrank ℝ (ULift.{u} ℂ))) hm)
    (((base.obj P).singularChainComplexπ (ModuleCat.of R R)).f 0 ≫
      (eqToHom (TopPair.singularChainComplexFunctor_obj_obj (C := ModuleCat.{u} R)
        (base.obj P) (ModuleCat.of R R)).symm).f 0 ≫
      ((((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj
        (ModuleCat.of R R)).obj (base.obj P)).extendXIso
          (ComplexShape.embeddingDownAdd (Module.finrank ℝ (ULift.{u} ℂ))) hm).inv)) z).symm

/-- The class in $H_0(B(Y); R)$ of the `0`-simplex at a point `b` is Tau Ceti's class of the
point, `TauCeti.singularHomology₀Section`. -/
@[reassoc (attr := simp)]
theorem baseChainsPointClass_comp_baseChainsToHomology₀ [IsEmpty (forget.obj P).snd]
    (b : baseSpace P) :
    baseChainsPointClass R P b ≫ baseChainsToHomology₀ R P =
      singularHomology₀Section (ModuleCat.of R R) b := by
  rw [baseChainsPointClass_def, Category.assoc, Category.assoc, Category.assoc,
    singularChainComplexπ_f_comp_relChainsXZeroIsoBaseChainsX_hom_comp_baseChainsToHomology₀]
  -- The vertex lies in the singular simplicial set of `(base.obj P).fst`, which is that of
  -- `baseSpace P` only after unfolding, so Tau Ceti's lemma is applied by `exact`.
  exact (SSet.ιChainComplex_cycles₀Iso_inv_homologyπ _ _).trans
    (singularHomology₀Section_def _ b).symm

/-- The augmentation sends the class of a point to `1`: `baseChainsPointClass R P b` followed by
`baseChainsAugmentation R P` is the identity of `R`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem baseChainsPointClass_comp_baseChainsAugmentation [IsEmpty (forget.obj P).snd]
    (b : baseSpace P) :
    baseChainsPointClass R P b ≫ baseChainsAugmentation R P = 𝟙 _ := by
  rw [baseChainsAugmentation_def, baseChainsPointClass_comp_baseChainsToHomology₀_assoc,
    singularHomology₀Section_singularHomology₀ε]

/-- `simp` uses the element form `baseChainsPointClass_comp_baseChainsAugmentation_apply`: the
augmentation sends `r` times the `0`-simplex at a point to `r`. -/
example [IsEmpty (forget.obj P).snd] (b : baseSpace P) (r : R) :
    baseChainsAugmentation R P (baseChainsPointClass R P b r) = r := by
  simp

/-- Two elements of degree `-1` with the same class in $H_0(B(Y); R)$ differ by a boundary, the
differential of an element of degree `-2`. -/
theorem exists_d_eq_sub_of_baseChainsToHomology₀_eq [IsEmpty (forget.obj P).snd]
    (x x' : ((baseChains R).obj P).X (-1))
    (h : baseChainsToHomology₀ R P x = baseChainsToHomology₀ R P x') :
    ∃ y : ((baseChains R).obj P).X (-2), ((baseChains R).obj P).d (-2) (-1) y = x - x' := by
  rw [baseChainsToHomology₀_def, ModuleCat.comp_apply, ModuleCat.comp_apply,
    ModuleCat.comp_apply, ModuleCat.comp_apply] at h
  have hπ := (ModuleCat.mono_iff_injective _).1 inferInstance h
  obtain ⟨y, hy⟩ :=
    (((baseChains R).obj P).moduleCat_homologyπ_eq_iff (m := -2) (by simp) _ _).1 hπ
  have e (z : ((baseChains R).obj P).X (-1)) : ((baseChains R).obj P).iCycles (-1)
      ((((baseChains R).obj P).iCyclesIso (-1) 0 (by simp)
        (baseChains_obj_d_neg_one_zero R P)).inv z) = z :=
    ConcreteCategory.congr_hom (((baseChains R).obj P).iCyclesIso_inv_hom_id _ _ _ _) z
  exact ⟨y, hy.trans (congrArg₂ (· - ·) (e x) (e x'))⟩

/-- **A `0`-chain of a path-connected orbit space is homologous to a multiple of a point.** For
a circle pair `P` with empty subspace whose Borel construction $B(Y)$ is path connected, every
element `x` of `(baseChains R).obj P` in degree `-1` differs from its augmentation times the class
of any point `b` by the differential of an element of degree `-2`. -/
theorem exists_d_eq_sub_smul_baseChainsPointClass [IsEmpty (forget.obj P).snd]
    [PathConnectedSpace (baseSpace P)] (x : ((baseChains R).obj P).X (-1)) (b : baseSpace P) :
    ∃ y : ((baseChains R).obj P).X (-2), ((baseChains R).obj P).d (-2) (-1) y =
      x - baseChainsAugmentation R P x • baseChainsPointClass R P b 1 := by
  refine exists_d_eq_sub_of_baseChainsToHomology₀_eq _ _ ?_
  rw [map_smul, ← ModuleCat.comp_apply (baseChainsPointClass R P b),
    baseChainsPointClass_comp_baseChainsToHomology₀, baseChainsAugmentation_def,
    ModuleCat.comp_apply]
  exact singularHomology₀_eq_smul_singularHomology₀Section b _

/-- `relChainsXZeroIsoBaseChainsX` is natural: for a morphism of circle pairs `f : P ⟶ Q`, the map
of `baseChains R` in degree `-1` is, through these isomorphisms, the map in degree `0` of the
relative chains of the Borel pairs along `circleBorel.base.map f`. -/
@[reassoc]
theorem relChainsXZeroIsoBaseChainsX_hom_naturality {Q : CirclePair.{u}} (f : P ⟶ Q) :
    (relChainsXZeroIsoBaseChainsX R P).hom ≫ ((baseChains R).map f).f (-1) =
      (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj
          (ModuleCat.of R R)).map (base.map f)).f 0 ≫ (relChainsXZeroIsoBaseChainsX R Q).hom :=
  -- `relChainsXZeroIsoBaseChainsX` is by definition the component of
  -- `relChainsXZeroNatIsoBaseChainsX`, and the maps of the composite functors are those above.
  ((relChainsXZeroNatIsoBaseChainsX R).hom.naturality f).symm

/-- **Point classes are natural**: for a morphism of circle pairs `f : P ⟶ Q`, the map of
`baseChains R` in degree `-1` sends the class of a point `b` of $B(Y)$ to the class of its image
under the map of orbit spaces `circleBorel.baseSpaceMap f`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem baseChainsPointClass_comp_baseChains_map_f {Q : CirclePair.{u}} (f : P ⟶ Q)
    (b : baseSpace P) :
    baseChainsPointClass R P b ≫ ((baseChains R).map f).f (-1) =
      baseChainsPointClass R Q (baseSpaceMap f b) := by
  -- Read in Tau Ceti's relative chain complexes, the map is `TopPair.singularChainComplexMap`.
  have hmap : (eqToHom (TopPair.singularChainComplexFunctor_obj_obj (base.obj P)
        (ModuleCat.of R R)).symm).f 0 ≫
      (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj
          (ModuleCat.of R R)).map (base.map f)).f 0 =
      (TopPair.singularChainComplexMap (base.map f) (ModuleCat.of R R)).f 0 ≫
        (eqToHom (TopPair.singularChainComplexFunctor_obj_obj (base.obj Q)
          (ModuleCat.of R R)).symm).f 0 := by
    simp
  rw [baseChainsPointClass_def, baseChainsPointClass_def, Category.assoc, Category.assoc,
    Category.assoc, relChainsXZeroIsoBaseChainsX_hom_naturality, reassoc_of% hmap,
    reassoc_of% (TopPair.ιChainComplex_singularChainComplexπ_f_singularChainComplexMap_f
      (base.map f) (ModuleCat.of R R) (TopCat.toSSetObj₀Equiv.symm b))]
  congr 2
  exact (TopCat.toSSet_map_app_toSSetObj₀Equiv_symm _ b).trans
    (congrArg TopCat.toSSetObj₀Equiv.symm (base_map_fst_apply f b))

/-- `simp` uses the element form `baseChainsPointClass_comp_baseChains_map_f_apply`. -/
example {Q : CirclePair.{u}} (f : P ⟶ Q) (b : baseSpace P) (r : R) :
    ((baseChains R).map f).f (-1) (baseChainsPointClass R P b r) =
      baseChainsPointClass R Q (baseSpaceMap f b) r := by
  simp

section IsEmpty

variable [IsEmpty (forget.obj P).snd]

/-- **The map to $H_0$ is natural**: for a morphism of circle pairs `f : P ⟶ Q` with empty
subspaces, the map of `baseChains R` in degree `-1` followed by `baseChainsToHomology₀` at `Q` is
`baseChainsToHomology₀` at `P` followed by the map of singular homology induced by the map of orbit
spaces `circleBorel.baseSpaceMap f`. -/
@[reassoc]
theorem baseChains_map_f_comp_baseChainsToHomology₀ {Q : CirclePair.{u}}
    [IsEmpty (forget.obj Q).snd] (f : P ⟶ Q) :
    ((baseChains R).map f).f (-1) ≫ baseChainsToHomology₀ R Q =
      baseChainsToHomology₀ R P ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)).map
          (baseSpaceMap f) := by
  have h₁ : ((baseChains R).map f).f (-1) ≫ (((baseChains R).obj Q).iCyclesIso (-1) 0
      (by simp) (baseChains_obj_d_neg_one_zero R Q)).inv =
      (((baseChains R).obj P).iCyclesIso (-1) 0 (by simp)
        (baseChains_obj_d_neg_one_zero R P)).inv ≫ cyclesMap ((baseChains R).map f) (-1) := by
    rw [← cancel_mono (iCycles _ _)]
    simp
  have h₂ : homologyMap ((baseChains R).map f) (-1) ≫ (baseChainsHomologyIso R 0).hom.app Q =
      (baseChainsHomologyIso R 0).hom.app P ≫
        (TopPair.singularHomologyFunctor (ModuleCat.of R R) 0).map (base.map f) :=
    (baseChainsHomologyIso R 0).hom.naturality f
  rw [baseChainsToHomology₀_def, baseChainsToHomology₀_def, reassoc_of% h₁]
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Iso.app_hom, Category.assoc]
  rw [← homologyπ_naturality_assoc, reassoc_of% h₂, TopPair.singularHomologyFunctor_map]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    singularChainsHomologyIsoOfIsEmpty_inv_naturality_assoc]
  -- Mathlib's `singularHomologyFunctor` is by definition the homology of `singularChains R`, so
  -- the map it gives and the cast to it agree with `homologyMap` and the cast only by unfolding it.
  rfl

/-- **The augmentation is natural**: for a morphism of circle pairs `f : P ⟶ Q` with empty
subspaces, the map of `baseChains R` in degree `-1` followed by the augmentation at `Q` is the
augmentation at `P`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem baseChains_map_f_comp_baseChainsAugmentation {Q : CirclePair.{u}}
    [IsEmpty (forget.obj Q).snd] (f : P ⟶ Q) :
    ((baseChains R).map f).f (-1) ≫ baseChainsAugmentation R Q = baseChainsAugmentation R P := by
  rw [baseChainsAugmentation_def, baseChainsAugmentation_def,
    baseChains_map_f_comp_baseChainsToHomology₀_assoc, singularHomologyMap_singularHomology₀ε]

/-- `simp` uses the element form `baseChains_map_f_comp_baseChainsAugmentation_apply`. -/
example {Q : CirclePair.{u}} [IsEmpty (forget.obj Q).snd] (f : P ⟶ Q)
    (x : ((baseChains R).obj P).X (-1)) :
    baseChainsAugmentation R Q (((baseChains R).map f).f (-1) x) =
      baseChainsAugmentation R P x := by
  simp

end IsEmpty

end SymplecticGeometry.circleChains
