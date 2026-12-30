/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocallyConstant
public import TauCeti.AlgebraicTopology.Singular.EquivariantChains
public import SymplecticGeometry.AlgebraicTopology.Singular.PairMap

/-!
# Multiplication of relative and invariant chains by a locally constant function

For a topological pair `P = (X, A)`, an object `M` of an `R`-linear category `C` with coproducts
and a locally constant function `d : X → R`, multiplication by `d` on the singular chains of `X`
(`TauCeti.singularChainLocallyConstantSmul`) sends the chains of `A` to chains of `A`, so it
passes to the relative chains: `TopPair.singularChainLocallyConstantSmul P M d`, an endomorphism
of `C(X, A; M)`.

For an action `P` of a monoid `G` on a pair and an action `L` of `G` on coefficients, a locally
constant function on the ambient space that is invariant under `G` gives an endomorphism
`TopPair.diagonalChainActionLocallyConstantSmul` of Tau Ceti's diagonal action
`TopPair.diagonalChainAction L P` on relative chains, and hence, through `limMap`, a chain map of
the invariant relative chains.

Main results:

* `TopPair.singularChainComplexπFst_singularChainLocallyConstantSmul`: the relative multiplication
  is the absolute one followed by the quotient map;
* `TopPair.singularChainLocallyConstantSmul_const`, `_zero`, `_one`, `_add`, `_neg`, `_sub`,
  `_mul` and `_comm`: the relative multiplication for constants, sums, differences and products;
* `TopPair.singularChainLocallyConstantSmul_naturality` and
  `TopPair.singularChainLocallyConstantSmul_coefficient_naturality`: compatibility with maps of
  pairs and with changes of coefficients;
* `TopPair.diagonalChainActionLocallyConstantSmul_app_comp_eqToHom` and
  `TopPair.limMap_diagonalChainActionLocallyConstantSmul_π_comp_eqToHom`: the endomorphism of the
  action, and the induced map of invariant chains, read in the relative chain complex;
* `TopPair.diagonalChainActionLocallyConstantSmul_one` and
  `TopPair.diagonalChainActionLocallyConstantSmul_mul`: the function `1` gives the identity, and a
  product gives the composite;
* `TopPair.diagonalChainActionMap_comp_diagonalChainActionLocallyConstantSmul` and its form on
  invariant chains
  `TopPair.limMap_diagonalChainActionMap_comp_limMap_diagonalChainActionLocallyConstantSmul`:
  naturality in equivariant maps of pairs `τ : P ⟶ P'`, for functions `d` on `P` and `d'` on `P'`
  with `d` the pullback of `d'` along `τ`; when `τ` is the identity on the ambient spaces, this
  says that `d` and `d'` are the same function.

The proof of `TopPair.limMap_diagonalChainActionLocallyConstantSmul_π_comp_eqToHom` follows that of
Tau Ceti's `TopPair.limMap_diagonalChainActionMap_π_comp_eqToHom`, for an endomorphism of the
action in place of the chain map of an equivariant map of pairs.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v u u'

namespace TopPair

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] {R : Type u'}
  [Semiring R] [Linear R C]

section Relative

variable (P : TopPair.{w}) (M : C)

private lemma singularChainLocallyConstantSmul_comp_singularChainComplexπFst_cond
    (d : LocallyConstant P.fst R) :
    SSet.chainComplexMap (TopCat.toSSet.map P.map) M ≫
        TauCeti.singularChainLocallyConstantSmul M d ≫ P.singularChainComplexπFst M =
      0 ≫ TauCeti.singularChainLocallyConstantSmul M d ≫ P.singularChainComplexπFst M := by
  rw [zero_comp,
    ← TauCeti.singularChainLocallyConstantSmul_naturality_assoc,
    chainComplexMap_comp_singularChainComplexπ_of_fac M P P.map (𝟙 _) (Category.id_comp _),
    comp_zero]

/-- **Multiplication of relative singular chains by a locally constant function.** For a pair
`P = (X, A)` and a locally constant `d : X → R`, the endomorphism of the relative chains
`C(X, A; M)` induced by multiplication by `d` on the chains of `X`, which maps the chains of `A`
to chains of `A`. -/
def singularChainLocallyConstantSmul (d : LocallyConstant P.fst R) :
    P.singularChainComplex M ⟶ P.singularChainComplex M :=
  Cofork.IsColimit.desc ((toSSetPair.obj P).isColimitCokernelCoforkChainComplex M)
    (TauCeti.singularChainLocallyConstantSmul M d ≫ P.singularChainComplexπFst M)
    (singularChainLocallyConstantSmul_comp_singularChainComplexπFst_cond P M d)

/-- Through the quotient map from the chains of `X` to the relative chains, multiplication by
`d` on relative chains is multiplication by `d` on the chains of `X`. -/
@[reassoc (attr := simp)]
lemma singularChainComplexπFst_singularChainLocallyConstantSmul (d : LocallyConstant P.fst R) :
    P.singularChainComplexπFst M ≫ P.singularChainLocallyConstantSmul M d =
      TauCeti.singularChainLocallyConstantSmul M d ≫ P.singularChainComplexπFst M :=
  Cofork.IsColimit.π_desc ((toSSetPair.obj P).isColimitCokernelCoforkChainComplex M)

/-- A constant function `r` acts on relative chains as the scalar `r`. -/
@[simp]
lemma singularChainLocallyConstantSmul_const (r : R) :
    P.singularChainLocallyConstantSmul M (LocallyConstant.const P.fst r) = r • 𝟙 _ := by
  refine (cancel_epi (P.singularChainComplexπFst M)).1 ?_
  simp

@[simp]
lemma singularChainLocallyConstantSmul_zero :
    P.singularChainLocallyConstantSmul M (0 : LocallyConstant P.fst R) = 0 := by
  refine (cancel_epi (P.singularChainComplexπFst M)).1 ?_
  simp

@[simp]
lemma singularChainLocallyConstantSmul_one :
    P.singularChainLocallyConstantSmul M (1 : LocallyConstant P.fst R) = 𝟙 _ := by
  refine (cancel_epi (P.singularChainComplexπFst M)).1 ?_
  simp

@[simp]
lemma singularChainLocallyConstantSmul_add (d e : LocallyConstant P.fst R) :
    P.singularChainLocallyConstantSmul M (d + e) =
      P.singularChainLocallyConstantSmul M d + P.singularChainLocallyConstantSmul M e := by
  refine (cancel_epi (P.singularChainComplexπFst M)).1 ?_
  simp

@[simp]
lemma singularChainLocallyConstantSmul_neg {R : Type u'} [Ring R] [Linear R C]
    (d : LocallyConstant P.fst R) :
    P.singularChainLocallyConstantSmul M (-d) = -P.singularChainLocallyConstantSmul M d := by
  refine (cancel_epi (P.singularChainComplexπFst M)).1 ?_
  simp

@[simp]
lemma singularChainLocallyConstantSmul_sub {R : Type u'} [Ring R] [Linear R C]
    (d e : LocallyConstant P.fst R) :
    P.singularChainLocallyConstantSmul M (d - e) =
      P.singularChainLocallyConstantSmul M d - P.singularChainLocallyConstantSmul M e := by
  refine (cancel_epi (P.singularChainComplexπFst M)).1 ?_
  simp

/-- The product `d * e` acts on relative chains as multiplication by `d` followed by
multiplication by `e`; for a commutative `R` the order does not matter, by
`TopPair.singularChainLocallyConstantSmul_comm`. -/
lemma singularChainLocallyConstantSmul_mul (d e : LocallyConstant P.fst R) :
    P.singularChainLocallyConstantSmul M (d * e) =
      P.singularChainLocallyConstantSmul M d ≫ P.singularChainLocallyConstantSmul M e := by
  refine (cancel_epi (P.singularChainComplexπFst M)).1 ?_
  simp [TauCeti.singularChainLocallyConstantSmul_mul]

/-- For a commutative `R`, multiplications of relative chains by two locally constant functions
commute. -/
lemma singularChainLocallyConstantSmul_comm {R : Type u'} [CommSemiring R] [Linear R C]
    (d e : LocallyConstant P.fst R) :
    P.singularChainLocallyConstantSmul M d ≫ P.singularChainLocallyConstantSmul M e =
      P.singularChainLocallyConstantSmul M e ≫ P.singularChainLocallyConstantSmul M d := by
  rw [← singularChainLocallyConstantSmul_mul, ← singularChainLocallyConstantSmul_mul, mul_comm]

variable {P} in
/-- Multiplication by `d` on relative chains commutes with the chain map of a map of pairs
`f : P ⟶ P'`, once `d` is pulled back along the map of ambient spaces. -/
@[reassoc]
lemma singularChainLocallyConstantSmul_naturality {P' : TopPair.{w}} (f : P ⟶ P')
    (d : LocallyConstant P'.fst R) :
    P.singularChainLocallyConstantSmul M (d.comap (Hom.fst f).hom) ≫ singularChainComplexMap f M =
      singularChainComplexMap f M ≫ P'.singularChainLocallyConstantSmul M d := by
  refine (cancel_epi (P.singularChainComplexπFst M)).1 ?_
  rw [singularChainComplexπFst_singularChainLocallyConstantSmul_assoc,
    ← singularChainComplexπFst_pair_naturality,
    TauCeti.singularChainLocallyConstantSmul_naturality_assoc,
    ← singularChainComplexπFst_pair_naturality_assoc,
    singularChainComplexπFst_singularChainLocallyConstantSmul]

/-- Multiplication by `d` on relative chains commutes with the change of coefficients along a
morphism `φ : M ⟶ M'`. -/
@[reassoc]
lemma singularChainLocallyConstantSmul_coefficient_naturality {M M' : C} (φ : M ⟶ M')
    (d : LocallyConstant P.fst R) :
    P.singularChainLocallyConstantSmul M d ≫
        ((SSetPair.chainComplexFunctor C).map φ).app (toSSetPair.obj P) =
      ((SSetPair.chainComplexFunctor C).map φ).app (toSSetPair.obj P) ≫
        P.singularChainLocallyConstantSmul M' d := by
  refine (cancel_epi (P.singularChainComplexπFst M)).1 ?_
  rw [singularChainComplexπFst_singularChainLocallyConstantSmul_assoc,
    ← singularChainComplexπFst_coefficient_naturality,
    ← singularChainComplexπFst_coefficient_naturality_assoc,
    singularChainComplexπFst_singularChainLocallyConstantSmul,
    TauCeti.singularChainLocallyConstantSmul_coefficient_naturality_assoc]

end Relative

section Equivariant

variable {G : Type*} [Monoid G] (L : SingleObj G ⥤ C) (P : SingleObj G ⥤ TopPair.{w})

/-- **Multiplication by an invariant locally constant function, on the diagonal action.** For an
action `P` of `G` on a pair `(X, A)`, an action `L` of `G` on coefficients and a locally constant
`d : X → R` invariant under `G`, multiplication by `d` on the relative chains `C(X, A; L)`
commutes with the diagonal action of `G`, and so is an endomorphism of that action. -/
def diagonalChainActionLocallyConstantSmul (d : LocallyConstant (P.obj (SingleObj.star G)).fst R)
    (hd : ∀ g : G,
      d.comap (Hom.fst (P.map (X := SingleObj.star G) (Y := SingleObj.star G) g)).hom = d) :
    diagonalChainAction L P ⟶ diagonalChainAction L P where
  app Y := eqToHom (diagonalChainAction_obj_eq L (P := P) Y) ≫
    (P.obj Y).singularChainLocallyConstantSmul (L.obj Y) d ≫
      eqToHom (diagonalChainAction_obj_eq L (P := P) Y).symm
  naturality Y Y' g := by
    obtain rfl : Y = SingleObj.star G := rfl
    obtain rfl : Y' = SingleObj.star G := rfl
    rw [← cancel_mono (eqToHom (diagonalChainAction_obj_eq L (P := P) (SingleObj.star G)))]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [diagonalChainAction_map_comp_eqToHom, diagonalChainAction_map_comp_eqToHom_assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have h := singularChainLocallyConstantSmul_naturality (L.obj (SingleObj.star G))
      (P.map (X := SingleObj.star G) (Y := SingleObj.star G) g) d
    rw [hd g] at h
    rw [← h,
      ← singularChainLocallyConstantSmul_coefficient_naturality_assoc]

/-- Read in the relative chain complex, the endomorphism of the diagonal action is multiplication
by `d`. -/
@[reassoc]
lemma diagonalChainActionLocallyConstantSmul_app_comp_eqToHom
    (d : LocallyConstant (P.obj (SingleObj.star G)).fst R)
    (hd : ∀ g : G,
      d.comap (Hom.fst (P.map (X := SingleObj.star G) (Y := SingleObj.star G) g)).hom = d)
    (Y : SingleObj G) :
    (diagonalChainActionLocallyConstantSmul L P d hd).app Y ≫
        eqToHom (diagonalChainAction_obj_eq L (P := P) Y) =
      eqToHom (diagonalChainAction_obj_eq L (P := P) Y) ≫
        (P.obj Y).singularChainLocallyConstantSmul (L.obj Y) d := by
  simp [diagonalChainActionLocallyConstantSmul]

/-- Read in the relative chain complex, the map of invariant chains induced by multiplication by
`d` is the inclusion of the invariant chains followed by multiplication by `d`. -/
@[reassoc]
lemma limMap_diagonalChainActionLocallyConstantSmul_π_comp_eqToHom
    [HasLimit (diagonalChainAction L P)] (d : LocallyConstant (P.obj (SingleObj.star G)).fst R)
    (hd : ∀ g : G,
      d.comap (Hom.fst (P.map (X := SingleObj.star G) (Y := SingleObj.star G) g)).hom = d)
    (Y : SingleObj G) :
    limMap (diagonalChainActionLocallyConstantSmul L P d hd) ≫ limit.π _ Y ≫
        eqToHom (diagonalChainAction_obj_eq L (P := P) Y) =
      (limit.π _ Y ≫ eqToHom (diagonalChainAction_obj_eq L (P := P) Y)) ≫
        (P.obj Y).singularChainLocallyConstantSmul (L.obj Y) d := by
  rw [limMap_π_assoc, Category.assoc, diagonalChainActionLocallyConstantSmul_app_comp_eqToHom]

/-- The constant function `1` gives the identity of the diagonal action. -/
@[simp]
lemma diagonalChainActionLocallyConstantSmul_one
    (hd : ∀ g : G, (1 : LocallyConstant (P.obj (SingleObj.star G)).fst R).comap
      (Hom.fst (P.map (X := SingleObj.star G) (Y := SingleObj.star G) g)).hom = 1) :
    diagonalChainActionLocallyConstantSmul L P 1 hd = 𝟙 _ := by
  ext Y : 2
  rw [← cancel_mono (eqToHom (diagonalChainAction_obj_eq L (P := P) Y)),
    diagonalChainActionLocallyConstantSmul_app_comp_eqToHom, singularChainLocallyConstantSmul_one,
    NatTrans.id_app, Category.comp_id, Category.id_comp]

/-- The product `d * e` of invariant functions gives the endomorphism of the diagonal action for
`d` followed by that for `e`. -/
lemma diagonalChainActionLocallyConstantSmul_mul
    (d e : LocallyConstant (P.obj (SingleObj.star G)).fst R)
    (hd : ∀ g : G,
      d.comap (Hom.fst (P.map (X := SingleObj.star G) (Y := SingleObj.star G) g)).hom = d)
    (he : ∀ g : G,
      e.comap (Hom.fst (P.map (X := SingleObj.star G) (Y := SingleObj.star G) g)).hom = e)
    (hde : ∀ g : G, (d * e).comap
      (Hom.fst (P.map (X := SingleObj.star G) (Y := SingleObj.star G) g)).hom = d * e) :
    diagonalChainActionLocallyConstantSmul L P (d * e) hde =
      diagonalChainActionLocallyConstantSmul L P d hd ≫
        diagonalChainActionLocallyConstantSmul L P e he := by
  ext Y : 2
  rw [← cancel_mono (eqToHom (diagonalChainAction_obj_eq L (P := P) Y)), NatTrans.comp_app,
    Category.assoc, diagonalChainActionLocallyConstantSmul_app_comp_eqToHom,
    diagonalChainActionLocallyConstantSmul_app_comp_eqToHom,
    diagonalChainActionLocallyConstantSmul_app_comp_eqToHom_assoc,
    singularChainLocallyConstantSmul_mul]

variable {P} {P' : SingleObj G ⥤ TopPair.{w}}

/-- **Naturality of the multiplication by an invariant locally constant function.** For an
equivariant map of pairs `τ : P ⟶ P'` and invariant locally constant functions `d` on the ambient
space of `P` and `d'` on that of `P'`, with `d` the pullback of `d'` along `τ`, the chain map of
`τ` intertwines the multiplications by `d` and by `d'`. -/
@[reassoc]
lemma diagonalChainActionMap_comp_diagonalChainActionLocallyConstantSmul (τ : P ⟶ P')
    (d : LocallyConstant (P.obj (SingleObj.star G)).fst R)
    (hd : ∀ g : G,
      d.comap (Hom.fst (P.map (X := SingleObj.star G) (Y := SingleObj.star G) g)).hom = d)
    (d' : LocallyConstant (P'.obj (SingleObj.star G)).fst R)
    (hd' : ∀ g : G,
      d'.comap (Hom.fst (P'.map (X := SingleObj.star G) (Y := SingleObj.star G) g)).hom = d')
    (hτ : d'.comap (Hom.fst (τ.app (SingleObj.star G))).hom = d) :
    diagonalChainActionMap L τ ≫ diagonalChainActionLocallyConstantSmul L P' d' hd' =
      diagonalChainActionLocallyConstantSmul L P d hd ≫ diagonalChainActionMap L τ := by
  ext Y : 2
  obtain rfl : Y = SingleObj.star G := rfl
  rw [← cancel_mono (eqToHom (diagonalChainAction_obj_eq L (P := P') (SingleObj.star G)))]
  simp only [NatTrans.comp_app, Category.assoc]
  rw [diagonalChainActionLocallyConstantSmul_app_comp_eqToHom,
    diagonalChainActionMap_app_comp_eqToHom_assoc, diagonalChainActionMap_app_comp_eqToHom]
  -- `Eq.trans` rather than `rw`: the source of the `eqToHom` is written as a value of the
  -- action on one side and as a value of the chain bifunctor on the other, which blocks rewriting.
  refine Eq.trans ?_ (diagonalChainActionLocallyConstantSmul_app_comp_eqToHom_assoc L P d hd _
    (singularChainComplexMap (τ.app (SingleObj.star G)) (L.obj (SingleObj.star G)))).symm
  have h : singularChainComplexMap (τ.app (SingleObj.star G)) (L.obj (SingleObj.star G)) ≫
        (P'.obj (SingleObj.star G)).singularChainLocallyConstantSmul (L.obj (SingleObj.star G)) d' =
      (P.obj (SingleObj.star G)).singularChainLocallyConstantSmul (L.obj (SingleObj.star G)) d ≫
        singularChainComplexMap (τ.app (SingleObj.star G)) (L.obj (SingleObj.star G)) := by
    rw [← singularChainLocallyConstantSmul_naturality, hτ]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h)

/-- `TopPair.diagonalChainActionMap_comp_diagonalChainActionLocallyConstantSmul` on invariant
chains: the map of invariant chains induced by `τ` intertwines the multiplications by `d` and by
`d'`. -/
@[reassoc]
lemma limMap_diagonalChainActionMap_comp_limMap_diagonalChainActionLocallyConstantSmul
    [HasLimit (diagonalChainAction L P)] [HasLimit (diagonalChainAction L P')] (τ : P ⟶ P')
    (d : LocallyConstant (P.obj (SingleObj.star G)).fst R)
    (hd : ∀ g : G,
      d.comap (Hom.fst (P.map (X := SingleObj.star G) (Y := SingleObj.star G) g)).hom = d)
    (d' : LocallyConstant (P'.obj (SingleObj.star G)).fst R)
    (hd' : ∀ g : G,
      d'.comap (Hom.fst (P'.map (X := SingleObj.star G) (Y := SingleObj.star G) g)).hom = d')
    (hτ : d'.comap (Hom.fst (τ.app (SingleObj.star G))).hom = d) :
    limMap (diagonalChainActionMap L τ) ≫
        limMap (diagonalChainActionLocallyConstantSmul L P' d' hd') =
      limMap (diagonalChainActionLocallyConstantSmul L P d hd) ≫
        limMap (diagonalChainActionMap L τ) := by
  refine limit.hom_ext fun j ↦ ?_
  simp only [Category.assoc, limMap_π, limMap_π_assoc, ← NatTrans.comp_app,
    diagonalChainActionMap_comp_diagonalChainActionLocallyConstantSmul L τ d hd d' hd' hτ]

end Equivariant

end TopPair
