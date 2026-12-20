/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.PairMap
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.Topology.Homotopy.Contractible

/-!
# Chain homotopies of homotopies of pairs

A homotopy `H` between maps of topological pairs induces a chain homotopy
`TopPair.Homotopy.singularChainComplexMap` between the induced maps of relative singular chain
complexes. This file shows that these chain homotopies are natural: if two homotopies of maps of
pairs form a commutative square with maps of pairs `u` and `v`, on the ambient spaces, then their
chain homotopies commute with the relative chain maps of `u` and `v`
(`TopPair.Homotopy.singularChainComplexMap_hom_comm`).

The proof reduces to the absolute case, Tau Ceti's
`TopCat.Homotopy.singularChainComplexFunctorObjMap_hom_comm`, which it applies to the ambient
homotopies: the quotient maps from ambient to relative chains are epimorphisms, and the chain
homotopies of pairs and the relative chain maps are the absolute ones on the quotients
(`TopPair.Homotopy.singularChainComplexπFst_f_comp_singularChainComplexMap_hom`,
`TopPair.singularChainComplexπFst_f_pair_naturality`, the forms of Tau Ceti's
`TopPair.Homotopy.singularChainComplexMap_hom` and `TopPair.singularChainComplexπ_pair_naturality`
with the quotient maps written as `TopPair.singularChainComplexπFst`).

This is the naturality of the prism operator, in its relative form.

The file also shows that a homotopy equivalence of pairs, that is, maps of pairs `f : P ⟶ P'` and
`g : P' ⟶ P` with homotopies of maps of pairs `f ≫ g ≃ 𝟙 P` and `g ≫ f ≃ 𝟙 P'`, induces a chain
homotopy equivalence of relative singular chains (`TopPair.singularChainComplexHomotopyEquiv`),
so that the chain maps of `f` and `g` are quasi-isomorphisms
(`TopPair.quasiIso_singularChainComplexMap`). This is the chain-level form of Tau Ceti's
`TopPair.isIso_singularHomologyMap`, which gives the isomorphisms on relative homology.

Two constructions of homotopies of pairs feed into this. The homotopy
`TopPair.Homotopy.ofEq` between two equal maps of pairs is the constant homotopy, without a
rewrite in its data. For a pair `P = (X, A)` and a space `Y`, `TopPair.prodRightFst` is the
projection `(X × Y, A × Y) ⟶ (X, A)` from Tau Ceti's product pair `TopPair.prodRight`, and
`TopPair.prodRightSection` is its section `x ↦ (x, y)` at a point `y`. When `Y` is contractible,
`TopPair.prodRightHomotopy` deforms the projection followed by the section into the identity
while fixing the first coordinate. This is the version for pairs of Tau Ceti's
`ContinuousMap.HomotopyEquiv.prodContractibleAt`, with the same homotopy. So the relative
singular chain maps of the projection and the section are inverse chain homotopy equivalences
(`TopPair.prodRightSingularChainComplexHomotopyEquiv`), and both are quasi-isomorphisms.

## References

* [S. Eilenberg, N. Steenrod, *Foundations of Algebraic Topology*][EilenbergSteenrod1952],
  Chapter VII
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], §2.1
-/

public section

open CategoryTheory Limits MonoidalCategory

universe w v u

namespace TopPair.Homotopy

section ofEq

variable {P Q : TopPair.{w}} {f g : P ⟶ Q}

/-- The homotopy of maps of pairs between two equal maps `f = g`: the constant homotopy of `f`,
on ambient spaces and on subspaces, with its end read as `g`. -/
def ofEq (h : f = g) : Homotopy f g where
  fst := (ContinuousMap.Homotopy.refl (Hom.fst f).hom).cast rfl (by rw [h])
  snd := (ContinuousMap.Homotopy.refl (Hom.snd f).hom).cast rfl (by rw [h])
  -- `ContinuousMap.Homotopy.cast` keeps the underlying maps, so the square is that of `refl f`.
  w := (refl f).w

@[simp]
theorem ofEq_fst_apply (h : f = g) (p : unitInterval × P.fst) :
    (ofEq h).fst p = Hom.fst f p.2 :=
  (rfl)

@[simp]
theorem ofEq_snd_apply (h : f = g) (p : unitInterval × P.snd) :
    (ofEq h).snd p = Hom.snd f p.2 :=
  (rfl)

@[simp]
theorem ofEq_rfl (f : P ⟶ Q) : ofEq (rfl : f = f) = refl f := by
  ext <;> rfl

end ofEq

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  {P P' Q Q' : TopPair.{w}} {f g : P ⟶ P'} {f' g' : Q ⟶ Q'}

/-- The chain homotopy of a homotopy `H` of maps of pairs `P ⟶ P'` is, on the quotients, the chain
homotopy of the ambient homotopy `H.fst`: it commutes, in each pair of degrees `p` and `q`, with
the quotient maps from the chains of the ambient spaces to the relative chains.

This is Tau Ceti's `TopPair.Homotopy.singularChainComplexMap_hom`, with the quotient maps written
as `TopPair.singularChainComplexπFst`, so that it and its `reassoc` form rewrite composites with
chain maps into the chains of `P.fst`. -/
@[reassoc]
lemma singularChainComplexπFst_f_comp_singularChainComplexMap_hom (H : Homotopy f g) (R : C)
    (p q : ℕ) :
    (P.singularChainComplexπFst R).f p ≫ (H.singularChainComplexMap R).hom p q =
      (H.fst.toSSet.chainComplexMap R).hom p q ≫ (P'.singularChainComplexπFst R).f q :=
  -- The two statements differ only in how the sources of the quotient maps are written.
  H.singularChainComplexMap_hom R p q

/-- The chain homotopies of homotopies `H` and `H'` of maps of pairs which form a commutative
square, on the ambient spaces, with maps of pairs `u : P ⟶ Q` and `v : P' ⟶ Q'`, that is,
`H' (u x, t) = v (H (x, t))`, commute with the relative singular chain maps of `u` and `v`. -/
@[reassoc]
lemma singularChainComplexMap_hom_comm (H : Homotopy f g) (H' : Homotopy f' g') {u : P ⟶ Q}
    {v : P' ⟶ Q'} (huv : Hom.fst u ▷ TopCat.I ≫ H'.fst.h = H.fst.h ≫ Hom.fst v) (R : C)
    (p q : ℕ) :
    (P.singularChainComplexMap u R).f p ≫ (H'.singularChainComplexMap R).hom p q =
      (H.singularChainComplexMap R).hom p q ≫ (P'.singularChainComplexMap v R).f q := by
  have : Epi ((P.singularChainComplexπFst R).f p) :=
    inferInstanceAs (Epi (((TopPair.toSSetPair.obj P).chainComplexπ R).f p))
  rw [← cancel_epi ((P.singularChainComplexπFst R).f p),
    ← singularChainComplexπFst_f_pair_naturality_assoc,
    singularChainComplexπFst_f_comp_singularChainComplexMap_hom,
    singularChainComplexπFst_f_comp_singularChainComplexMap_hom_assoc,
    ← singularChainComplexπFst_f_pair_naturality]
  -- The absolute square for the ambient homotopies, followed by the quotient onto `Q'`.
  have h := H.fst.singularChainComplexFunctorObjMap_hom_comm_assoc H'.fst huv R p q
    ((Q'.singularChainComplexπFst R).f q)
  simp only [TauCeti.singularChainComplexFunctor_obj_map,
    TopCat.Homotopy.singularChainComplexFunctorObjMap] at h
  exact h

end TopPair.Homotopy

namespace TopPair

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] {P P' : TopPair.{w}}

/-- **A homotopy equivalence of pairs induces a chain homotopy equivalence of relative singular
chains**: maps of pairs `f : P ⟶ P'` and `g : P' ⟶ P` with homotopies of maps of pairs
`f ≫ g ≃ 𝟙 P` and `g ≫ f ≃ 𝟙 P'` give a chain homotopy equivalence from the relative singular
chains of `P` to those of `P'`, with coefficients in `R`, whose maps are the chain maps of `f` and
`g` and whose homotopies come from the chain homotopies of the two homotopies of pairs. -/
noncomputable def singularChainComplexHomotopyEquiv (f : P ⟶ P') (g : P' ⟶ P)
    (H : Homotopy (f ≫ g) (𝟙 P)) (H' : Homotopy (g ≫ f) (𝟙 P')) (R : C) :
    HomotopyEquiv (P.singularChainComplex R) (P'.singularChainComplex R) where
  hom := singularChainComplexMap f R
  inv := singularChainComplexMap g R
  homotopyHomInvId :=
    (_root_.Homotopy.ofEq (singularChainComplexMap_comp f R g).symm).trans <|
      (H.singularChainComplexMap R).trans (.ofEq (singularChainComplexMap_id P R))
  homotopyInvHomId :=
    (_root_.Homotopy.ofEq (singularChainComplexMap_comp g R f).symm).trans <|
      (H'.singularChainComplexMap R).trans (.ofEq (singularChainComplexMap_id P' R))

@[simp]
theorem singularChainComplexHomotopyEquiv_hom (f : P ⟶ P') (g : P' ⟶ P)
    (H : Homotopy (f ≫ g) (𝟙 P)) (H' : Homotopy (g ≫ f) (𝟙 P')) (R : C) :
    (singularChainComplexHomotopyEquiv f g H H' R).hom = singularChainComplexMap f R :=
  (rfl)

@[simp]
theorem singularChainComplexHomotopyEquiv_inv (f : P ⟶ P') (g : P' ⟶ P)
    (H : Homotopy (f ≫ g) (𝟙 P)) (H' : Homotopy (g ≫ f) (𝟙 P')) (R : C) :
    (singularChainComplexHomotopyEquiv f g H H' R).inv = singularChainComplexMap g R :=
  (rfl)

/-- **A homotopy equivalence of pairs induces a quasi-isomorphism of relative singular chains**:
if `g : P' ⟶ P` is inverse to the map of pairs `f : P ⟶ P'` up to homotopies of maps of pairs,
then the chain map of `f` on relative singular chains is a quasi-isomorphism. Applied to `g`, with
the two homotopies exchanged, it says the same of the chain map of `g`. -/
theorem quasiIso_singularChainComplexMap [CategoryWithHomology C] (f : P ⟶ P') (g : P' ⟶ P)
    (H : Homotopy (f ≫ g) (𝟙 P)) (H' : Homotopy (g ≫ f) (𝟙 P')) (R : C) :
    QuasiIso (singularChainComplexMap f R) :=
  (singularChainComplexHomotopyEquiv f g H H' R).quasiIso_hom

section prodRight

open MonoidalCategory

variable (P) {Y : TopCat.{w}}

variable (Y) in
/-- The projection `(X × Y, A × Y) ⟶ (X, A)` from the product `P.prodRight Y` of a pair
`P = (X, A)` with a space `Y` to `P`. -/
def prodRightFst : P.prodRight Y ⟶ P :=
  ofHom (CartesianMonoidalCategory.fst P.fst Y) (CartesianMonoidalCategory.fst P.snd Y)
    (CartesianMonoidalCategory.whiskerRight_fst P.map Y).symm

variable (Y) in
@[simp]
theorem prodRightFst_fst_apply (x : (P.prodRight Y).fst) : Hom.fst (P.prodRightFst Y) x = x.1 :=
  (rfl)

/-- The section `x ↦ (x, y)` of the projection `(X × Y, A × Y) ⟶ (X, A)`, at a point `y` of
`Y`. -/
def prodRightSection (y : Y) : P ⟶ P.prodRight Y :=
  ofHom (CartesianMonoidalCategory.lift (𝟙 P.fst) (TopCat.ofHom (ContinuousMap.const _ y)))
    (CartesianMonoidalCategory.lift (𝟙 P.snd) (TopCat.ofHom (ContinuousMap.const _ y)))
    (by ext; rfl)

@[simp]
theorem prodRightSection_fst_apply (y : Y) (x : P.fst) :
    Hom.fst (P.prodRightSection y) x = (x, y) :=
  (rfl)

/-- The section at `y` followed by the projection is the identity of `P`. -/
@[reassoc (attr := simp)]
theorem prodRightSection_comp_prodRightFst (y : Y) :
    P.prodRightSection y ≫ P.prodRightFst Y = 𝟙 P :=
  hom_ext_of_fst _ (by ext; rfl)

/-- **The product of a pair with a contractible space deforms onto a slice.** For a contractible
space `Y` and a point `y` of `Y`, this is a homotopy of maps of pairs from the projection
`(X × Y, A × Y) ⟶ (X, A)` followed by the section `x ↦ (x, y)` to the identity of
`(X × Y, A × Y)`. It is the product of the constant homotopy of `X`, and of `A`, with a
homotopy on `Y` from the constant map at `y` to the identity, so it does not move the first
coordinate (`TopPair.prodRightHomotopy_fst_apply_fst`). -/
noncomputable def prodRightHomotopy [ContractibleSpace Y] (y : Y) :
    Homotopy (P.prodRightFst Y ≫ P.prodRightSection y) (𝟙 (P.prodRight Y)) :=
  let F := (ContinuousMap.homotopic_of_contractibleSpace (.const Y y) (.id Y)).some
  -- The endpoints of the products are `id × const y` and `id × id`, which are the maps of
  -- ambient spaces and of subspaces of the two maps of pairs by definition.
  { fst := ((ContinuousMap.Homotopy.refl (ContinuousMap.id P.fst)).prodMap F).cast rfl rfl
    snd := ((ContinuousMap.Homotopy.refl (ContinuousMap.id P.snd)).prodMap F).cast rfl rfl
    w := by ext; rfl }

/-- On ambient spaces, the homotopy `P.prodRightHomotopy y` does not move the first coordinate. -/
@[simp]
theorem prodRightHomotopy_fst_apply_fst [ContractibleSpace Y] (y : Y)
    (p : unitInterval × (P.prodRight Y).fst) :
    ((P.prodRightHomotopy y).fst p).1 = p.2.1 :=
  (rfl)

/-- **The projection of the product of a pair with a contractible space is a chain homotopy
equivalence.** For a pair `P = (X, A)`, a contractible space `Y` and a point `y` of `Y`, the
relative singular chain map of the projection `(X × Y, A × Y) ⟶ (X, A)`, with coefficients in
`R`, is a chain homotopy equivalence, with inverse the chain map of the section `x ↦ (x, y)`. -/
noncomputable def prodRightSingularChainComplexHomotopyEquiv [ContractibleSpace Y] (y : Y)
    (R : C) :
    HomotopyEquiv ((P.prodRight Y).singularChainComplex R) (P.singularChainComplex R) :=
  singularChainComplexHomotopyEquiv (P.prodRightFst Y) (P.prodRightSection y)
    (P.prodRightHomotopy y) (.ofEq (P.prodRightSection_comp_prodRightFst y)) R

@[simp]
theorem prodRightSingularChainComplexHomotopyEquiv_hom [ContractibleSpace Y] (y : Y) (R : C) :
    (P.prodRightSingularChainComplexHomotopyEquiv y R).hom =
      singularChainComplexMap (P.prodRightFst Y) R :=
  singularChainComplexHomotopyEquiv_hom _ _ _ _ R

@[simp]
theorem prodRightSingularChainComplexHomotopyEquiv_inv [ContractibleSpace Y] (y : Y) (R : C) :
    (P.prodRightSingularChainComplexHomotopyEquiv y R).inv =
      singularChainComplexMap (P.prodRightSection y) R :=
  singularChainComplexHomotopyEquiv_inv _ _ _ _ R

/-- The projection `(X × Y, A × Y) ⟶ (X, A)`, for a contractible space `Y`, induces a
quasi-isomorphism of relative singular chains. -/
theorem quasiIso_singularChainComplexMap_prodRightFst [CategoryWithHomology C]
    [ContractibleSpace Y] [Nonempty Y] (R : C) :
    QuasiIso (singularChainComplexMap (P.prodRightFst Y) R) := by
  rw [← P.prodRightSingularChainComplexHomotopyEquiv_hom (Classical.arbitrary Y)]
  exact HomotopyEquiv.quasiIso_hom _

/-- The section `x ↦ (x, y)` of the projection `(X × Y, A × Y) ⟶ (X, A)`, for a contractible space
`Y`, induces a quasi-isomorphism of relative singular chains. -/
theorem quasiIso_singularChainComplexMap_prodRightSection [CategoryWithHomology C]
    [ContractibleSpace Y] (y : Y) (R : C) :
    QuasiIso (singularChainComplexMap (P.prodRightSection y) R) := by
  rw [← P.prodRightSingularChainComplexHomotopyEquiv_inv y]
  exact HomotopyEquiv.quasiIso_inv _

end prodRight

end TopPair

end
