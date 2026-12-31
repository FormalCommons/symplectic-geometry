/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.PairMap
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Relative.RestrictScalars
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import SymplecticGeometry.Algebra.Homology.Homotopy.ModuleCat

/-!
# Chain homotopies of homotopies of pairs

A homotopy `H` between maps of topological pairs induces a chain homotopy
`TopPair.Homotopy.singularChainComplexMap` between the induced maps of relative singular chain
complexes. This file shows that these chain homotopies are natural: if two homotopies of maps of
pairs form a commutative square with maps of pairs `u` and `v`, on the ambient spaces, then their
chain homotopies commute with the relative chain maps of `u` and `v`
(`TopPair.Homotopy.singularChainComplexMap_hom_comm`). The same holds when the square closes only
after the second homotopy is followed by a map of pairs `k`
(`TopPair.Homotopy.singularChainComplexMap_hom_comm_comp`).

The proof reduces to the absolute case, Tau Ceti's
`TopCat.Homotopy.singularChainComplexFunctorObjMap_hom_comm`, which it applies to the ambient
homotopies: the quotient maps from ambient to relative chains are epimorphisms, and the chain
homotopies of pairs and the relative chain maps are the absolute ones on the quotients
(`TopPair.Homotopy.singularChainComplexπFst_f_comp_singularChainComplexMap_hom`,
`TopPair.singularChainComplexπFst_f_pair_naturality`, the forms of Tau Ceti's
`TopPair.Homotopy.singularChainComplexMap_hom` and `TopPair.singularChainComplexπ_pair_naturality`
with the quotient maps written as `TopPair.singularChainComplexπFst`).

This is the naturality of the prism operator, in its relative form.

The homotopy formula of a chain homotopy at a cycle, in the form `Homotopy.d_neg_hom_add_apply`,
gives explicit bounding chains: if `H` is a homotopy of maps of spaces from `p ≫ s` to `g`, then
for a singular cycle `x` of the source and a chain `y` with $dy = p_* x$, the boundary of
$-H(x) + s_* y$ is $g_* x$ (`TopCat.Homotopy.d_neg_hom_add_singularChainComplexFunctor_map_f`).
The same holds on relative chains, for a homotopy of maps of pairs
(`TopPair.Homotopy.d_neg_hom_add_singularChainComplexMap_f`). So if `g ≫ k` induces zero
on relative chains, the chain $k_*(-H(x) + s_* y)$ is a relative cycle
(`TopPair.Homotopy.d_singularChainComplexMap_f_neg_hom_add`).

These chain homotopies also commute with a change of coefficients along a ring homomorphism
`f : R →+* S` and a map `g : M ⟶ f^* N` of coefficient modules: for a simplicial homotopy, with
the change of coefficients `SSet.restrictScalarsChainMap f g`
(`SSet.Homotopy.restrictScalarsChainMap_f_comp_chainComplexMap_hom`), checked on the summand of
each simplex by Tau Ceti's `SSet.Homotopy.ιChainComplex_chainComplexMap_hom`, and for a homotopy
of maps of pairs, with the relative change of coefficients `SSetPair.restrictScalarsChainMap f g`
(`TopPair.Homotopy.restrictScalarsChainMap_f_comp_singularChainComplexMap_hom`), which follows on
the quotients of the ambient chains.

The file also shows that a homotopy equivalence of pairs, that is, maps of pairs `f : P ⟶ P'` and
`g : P' ⟶ P` with homotopies of maps of pairs `f ≫ g ≃ 𝟙 P` and `g ≫ f ≃ 𝟙 P'`, induces a chain
homotopy equivalence of relative singular chains (`TopPair.singularChainComplexHomotopyEquiv`),
so that the chain maps of `f` and `g` are quasi-isomorphisms
(`TopPair.quasiIso_singularChainComplexMap`). This is the chain-level form of Tau Ceti's
`TopPair.isIso_singularHomologyMap`, which gives the isomorphisms on relative homology.

For a pair `P = (X, A)`, a contractible space `Y` and a point `y` of `Y`, the projection
`TopPair.prodRightFst` from Tau Ceti's product pair `TopPair.prodRight` and its section
`TopPair.prodRightSection` at `y` are inverse homotopy equivalences of pairs, through
`TopPair.prodRightHomotopy` (all three in `SymplecticGeometry/Topology/Category/TopPair.lean`).
So their relative singular chain maps are inverse chain homotopy equivalences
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

/-- The chain homotopies of homotopies `H` and `H'` of maps of pairs commute with relative singular
chain maps as in `singularChainComplexMap_hom_comm`, when the square closes only after `H'` is
followed by a map of pairs `k : Q' ⟶ Q''`: if `k (H' (u x, t)) = v (H (x, t))` on the ambient
spaces, then $k_* \circ H' \circ u_* = v_* \circ H$. This is `singularChainComplexMap_hom_comm`
for the homotopy `H'` followed by `k` (Mathlib's `TopPair.Homotopy.comp` with the constant
homotopy of `k`), whose chain homotopy is that of `H'` followed by $k_*$. -/
@[reassoc]
lemma singularChainComplexMap_hom_comm_comp (H : Homotopy f g) (H' : Homotopy f' g')
    {Q'' : TopPair.{w}} {u : P ⟶ Q} {v : P' ⟶ Q''} (k : Q' ⟶ Q'')
    (huv : Hom.fst u ▷ TopCat.I ≫ H'.fst.h ≫ Hom.fst k = H.fst.h ≫ Hom.fst v) (R : C)
    (p q : ℕ) :
    (P.singularChainComplexMap u R).f p ≫ (H'.singularChainComplexMap R).hom p q ≫
        (Q'.singularChainComplexMap k R).f q =
      (H.singularChainComplexMap R).hom p q ≫ (P'.singularChainComplexMap v R).f q := by
  -- On the ambient spaces, `H'` followed by `k` is `H'` followed by the map of `k`.
  have hk : ((Homotopy.refl k).comp H').fst.h = H'.fst.h ≫ Hom.fst k := by
    ext p
    rw [TopCat.Homotopy.h_hom_apply, TopCat.comp_app, TopCat.Homotopy.h_hom_apply]
    exact (ContinuousMap.Homotopy.comp_apply (TopCat.Homotopy.refl (Hom.fst k)) H'.fst _).trans
      (ContinuousMap.Homotopy.refl_apply _ _)
  have h := singularChainComplexMap_hom_comm H' ((Homotopy.refl k).comp H') (u := 𝟙 Q) (v := k)
    (by rw [hk, Hom.fst_id, id_whiskerRight, Category.id_comp]) R p q
  rw [singularChainComplexMap_id, HomologicalComplex.id_f, Category.id_comp] at h
  rw [← h]
  exact singularChainComplexMap_hom_comm H ((Homotopy.refl k).comp H') (by rw [hk]; exact huv) R p q

end TopPair.Homotopy

namespace TopCat.Homotopy

open AlgebraicTopology

variable {R : Type*} [Ring R] (M : ModuleCat.{w} R) {X Y Z : TopCat.{w}} {p : X ⟶ Y} {s : Y ⟶ Z}
  {g : X ⟶ Z}

/-- **The boundary of a singular chain built from a homotopy through `Y`.** Let `H` be a homotopy
from `p ≫ s`, for maps `p : X ⟶ Y` and `s : Y ⟶ Z`, to `g : X ⟶ Z`. If `x` is a singular
`n`-cycle of `X` and `y` a singular `(n + 1)`-chain of `Y` with $dy = p_* x$, then
$d(-H(x) + s_* y) = g_* x$, since the homotopy formula gives $d H(x) = s_* p_* x - g_* x$. -/
theorem d_neg_hom_add_singularChainComplexFunctor_map_f (H : TopCat.Homotopy (p ≫ s) g) {n : ℕ}
    (x : (((singularChainComplexFunctor (ModuleCat.{w} R)).obj M).obj X).X n)
    (y : (((singularChainComplexFunctor (ModuleCat.{w} R)).obj M).obj Y).X (n + 1))
    (hx : (((singularChainComplexFunctor (ModuleCat.{w} R)).obj M).obj X).d n (n - 1) x = 0)
    (hy : (((singularChainComplexFunctor (ModuleCat.{w} R)).obj M).obj Y).d (n + 1) n y =
      (((singularChainComplexFunctor (ModuleCat.{w} R)).obj M).map p).f n x) :
    (((singularChainComplexFunctor (ModuleCat.{w} R)).obj M).obj Z).d (n + 1) n
      (-(H.singularChainComplexFunctorObjMap M).hom n (n + 1) x +
        (((singularChainComplexFunctor (ModuleCat.{w} R)).obj M).map s).f (n + 1) y) =
      (((singularChainComplexFunctor (ModuleCat.{w} R)).obj M).map g).f n x := by
  refine (H.singularChainComplexFunctorObjMap M).d_neg_hom_add_apply x _ hx ?_
  rw [HomologicalComplex.Hom.comm_apply, hy, Functor.map_comp, HomologicalComplex.comp_f,
    ModuleCat.comp_apply]

end TopCat.Homotopy

namespace TopPair.Homotopy

variable {R : Type*} [Ring R] (M : ModuleCat.{w} R) {P Q P' P'' : TopPair.{w}}
  {p : P ⟶ Q} {s : Q ⟶ P'} {g : P ⟶ P'}

/-- **The boundary of a chain built from a homotopy through `Q`.** Let `H` be a homotopy of maps of
pairs from `p ≫ s`, for maps of pairs `p : P ⟶ Q` and `s : Q ⟶ P'`, to `g : P ⟶ P'`. If `x` is a
relative `n`-cycle of `P` and `y` a relative `(n + 1)`-chain of `Q` with $dy = p_* x$, then
$d(-H(x) + s_* y) = g_* x$, since the homotopy formula gives $d H(x) = s_* p_* x - g_* x$. -/
theorem d_neg_hom_add_singularChainComplexMap_f (H : Homotopy (p ≫ s) g) {n : ℕ}
    (x : (P.singularChainComplex M).X n) (y : (Q.singularChainComplex M).X (n + 1))
    (hx : (P.singularChainComplex M).d n (n - 1) x = 0)
    (hy : (Q.singularChainComplex M).d (n + 1) n y = (TopPair.singularChainComplexMap p M).f n x) :
    (P'.singularChainComplex M).d (n + 1) n
      (-(H.singularChainComplexMap M).hom n (n + 1) x +
        (TopPair.singularChainComplexMap s M).f (n + 1) y) =
      (TopPair.singularChainComplexMap g M).f n x := by
  refine (H.singularChainComplexMap M).d_neg_hom_add_apply x _ hx ?_
  rw [HomologicalComplex.Hom.comm_apply, hy, TopPair.singularChainComplexMap_comp,
    HomologicalComplex.comp_f, ModuleCat.comp_apply]

/-- **The relative cycle of a homotopy from a map through `Q`.** Let `H` be a homotopy of maps of
pairs from `p ≫ s`, for maps of pairs `p : P ⟶ Q` and `s : Q ⟶ P'`, to `g : P ⟶ P'`, and let
`k : P' ⟶ P''` be a map of pairs such that `g ≫ k` induces zero on relative singular chains. If
`x` is a relative `n`-cycle of `P` and `y` a relative `(n + 1)`-chain of `Q` with
$dy = p_* x$, then $k_*(-H(x) + s_* y)$ is a relative cycle of `P''`: its boundary is
$k_* g_* x$ by `d_neg_hom_add_singularChainComplexMap_f`, which is zero. -/
theorem d_singularChainComplexMap_f_neg_hom_add (H : Homotopy (p ≫ s) g) (k : P' ⟶ P'')
    (hk : TopPair.singularChainComplexMap (g ≫ k) M = 0) {n : ℕ}
    (x : (P.singularChainComplex M).X n) (y : (Q.singularChainComplex M).X (n + 1))
    (hx : (P.singularChainComplex M).d n (n - 1) x = 0)
    (hy : (Q.singularChainComplex M).d (n + 1) n y = (TopPair.singularChainComplexMap p M).f n x) :
    (P''.singularChainComplex M).d (n + 1) n ((TopPair.singularChainComplexMap k M).f (n + 1)
      (-(H.singularChainComplexMap M).hom n (n + 1) x +
        (TopPair.singularChainComplexMap s M).f (n + 1) y)) = 0 := by
  rw [HomologicalComplex.Hom.comm_apply, d_neg_hom_add_singularChainComplexMap_f M H x y hx hy,
    ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, ← TopPair.singularChainComplexMap_comp,
    hk, HomologicalComplex.zero_f]
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply]

end TopPair.Homotopy

/-! ### Change of coefficients -/

namespace SSet.Homotopy

variable {R S : Type*} [Ring R] [Ring S] (f : R →+* S) {M : ModuleCat.{w} R}
  {N : ModuleCat.{w} S} (g : M ⟶ (ModuleCat.restrictScalars f).obj N) {X Y : SSet.{w}}
  {f₀ f₁ : X ⟶ Y}

/-- The chain homotopy of a simplicial homotopy `H` commutes with the change of coefficients
`SSet.restrictScalarsChainMap` along `g : M ⟶ f^* N`: in each pair of degrees `p` and `q`, the
component of the chain homotopy with coefficients in `M` followed by the change of coefficients is
the change of coefficients followed by the component with coefficients in `N`. -/
@[reassoc, elementwise]
theorem restrictScalarsChainMap_f_comp_chainComplexMap_hom (H : SSet.Homotopy f₀ f₁) (p q : ℕ) :
    (restrictScalarsChainMap f g X).f p ≫
        (ModuleCat.restrictScalars f).map ((H.chainComplexMap N).hom p q) =
      (H.chainComplexMap M).hom p q ≫ (restrictScalarsChainMap f g Y).f q := by
  by_cases hpq : p + 1 = q
  · subst hpq
    refine chainComplex_hom_ext fun x ↦ ?_
    rw [ιChainComplex_restrictScalarsChainMap_f_assoc, ← Functor.map_comp,
      ιChainComplex_chainComplexMap_hom, ιChainComplex_chainComplexMap_hom_assoc]
    simp [Preadditive.sum_comp, Functor.map_sum, ιChainComplex_restrictScalarsChainMap_f,
      Preadditive.comp_sum]
  · rw [(H.chainComplexMap N).zero p q (by simpa using hpq),
      (H.chainComplexMap M).zero p q (by simpa using hpq)]
    simp

end SSet.Homotopy

namespace TopPair.Homotopy

variable {R S : Type*} [Ring R] [Ring S] (f : R →+* S) {M : ModuleCat.{w} R}
  {N : ModuleCat.{w} S} (g : M ⟶ (ModuleCat.restrictScalars f).obj N) {P P' : TopPair.{w}}
  {f₀ f₁ : P ⟶ P'}

/-- The chain homotopy of a homotopy `H` of maps of pairs commutes with the change of
coefficients `SSetPair.restrictScalarsChainMap` along `g : M ⟶ f^* N` on relative singular
chains: in each pair of degrees `p` and `q`, the component of the chain homotopy with coefficients
in `M` followed by the change of coefficients is the change of coefficients followed by the
component with coefficients in `N`. -/
@[elementwise]
theorem restrictScalarsChainMap_f_comp_singularChainComplexMap_hom (H : Homotopy f₀ f₁)
    (p q : ℕ) :
    (SSetPair.restrictScalarsChainMap f g (TopPair.toSSetPair.obj P)).f p ≫
        (ModuleCat.restrictScalars f).map ((H.singularChainComplexMap N).hom p q) =
      (H.singularChainComplexMap M).hom p q ≫
        (SSetPair.restrictScalarsChainMap f g (TopPair.toSSetPair.obj P')).f q := by
  refine (cancel_epi ((P.singularChainComplexπ M).f p)).1 ?_
  -- The square of `TopPair.Homotopy.singularChainComplexMap_hom` with coefficients in `N`, under
  -- the restriction of scalars. It is stated by hand, and the steps below are composed as terms,
  -- because the quotient maps of `P'` have the chains of `(TopPair.toSSetPair.obj P').right` as
  -- source, which `rw` does not identify with the chains of `TopCat.toSSet.obj P'.fst`.
  have hN : (ModuleCat.restrictScalars f).map ((P.singularChainComplexπ N).f p) ≫
      (ModuleCat.restrictScalars f).map ((H.singularChainComplexMap N).hom p q) =
        (ModuleCat.restrictScalars f).map ((H.fst.toSSet.chainComplexMap N).hom p q) ≫
          (ModuleCat.restrictScalars f).map ((P'.singularChainComplexπ N).f q) :=
    ((ModuleCat.restrictScalars f).map_comp _ _).symm.trans
      ((congrArg _ (H.singularChainComplexMap_hom N p q)).trans
        ((ModuleCat.restrictScalars f).map_comp _ _))
  rw [SSetPair.chainComplexπ_f_restrictScalarsChainMap_f_assoc]
  refine (congrArg (_ ≫ ·) hN).trans <|
    (H.fst.toSSet.restrictScalarsChainMap_f_comp_chainComplexMap_hom_assoc f g p q _).trans <|
      (congrArg (_ ≫ ·) (SSetPair.chainComplexπ_f_restrictScalarsChainMap_f f g
        (TopPair.toSSetPair.obj P') q).symm).trans <|
        (Category.assoc _ _ _).symm.trans (H.singularChainComplexMap_hom_assoc M p q _).symm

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

variable (P) (Y : TopCat.{w})

/-- **The projection of the product of a pair with a contractible space is a chain homotopy
equivalence.** For a pair `P = (X, A)`, a contractible space `Y` and a point `y` of `Y`, the
relative singular chain map of the projection `(X × Y, A × Y) ⟶ (X, A)`, with coefficients in
`R`, is a chain homotopy equivalence, with inverse the chain map of the section `x ↦ (x, y)`. -/
noncomputable def prodRightSingularChainComplexHomotopyEquiv [ContractibleSpace Y] (y : Y)
    (R : C) :
    HomotopyEquiv ((P.prodRight Y).singularChainComplex R) (P.singularChainComplex R) :=
  singularChainComplexHomotopyEquiv (P.prodRightFst Y) (P.prodRightSection Y y)
    (P.prodRightHomotopy Y y) (.ofEq (P.prodRightSection_comp_prodRightFst Y y)) R

@[simp]
theorem prodRightSingularChainComplexHomotopyEquiv_hom [ContractibleSpace Y] (y : Y) (R : C) :
    (P.prodRightSingularChainComplexHomotopyEquiv Y y R).hom =
      singularChainComplexMap (P.prodRightFst Y) R :=
  singularChainComplexHomotopyEquiv_hom _ _ _ _ R

@[simp]
theorem prodRightSingularChainComplexHomotopyEquiv_inv [ContractibleSpace Y] (y : Y) (R : C) :
    (P.prodRightSingularChainComplexHomotopyEquiv Y y R).inv =
      singularChainComplexMap (P.prodRightSection Y y) R :=
  singularChainComplexHomotopyEquiv_inv _ _ _ _ R

/-- The projection `(X × Y, A × Y) ⟶ (X, A)`, for a contractible space `Y`, induces a
quasi-isomorphism of relative singular chains. -/
theorem quasiIso_singularChainComplexMap_prodRightFst [CategoryWithHomology C]
    [ContractibleSpace Y] (R : C) :
    QuasiIso (singularChainComplexMap (P.prodRightFst Y) R) := by
  rw [← P.prodRightSingularChainComplexHomotopyEquiv_hom Y (Classical.arbitrary Y)]
  exact HomotopyEquiv.quasiIso_hom _

/-- The section `x ↦ (x, y)` of the projection `(X × Y, A × Y) ⟶ (X, A)`, for a contractible space
`Y`, induces a quasi-isomorphism of relative singular chains. -/
theorem quasiIso_singularChainComplexMap_prodRightSection [CategoryWithHomology C]
    [ContractibleSpace Y] (y : Y) (R : C) :
    QuasiIso (singularChainComplexMap (P.prodRightSection Y y) R) := by
  rw [← P.prodRightSingularChainComplexHomotopyEquiv_inv Y y]
  exact HomotopyEquiv.quasiIso_inv _

end prodRight

end TopPair

end
