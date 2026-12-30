/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Borel.Basic
public import TauCeti.AlgebraicTopology.Singular.Empty
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic

/-!
# Relative homology of Borel pairs, from the homology of singular chains

For a circle pair `P` and a ring `k`, Tau Ceti's quotient map `TopPair.singularHomologyπ` goes
from the singular homology of the ambient space of the Borel pair `circleBorel.base.obj P` to the
relative singular homology of that pair, and `TopPair.singularHomologyIsoOfIsEmpty` makes it an
isomorphism when the subspace is empty. In Tau Ceti their source is a value of
`AlgebraicTopology.singularHomologyFunctor` at `(base.obj P).fst`. Maps such as
`circleBorel.universalChainsHomologyIso` land instead in the homology of
`(singularChains k).obj (baseSpace P)`. The two objects agree only after unfolding both
`TauCeti.singularHomologyFunctor_obj_obj` and `circleBorel.base_obj_fst`, so `rw` and `simp`
cannot rewrite composites of such maps with Tau Ceti's lemmas. This file restates the quotient map,
its naturality and the isomorphism with their source written as the homology of
`(singularChains k).obj (baseSpace P)`.

## Main definitions

* `SymplecticGeometry.circleBorel.singularChainsHomologyπ`: the quotient map
  $H_n(B(Y); k) \to H_n(B(Y), B(Y'); k)$, with source the homology of `singularChains k`.
* `SymplecticGeometry.circleBorel.singularChainsHomologyIsoOfIsEmpty`: for `P` with empty
  subspace, the isomorphism $H_n(B(Y); k) \cong H_n(B(Y), \emptyset; k)$, with the same source.

## Main results

* `SymplecticGeometry.circleBorel.singularChainsHomologyπ_naturality`: the quotient map commutes
  with the maps induced by a morphism of circle pairs. This is Tau Ceti's
  `TopPair.singularHomologyπ_naturality` for the map of Borel pairs `circleBorel.base.map f`,
  whose map of ambient spaces is written as `circleBorel.baseSpaceMap f`.
* `SymplecticGeometry.circleBorel.singularChainsHomologyIsoOfIsEmpty_hom`: the isomorphism is the
  quotient map, as in Tau Ceti's `TopPair.singularHomologyIsoOfIsEmpty_hom`.
* `circleBorel.singularChainsHomologyπ_comp_singularChainsHomologyIsoOfIsEmpty_inv` and
  `circleBorel.singularChainsHomologyIsoOfIsEmpty_inv_comp_singularChainsHomologyπ`: the quotient
  map and the inverse of the isomorphism compose to identities in both orders, as in Tau Ceti's
  `TopPair.singularHomologyπ_comp_singularHomologyIsoOfIsEmpty_inv` and
  `TopPair.singularHomologyIsoOfIsEmpty_inv_comp_singularHomologyπ`. Unlike those, they and
  their `_assoc` forms are `@[simp]`.
* `SymplecticGeometry.circleBorel.singularChainsHomologyIsoOfIsEmpty_hom_naturality` and
  `circleBorel.singularChainsHomologyIsoOfIsEmpty_inv_naturality`: the isomorphism and its inverse
  commute with the maps induced by a morphism of circle pairs with empty subspaces.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1 (relative
  homology groups).
-/

public section

noncomputable section

universe u

open CategoryTheory TauCeti

namespace SymplecticGeometry.circleBorel

open CirclePair

variable (k : Type u) [Ring k] (P : CirclePair.{u})

/-- The quotient map from the singular homology $H_n(B(Y); k)$ of the ambient space of the Borel
pair of a circle pair `P` to the relative singular homology $H_n(B(Y), B(Y'); k)$ of that pair:
Tau Ceti's `TopPair.singularHomologyπ`, with its source written as the homology of
`(singularChains k).obj (baseSpace P)`. -/
abbrev singularChainsHomologyπ (n : ℕ) :
    ((singularChains k).obj (baseSpace P)).homology n ⟶
      (base.obj P).singularHomology (ModuleCat.of k k) n :=
  (base.obj P).singularHomologyπ (ModuleCat.of k k) n

/-- `circleBorel.singularChainsHomologyπ` is Tau Ceti's quotient map `TopPair.singularHomologyπ`
of the Borel pair `circleBorel.base.obj P`. -/
lemma singularChainsHomologyπ_eq (n : ℕ) :
    singularChainsHomologyπ k P n = (base.obj P).singularHomologyπ (ModuleCat.of k k) n :=
  (rfl)

variable {P} in
/-- The quotient maps `circleBorel.singularChainsHomologyπ` to the relative homology of Borel
pairs commute with the map on the homology of singular chains of the map of Borel constructions
`circleBorel.baseSpaceMap f` and the map on relative homology of the map of Borel pairs
`circleBorel.base.map f`, for a morphism of circle pairs `f : P ⟶ Q`. -/
@[reassoc]
lemma singularChainsHomologyπ_naturality {Q : CirclePair.{u}} (f : P ⟶ Q) (n : ℕ) :
    HomologicalComplex.homologyMap ((singularChains k).map (baseSpaceMap f)) n ≫
        singularChainsHomologyπ k Q n =
      singularChainsHomologyπ k P n ≫
        TopPair.singularHomologyMap (base.map f) (ModuleCat.of k k) n := by
  have h := TopPair.singularHomologyπ_naturality (base.map f) (ModuleCat.of k k) n
  rw [base_map_fst] at h
  -- `h` is this statement with the homology of singular chains written as values of
  -- `AlgebraicTopology.singularHomologyFunctor` at the ambient spaces of the Borel pairs, which
  -- are the homology of `(singularChains k).obj (baseSpace _)` only after unfolding.
  exact h

/-- **Homology of a Borel pair with empty subspace.** For a circle pair `P` with empty subspace,
the isomorphism from the homology of `(singularChains k).obj (baseSpace P)`, the singular homology
$H_n(B(Y); k)$, to the relative singular homology of the Borel pair `circleBorel.base.obj P`:
Tau Ceti's `TopPair.singularHomologyIsoOfIsEmpty`, with that source. Its forward map is
`circleBorel.singularChainsHomologyπ` (`circleBorel.singularChainsHomologyIsoOfIsEmpty_hom`). -/
def singularChainsHomologyIsoOfIsEmpty [IsEmpty (forget.obj P).snd] (n : ℕ) :
    ((singularChains k).obj (baseSpace P)).homology n ≅
      (base.obj P).singularHomology (ModuleCat.of k k) n :=
  (base.obj P).singularHomologyIsoOfIsEmpty (ModuleCat.of k k) n

/-- `circleBorel.singularChainsHomologyIsoOfIsEmpty` is Tau Ceti's
`TopPair.singularHomologyIsoOfIsEmpty` of the Borel pair `circleBorel.base.obj P`. -/
lemma singularChainsHomologyIsoOfIsEmpty_def [IsEmpty (forget.obj P).snd] (n : ℕ) :
    singularChainsHomologyIsoOfIsEmpty k P n =
      (base.obj P).singularHomologyIsoOfIsEmpty (ModuleCat.of k k) n :=
  (rfl)

/-- The forward map of `circleBorel.singularChainsHomologyIsoOfIsEmpty` is the quotient map
`circleBorel.singularChainsHomologyπ`. -/
lemma singularChainsHomologyIsoOfIsEmpty_hom [IsEmpty (forget.obj P).snd] (n : ℕ) :
    (singularChainsHomologyIsoOfIsEmpty k P n).hom = singularChainsHomologyπ k P n :=
  (base.obj P).singularHomologyIsoOfIsEmpty_hom (ModuleCat.of k k) n

/-- The quotient map `circleBorel.singularChainsHomologyπ` followed by the inverse of
`circleBorel.singularChainsHomologyIsoOfIsEmpty` is the identity. -/
@[reassoc (attr := simp)]
lemma singularChainsHomologyπ_comp_singularChainsHomologyIsoOfIsEmpty_inv
    [IsEmpty (forget.obj P).snd] (n : ℕ) :
    singularChainsHomologyπ k P n ≫ (singularChainsHomologyIsoOfIsEmpty k P n).inv = 𝟙 _ := by
  rw [← singularChainsHomologyIsoOfIsEmpty_hom, Iso.hom_inv_id]

/-- The inverse of `circleBorel.singularChainsHomologyIsoOfIsEmpty` followed by the quotient map
`circleBorel.singularChainsHomologyπ` is the identity. -/
@[reassoc (attr := simp)]
lemma singularChainsHomologyIsoOfIsEmpty_inv_comp_singularChainsHomologyπ
    [IsEmpty (forget.obj P).snd] (n : ℕ) :
    (singularChainsHomologyIsoOfIsEmpty k P n).inv ≫ singularChainsHomologyπ k P n = 𝟙 _ := by
  rw [← singularChainsHomologyIsoOfIsEmpty_hom, Iso.inv_hom_id]

variable {P} in
/-- `circleBorel.singularChainsHomologyIsoOfIsEmpty` is natural: for a morphism of circle pairs
`f : P ⟶ Q` with empty subspaces, it commutes with the map on the homology of singular chains of
the map of Borel constructions `circleBorel.baseSpaceMap f` and the map on relative homology of
the map of Borel pairs `circleBorel.base.map f`. -/
@[reassoc]
lemma singularChainsHomologyIsoOfIsEmpty_hom_naturality {Q : CirclePair.{u}}
    [IsEmpty (forget.obj P).snd] [IsEmpty (forget.obj Q).snd] (f : P ⟶ Q) (n : ℕ) :
    HomologicalComplex.homologyMap ((singularChains k).map (baseSpaceMap f)) n ≫
        (singularChainsHomologyIsoOfIsEmpty k Q n).hom =
      (singularChainsHomologyIsoOfIsEmpty k P n).hom ≫
        TopPair.singularHomologyMap (base.map f) (ModuleCat.of k k) n := by
  rw [singularChainsHomologyIsoOfIsEmpty_hom, singularChainsHomologyIsoOfIsEmpty_hom,
    singularChainsHomologyπ_naturality]

variable {P} in
/-- The inverse of `circleBorel.singularChainsHomologyIsoOfIsEmpty` is natural: for a morphism of
circle pairs `f : P ⟶ Q` with empty subspaces, it commutes with the map on relative homology of
the map of Borel pairs `circleBorel.base.map f` and the map on the homology of singular chains of
the map of Borel constructions `circleBorel.baseSpaceMap f`. -/
@[reassoc]
lemma singularChainsHomologyIsoOfIsEmpty_inv_naturality {Q : CirclePair.{u}}
    [IsEmpty (forget.obj P).snd] [IsEmpty (forget.obj Q).snd] (f : P ⟶ Q) (n : ℕ) :
    TopPair.singularHomologyMap (base.map f) (ModuleCat.of k k) n ≫
        (singularChainsHomologyIsoOfIsEmpty k Q n).inv =
      (singularChainsHomologyIsoOfIsEmpty k P n).inv ≫
        HomologicalComplex.homologyMap ((singularChains k).map (baseSpaceMap f)) n := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq,
    singularChainsHomologyIsoOfIsEmpty_hom_naturality]

end SymplecticGeometry.circleBorel
