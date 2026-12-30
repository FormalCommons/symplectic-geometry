/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.CategoryTheory.Products.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Borel.Basic
import SymplecticGeometry.Algebra.Homology.Embedding.Extend
import SymplecticGeometry.Algebra.Homology.HomotopyCategory.MappingCone
public import SymplecticGeometry.AlgebraicTopology.Singular.ChainComplexFunctor
import SymplecticGeometry.AlgebraicTopology.Singular.PairMap
import SymplecticGeometry.AlgebraicTopology.Singular.Subpair
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone.Basic
import TauCeti.Algebra.Homology.Embedding.Extend
import TauCeti.Algebra.Homology.ModuleCat.HomotopyCofiber
import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Basic
import TauCeti.Algebra.Homology.HomotopyCategory.ShortExact
public import TauCeti.AlgebraicTopology.Singular.EquivariantChains
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.AlgebraicTopology.Singular.Relative

/-!
# Equivariant chains for circle actions

The chain model of `Circle`-equivariant homology used for implicit atlases with a circle action.

It is built on the Borel pairs of `Circle/Chains/Borel/Basic.lean`: for a circle pair `P` with pair
$(Y, Y')$, the pair $(E(Y), E(Y'))$ of `circleBorel.total`, with $E(Y) = Y \times ES^1$, the pair
$(B(Y), B(Y'))$ of its orbit spaces (`circleBorel.base`), and the quotient map
$\pi : E(Y) \to B(Y)$ between them (`circleBorel`).

The equivariant chains are the mapping cone (`CochainComplex.mappingCone`) of the map
$\pi_*$ of relative singular chains from $(E(Y), E(Y'))$ to $(B(Y), B(Y'))$, after reading chains in
degree $n$ in cochain degree $1 - n$ (`ComplexShape.embeddingUpIntLE 1`). In cochain degree $-j$
the cone is $C_j(E(Y), E(Y')) \oplus C_{j+1}(B(Y), B(Y'))$, the chain degree $j + 1$ of the cone of
$\pi_*$, so the equivariant chains $C^{S^1}_{j-1}$ sit there with no further shift. The map
$\pi_*$ is natural in the coefficient object and the circle pair (`circleChains.borelChainMap`),
so its cone is a functor of both (`circleChains.bifunctor`, by Tau Ceti's
`NatTrans.mappingConeFunctor`); with coefficients `R` it is `circleChains R`, and with
coefficients carrying an action of a monoid that also acts on the pair it is
`circleChains.diagonalAction`, as Tau Ceti's `TopPair.diagonalChainAction` is for relative
chains. For an equivariant map of pairs
$f : (Y, Y') \to (Z, Z')$ that is injective with $Y' = f^{-1}(Z')$, the maps that $f$ induces on
the relative chains of $E$ and $B$ are monomorphisms in each degree
(`TopPair.mono_singularChainComplexFunctor_obj_map_f`), hence so is the map of cones
(`CochainComplex.mappingCone.mono_map_f`, `circleChains.mono_map_of_subset`).
For a circle pair whose subspace is all of $Y$, the Borel pairs are of the same kind, so their
relative chains and the cone vanish (`circleChains.isZero_bifunctor_obj_of_surjective`).
The relative chains read in cochain degree $N - n$ (`circleChains.chainsFunctor`) have, in
that degree, the relative singular homology in degree $n$ as their homology
(`circleChains.chainsFunctorHomologyIso`).

The transfer $\pi^! : C^{S^1}_{j-1}(Y, Y') \to C_j(Y, Y')$ (`circleChains.transfer`) is the third
map of the mapping cone triangle of $\pi_*$ (`CochainComplex.mappingCone.triangle`, which maps the
cone to the shifted source with Mathlib's sign, through `-CochainComplex.mappingCone.fst`),
followed by the map of chains that the projection $E(Y) \to Y$ induces
(`circleChains.transfer_app`). It is natural in the
coefficient object and the circle pair (`circleChains.bifunctorTransfer`, built from the
map `g` of Tau Ceti's `CategoryTheory.NatTrans.mappingConeInrShortComplex`), so it commutes with
the maps that equivariant maps of pairs induce (`circleChains.transfer_naturality`) and, for twisted
coefficients, with the action of the monoid (`circleChains.diagonalActionTransfer`). In cochain
degree $-j$ its target, the chains shifted by one, is $C_j(Y, Y')$.

## Main definitions

* `SymplecticGeometry.circleChains.bifunctor`: the cone of $\pi_*$, as a functor of the coefficient
  object and the circle pair.
* `SymplecticGeometry.circleChains R`: the cone of $\pi_*$ with coefficients in `R`;
  `circleChains.inl`, `circleChains.inr` and `circleChains.triangleMor₃` are the cochain of degree
  `-1` from the chains of the total pair into it, the inclusion of the chains of the orbit pair
  into it and the third map of its triangle, typed by `circleChains R`; `circleChains.fst` and
  `circleChains.snd` are its projections to the chains of the total and of the orbit pair. The
  lemmas `circleChains.inl_v_fst_v`, `circleChains.inl_v_d`, `circleChains.d_snd_v`,
  `circleChains.id_X`, `circleChains.ext_to` and their neighbours restate those of
  `CochainComplex.mappingCone` with these maps, `circleChains.inl_v_d_apply` restates Tau Ceti's
  `CochainComplex.mappingCone.inl_v_d_apply` with them, and `circleChains.inl_v_naturality`,
  `circleChains.fst_v_naturality` and `circleChains.snd_v_naturality` restate Tau Ceti's
  `CochainComplex.mappingCone.inl_v_map_f`, `map_f_fst_v` and `map_f_snd_v` for Mathlib's
  `CochainComplex.mappingCone.map`.
* `SymplecticGeometry.circleChains.diagonalAction`: the cone with coefficients carrying a
  commuting action of a monoid.
* `SymplecticGeometry.circleChains.transfer`: the transfer $\pi^!$ from `circleChains R` to the
  relative singular chains of the pair, shifted by one; `circleChains.bifunctorTransfer` and
  `circleChains.diagonalActionTransfer` are its versions for any coefficient object and for
  twisted coefficients.

## Main results

* `SymplecticGeometry.circleChains.mono_map_of_subset`: an injective equivariant map of pairs
  `f` with $Y' = f^{-1}(Z')$, such as the inclusion of an invariant subpair, induces a
  monomorphism of cones in each degree.

## Implementation notes

A map of pairs `(M, P) ⟶ (M, Q)` with the identity on the coefficient object `M`, such as
`ModuleCat.of R R`, is written `𝟙 M ×ₘ f` (`Prod.mkHom`) rather than as an ascribed pair
`((𝟙 _, f) : _ ⟶ _)`. Whatever form a lemma is stated in, `simp` can fail to rewrite with it a
map of pairs that the goal writes as an ascribed pair: `simp only [← circleChains_map]` leaves
`(circleChains.bifunctor _).map ((𝟙 _, f) : _ ⟶ _)` unchanged. It rewrites one written with
`×ₘ`. So statements, and the terms they produce, write maps of pairs with `×ₘ`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.1][Pardon2016]
-/

public noncomputable section

universe u

namespace SymplecticGeometry

/-! ### The cone of the Borel projection -/

namespace circleChains

open CategoryTheory Limits CirclePair
open scoped CategoryTheory.Prod

variable (C : Type*) [Category* C] [HasCoproducts.{u} C] [Preadditive C] [HasZeroObject C]

/-- The relative singular chains, as a functor of the coefficient object and the pair, with chain
degree $n$ read in cochain degree $N - n$. -/
-- A `def`, so that `@[reassoc]` keeps it in its lemmas; exposed, since `chainsFunctor_map` and the
-- products in `Circle/CrossProduct.lean` typecheck only then. Implicitly reducible, so that `simp`
-- matches values with their unfoldings as implicit arguments: in `NatTrans.naturality`, and in a
-- leading `id_comp`. For `comp_id`, see `comp_id_extend_singularChainComplex` and
-- `comp_id_chainsFunctor_obj`.
@[expose, implicit_reducible]
noncomputable def chainsFunctor (N : ℤ) : C × TopPair.{u} ⥤ CochainComplex C ℤ :=
  Functor.uncurry.obj (TopPair.singularChainComplexFunctor C) ⋙
    (ComplexShape.embeddingUpIntLE N).extendFunctor C

lemma chainsFunctor_def (N : ℤ) :
    chainsFunctor C N = Functor.uncurry.obj (TopPair.singularChainComplexFunctor C) ⋙
      (ComplexShape.embeddingUpIntLE N).extendFunctor C :=
  (rfl)

/-- The value of `chainsFunctor C N` at a coefficient object and a pair is the complex of relative
singular chains of the pair with those coefficients, extended along
`ComplexShape.embeddingUpIntLE N`. -/
lemma chainsFunctor_obj (N : ℤ) (X : C × TopPair.{u}) :
    (chainsFunctor C N).obj X =
      (((TopPair.singularChainComplexFunctor C).obj X.1).obj X.2).extend
        (ComplexShape.embeddingUpIntLE N) :=
  rfl

/-- The image under `chainsFunctor C N` of a map of coefficient objects and pairs is the extension,
along `ComplexShape.embeddingUpIntLE N`, of the map of relative singular chains that it induces. -/
lemma chainsFunctor_map (N : ℤ) {X Y : C × TopPair.{u}} (f : X ⟶ Y) :
    (chainsFunctor C N).map f = HomologicalComplex.extendMap
      ((Functor.uncurry.obj (TopPair.singularChainComplexFunctor C)).map f)
      (ComplexShape.embeddingUpIntLE N) :=
  rfl

/-- With the identity on coefficients, `chainsFunctor` sends a map of pairs `g` to the extension of
the map of relative singular chains that `g` induces. -/
lemma chainsFunctor_map_id_prod (N : ℤ) (M : C) {P P' : TopPair.{u}} (g : P ⟶ P') :
    (chainsFunctor C N).map (𝟙 M ×ₘ g) = HomologicalComplex.extendMap
      (((TopPair.singularChainComplexFunctor C).obj M).map g)
      (ComplexShape.embeddingUpIntLE N) :=
  -- `rw [chainsFunctor_def]` fails here, since the right side is typed by the unfolded functor.
  ComplexShape.Embedding.uncurry_comp_extendFunctor_map_id_prod _ _ _ _

/-- At a fixed coefficient object `M`, `chainsFunctor C N` is the functor of extended relative
singular chains with coefficients in `M`, with chain degree $n$ read in cochain degree $N - n$. -/
noncomputable def sectRCompChainsFunctorIso (N : ℤ) (M : C) :
    Prod.sectR M TopPair.{u} ⋙ chainsFunctor C N ≅
      (TopPair.singularChainComplexFunctor C).obj M ⋙
        (ComplexShape.embeddingUpIntLE N).extendFunctor C :=
  Functor.isoWhiskerRight
    ((Functor.currying.unitIso.app (TopPair.singularChainComplexFunctor C)).app M).symm
    ((ComplexShape.embeddingUpIntLE N).extendFunctor C)

/-- The components of `sectRCompChainsFunctorIso` are identities. -/
@[simp]
lemma sectRCompChainsFunctorIso_hom_app (N : ℤ) (M : C) (P : TopPair.{u}) :
    (sectRCompChainsFunctorIso C N M).hom.app P = 𝟙 ((chainsFunctor C N).obj (M, P)) := by
  simp [sectRCompChainsFunctorIso, chainsFunctor_obj]

/-- The components of the inverse of `sectRCompChainsFunctorIso` are identities of their sources. -/
@[simp]
lemma sectRCompChainsFunctorIso_inv_app (N : ℤ) (M : C) (P : TopPair.{u}) :
    (sectRCompChainsFunctorIso C N M).inv.app P =
      𝟙 ((((TopPair.singularChainComplexFunctor C).obj M).obj P).extend
        (ComplexShape.embeddingUpIntLE N)) := by
  simp [sectRCompChainsFunctorIso]

/-- A map into a value of `chainsFunctor C N`, followed by the identity of the extended complex of
relative singular chains that this value unfolds to, is the map itself. -/
@[reassoc (attr := simp)]
lemma comp_id_extend_singularChainComplex (N : ℤ) (M : C) (P : TopPair.{u})
    {Y : CochainComplex C ℤ} (f : Y ⟶ (chainsFunctor C N).obj (M, P)) :
    f ≫ 𝟙 ((((TopPair.singularChainComplexFunctor C).obj M).obj P).extend
      (ComplexShape.embeddingUpIntLE N)) = f :=
  Category.comp_id f

/-- A map into the extended complex of relative singular chains, followed by the identity of the
value of `chainsFunctor C N` that unfolds to it, is the map itself. -/
@[reassoc (attr := simp)]
lemma comp_id_chainsFunctor_obj (N : ℤ) (M : C) (P : TopPair.{u}) {Y : CochainComplex C ℤ}
    (f : Y ⟶ (((TopPair.singularChainComplexFunctor C).obj M).obj P).extend
      (ComplexShape.embeddingUpIntLE N)) :
    f ≫ 𝟙 ((chainsFunctor C N).obj (M, P)) = f :=
  Category.comp_id f

/-- The complexes of `chainsFunctor C N`, with chain degree $n$ in cochain degree $N - n$, are zero
in the cochain degrees above `N`. -/
instance isStrictlyLE_chainsFunctor_obj (N : ℤ) (X : C × TopPair.{u}) :
    CochainComplex.IsStrictlyLE ((chainsFunctor C N).obj X) N := by
  rw [chainsFunctor_obj]
  infer_instance

variable {C} in
/-- The relative chains of a pair whose subspace is everything vanish, by
`TopPair.isZero_singularChainComplex_of_surjective_map`. -/
lemma isZero_chainsFunctor_obj_of_surjective (N : ℤ) (M : C) {Q : TopPair.{u}}
    (hQ : Function.Surjective Q.map) : IsZero ((chainsFunctor C N).obj (M, Q)) := by
  rw [chainsFunctor_obj, TopPair.singularChainComplexFunctor_obj_obj]
  exact (ComplexShape.embeddingUpIntLE N).extendFunctor C |>.map_isZero
    (TopPair.isZero_singularChainComplex_of_surjective_map _ _ hQ)

section Homology

open HomologicalComplex

variable {C} [CategoryWithHomology C]

/-- The homology of `chainsFunctor C N` at a coefficient object `M` and a pair `Q`, in cochain
degree `k = N - n`, is the relative singular homology of `Q` in degree `n` with coefficients in
`M`: the homology isomorphism of the extension along `ComplexShape.embeddingUpIntLE N`, followed
by `TopPair.singularChainComplexFunctorHomologyIso`. -/
def chainsFunctorHomologyIso (N : ℤ) (M : C) (Q : TopPair.{u}) (n : ℕ) {k : ℤ}
    (hk : N - n = k) :
    ((chainsFunctor C N).obj (M, Q)).homology k ≅ Q.singularHomology M n :=
  (((TopPair.singularChainComplexFunctor C).obj M).obj Q).extendHomologyIso
      (ComplexShape.embeddingUpIntLE N) (j := n) hk ≪≫
    TopPair.singularChainComplexFunctorHomologyIso Q M n

/-- `chainsFunctorHomologyIso` is the homology isomorphism of the extension followed by
`TopPair.singularChainComplexFunctorHomologyIso`. -/
lemma chainsFunctorHomologyIso_hom (N : ℤ) (M : C) (Q : TopPair.{u}) (n : ℕ) {k : ℤ}
    (hk : N - n = k) :
    (chainsFunctorHomologyIso N M Q n hk).hom =
      ((((TopPair.singularChainComplexFunctor C).obj M).obj Q).extendHomologyIso
        (ComplexShape.embeddingUpIntLE N) (j := n) hk).hom ≫
        (TopPair.singularChainComplexFunctorHomologyIso Q M n).hom :=
  (rfl)

/-- The homology of the chains `chainsFunctor C 1` at `M` and `Q`, shifted by one, in cochain
degree $-(j+1)$, vanishes when the relative singular homology $H_{j+1}(Q; M)$ does: it is that
homology. -/
lemma isZero_homology_shift_chainsFunctor_obj (M : C) (Q : TopPair.{u}) (j : ℕ)
    (hQ : IsZero (Q.singularHomology M (j + 1))) :
    IsZero ((((chainsFunctor C 1).obj (M, Q))⟦(1 : ℤ)⟧).homology (-((j : ℤ) + 1))) :=
  (((homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso 1 _ _ rfl).app _ ≪≫
    chainsFunctorHomologyIso 1 M Q (j + 1) (by push_cast; ring)).isZero_iff.2 hQ

/-- A map of pairs `g` that induces isomorphisms on relative singular homology with coefficients
in `M` in every degree induces a quasi-isomorphism of the chains `chainsFunctor C N` at `M`. -/
lemma quasiIso_chainsFunctor_map_of_isIso_singularHomologyMap (N : ℤ) (M : C)
    {Q Q' : TopPair.{u}} (g : Q ⟶ Q') (hg : ∀ n, IsIso (TopPair.singularHomologyMap g M n)) :
    QuasiIso ((chainsFunctor C N).map (𝟙 M ×ₘ g)) := by
  have : QuasiIso (TopPair.singularChainComplexMap g M) :=
    (TopPair.quasiIso_singularChainComplexMap_iff _ _).2 hg
  rw [chainsFunctor_map_id_prod, TopPair.singularChainComplexFunctor_obj_map]
  infer_instance

end Homology

section Quotient

variable (R : Type u) [Ring R]

/-- The quotient map from the singular chains of the ambient space of a pair `Q` to its relative
singular chains with coefficients in `R` (Tau Ceti's `TopPair.singularChainComplexπ`), with
chain degree $n$ read in cochain degree $N - n$ on both sides, so that its target is a value of
`chainsFunctor`. -/
noncomputable def chainsFunctorπ (N : ℤ) (Q : TopPair.{u}) :
    ((TauCeti.singularChains R).obj Q.fst).extend (ComplexShape.embeddingUpIntLE N) ⟶
      (chainsFunctor (ModuleCat.{u} R) N).obj (ModuleCat.of R R, Q) :=
  HomologicalComplex.extendMap (Q.singularChainComplexπ (ModuleCat.of R R) ≫
    eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm) _

lemma chainsFunctorπ_def (N : ℤ) (Q : TopPair.{u}) :
    chainsFunctorπ R N Q = HomologicalComplex.extendMap
      (Q.singularChainComplexπ (ModuleCat.of R R) ≫
        eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm) _ :=
  (rfl)

variable {R} in
/-- The quotient map `chainsFunctorπ` is natural in maps of pairs `f`: it commutes with the map of
relative chains that `chainsFunctor` gives `f` and the map of singular chains of the ambient
spaces. -/
@[reassoc]
lemma chainsFunctorπ_naturality (N : ℤ) {Q Q' : TopPair.{u}} (f : Q ⟶ Q') :
    chainsFunctorπ R N Q ≫ (chainsFunctor (ModuleCat.{u} R) N).map (𝟙 (ModuleCat.of R R) ×ₘ f) =
      HomologicalComplex.extendMap ((TauCeti.singularChains R).map (TopPair.Hom.fst f)) _ ≫
        chainsFunctorπ R N Q' := by
  have h : (Q.singularChainComplexπ (ModuleCat.of R R) ≫
      eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm) ≫
        ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map f =
      (TauCeti.singularChains R).map (TopPair.Hom.fst f) ≫
        (Q'.singularChainComplexπ (ModuleCat.of R R) ≫
          eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm) := by
    rw [TopPair.singularChainComplexFunctor_obj_map]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact (TopPair.singularChainComplexπ_pair_naturality_assoc f _ _).symm
  rw [chainsFunctor_map_id_prod]
  exact (HomologicalComplex.extendMap_comp _ _ _).symm.trans
    ((congrArg (HomologicalComplex.extendMap · _) h).trans
      (HomologicalComplex.extendMap_comp _ _ _))

variable {R} in
/-- The differential of the relative chains of a pair `Q` on the image under `chainsFunctorπ` of
a singular `i`-chain `x` of the ambient space, read in cochain degree `i'`, is the image of the
differential of `x`, read in cochain degree `j'`. -/
lemma d_chainsFunctorπ_f_extendXIso_inv (N : ℤ) (Q : TopPair.{u}) {i j : ℕ} {i' j' : ℤ}
    (hi : (ComplexShape.embeddingUpIntLE N).f i = i')
    (hj : (ComplexShape.embeddingUpIntLE N).f j = j')
    (x : ((TauCeti.singularChains R).obj Q.fst).X i) :
    ((chainsFunctor (ModuleCat.{u} R) N).obj (ModuleCat.of R R, Q)).d i' j'
        ((chainsFunctorπ R N Q).f i'
          ((((TauCeti.singularChains R).obj Q.fst).extendXIso _ hi).inv x)) =
      (chainsFunctorπ R N Q).f j' ((((TauCeti.singularChains R).obj Q.fst).extendXIso _ hj).inv
        (((TauCeti.singularChains R).obj Q.fst).d i j x)) := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.Hom.comm, ModuleCat.comp_apply,
    HomologicalComplex.extend_d_eq _ _ hi hj, ModuleCat.comp_apply, ModuleCat.comp_apply,
    Iso.inv_hom_id_apply]

variable {R} in
/-- The image under `chainsFunctorπ` of a singular `i`-chain `x` of the ambient space of a pair
`Q`, read in cochain degree `i'`, is in chain degree `i` of the relative chains the image of `x`
under Tau Ceti's quotient map `TopPair.singularChainComplexπ`. -/
lemma extendXIso_hom_chainsFunctorπ_f_extendXIso_inv (N : ℤ) (Q : TopPair.{u}) {i : ℕ} {i' : ℤ}
    (hi : (ComplexShape.embeddingUpIntLE N).f i = i')
    (x : ((TauCeti.singularChains R).obj Q.fst).X i) :
    ((((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        Q).extendXIso _ hi).hom ((chainsFunctorπ R N Q).f i'
          ((((TauCeti.singularChains R).obj Q.fst).extendXIso _ hi).inv x)) =
      (eqToHom (TopPair.singularChainComplexFunctor_obj_obj (C := ModuleCat.{u} R) Q
        (ModuleCat.of R R)).symm).f i ((Q.singularChainComplexπ (ModuleCat.of R R)).f i x) := by
  rw [chainsFunctorπ_def]
  exact (HomologicalComplex.extendMap_f_comp_extendXIso_hom_apply _ _ hi _).trans
    (congrArg _ (Iso.inv_hom_id_apply _ _))

variable {R} in
/-- A map of pairs `f : Q ⟶ Q'` sends the image under `chainsFunctorπ` of a singular `i`-chain
`x` of the ambient space of `Q`, read in cochain degree `i'`, to the image of the pushforward of
`x` along `f`. -/
lemma chainsFunctor_map_chainsFunctorπ_f_extendXIso_inv (N : ℤ) {Q Q' : TopPair.{u}}
    (f : Q ⟶ Q') {i : ℕ} {i' : ℤ} (hi : (ComplexShape.embeddingUpIntLE N).f i = i')
    (x : ((TauCeti.singularChains R).obj Q.fst).X i) :
    ((chainsFunctor (ModuleCat.{u} R) N).map (𝟙 (ModuleCat.of R R) ×ₘ f)).f i'
        ((chainsFunctorπ R N Q).f i'
          ((((TauCeti.singularChains R).obj Q.fst).extendXIso _ hi).inv x)) =
      (chainsFunctorπ R N Q').f i' ((((TauCeti.singularChains R).obj Q'.fst).extendXIso _ hi).inv
        (((TauCeti.singularChains R).map (TopPair.Hom.fst f)).f i x)) := by
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, chainsFunctorπ_naturality,
    HomologicalComplex.comp_f, ModuleCat.comp_apply, HomologicalComplex.extendMap_f _ _ hi]
  simp only [ModuleCat.comp_apply, Iso.inv_hom_id_apply]

end Quotient

/-- The map of relative singular chains $\pi_* : C_\bullet(E(Y), E(Y')) \to
C_\bullet(B(Y), B(Y'))$ induced by the Borel projection `circleBorel`, natural in the coefficient
object and the circle pair, with chain degree $n$ read in cochain degree $1 - n$. -/
def borelChainMap :
    (𝟭 C).prod (circleBorel.total.{u} ⋙ forget) ⋙ chainsFunctor C 1 ⟶
      (𝟭 C).prod circleBorel.base.{u} ⋙ chainsFunctor C 1 :=
  Functor.whiskerRight (NatTrans.prod (𝟙 _) circleBorel) (chainsFunctor C 1)

lemma borelChainMap_app (X : C × CirclePair.{u}) :
    (borelChainMap C).app X = (chainsFunctor C 1).map (𝟙 X.1 ×ₘ circleBorel.app X.2) :=
  (rfl)

variable [HasBinaryBiproducts C]

/-- The cone of the Borel projection as a functor of the coefficient object and the circle pair:
the mapping cone of `circleChains.borelChainMap`. -/
-- Exposed so that its values and maps are definitionally the mapping cones of `borelChainMap` and
-- the maps between them: the statement of `bifunctor_map` typechecks only then.
@[expose]
noncomputable def bifunctor : C × CirclePair.{u} ⥤ CochainComplex C ℤ :=
  NatTrans.mappingConeFunctor (borelChainMap C)

@[simp]
lemma bifunctor_obj (X : C × CirclePair.{u}) :
    (bifunctor C).obj X = CochainComplex.mappingCone ((borelChainMap C).app X) :=
  (rfl)

lemma bifunctor_map {X Y : C × CirclePair.{u}} (f : X ⟶ Y) :
    (bifunctor C).map f = CochainComplex.mappingCone.map _ _
      (((𝟭 C).prod (circleBorel.total ⋙ forget) ⋙ chainsFunctor C 1).map f)
      (((𝟭 C).prod circleBorel.base ⋙ chainsFunctor C 1).map f)
      ((borelChainMap C).naturality f).symm :=
  (rfl)

/-- The cone of the Borel projection is zero in the cochain degrees `n ≥ 2`, since both of its
complexes are (`circleChains.isStrictlyLE_chainsFunctor_obj`). -/
instance isStrictlyLE_bifunctor_obj (X : C × CirclePair.{u}) :
    CochainComplex.IsStrictlyLE ((bifunctor C).obj X) 1 := by
  rw [bifunctor_obj]
  -- `K` and `L` are given so that instance search sees `isStrictlyLE_chainsFunctor_obj` through
  -- the composite functors of `borelChainMap`.
  exact CochainComplex.isStrictlyLE_mappingCone (K := (chainsFunctor C 1).obj _)
    (L := (chainsFunctor C 1).obj _) _ 1 1 1

/-- The third map of the mapping cone triangle of `circleChains.borelChainMap`, with coefficients
in any object: the map `(CochainComplex.mappingCone.triangle _).mor₃` from the cone
`(circleChains.bifunctor C).obj X` to the shifted relative singular chains of the total
pair, with its source and target written through `circleChains.bifunctor` and
`circleChains.chainsFunctor`, so that it composes with the maps typed by them. -/
noncomputable def bifunctorTriangleMor₃ (X : C × CirclePair.{u}) :
    (bifunctor C).obj X ⟶
      ((chainsFunctor C 1).obj (X.1, forget.obj (circleBorel.total.obj X.2)))⟦(1 : ℤ)⟧ :=
  (CochainComplex.mappingCone.triangle ((borelChainMap C).app X)).mor₃

lemma bifunctorTriangleMor₃_def (X : C × CirclePair.{u}) :
    bifunctorTriangleMor₃ C X =
      (CochainComplex.mappingCone.triangle ((borelChainMap C).app X)).mor₃ :=
  (rfl)

variable {C} in
/-- **The cone of the Borel projection vanishes on a pair whose subspace is everything.** If the
embedding of the subspace of the circle pair `P` is surjective, then so are those of its Borel
pairs `(E(Y), E(Y'))` and `(B(Y), B(Y'))`, whose relative chains therefore vanish
(`TopPair.isZero_singularChainComplex_of_surjective_map`), and with them the cone of `π_*`. -/
lemma isZero_bifunctor_obj_of_surjective (M : C) {P : CirclePair.{u}}
    (hP : Function.Surjective (forget.obj P).map) : IsZero ((bifunctor C).obj (M, P)) := by
  rw [bifunctor_obj]
  refine (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun n ↦ ?_)
  exact ((CochainComplex.mappingCone.isZero_X_iff _ n).2
    ⟨(HomologicalComplex.eval _ _ _).map_isZero (isZero_chainsFunctor_obj_of_surjective 1 M
        (circleBorel.forget_obj_total_obj_map_surjective P hP)),
      (HomologicalComplex.eval _ _ _).map_isZero (isZero_chainsFunctor_obj_of_surjective 1 M
        (circleBorel.base_obj_map_surjective P hP))⟩).eq_of_src _ _

end circleChains

open CategoryTheory in
/-- **The cone of the Borel projection.** For a circle pair `P` with pair $(Y, Y')$, the mapping
cone of the map $\pi_*$ of relative singular chains with coefficients in `R` from
$(E(Y), E(Y'))$ to $(B(Y), B(Y'))$ (`circleBorel`), with chain degree $n$ read in cochain degree
$1 - n$. In cochain degree $-j$ it is $C_j(E(Y), E(Y')) \oplus C_{j+1}(B(Y), B(Y'))$, the chain
degree $j + 1$ of the cone of $\pi_*$; so the equivariant chains $C^{S^1}_{j-1}$, the chain degree
$j + 1$ of that cone, sit in cochain degree $-j$. It is functorial in equivariant maps of pairs. -/
-- Exposed so that its values and maps are definitionally those of `circleChains.bifunctor`: the
-- statement of `circleChains_map` typechecks only then.
@[expose]
noncomputable def circleChains (R : Type u) [Ring R] :
    CirclePair.{u} ⥤ CochainComplex (ModuleCat.{u} R) ℤ :=
  Prod.sectR (ModuleCat.of R R) CirclePair.{u} ⋙ circleChains.bifunctor (ModuleCat.{u} R)

open CategoryTheory in
lemma circleChains_def (R : Type u) [Ring R] :
    circleChains R =
      Prod.sectR (ModuleCat.of R R) CirclePair.{u} ⋙ circleChains.bifunctor (ModuleCat.{u} R) :=
  (rfl)

open CategoryTheory in
@[simp]
lemma circleChains_obj (R : Type u) [Ring R] (P : CirclePair.{u}) :
    (circleChains R).obj P =
      (circleChains.bifunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R, P) :=
  (rfl)

open CategoryTheory in
open scoped CategoryTheory.Prod in
lemma circleChains_map (R : Type u) [Ring R] {P Q : CirclePair.{u}} (f : P ⟶ Q) :
    (circleChains R).map f = (circleChains.bifunctor (ModuleCat.{u} R)).map
      (𝟙 (ModuleCat.of R R) ×ₘ f) :=
  (rfl)

namespace circleChains

open CategoryTheory CirclePair circleBorel
open scoped CategoryTheory.Prod

variable (R : Type u) [Ring R] (P : CirclePair.{u})

/-- The inclusion of the relative singular chains of the orbit pair $(B(Y), B(Y'))$ into the cone
`(circleChains R).obj P`: the map `CochainComplex.mappingCone.inr` of the cone of $\pi_*$, with
its target written as `(circleChains R).obj P`, so that it composes with maps typed by
`circleChains R`. -/
noncomputable def inr :
    (chainsFunctor (ModuleCat.{u} R) 1).obj (ModuleCat.of R R, base.obj P) ⟶
      (circleChains R).obj P :=
  CochainComplex.mappingCone.inr ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P))

lemma inr_def :
    inr R P =
      CochainComplex.mappingCone.inr
        ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P)) :=
  (rfl)

/-- The relative singular chains of the total pair $(E(Y), E(Y'))$ as a cochain of degree `-1`
into the cone `(circleChains R).obj P`: the cochain `CochainComplex.mappingCone.inl` of the cone
of $\pi_*$, with its target written as `(circleChains R).obj P`, so that its components compose
with maps typed by `circleChains R`. -/
noncomputable def inl :
    CochainComplex.HomComplex.Cochain
      ((chainsFunctor (ModuleCat.{u} R) 1).obj (ModuleCat.of R R, forget.obj (total.obj P)))
      ((circleChains R).obj P) (-1) :=
  CochainComplex.mappingCone.inl ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P))

lemma inl_def :
    inl R P =
      CochainComplex.mappingCone.inl
        ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P)) :=
  (rfl)

/-- The components of `circleChains.inl` are those of `CochainComplex.mappingCone.inl`. Unlike
`circleChains.inl_def`, this rewrites inside a composition, whose objects stay those of
`circleChains R`. -/
lemma inl_v (p q : ℤ) (hpq : p + -1 = q) :
    (inl R P).v p q hpq =
      (CochainComplex.mappingCone.inl
        ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P))).v p q hpq :=
  (rfl)

/-- The projection of the cone `(circleChains R).obj P` to the relative singular chains of the
total pair $(E(Y), E(Y'))$, as a cocycle of degree `1`: the cocycle
`CochainComplex.mappingCone.fst` of the cone of $\pi_*$, with its source and target written as
`(circleChains R).obj P` and through `circleChains.chainsFunctor`, so that its components compose
with maps typed by them. -/
noncomputable def fst :
    CochainComplex.HomComplex.Cocycle ((circleChains R).obj P)
      ((chainsFunctor (ModuleCat.{u} R) 1).obj (ModuleCat.of R R, forget.obj (total.obj P))) 1 :=
  CochainComplex.mappingCone.fst ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P))

lemma fst_def :
    fst R P =
      CochainComplex.mappingCone.fst
        ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P)) :=
  (rfl)

/-- The projection of the cone `(circleChains R).obj P` to the relative singular chains of the
orbit pair $(B(Y), B(Y'))$, as a cochain of degree `0`: the cochain
`CochainComplex.mappingCone.snd` of the cone of $\pi_*$, with its source and target written as
`(circleChains R).obj P` and through `circleChains.chainsFunctor`, so that its components compose
with maps typed by them. -/
noncomputable def snd :
    CochainComplex.HomComplex.Cochain ((circleChains R).obj P)
      ((chainsFunctor (ModuleCat.{u} R) 1).obj (ModuleCat.of R R, base.obj P)) 0 :=
  CochainComplex.mappingCone.snd ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P))

lemma snd_def :
    snd R P =
      CochainComplex.mappingCone.snd
        ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P)) :=
  (rfl)

/-- The third map of the mapping cone triangle of $\pi_*$, from the cone `(circleChains R).obj P`
to the relative singular chains of $(E(Y), E(Y'))$ shifted by one: the map
`circleChains.bifunctorTriangleMor₃` with coefficients in `R`, with its source written as
`(circleChains R).obj P`, so that it composes with maps typed by `circleChains R`. -/
noncomputable def triangleMor₃ :
    (circleChains R).obj P ⟶
      ((chainsFunctor (ModuleCat.{u} R) 1).obj
        (ModuleCat.of R R, forget.obj (total.obj P)))⟦(1 : ℤ)⟧ :=
  bifunctorTriangleMor₃ (ModuleCat.{u} R) (ModuleCat.of R R, P)

lemma triangleMor₃_def :
    triangleMor₃ R P = (CochainComplex.mappingCone.triangle
      ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P))).mor₃ :=
  (rfl)

variable {R P} in
/-- **Naturality of `circleChains.inr`**: for an equivariant map of pairs `f : P ⟶ P'`, the
inclusion of the chains of the orbit pair into the cone commutes with the maps that `f` induces on
the chains of the orbit pairs and on the cones. -/
@[reassoc (attr := simp)]
lemma inr_naturality {P' : CirclePair.{u}} (f : P ⟶ P') :
    inr R P ≫ (circleChains R).map f =
      (chainsFunctor (ModuleCat.{u} R) 1).map (𝟙 (ModuleCat.of R R) ×ₘ base.map f) ≫ inr R P' :=
  ((NatTrans.mappingConeInr (borelChainMap (ModuleCat.{u} R))).naturality
    (𝟙 (ModuleCat.of R R) ×ₘ f)).symm

variable {R P} in
/-- **Naturality of `circleChains.triangleMor₃`**: for an equivariant map of pairs `f : P ⟶ P'`,
the third map of the cone triangle commutes with the map that `f` induces on the cones and the
shift of the map that it induces on the chains of the total pairs. -/
@[reassoc]
lemma triangleMor₃_naturality {P' : CirclePair.{u}} (f : P ⟶ P') :
    (circleChains R).map f ≫ triangleMor₃ R P' =
      triangleMor₃ R P ≫ ((chainsFunctor (ModuleCat.{u} R) 1).map
        (𝟙 (ModuleCat.of R R) ×ₘ forget.map (total.map f)))⟦(1 : ℤ)⟧' :=
  (NatTrans.mappingConeInrShortComplex (borelChainMap (ModuleCat.{u} R))).g.naturality
    (𝟙 (ModuleCat.of R R) ×ₘ f)

variable {R P} in
/-- **Naturality of `circleChains.inl`**: for an equivariant map of pairs `f : P ⟶ P'`, the
components of the cochain from the chains of the total pair into the cone commute with the maps
that `f` induces on the chains of the total pairs and on the cones. -/
@[reassoc (attr := simp)]
lemma inl_v_naturality {P' : CirclePair.{u}} (f : P ⟶ P') (p q : ℤ) (hpq : p + -1 = q) :
    (inl R P).v p q hpq ≫ ((circleChains R).map f).f q =
      ((chainsFunctor (ModuleCat.{u} R) 1).map
        (𝟙 (ModuleCat.of R R) ×ₘ forget.map (total.map f))).f p ≫ (inl R P').v p q hpq :=
  CochainComplex.mappingCone.inl_v_map_f _ _ _ _
    ((borelChainMap (ModuleCat.{u} R)).naturality (𝟙 (ModuleCat.of R R) ×ₘ f)).symm p q hpq

variable {R P} in
/-- **Naturality of `circleChains.fst`**: for an equivariant map of pairs `f : P ⟶ P'`, the
components of the projection of the cone to the chains of the total pair commute with the maps
that `f` induces on the cones and on the chains of the total pairs. -/
@[reassoc (attr := simp)]
lemma fst_v_naturality {P' : CirclePair.{u}} (f : P ⟶ P') (p q : ℤ) (hpq : p + 1 = q) :
    ((circleChains R).map f).f p ≫ (fst R P').val.v p q hpq =
      (fst R P).val.v p q hpq ≫ ((chainsFunctor (ModuleCat.{u} R) 1).map
        (𝟙 (ModuleCat.of R R) ×ₘ forget.map (total.map f))).f q :=
  CochainComplex.mappingCone.map_f_fst_v _ _ _ _
    ((borelChainMap (ModuleCat.{u} R)).naturality (𝟙 (ModuleCat.of R R) ×ₘ f)).symm p q hpq

variable {R P} in
/-- **Naturality of `circleChains.snd`**: for an equivariant map of pairs `f : P ⟶ P'`, the
components of the projection of the cone to the chains of the orbit pair commute with the maps
that `f` induces on the cones and on the chains of the orbit pairs. -/
@[reassoc (attr := simp)]
lemma snd_v_naturality {P' : CirclePair.{u}} (f : P ⟶ P') (p : ℤ) :
    ((circleChains R).map f).f p ≫ (snd R P').v p p (add_zero p) =
      (snd R P).v p p (add_zero p) ≫
        ((chainsFunctor (ModuleCat.{u} R) 1).map (𝟙 (ModuleCat.of R R) ×ₘ base.map f)).f p :=
  CochainComplex.mappingCone.map_f_snd_v _ _ _ _
    ((borelChainMap (ModuleCat.{u} R)).naturality (𝟙 (ModuleCat.of R R) ×ₘ f)).symm p

/-- The projection `circleChains.fst` is a left inverse of the components of `circleChains.inl`. -/
@[reassoc (attr := simp)]
lemma inl_v_fst_v (p q : ℤ) (hpq : q + 1 = p) :
    (inl R P).v p q (by rw [← hpq, add_neg_cancel_right]) ≫ (fst R P).val.v q p hpq = 𝟙 _ :=
  CochainComplex.mappingCone.inl_v_fst_v _ p q hpq

/-- The projection `circleChains.snd` vanishes on the components of `circleChains.inl`. -/
@[reassoc (attr := simp)]
lemma inl_v_snd_v (p q : ℤ) (hpq : p + -1 = q) :
    (inl R P).v p q hpq ≫ (snd R P).v q q (add_zero q) = 0 :=
  CochainComplex.mappingCone.inl_v_snd_v _ p q hpq

/-- The projection `circleChains.fst` vanishes on the components of `circleChains.inr`. -/
@[reassoc (attr := simp)]
lemma inr_f_fst_v (p q : ℤ) (hpq : p + 1 = q) :
    (inr R P).f p ≫ (fst R P).val.v p q hpq = 0 :=
  CochainComplex.mappingCone.inr_f_fst_v _ p q hpq

/-- The projection `circleChains.snd` is a left inverse of the components of `circleChains.inr`. -/
@[reassoc (attr := simp)]
lemma inr_f_snd_v (p : ℤ) :
    (inr R P).f p ≫ (snd R P).v p p (add_zero p) = 𝟙 _ :=
  CochainComplex.mappingCone.inr_f_snd_v _ p

/-- The differential of the cone `(circleChains R).obj P` on the components of `circleChains.inl`:
with Mathlib's signs, it sends $a$ to $\pi_* a - da$, the first term in the chains of the orbit
pair through `circleChains.inr`. -/
@[reassoc]
lemma inl_v_d (i j k : ℤ) (hij : i + -1 = j) (hik : k + -1 = i) :
    (inl R P).v i j hij ≫ ((circleChains R).obj P).d j i =
      -- The ascription writes the source as that of `circleChains.inl`, so that the difference
      -- typechecks; `borelChainMap` writes it through composite functors.
      (((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P)).f i ≫ (inr R P).f i :
        ((chainsFunctor (ModuleCat.{u} R) 1).obj
          (ModuleCat.of R R, forget.obj (total.obj P))).X i ⟶ ((circleChains R).obj P).X i) -
        ((chainsFunctor (ModuleCat.{u} R) 1).obj
          (ModuleCat.of R R, forget.obj (total.obj P))).d i k ≫ (inl R P).v k i hik :=
  CochainComplex.mappingCone.inl_v_d _ i j k hij hik

/-- The differential of the cone `(circleChains R).obj P` on the image under `circleChains.inl` of
an element `x`: with Mathlib's signs, it is $\pi_* x - dx$, the first term in the chains of the
orbit pair through `circleChains.inr`. This restates Tau Ceti's
`CochainComplex.mappingCone.inl_v_d_apply` with the maps of `circleChains R`. -/
lemma inl_v_d_apply (i j k : ℤ) (hij : i + -1 = j) (hik : k + -1 = i)
    (x : ((chainsFunctor (ModuleCat.{u} R) 1).obj
      (ModuleCat.of R R, forget.obj (total.obj P))).X i) :
    ((circleChains R).obj P).d j i ((inl R P).v i j hij x) =
      (inr R P).f i (((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P)).f i x) -
        (inl R P).v k i hik (((chainsFunctor (ModuleCat.{u} R) 1).obj
          (ModuleCat.of R R, forget.obj (total.obj P))).d i k x) :=
  CochainComplex.mappingCone.inl_v_d_apply _ i j k hij hik x

/-- The differential of the cone `(circleChains R).obj P` followed by the projection
`circleChains.fst`: with Mathlib's signs, the component in the chains of the total pair of the
differential of an element is minus the differential of its component. -/
@[reassoc]
lemma d_fst_v (i j k : ℤ) (hij : i + 1 = j) (hjk : j + 1 = k) :
    ((circleChains R).obj P).d i j ≫ (fst R P).val.v j k hjk =
      -(fst R P).val.v i j hij ≫
        ((chainsFunctor (ModuleCat.{u} R) 1).obj
          (ModuleCat.of R R, forget.obj (total.obj P))).d j k :=
  CochainComplex.mappingCone.d_fst_v _ i j k hij hjk

/-- The differential of the cone `(circleChains R).obj P` followed by the projection
`circleChains.snd`: with Mathlib's signs, the component in the chains of the orbit pair of the
differential of $(a, b)$ is $\pi_* a + db$. -/
@[reassoc]
lemma d_snd_v (i j : ℤ) (hij : i + 1 = j) :
    ((circleChains R).obj P).d i j ≫ (snd R P).v j j (add_zero j) =
      -- The ascription writes the target as that of `circleChains.snd`, so that the sum
      -- typechecks; `borelChainMap` writes it through composite functors.
      ((fst R P).val.v i j hij ≫
          ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P)).f j :
        ((circleChains R).obj P).X i ⟶
          ((chainsFunctor (ModuleCat.{u} R) 1).obj (ModuleCat.of R R, base.obj P)).X j) +
        (snd R P).v i i (add_zero i) ≫
          ((chainsFunctor (ModuleCat.{u} R) 1).obj (ModuleCat.of R R, base.obj P)).d i j :=
  CochainComplex.mappingCone.d_snd_v _ i j hij

/-- The form of `circleChains.d_fst_v` at the degrees `i - 1, i`, which `simp` uses. -/
@[reassoc (attr := simp)]
lemma d_fst_v' (i j : ℤ) (hij : i + 1 = j) :
    ((circleChains R).obj P).d (i - 1) i ≫ (fst R P).val.v i j hij =
      -(fst R P).val.v (i - 1) i (by lia) ≫
        ((chainsFunctor (ModuleCat.{u} R) 1).obj
          (ModuleCat.of R R, forget.obj (total.obj P))).d i j :=
  d_fst_v R P (i - 1) i j (by lia) hij

/-- The form of `circleChains.d_snd_v` at the degrees `n - 1, n`, which `simp` uses. -/
@[reassoc (attr := simp)]
lemma d_snd_v' (n : ℤ) :
    ((circleChains R).obj P).d (n - 1) n ≫ (snd R P).v n n (add_zero n) =
      -- The ascription writes the target as that of `circleChains.snd`, as in `d_snd_v`.
      ((fst R P).val.v (n - 1) n (by lia) ≫
          ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P)).f n :
        ((circleChains R).obj P).X (n - 1) ⟶
          ((chainsFunctor (ModuleCat.{u} R) 1).obj (ModuleCat.of R R, base.obj P)).X n) +
        (snd R P).v (n - 1) (n - 1) (add_zero _) ≫
          ((chainsFunctor (ModuleCat.{u} R) 1).obj (ModuleCat.of R R, base.obj P)).d (n - 1) n :=
  d_snd_v R P (n - 1) n (by lia)

/-- Each component of the cone `(circleChains R).obj P` is the sum of its images under the
projections `circleChains.fst` and `circleChains.snd`, included back by `circleChains.inl` and
`circleChains.inr`. -/
lemma id_X (p q : ℤ) (hpq : p + 1 = q) :
    (fst R P).val.v p q hpq ≫ (inl R P).v q p (by lia) +
      (snd R P).v p p (add_zero p) ≫ (inr R P).f p = 𝟙 (((circleChains R).obj P).X p) :=
  CochainComplex.mappingCone.id_X _ p q hpq

variable {R P} in
/-- Two maps into a component of the cone `(circleChains R).obj P` are equal if their
compositions with the projections `circleChains.fst` and `circleChains.snd` are. -/
lemma ext_to (i j : ℤ) (hij : i + 1 = j) {A : ModuleCat.{u} R}
    {f g : A ⟶ ((circleChains R).obj P).X i}
    (h₁ : f ≫ (fst R P).val.v i j hij = g ≫ (fst R P).val.v i j hij)
    (h₂ : f ≫ (snd R P).v i i (add_zero i) = g ≫ (snd R P).v i i (add_zero i)) :
    f = g :=
  CochainComplex.mappingCone.ext_to _ i j hij h₁ h₂

variable {R P} in
/-- Two maps out of a component of the cone `(circleChains R).obj P` are equal if their
compositions with the components of `circleChains.inl` and `circleChains.inr` are. -/
lemma ext_from (i j : ℤ) (hij : j + 1 = i) {A : ModuleCat.{u} R}
    {f g : ((circleChains R).obj P).X j ⟶ A}
    (h₁ : (inl R P).v i j (by lia) ≫ f = (inl R P).v i j (by lia) ≫ g)
    (h₂ : (inr R P).f j ≫ f = (inr R P).f j ≫ g) :
    f = g :=
  CochainComplex.mappingCone.ext_from _ i j hij h₁ h₂

/-- The inclusion `circleChains.inr` followed by the third map `circleChains.triangleMor₃` of the
cone triangle is zero. -/
@[reassoc (attr := simp)]
lemma inr_triangleMor₃ : inr R P ≫ triangleMor₃ R P = 0 := by
  rw [inr_def, triangleMor₃_def]
  exact (CochainComplex.mappingCone.triangleRotateShortComplex _).zero

end circleChains

namespace circleChains

open CategoryTheory Limits CirclePair
open scoped CategoryTheory.Prod

variable {C : Type*} [Category* C] [HasCoproducts.{u} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C] {G : Type*} [Monoid G]

/-- **The cone of the Borel projection with twisted coefficients.** For an action `P` of a monoid
`G` on a circle pair, commuting with the action of `Circle`, and an action `L` of `G` on a
coefficient object, `g` acts on the cone `circleChains.bifunctor` of `P` with coefficients in `L`
by its action on the coefficients together with the map that its action on the pair induces. This
is the analogue for the cone of Tau Ceti's `TopPair.diagonalChainAction`. -/
-- Exposed, as Tau Ceti's `TopPair.diagonalChainAction` is, so that the statement of
-- `diagonalAction_map` typechecks.
@[expose]
noncomputable def diagonalAction (L : SingleObj G ⥤ C) (P : SingleObj G ⥤ CirclePair.{u}) :
    SingleObj G ⥤ CochainComplex C ℤ :=
  L.prod' P ⋙ bifunctor C

variable (L : SingleObj G ⥤ C) (P : SingleObj G ⥤ CirclePair.{u})

@[simp]
lemma diagonalAction_obj (Y : SingleObj G) :
    (diagonalAction L P).obj Y = (bifunctor C).obj (L.obj Y, P.obj Y) :=
  (rfl)

lemma diagonalAction_map {Y Y' : SingleObj G} (g : Y ⟶ Y') :
    (diagonalAction L P).map g = (bifunctor C).map (L.map g ×ₘ P.map g) :=
  (rfl)

/-- The third map of the mapping cone triangle of the Borel projection on the cone with twisted
coefficients: the map `circleChains.bifunctorTriangleMor₃` at `(L.obj Y, P.obj Y)`, with its
source written as `(circleChains.diagonalAction L P).obj Y`, so that it composes with maps typed by
`circleChains.diagonalAction`. -/
noncomputable def diagonalActionTriangleMor₃ (Y : SingleObj G) :
    (diagonalAction L P).obj Y ⟶
      ((chainsFunctor C 1).obj
        (L.obj Y, forget.obj (circleBorel.total.obj (P.obj Y))))⟦(1 : ℤ)⟧ :=
  bifunctorTriangleMor₃ C (L.obj Y, P.obj Y)

lemma diagonalActionTriangleMor₃_def (Y : SingleObj G) :
    diagonalActionTriangleMor₃ L P Y = bifunctorTriangleMor₃ C (L.obj Y, P.obj Y) :=
  (rfl)

end circleChains

namespace circleChains

open CategoryTheory Limits CirclePair circleBorel
open scoped CategoryTheory.Prod

attribute [local instance] CirclePair.mulAction CirclePair.continuousSMul

variable {C : Type*} [Category* C] [HasCoproducts.{u} C] [Preadditive C] [HasZeroObject C]

/-- In each degree, `chainsFunctor` sends a map of subpairs, with the identity on coefficients,
to a monomorphism. -/
private lemma mono_chainsFunctor_map_f {N : ℤ} (M : C) {P P' : TopPair.{u}} (g : P ⟶ P')
    (hg : Function.Injective (TopPair.Hom.fst g))
    (hA : ∀ x, TopPair.Hom.fst g x ∈ Set.range P'.map → x ∈ Set.range P.map) (i : ℤ) :
    Mono (((chainsFunctor C N).map (𝟙 M ×ₘ g)).f i) := by
  have := TopPair.mono_singularChainComplexFunctor_obj_map_f g M hg hA
  rw [chainsFunctor_map_id_prod]
  exact HomologicalComplex.mono_extendMap_f _ _ i

variable {P Q : CirclePair.{u}} {f : P ⟶ Q}

private lemma mem_range_total_of_mem_range
    (hA : ∀ y, TopPair.Hom.fst (forget.map f) y ∈ Set.range (forget.obj Q).map →
      y ∈ Set.range (forget.obj P).map) (x : (forget.obj (total.obj P)).fst)
    (hx : TopPair.Hom.fst (forget.map (total.map f)) x ∈ Set.range (forget.obj (total.obj Q)).map) :
    x ∈ Set.range (forget.obj (total.obj P)).map := by
  -- `rw [range_forget_obj_total_map]` cannot be used here, since `x` and the map of pairs are
  -- typed by the pairs of `total`.
  have hQ := Set.ext_iff.1 (range_forget_obj_total_map Q) _ |>.1 hx
  rw [total_map_fst_apply] at hQ
  exact (Set.ext_iff.1 (range_forget_obj_total_map P) x).2
    ((mem_totalSubset_iff (P := P) _).2 (hA _ ((mem_totalSubset_iff (P := Q) _).1 hQ)))

private lemma mem_range_base_of_mem_range
    (hA : ∀ y, TopPair.Hom.fst (forget.map f) y ∈ Set.range (forget.obj Q).map →
      y ∈ Set.range (forget.obj P).map) (x : (base.obj P).fst)
    (hx : TopPair.Hom.fst (base.map f) x ∈ Set.range (base.obj Q).map) :
    x ∈ Set.range (base.obj P).map := by
  rw [range_base_obj_map, base_map_fst_apply] at hx
  rw [range_base_obj_map]
  exact (mem_baseSubset_iff_baseSpaceMap_mem f hA x).2 hx

variable [HasBinaryBiproducts C]

/-- **Injectivity of the cone for invariant subpairs**, with coefficients in any object: for an
equivariant map of pairs `f : (Y, Y') ⟶ (Z, Z')` that is injective with `Y' = f⁻¹(Z')`, such as
the inclusion of an invariant subpair $(Y, Y \cap Z')$, the map of cones that `f` induces is a
monomorphism in each degree. -/
theorem mono_bifunctor_map_f (M : C)
    (hf : Function.Injective (TopPair.Hom.fst (forget.map f)))
    (hA : ∀ y, TopPair.Hom.fst (forget.map f) y ∈ Set.range (forget.obj Q).map →
      y ∈ Set.range (forget.obj P).map) (n : ℤ) :
    Mono (((bifunctor C).map (𝟙 M ×ₘ f)).f n) := by
  -- `Functor.prod` maps `𝟙 M ×ₘ f` to `𝟙 M ×ₘ forget.map (total.map f)` and `𝟙 M ×ₘ base.map f`
  -- by definition.
  have : ∀ i, Mono ((((𝟭 C).prod (total ⋙ forget) ⋙ chainsFunctor C 1).map
      (𝟙 M ×ₘ f)).f i) := mono_chainsFunctor_map_f M (forget.map (total.map f))
    (by rw [total_map_fst]; exact totalSpaceMap_injective hf) (mem_range_total_of_mem_range hA)
  have : ∀ i, Mono ((((𝟭 C).prod base ⋙ chainsFunctor C 1).map
      (𝟙 M ×ₘ f)).f i) := mono_chainsFunctor_map_f M (base.map f)
    (by rw [base_map_fst]; exact baseSpaceMap_injective hf) (mem_range_base_of_mem_range hA)
  rw [bifunctor_map]
  exact CochainComplex.mappingCone.mono_map_f _ _ _ _ _ n (n + 1) rfl

/-- **Injectivity of the cone for invariant subpairs**: for an equivariant map of pairs
`f : (Y, Y') ⟶ (Z, Z')` that is injective with `Y' = f⁻¹(Z')`, such as the inclusion of an
invariant subpair $(Y, Y \cap Z')$, the map `(circleChains R).map f` is a monomorphism in each
degree. -/
theorem mono_map_of_subset (R : Type u) [Ring R]
    (hf : Function.Injective (TopPair.Hom.fst (forget.map f)))
    (hA : ∀ y, TopPair.Hom.fst (forget.map f) y ∈ Set.range (forget.obj Q).map →
      y ∈ Set.range (forget.obj P).map) (n : ℤ) :
    Mono (((circleChains R).map f).f n) := by
  rw [circleChains_map]
  exact mono_bifunctor_map_f (ModuleCat.of R R) hf hA n

end circleChains

/-! ### The transfer -/

namespace circleChains

open CategoryTheory Limits CirclePair circleBorel
open scoped CategoryTheory.Prod

variable (C : Type*) [Category* C] [HasCoproducts.{u} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C]

/-- **The transfer**, with coefficients in any object: the map from the cone of the Borel
projection to the relative singular chains of the pair, shifted by one, given by the third map of
the mapping cone triangle (`CochainComplex.mappingCone.triangle`, the map to the shifted source
induced by `-CochainComplex.mappingCone.fst`) followed by the map that the projection
$E(Y) \to Y$ (`circleBorel.proj`) induces on chains. In cochain degree $-j$ it sends
$C^{S^1}_{j-1}(Y, Y')$ to $C_j(Y, Y')$, raising the chain degree by one. It is natural in the
coefficient object and the circle pair. -/
noncomputable def bifunctorTransfer :
    bifunctor C ⟶
      (𝟭 C).prod forget.{u} ⋙ chainsFunctor C 1 ⋙ shiftFunctor (CochainComplex C ℤ) (1 : ℤ) :=
  (NatTrans.mappingConeInrShortComplex (borelChainMap C)).g ≫
    Functor.whiskerRight (Functor.whiskerRight
      (NatTrans.prod (𝟙 (𝟭 C)) (Functor.whiskerRight proj forget)) (chainsFunctor C 1))
      (shiftFunctor (CochainComplex C ℤ) (1 : ℤ))

@[simp]
lemma bifunctorTransfer_app (X : C × CirclePair.{u}) :
    (bifunctorTransfer C).app X =
      bifunctorTriangleMor₃ C X ≫
        ((chainsFunctor C 1).map (𝟙 X.1 ×ₘ forget.map (proj.app X.2)))⟦(1 : ℤ)⟧' :=
  -- `bifunctor C` is `NatTrans.mappingConeFunctor (borelChainMap C)` by definition, so `rw` cannot
  -- split the composite; after the first map, which is `bifunctorTriangleMor₃` by definition, the
  -- components of the whiskered natural transformations are those of `proj` by definition.
  NatTrans.comp_app _ _ X |>.trans (by rw [NatTrans.mappingConeInrShortComplex_g_app]; rfl)

end circleChains

namespace circleChains

open CategoryTheory Limits CirclePair circleBorel
open scoped CategoryTheory.Prod

variable (R : Type u) [Ring R]

/-- **The transfer** $\pi^! : C^{S^1}_{j-1}(Y, Y') \to C_j(Y, Y')$, from `circleChains R` to the
relative singular chains of the pair with coefficients in `R`, shifted by one: the third map of
the mapping cone triangle of $\pi_*$, that is the map to the shifted source $C_\bullet(E(Y), E(Y'))$
with Mathlib's sign convention, followed by the map that the projection $E(Y) \to Y$ induces on
chains. In cochain degree $-j$ the target is $C_j(Y, Y')$. -/
noncomputable def transfer :
    circleChains R ⟶ forget ⋙ Prod.sectR (ModuleCat.of R R) TopPair.{u} ⋙
      chainsFunctor (ModuleCat.{u} R) 1 ⋙
        shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (1 : ℤ) :=
  Functor.whiskerLeft (Prod.sectR (ModuleCat.of R R) CirclePair.{u})
    (bifunctorTransfer (ModuleCat.{u} R))

/-- The transfer is the third map `circleChains.triangleMor₃` of the mapping cone triangle,
followed by the map that the projection $E(Y) \to Y$ induces on chains, shifted by one. -/
@[simp]
lemma transfer_app (P : CirclePair.{u}) :
    (transfer R).app P =
      triangleMor₃ R P ≫ ((chainsFunctor (ModuleCat.{u} R) 1).map
        (𝟙 (ModuleCat.of R R) ×ₘ forget.map (proj.app P)))⟦(1 : ℤ)⟧' :=
  -- `(transfer R).app P` is `(bifunctorTransfer _).app (ModuleCat.of R R, P)` by definition, and
  -- `triangleMor₃ R P` is `bifunctorTriangleMor₃ _ (ModuleCat.of R R, P)` with its source written
  -- as `(circleChains R).obj P`, so `bifunctorTransfer_app` states this up to the way the two
  -- sides write their objects.
  bifunctorTransfer_app _ _

/-- **Naturality of the transfer**: for an equivariant map of pairs `f`, the transfer commutes
with the map of cones and the map of chains that `f` induces. -/
@[reassoc]
lemma transfer_naturality {P Q : CirclePair.{u}} (f : P ⟶ Q) :
    (circleChains R).map f ≫ (transfer R).app Q =
      (transfer R).app P ≫ ((chainsFunctor (ModuleCat.{u} R) 1).map
        (𝟙 (ModuleCat.of R R) ×ₘ forget.map f))⟦(1 : ℤ)⟧' := by
  rw [(transfer R).naturality, Functor.comp_map, Functor.comp_map, Functor.comp_map,
    Prod.sectR_map]

end circleChains

namespace circleChains

open CategoryTheory Limits CirclePair
open scoped CategoryTheory.Prod

variable {C : Type*} [Category* C] [HasCoproducts.{u} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C] {G : Type*} [Monoid G]

/-- **The transfer with twisted coefficients**: for an action `P` of a monoid `G` on a circle
pair, commuting with the action of `Circle`, and an action `L` of `G` on a coefficient object, the
transfer `circleChains.bifunctorTransfer` from the cone with the diagonal action
`circleChains.diagonalAction L P` to the relative singular chains with Tau Ceti's diagonal action
`TopPair.diagonalChainAction`, shifted by one. Its naturality says that the transfer commutes
with the actions of `G`. -/
noncomputable def diagonalActionTransfer (L : SingleObj G ⥤ C)
    (P : SingleObj G ⥤ CirclePair.{u}) :
    diagonalAction L P ⟶ TopPair.diagonalChainAction L (P ⋙ forget) ⋙
      (ComplexShape.embeddingUpIntLE 1).extendFunctor C ⋙
        shiftFunctor (CochainComplex C ℤ) (1 : ℤ) :=
  Functor.whiskerLeft (L.prod' P) (bifunctorTransfer C)

omit [HasBinaryBiproducts C] in
/-- The map that the projection $E(Y) \to Y$ (`circleBorel.proj`) induces on the relative
singular chains with coefficients in `L.obj Y`, shifted by one, with its target written as the
value at `Y` of the target of `circleChains.diagonalActionTransfer L P`, so that it composes with
maps typed by `TopPair.diagonalChainAction`. -/
noncomputable def diagonalActionProjMap (L : SingleObj G ⥤ C) (P : SingleObj G ⥤ CirclePair.{u})
    (Y : SingleObj G) :
    ((chainsFunctor C 1).obj
        (L.obj Y, forget.obj (circleBorel.total.obj (P.obj Y))))⟦(1 : ℤ)⟧ ⟶
      (TopPair.diagonalChainAction L (P ⋙ forget) ⋙
        (ComplexShape.embeddingUpIntLE 1).extendFunctor C ⋙
          shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).obj Y :=
  ((chainsFunctor C 1).map (𝟙 (L.obj Y) ×ₘ forget.map (circleBorel.proj.app (P.obj Y))))⟦(1 : ℤ)⟧'

omit [HasBinaryBiproducts C] in
lemma diagonalActionProjMap_def (L : SingleObj G ⥤ C) (P : SingleObj G ⥤ CirclePair.{u})
    (Y : SingleObj G) :
    diagonalActionProjMap L P Y =
      ((chainsFunctor C 1).map
        (𝟙 (L.obj Y) ×ₘ forget.map (circleBorel.proj.app (P.obj Y))))⟦(1 : ℤ)⟧' :=
  (rfl)

/-- The transfer with twisted coefficients is the third map
`circleChains.diagonalActionTriangleMor₃` of the mapping cone triangle, followed by the map
`circleChains.diagonalActionProjMap` that the projection $E(Y) \to Y$ induces on chains, shifted
by one. -/
@[simp]
lemma diagonalActionTransfer_app (L : SingleObj G ⥤ C) (P : SingleObj G ⥤ CirclePair.{u})
    (Y : SingleObj G) :
    (diagonalActionTransfer L P).app Y =
      diagonalActionTriangleMor₃ L P Y ≫ diagonalActionProjMap L P Y :=
  -- `(diagonalActionTransfer L P).app Y` is `(bifunctorTransfer C).app (L.obj Y, P.obj Y)` by
  -- definition, and the two factors are those of `bifunctorTransfer_app` there, with the source
  -- written through `diagonalAction` and the target through `TopPair.diagonalChainAction`, so
  -- `bifunctorTransfer_app` states this up to the way the two sides write their objects.
  bifunctorTransfer_app _ _

lemma diagonalActionTransfer_def (L : SingleObj G ⥤ C) (P : SingleObj G ⥤ CirclePair.{u}) :
    diagonalActionTransfer L P = Functor.whiskerLeft (L.prod' P) (bifunctorTransfer C) :=
  (rfl)

end circleChains

end SymplecticGeometry

end
