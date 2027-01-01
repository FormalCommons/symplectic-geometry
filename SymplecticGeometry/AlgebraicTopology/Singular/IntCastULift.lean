/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Category.ModuleCat.RestrictScalars
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.RestrictScalars
public import SymplecticGeometry.AlgebraicTopology.Singular.RestrictScalars
public import SymplecticGeometry.AlgebraicTopology.Singular.ULift
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
import SymplecticGeometry.Algebra.Homology.ModuleCat.HomologyFunctorIso

/-!
# Integral singular chains as chains over a ring of a larger universe

Let `X : TopCat.{v}` be a space and `R : Type (max v u)` a ring. An integral singular chain of
`X`, a chain with coefficients `ULift.{v} ℤ` over the ring `ULift.{v} ℤ`, can be read as a
singular chain of the universe lift `TopCat.uliftFunctor.{u}.obj X` with coefficients in `R`:
each simplex `σ` with coefficient `m` goes to the lifted simplex with coefficient `(m.down : R)`.
This changes both the universe and the ring of coefficients, so the two chain complexes live in
different categories, `ModuleCat.{v} (ULift ℤ)` and `ModuleCat.{max v u} R`.

## Main declarations

* `SSet.uliftIntCastChainMap R X`: for a simplicial set `X : SSet.{v}`, the change of universe and
  of coefficients as a map of complexes of `ULift ℤ`-modules, from the universe lift of the
  integral chains of `X` to the chains of the lift of `X` with coefficients in `R`, with scalars
  restricted along the cast `ULift.intCastRingHom R : ULift ℤ →+* R`. It is the composite of the
  lift of coefficients (Mathlib's `SSet.chainComplexFunctorObjCompMapIso`), the lift of simplices
  (`SSet.chainComplexUliftIso`) and the cast `SSet.restrictScalarsChainMap` along
  `ModuleCat.uliftIntCastToRestrictScalars R`. On simplices it is
  `SSet.map_ιChainComplex_uliftIntCastChainMap_f`, and it commutes with the chain maps of maps
  of simplicial sets
  (`SSet.mapHomologicalComplex_map_chainComplexMap_comp_uliftIntCastChainMap`).
* `TopCat.uliftIntCastChainMap R X`: the same for singular chains of `X : TopCat.{v}`, followed by
  the identification `TopCat.toSSetUliftIso` of the lifted singular simplicial set with that of
  the lifted space; on simplices `TopCat.map_ιChainComplex_uliftIntCastChainMap_f`, natural by
  `TopCat.mapHomologicalComplex_map_singularChains_map_comp_uliftIntCastChainMap`.
* `SSet.homologyMap_uliftIntCastChainMap`, `TopCat.homologyMap_uliftIntCastChainMap`: on
  homology, the change of universe and of coefficients is the comparison of homology across
  universes (`SSet.uliftHomologyIso`, `TopCat.uliftSingularHomologyIso`) followed by the change of
  coefficients `SSet.restrictScalarsHomologyMap` along `ModuleCat.uliftIntCastToRestrictScalars R`.
* `TopCat.uliftIntCastChainsHom R X n`: the same map on `n`-chains, as an additive map from the
  integral `n`-chains of `X` to the `n`-chains of the lift of `X` with coefficients in `R`.
* `TopCat.uliftIntCastChainsHom_simplexChain`: it sends a simplex `σ` with coefficient `m` to
  the lifted simplex with coefficient `(m.down : R)`.
* `TopCat.singularChains_d_uliftIntCastChainsHom`: it commutes with the differentials, so it
  sends cycles to cycles.
* `TopCat.homologyπ_moduleCatCyclesMk_uliftIntCastChainsHom`: on homology, it sends the class of
  an integral cycle `x` to the image of `ULift.up` of the class of `x` under
  `TopCat.uliftSingularHomologyIso` followed by `SSet.restrictScalarsHomologyMap`; this is
  `TopCat.homologyMap_uliftIntCastChainMap` on classes of cycles.
* `TopCat.singularChains_map_f_uliftIntCastChainsHom`: it is natural in continuous maps.
* `TopCat.restrictScalarsChainMap_f_uliftIntCastChainsHom`: followed by the change of
  coefficients `SSet.restrictScalarsChainMap` along a ring homomorphism `f : R →+* S`, it is the
  same map with `S` in place of `R`; with a pushforward in between, this is
  `TopCat.restrictScalarsChainMap_f_singularChains_map_f_uliftIntCastChainsHom`.
* `TopCat.singularChains_map_isoOfHomeo_inv_f_uliftIntCastChainsHom_simplexChain`,
  `TopCat.singularChains_map_isoOfHomeo_inv_f_uliftIntCastChainsHom_map`: when `X` and `R` are in
  one universe, the map followed by the pushforward back along `TopCat.uliftFunctorObjHomeo`
  sends a simplex `σ` with coefficient `m` to `σ` with coefficient `(m.down : R)`, and is natural
  in continuous maps.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Sections 2.1 and 3.A.
-/

public section

noncomputable section

universe v u

open CategoryTheory Limits AlgebraicTopology TauCeti
open scoped Simplicial

variable (R : Type (max v u)) [Ring R]

namespace SSet

/-- The change of universe and of coefficients of integral simplicial chains: a map of complexes
of `ULift ℤ`-modules from the universe lift of the chains of `X : SSet.{v}` with coefficients
`ULift ℤ` to the chains of the universe lift of `X` with coefficients in `R`, with scalars
restricted along the cast `ULift ℤ →+* R`. -/
def uliftIntCastChainMap (X : SSet.{v}) :
    ((ModuleCat.uliftFunctor.{u} (ULift.{v} ℤ)).mapHomologicalComplex _).obj
        (X.chainComplex (ModuleCat.of (ULift.{v} ℤ) (ULift.{v} ℤ))) ⟶
      ((ModuleCat.restrictScalars (ULift.intCastRingHom R)).mapHomologicalComplex _).obj
        ((uliftFunctor.{u}.obj X).chainComplex (ModuleCat.of R R)) :=
  (chainComplexFunctorObjCompMapIso (ModuleCat.uliftFunctor.{u} (ULift.{v} ℤ))
      (ModuleCat.of (ULift.{v} ℤ) (ULift.{v} ℤ))).hom.app X ≫
    (X.chainComplexUliftIso.{v, u} _).hom ≫
    restrictScalarsChainMap (ULift.intCastRingHom R)
      (ModuleCat.uliftIntCastToRestrictScalars.{v, u} R)
      (uliftFunctor.{u}.obj X)

/-- The change of universe and of coefficients of simplicial chains is the lift of coefficients,
followed by the lift of simplices and by the cast of coefficients along `ULift ℤ →+* R`. -/
theorem uliftIntCastChainMap_def (X : SSet.{v}) :
    uliftIntCastChainMap R X =
      (chainComplexFunctorObjCompMapIso (ModuleCat.uliftFunctor.{u} (ULift.{v} ℤ))
          (ModuleCat.of (ULift.{v} ℤ) (ULift.{v} ℤ))).hom.app X ≫
        (X.chainComplexUliftIso.{v, u} _).hom ≫
        restrictScalarsChainMap (ULift.intCastRingHom R)
          (ModuleCat.uliftIntCastToRestrictScalars.{v, u} R)
          (uliftFunctor.{u}.obj X) :=
  (rfl)

/-- The change of universe and of coefficients sends the lifted summand of a simplex `x` of `X`
to the summand of the lifted simplex, through the cast `ULift (ULift ℤ) → R` on coefficients. -/
-- Not a simp lemma: `ModuleCat.uliftFunctor_map` rewrites the universe lift of the summand first.
@[reassoc]
theorem map_ιChainComplex_uliftIntCastChainMap_f (X : SSet.{v}) {n : ℕ} (x : X _⦋n⦌) :
    (ModuleCat.uliftFunctor.{u} (ULift.{v} ℤ)).map
          (X.ιChainComplex (R := ModuleCat.of (ULift.{v} ℤ) (ULift.{v} ℤ)) x) ≫
        (uliftIntCastChainMap R X).f n =
      ModuleCat.uliftIntCastToRestrictScalars.{v, u} R ≫
        (ModuleCat.restrictScalars (ULift.intCastRingHom R)).map
          ((uliftFunctor.{u}.obj X).ιChainComplex (R := ModuleCat.of R R)
            (X.uliftFunctorObjEquiv _ x)) := by
  rw [uliftIntCastChainMap_def, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f_assoc,
    ιChainComplex_chainComplexUliftIso_hom_f_assoc, ιChainComplex_restrictScalarsChainMap_f]

/-- The change of universe and of coefficients commutes with the chain maps induced by maps of
simplicial sets. -/
@[reassoc]
theorem mapHomologicalComplex_map_chainComplexMap_comp_uliftIntCastChainMap {X Y : SSet.{v}}
    (g : X ⟶ Y) :
    ((ModuleCat.uliftFunctor.{u} (ULift.{v} ℤ)).mapHomologicalComplex _).map
          (chainComplexMap g (ModuleCat.of (ULift.{v} ℤ) (ULift.{v} ℤ))) ≫
        uliftIntCastChainMap R Y =
      uliftIntCastChainMap R X ≫
        ((ModuleCat.restrictScalars (ULift.intCastRingHom R)).mapHomologicalComplex _).map
          (chainComplexMap (uliftFunctor.{u}.map g) (ModuleCat.of R R)) := by
  rw [uliftIntCastChainMap_def, uliftIntCastChainMap_def]
  have := (chainComplexFunctorObjCompMapIso (ModuleCat.uliftFunctor.{u} (ULift.{v} ℤ))
      (ModuleCat.of (ULift.{v} ℤ) (ULift.{v} ℤ))).hom.naturality g
  rw [reassoc_of% this, chainComplexMap_comp_chainComplexUliftIso_hom_assoc]
  ext n : 1
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f, Category.assoc]
  rw [chainComplexMap_f_restrictScalarsChainMap]

open HomologicalComplex in
/-- On homology, the change of universe and of coefficients of simplicial chains is the
comparison `SSet.uliftHomologyIso` of the homology of `X` with that of its universe lift, followed
by the change of coefficients `SSet.restrictScalarsHomologyMap` along
`ModuleCat.uliftIntCastToRestrictScalars R`: here the homology of the lifted complex is identified
with the lift of the homology, and that of the restricted complex with the restriction of the
homology. -/
@[reassoc]
theorem homologyMap_uliftIntCastChainMap (X : SSet.{v}) (n : ℕ) :
    ((ModuleCat.uliftFunctor.{u} (ULift.{v} ℤ)).mapHomologicalComplexCompHomologyFunctorIso
          (.down ℕ) n).inv.app (X.chainComplex (ModuleCat.of (ULift.{v} ℤ) (ULift.{v} ℤ))) ≫
        homologyMap (uliftIntCastChainMap R X) n ≫
        (Functor.mapHomologicalComplexCompHomologyFunctorIso
          (ModuleCat.restrictScalars (ULift.intCastRingHom R)) (.down ℕ) n).hom.app
          ((uliftFunctor.{u}.obj X).chainComplex (ModuleCat.of R R)) =
      (X.uliftHomologyIso (ModuleCat.of (ULift.{v} ℤ) (ULift.{v} ℤ)) n).hom ≫
        restrictScalarsHomologyMap (ULift.intCastRingHom R)
          (ModuleCat.uliftIntCastToRestrictScalars.{v, u} R) (uliftFunctor.{u}.obj X) n := by
  rw [uliftIntCastChainMap_def, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp, uliftHomologyIso_hom,
    homologyMapCoefficientsIso_hom, restrictScalarsHomologyMap_def]
  simp only [Category.assoc]

end SSet

namespace TopCat

/-- The change of universe and of coefficients of integral singular chains: a map of complexes of
`ULift ℤ`-modules from the universe lift of the chains of `X : TopCat.{v}` with coefficients
`ULift ℤ` to the chains of the universe lift of `X` with coefficients in `R`, with scalars
restricted along the cast `ULift ℤ →+* R`. It is `SSet.uliftIntCastChainMap` on the singular
simplicial set of `X`, followed by the identification `TopCat.toSSetUliftIso` of the lift of
that simplicial set with the singular simplicial set of the lift of `X`. -/
def uliftIntCastChainMap (X : TopCat.{v}) :
    ((ModuleCat.uliftFunctor.{u} (ULift.{v} ℤ)).mapHomologicalComplex _).obj
        ((singularChains (ULift.{v} ℤ)).obj X) ⟶
      ((ModuleCat.restrictScalars (ULift.intCastRingHom R)).mapHomologicalComplex _).obj
        ((singularChains R).obj (uliftFunctor.{u}.obj X)) :=
  SSet.uliftIntCastChainMap R (toSSet.obj X) ≫
    ((ModuleCat.restrictScalars (ULift.intCastRingHom R)).mapHomologicalComplex _).map
      (SSet.chainComplexMap (toSSetUliftIso.{v, u} X).inv (ModuleCat.of R R))

/-- The change of universe and of coefficients of singular chains is the simplicial one on the
singular simplicial set, followed by the identification `TopCat.toSSetUliftIso`. -/
theorem uliftIntCastChainMap_def (X : TopCat.{v}) :
    uliftIntCastChainMap R X =
      SSet.uliftIntCastChainMap R (toSSet.obj X) ≫
        ((ModuleCat.restrictScalars (ULift.intCastRingHom R)).mapHomologicalComplex _).map
          (SSet.chainComplexMap (toSSetUliftIso X).inv (ModuleCat.of R R)) :=
  (rfl)

/-- The change of universe and of coefficients sends the lifted summand of a singular simplex
`σ` of `X` to the summand of the lifted simplex, through the cast `ULift (ULift ℤ) → R` on
coefficients. -/
-- Not a simp lemma: `ModuleCat.uliftFunctor_map` rewrites the universe lift of the summand first.
theorem map_ιChainComplex_uliftIntCastChainMap_f (X : TopCat.{v}) {n : ℕ}
    (σ : (toSSet.obj X) _⦋n⦌) :
    (ModuleCat.uliftFunctor.{u} (ULift.{v} ℤ)).map
          ((toSSet.obj X).ιChainComplex (R := ModuleCat.of (ULift.{v} ℤ) (ULift.{v} ℤ)) σ) ≫
        (uliftIntCastChainMap R X).f n =
      ModuleCat.uliftIntCastToRestrictScalars.{v, u} R ≫
        (ModuleCat.restrictScalars (ULift.intCastRingHom R)).map
          ((toSSet.obj (uliftFunctor.{u}.obj X)).ιChainComplex (R := ModuleCat.of R R)
            ((toSSetUliftIso X).inv.app _ ((toSSet.obj X).uliftFunctorObjEquiv _ σ))) := by
  -- `TopCat.uliftIntCastChainMap_def` cannot be rewritten here: its source and target are written
  -- with `TauCeti.singularChains`, which only unfolds by `Functor.obj` to chains of `toSSet.obj X`.
  refine (SSet.map_ιChainComplex_uliftIntCastChainMap_f_assoc R (toSSet.obj X) σ _).trans ?_
  exact congrArg (_ ≫ ·) (((ModuleCat.restrictScalars _).map_comp _ _).symm.trans
    (congrArg _ (SSet.ι_chainComplexMap_f _ _ _ _ _)))

/-- `TopCat.map_ιChainComplex_uliftIntCastChainMap_f` followed by a further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the middle object of the composite is spelled
-- differently as the target of the first morphism and the source of the second, so the
-- generated form keeps the left side as `(_ ≫ _) ≫ h`.
theorem map_ιChainComplex_uliftIntCastChainMap_f_assoc (X : TopCat.{v}) {n : ℕ}
    (σ : (toSSet.obj X) _⦋n⦌) {Z : ModuleCat.{max v u} (ULift.{v} ℤ)} (h : _ ⟶ Z) :
    (ModuleCat.uliftFunctor.{u} (ULift.{v} ℤ)).map
          ((toSSet.obj X).ιChainComplex (R := ModuleCat.of (ULift.{v} ℤ) (ULift.{v} ℤ)) σ) ≫
        (uliftIntCastChainMap R X).f n ≫ h =
      ModuleCat.uliftIntCastToRestrictScalars.{v, u} R ≫
        (ModuleCat.restrictScalars (ULift.intCastRingHom R)).map
          ((toSSet.obj (uliftFunctor.{u}.obj X)).ιChainComplex (R := ModuleCat.of R R)
            ((toSSetUliftIso X).inv.app _ ((toSSet.obj X).uliftFunctorObjEquiv _ σ))) ≫ h := by
  apply reassoc_of% @map_ιChainComplex_uliftIntCastChainMap_f

/-- The change of universe and of coefficients of singular chains commutes with the chain maps
induced by continuous maps. -/
@[reassoc]
theorem mapHomologicalComplex_map_singularChains_map_comp_uliftIntCastChainMap
    {X Y : TopCat.{v}} (g : X ⟶ Y) :
    ((ModuleCat.uliftFunctor.{u} (ULift.{v} ℤ)).mapHomologicalComplex _).map
          ((singularChains (ULift.{v} ℤ)).map g) ≫ uliftIntCastChainMap R Y =
      uliftIntCastChainMap R X ≫
        ((ModuleCat.restrictScalars (ULift.intCastRingHom R)).mapHomologicalComplex _).map
          ((singularChains R).map (uliftFunctor.{u}.map g)) := by
  refine (SSet.mapHomologicalComplex_map_chainComplexMap_comp_uliftIntCastChainMap_assoc R
    (toSSet.map g) _).trans ?_
  have key : SSet.chainComplexMap (SSet.uliftFunctor.map (toSSet.map g)) (ModuleCat.of R R) ≫
      SSet.chainComplexMap (toSSetUliftIso Y).inv (ModuleCat.of R R) =
      SSet.chainComplexMap (toSSetUliftIso X).inv (ModuleCat.of R R) ≫
        SSet.chainComplexMap (toSSet.map (uliftFunctor.{u}.map g)) (ModuleCat.of R R) := by
    rw [← Functor.map_comp, ← Functor.map_comp,
      uliftFunctor_map_toSSet_map_comp_toSSetUliftIso_inv]
  -- As above, `TopCat.uliftIntCastChainMap_def` and the chain maps of `TauCeti.singularChains`
  -- are unfolded by unification, not by rewriting.
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (SSet.uliftIntCastChainMap R (toSSet.obj X) ≫ ·)
    (((Functor.map_comp _ _ _).symm.trans (congrArg _ key)).trans (Functor.map_comp _ _ _))

/-- The change of universe and of coefficients on integral singular `n`-chains, as an additive
map from the `n`-chains of `X : TopCat.{v}` with coefficients `ULift ℤ` to the `n`-chains of the
universe lift of `X` with coefficients in `R`: the component in degree `n` of
`TopCat.uliftIntCastChainMap R X`, after the universe lift `ULift.up` of chains. -/
def uliftIntCastChainsHom (X : TopCat.{v}) (n : ℕ) :
    ((singularChains (ULift.{v} ℤ)).obj X).X n →+
      ((singularChains R).obj (uliftFunctor.{u}.obj X)).X n :=
  ((uliftIntCastChainMap R X).f n).hom.toAddMonoidHom.comp AddEquiv.ulift.symm.toAddMonoidHom

/-- `TopCat.uliftIntCastChainsHom R X n` is the component in degree `n` of
`TopCat.uliftIntCastChainMap R X` on the universe lift of a chain. -/
theorem uliftIntCastChainsHom_apply (X : TopCat.{v}) (n : ℕ)
    (c : ((singularChains (ULift.{v} ℤ)).obj X).X n) :
    uliftIntCastChainsHom R X n c = (uliftIntCastChainMap R X).f n (ULift.up c) :=
  (rfl)

/-- The change of universe and of coefficients sends a singular simplex `σ` of `X` with
coefficient `m` to the lifted simplex with coefficient `(m.down : R)`. -/
@[simp]
theorem uliftIntCastChainsHom_simplexChain (X : TopCat.{v}) {n : ℕ} (σ : (toSSet.obj X) _⦋n⦌)
    (m : ULift.{v} ℤ) :
    uliftIntCastChainsHom R X n (simplexChain σ m) =
      simplexChain ((toSSetUliftIso X).inv.app _ ((toSSet.obj X).uliftFunctorObjEquiv _ σ))
        (m.down : R) := by
  rw [uliftIntCastChainsHom_apply]
  -- The universe lift of the chain of `σ` with coefficient `m` is the universe lift of the
  -- inclusion of the summand of `σ`, applied to `ULift.up m`, by `ModuleCat.uliftFunctor_map_up`.
  refine (congrArg ((uliftIntCastChainMap R X).f n).hom
    (ModuleCat.uliftFunctor_map_up ((toSSet.obj X).ιChainComplex
      (R := ModuleCat.of (ULift.{v} ℤ) (ULift.{v} ℤ)) σ) m).symm).trans ?_
  -- The restriction of scalars of the summand of the lifted simplex is that summand, whose
  -- target `TauCeti.singularChains` unfolds to chains of `toSSet.obj _` only by `Functor.obj`.
  refine (congrArg (fun φ ↦ φ.hom (ULift.up m :
    (ModuleCat.uliftFunctor.{u} (ULift.{v} ℤ)).obj (ModuleCat.of _ (ULift.{v} ℤ))))
      (map_ιChainComplex_uliftIntCastChainMap_f R X σ)).trans ?_
  exact congrArg (simplexChain _) (ModuleCat.uliftIntCastToRestrictScalars_apply R (ULift.up m))

/-- The change of universe and of coefficients commutes with the differentials: it sends the
boundary of a chain to the boundary of its image, and so cycles to cycles. -/
theorem singularChains_d_uliftIntCastChainsHom (X : TopCat.{v}) (i j : ℕ)
    (c : ((singularChains (ULift.{v} ℤ)).obj X).X i) :
    ((singularChains R).obj (uliftFunctor.{u}.obj X)).d i j (uliftIntCastChainsHom R X i c) =
      uliftIntCastChainsHom R X j (((singularChains (ULift.{v} ℤ)).obj X).d i j c) :=
  -- The square of differentials of `TopCat.uliftIntCastChainMap R X`, applied to `ULift.up c`:
  -- the differentials of the lifted and of the restricted complexes are those of the complexes.
  congrArg (fun φ ↦ φ.hom (ULift.up c)) ((uliftIntCastChainMap R X).comm i j)

/-- The change of universe and of coefficients is natural in continuous maps `g : X ⟶ Y`, through
the universe lift of `g`. -/
theorem singularChains_map_f_uliftIntCastChainsHom {X Y : TopCat.{v}} (g : X ⟶ Y) (n : ℕ)
    (c : ((singularChains (ULift.{v} ℤ)).obj X).X n) :
    ((singularChains R).map (uliftFunctor.{u}.map g)).f n (uliftIntCastChainsHom R X n c) =
      uliftIntCastChainsHom R Y n (((singularChains (ULift.{v} ℤ)).map g).f n c) :=
  -- The naturality square of `TopCat.uliftIntCastChainMap`, in degree `n`, applied to `ULift.up c`.
  (congrArg (fun φ ↦ (φ.f n).hom (ULift.up c))
    (mapHomologicalComplex_map_singularChains_map_comp_uliftIntCastChainMap R g)).symm

open HomologicalComplex in
/-- On homology, the change of universe and of coefficients of singular chains is the comparison
`TopCat.uliftSingularHomologyIso` of the homology of `X` with that of its universe lift, followed
by the change of coefficients `SSet.restrictScalarsHomologyMap` along
`ModuleCat.uliftIntCastToRestrictScalars R`: here the homology of the lifted complex is identified
with the lift of the homology, and that of the restricted complex with the restriction of the
homology. -/
theorem homologyMap_uliftIntCastChainMap (X : TopCat.{v}) (n : ℕ) :
    ((ModuleCat.uliftFunctor.{u} (ULift.{v} ℤ)).mapHomologicalComplexCompHomologyFunctorIso
          (.down ℕ) n).inv.app ((singularChains (ULift.{v} ℤ)).obj X) ≫
        homologyMap (uliftIntCastChainMap R X) n ≫
        (Functor.mapHomologicalComplexCompHomologyFunctorIso
          (ModuleCat.restrictScalars (ULift.intCastRingHom R)) (.down ℕ) n).hom.app
          ((singularChains R).obj (uliftFunctor.{u}.obj X)) =
      (X.uliftSingularHomologyIso (ModuleCat.of (ULift.{v} ℤ) (ULift.{v} ℤ)) n).hom ≫
        SSet.restrictScalarsHomologyMap (ULift.intCastRingHom R)
          (ModuleCat.uliftIntCastToRestrictScalars.{v, u} R)
          (toSSet.obj (uliftFunctor.{u}.obj X)) n := by
  have key := (Functor.mapHomologicalComplexCompHomologyFunctorIso
    (ModuleCat.restrictScalars (ULift.intCastRingHom R)) (.down ℕ) n).hom.naturality
      (SSet.chainComplexMap (toSSetUliftIso.{v, u} X).inv (ModuleCat.of R R))
  simp only [Functor.comp_map, homologyFunctor_map] at key
  -- The two sides are written with `TauCeti.singularChains` and with chains of `toSSet.obj _`,
  -- which agree only by unfolding `Functor.obj`, so the steps are glued by unification.
  refine Eq.trans (congrArg (_ ≫ ·) ((congrArg (· ≫ _) (HomologicalComplex.homologyMap_comp
      (SSet.uliftIntCastChainMap R (toSSet.obj X)) _ n)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) key))))
    ((SSet.homologyMap_uliftIntCastChainMap_assoc R (toSSet.obj X) n _).trans ?_)
  rw [uliftSingularHomologyIso_hom, Category.assoc, SSet.restrictScalarsHomologyMap_naturality,
    SSet.homologyMap]
  -- The two sides differ only in how a universe level of `HomologicalComplex.homologyMap` is
  -- written, `max (u + 1) (v + 1)` against `max (max (u + 1) (v + 1)) v`.
  rfl

open HomologicalComplex in
/-- On classes of cycles, the change of universe and of coefficients of singular homology: for an
integral singular `n`-cycle `x` of `X`, the class of the cycle
`TopCat.uliftIntCastChainsHom R X n x` in `Hₙ(TopCat.uliftFunctor.obj X; R)` is the image of the
universe lift `ULift.up` of the class of `x` under the comparison
`TopCat.uliftSingularHomologyIso` followed by the change of coefficients
`SSet.restrictScalarsHomologyMap` along `ModuleCat.uliftIntCastToRestrictScalars R`. This is
`TopCat.homologyMap_uliftIntCastChainMap` on the class of `x`. -/
theorem homologyπ_moduleCatCyclesMk_uliftIntCastChainsHom (X : TopCat.{v}) {n : ℕ}
    (x : ((singularChains (ULift.{v} ℤ)).obj X).X n) (m : ℕ)
    (hm : (ComplexShape.down ℕ).next n = m)
    (hx : ((singularChains (ULift.{v} ℤ)).obj X).d n m x = 0) :
    ((singularChains R).obj (uliftFunctor.{u}.obj X)).homologyπ n
        (moduleCatCyclesMk _ (uliftIntCastChainsHom R X n x) m hm
          (by rw [singularChains_d_uliftIntCastChainsHom, hx, map_zero])) =
      SSet.restrictScalarsHomologyMap (ULift.intCastRingHom R)
        (ModuleCat.uliftIntCastToRestrictScalars.{v, u} R)
        (toSSet.obj (uliftFunctor.{u}.obj X)) n
        ((X.uliftSingularHomologyIso (ModuleCat.of (ULift.{v} ℤ) (ULift.{v} ℤ)) n).hom
          (ULift.up (((singularChains (ULift.{v} ℤ)).obj X).homologyπ n
            (moduleCatCyclesMk _ x m hm hx)))) := by
  have hd : ((singularChains R).obj (uliftFunctor.{u}.obj X)).d n m
      (uliftIntCastChainsHom R X n x) = 0 := by
    rw [singularChains_d_uliftIntCastChainsHom, hx, map_zero]
  -- The lift of the class of `x` is the class of the lift of `x` in the lifted complex.
  have h₁ := uliftFunctor_mapHomologicalComplexCompHomologyFunctorIso_inv_app_up_homologyπ.{v, v, u}
    (ULift.{v} ℤ) ((singularChains (ULift.{v} ℤ)).obj X) n (moduleCatCyclesMk _ x m hm hx)
    (moduleCatCyclesMk _ (ULift.up x) m hm (congrArg ULift.up hx))
    ((iCycles_moduleCatCyclesMk _ _ _ _ _ _).trans
      (congrArg ULift.up (iCycles_moduleCatCyclesMk _ _ _ _ _ _).symm))
  -- `TopCat.uliftIntCastChainMap R X` sends it to the class of the image of `ULift.up x`, which
  -- is `TopCat.uliftIntCastChainsHom R X n x` by `TopCat.uliftIntCastChainsHom_apply`.
  have h₂ := homologyMap_homologyπ_moduleCatCyclesMk (uliftIntCastChainMap R X)
    (ULift.up x) m hm (congrArg ULift.up hx)
  -- The class of that chain in the restricted complex is its class in the complex.
  have h₃ := restrictScalars_mapHomologicalComplexCompHomologyFunctorIso_hom_app_homologyπ
    (ULift.intCastRingHom R) _ n
    (moduleCatCyclesMk _ (uliftIntCastChainsHom R X n x) m hm hd)
    (moduleCatCyclesMk _ (uliftIntCastChainsHom R X n x) m hm hd)
    ((iCycles_moduleCatCyclesMk _ _ _ _ _ _).trans (iCycles_moduleCatCyclesMk
      (((ModuleCat.restrictScalars (ULift.intCastRingHom R)).mapHomologicalComplex _).obj
        ((singularChains R).obj (uliftFunctor.{u}.obj X))) n _ m hm _).symm)
  have key := ConcreteCategory.congr_hom (homologyMap_uliftIntCastChainMap.{v, u} R X n)
    (ULift.up (((singularChains (ULift.{v} ℤ)).obj X).homologyπ n
      (moduleCatCyclesMk _ x m hm hx)))
  -- The steps are glued by unification: the composites of `key` are applied elementwise, and
  -- `ULift.up` of a homology class of `TauCeti.singularChains` is typed as an element of the lift
  -- of the homology of `toSSet.obj X` only by unfolding `Functor.obj`, so `rw` cannot be used.
  exact (h₃.symm.trans (congrArg _ (h₂.symm.trans (congrArg _ h₁.symm)))).trans key

section RestrictScalars

variable {R} {S : Type (max v u)} [Ring S]

/-- Casting integral coefficients to `R` and then changing them along a ring homomorphism
`f : R →+* S` (`SSet.restrictScalarsChainMap` along `ModuleCat.unitToRestrictScalars f`) is
casting them to `S`. -/
theorem restrictScalarsChainMap_f_uliftIntCastChainsHom (f : R →+* S) (X : TopCat.{v}) (n : ℕ)
    (c : ((singularChains (ULift.{v} ℤ)).obj X).X n) :
    (SSet.restrictScalarsChainMap f (ModuleCat.unitToRestrictScalars f)
        (toSSet.obj (uliftFunctor.{u}.obj X))).f n (uliftIntCastChainsHom R X n c) =
      uliftIntCastChainsHom S X n c := by
  let L : ((singularChains (ULift.{v} ℤ)).obj X).X n →+
      ((singularChains S).obj (uliftFunctor.{u}.obj X)).X n :=
    ((SSet.restrictScalarsChainMap f (ModuleCat.unitToRestrictScalars f)
        (toSSet.obj (uliftFunctor.{u}.obj X))).f n).hom.toAddMonoidHom.comp
      (uliftIntCastChainsHom R X n)
  refine DFunLike.congr_fun (singularChains_addMonoidHom_ext ULift.ringEquiv
    (f := L) (g := uliftIntCastChainsHom S X n) fun σ ↦ ?_) c
  rw [uliftIntCastChainsHom_simplexChain]
  exact (congrArg _ (uliftIntCastChainsHom_simplexChain R X σ _)).trans
    ((restrictScalarsChainMap_f_simplexChain f _ _).trans (congrArg _ (map_intCast f _)))

/-- Casting integral coefficients to `R`, pushing forward along a map `g` from the universe lift
of `X`, and then changing the coefficients along a ring homomorphism `f : R →+* S`, is casting
them to `S` and pushing forward along `g`. -/
theorem restrictScalarsChainMap_f_singularChains_map_f_uliftIntCastChainsHom (f : R →+* S)
    {X : TopCat.{v}} {Y : TopCat.{max v u}} (g : uliftFunctor.{u}.obj X ⟶ Y) (n : ℕ)
    (c : ((singularChains (ULift.{v} ℤ)).obj X).X n) :
    (SSet.restrictScalarsChainMap f (ModuleCat.unitToRestrictScalars f) (toSSet.obj Y)).f n
        (((singularChains R).map g).f n (uliftIntCastChainsHom R X n c)) =
      ((singularChains S).map g).f n (uliftIntCastChainsHom S X n c) := by
  rw [← restrictScalarsChainMap_f_uliftIntCastChainsHom f]
  exact restrictScalarsChainMap_f_singularChains_map_f f g n _

end RestrictScalars

section SameUniverse

/-! ### Within one universe

When `X` and `R` are in the same universe, the universe lift of `X` is homeomorphic to `X` by
`TopCat.uliftFunctorObjHomeo`, so the change of universe and of coefficients followed by the
pushforward back to `X` is a change of coefficients from `ULift ℤ` to `R` on the chains of `X`. -/

/-- Within one universe, casting integral coefficients to `R` and pushing forward back from the
universe lift of `X` sends a singular simplex `σ` of `X` with coefficient `m` to `σ` with
coefficient `(m.down : R)`. -/
theorem singularChains_map_isoOfHomeo_inv_f_uliftIntCastChainsHom_simplexChain
    (R : Type u) [Ring R] (X : TopCat.{u}) {n : ℕ} (σ : (toSSet.obj X) _⦋n⦌) (m : ULift.{u} ℤ) :
    ((singularChains R).map (isoOfHomeo X.uliftFunctorObjHomeo.{u}).inv).f n
        (uliftIntCastChainsHom.{u, u} R X n (simplexChain σ m)) =
      simplexChain σ (m.down : R) := by
  rw [uliftIntCastChainsHom_simplexChain, singularChains_map_f_simplexChain]
  congr 1
  -- The lifted simplex, followed by the map back to `X`, is `σ`.
  apply (X.toSSetObjEquiv _).injective
  refine ContinuousMap.ext fun x ↦ ?_
  simp

/-- Within one universe, casting integral coefficients to `R` and pushing forward back from the
universe lift is natural in continuous maps `f : X ⟶ Y`. -/
theorem singularChains_map_isoOfHomeo_inv_f_uliftIntCastChainsHom_map (R : Type u) [Ring R]
    {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (c : ((singularChains (ULift.{u} ℤ)).obj X).X n) :
    ((singularChains R).map (isoOfHomeo Y.uliftFunctorObjHomeo.{u}).inv).f n
        (uliftIntCastChainsHom.{u, u} R Y n (((singularChains (ULift.{u} ℤ)).map f).f n c)) =
      ((singularChains R).map f).f n
        (((singularChains R).map (isoOfHomeo X.uliftFunctorObjHomeo.{u}).inv).f n
          (uliftIntCastChainsHom.{u, u} R X n c)) := by
  rw [← singularChains_map_f_uliftIntCastChainsHom, ← ModuleCat.comp_apply,
    ← HomologicalComplex.comp_f, ← Functor.map_comp, ← ModuleCat.comp_apply,
    ← HomologicalComplex.comp_f, ← Functor.map_comp]
  refine congrArg (fun φ ↦ (((singularChains R).map φ).f n).hom _) ?_
  ext x
  exact uliftFunctorObjHomeo_symm_naturality_apply f x

end SameUniverse

end TopCat

end
