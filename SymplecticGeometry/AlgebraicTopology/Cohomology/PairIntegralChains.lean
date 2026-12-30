/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralChains
public import SymplecticGeometry.AlgebraicTopology.Singular.RelativeClass
import SymplecticGeometry.Algebra.Homology.Additive

/-!
# Cohomology of a pair over a commutative ring from integral chains

For a commutative ring `k` and a topological pair `P = (X, A)`, in any universe `w`, the
`k`-linear relative cochains `Hom_k(C(X, A; k), k)`, read as abelian groups through the
restriction of scalars `F` along `ℤ → k`, are the integral relative cochains
`Hom_ℤ(C(X, A; ℤ), k)`, integral chains having coefficients `ModuleCat.of ℤ (ULift ℤ)`. This is
the counterpart for pairs of `TopCat.singularCohomologyIntChainsIso` (`IntegralChains.lean`).

* `TopPair.singularCochainComplexIntChainsIso`: the comparison of relative cochains, precomposing
  a cochain with the chain map `SSetPair.intCastChainMap` that casts integral relative chains to
  `k` (`SimplicialSet/Homology/Relative/RestrictScalars.lean`) and identifying the values with
  the abelian group `k` (`TopPair.singularCochainComplexIntChainsHom_f_apply`). Like the
  comparison for spaces, it is a case of the map of morphism complexes
  `RingHom.linearYonedaObjMap` (`TopPair.singularCochainComplexIntChainsHom_def`). It is an
  isomorphism by the four lemma `CategoryTheory.ShortComplex.epi_of_mono_of_epi_of_mono`,
  applied to the comparison of the short exact cochain sequences of the pair (Tau Ceti's
  `TopPair.shortExact_singularCochainComplexShortComplex`) that the absolute comparisons for `X`
  and for `A` complete.
* `TopPair.singularCohomologyIntChainsIso : F (Hᵖ(X, A; k)) ≅ Hᵖ(X, A; ℤ, k)`: the induced
  isomorphism of cohomology, natural in maps of pairs
  (`TopPair.singularCohomologyIntChainsIso_hom_naturality`), and compatible with the map to the
  cohomology of `X` and `TopCat.singularCohomologyIntChainsIso` there
  (`TopPair.singularCohomologyπ_singularCohomologyIntChainsIso_hom`). On the class of a cocycle it
  is the class of the compared cocycle (`TopPair.map_homologyπ_singularCohomologyIntChainsIso_hom`).
* `TopPair.singularKronecker_singularCohomologyIntChainsIso_hom`: a class over `k`, read through
  integral chains, pairs with an integral relative class as the class itself pairs with that
  class cast to `k` by `SSetPair.intCastHomologyMap`
  (`SimplicialSet/Homology/Relative/RestrictScalars.lean`): on classes of cycles both pairings
  evaluate the cocycle on the cycle cast to `k`. Its form on elements,
  `TopPair.singularKronecker_singularCohomologyIntChainsIso_hom_apply`, is the one the pairing
  lemmas below and of `PairIntCast.lean` use.
* `TopPair.singularKronecker_singularCohomologyIntChainsIso_hom_relClass`: its case on the
  integral class `TopPair.relClass` of a singular simplex whose faces lie in the subspace, which
  the cast sends to its class over `k` (`TopPair.relClass_intCastHomologyMap`,
  `Singular/RelativeClass.lean`).

The cochain comparison follows Tau Ceti's `TopCat.restrictScalarsCochainMap`, with the relative
chain map in place of `TopCat.restrictScalarsChainMap`, and the cohomology comparison and its
naturality follow `TopCat.singularCohomologyIntChainsIso` and
`TopCat.singularCohomologyIntChainsIso_hom_naturality` of this library.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Sections 3.1 and 3.A.
-/

public section

noncomputable section

open CategoryTheory Limits Simplicial TauCeti

universe w

namespace TopPair

variable (k : Type w) [CommRing k] (P : TopPair.{w})

/-! ### Cochains -/

/-- The comparison of relative cochains: a `k`-linear relative cochain `ψ` of `P`, read as an
element of an abelian group, goes to the integral relative cochain obtained by precomposing `ψ`
with the chain map `SSetPair.intCastChainMap` that casts integral coefficients to
`k`, and identifying the values with the abelian group `k`. -/
def singularCochainComplexIntChainsHom :
    ((ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).mapHomologicalComplex _).obj
        (P.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)) ⟶
      P.singularCochainComplex (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ k) :=
  (algebraMap ℤ k).linearYonedaObjMap (SSetPair.intCastChainMap k (toSSetPair.obj P))
    (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := k) k).hom

/-- The comparison of relative cochains is the map of morphism complexes
`RingHom.linearYonedaObjMap` induced by the cast `SSetPair.intCastChainMap` of integral relative
chains to `k` and the identification of the values with the abelian group `k`. -/
theorem singularCochainComplexIntChainsHom_def :
    P.singularCochainComplexIntChainsHom k =
      (algebraMap ℤ k).linearYonedaObjMap (SSetPair.intCastChainMap k (toSSetPair.obj P))
        (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := k) k).hom :=
  (rfl)

/-- The comparison of relative cochains precomposes a cochain with the chain map casting integral
coefficients to `k`, and identifies the values with the abelian group `k`. -/
theorem singularCochainComplexIntChainsHom_f_apply (p : ℕ)
    (ψ : (P.singularChainComplex (ModuleCat.of k k)).X p ⟶ ModuleCat.of k k) :
    (P.singularCochainComplexIntChainsHom k).f p ψ =
      (SSetPair.intCastChainMap k (toSSetPair.obj P)).f p ≫
        (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).map ψ ≫
          (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := k) k).hom := by
  rw [singularCochainComplexIntChainsHom_def]
  exact RingHom.linearYonedaObjMap_f_apply _ _ _ p ψ

/-- Read on ambient chains, the comparison of relative cochains is the comparison of cochains of
the ambient space `TopCat.singularCochainComplexIntChainsHom`: precomposing with the quotient map
from ambient to relative integral chains, it takes `ψ` to the comparison of `ψ` precomposed with
the quotient map from ambient to relative chains over `k`. -/
theorem singularChainComplexπ_f_comp_singularCochainComplexIntChainsHom_f (p : ℕ)
    (ψ : (P.singularChainComplex (ModuleCat.of k k)).X p ⟶ ModuleCat.of k k) :
    (P.singularChainComplexπ (ModuleCat.of ℤ (ULift.{w} ℤ))).f p ≫
        (P.singularCochainComplexIntChainsHom k).f p ψ =
      (P.fst.singularCochainComplexIntChainsHom k).f p
        ((P.singularChainComplexπ (ModuleCat.of k k)).f p ≫ ψ) := by
  rw [singularCochainComplexIntChainsHom_f_apply,
    TopCat.singularCochainComplexIntChainsHom_f_apply,
    SSetPair.chainComplexπ_f_intCastChainMap_f_assoc]
  exact congrArg _ (Functor.map_comp_assoc _ _ _ _).symm

variable {P} in
/-- The comparison of relative cochains commutes with the maps induced by a map of pairs. -/
@[reassoc]
theorem singularCochainComplexIntChainsHom_naturality {P' : TopPair.{w}} (f : P ⟶ P') :
    ((ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).mapHomologicalComplex _).map
        (singularCochainComplexMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k) f) ≫
      P.singularCochainComplexIntChainsHom k =
    P'.singularCochainComplexIntChainsHom k ≫
      singularCochainComplexMap (R := ModuleCat.of ℤ (ULift.{w} ℤ)) (k := ℤ)
        (M := ModuleCat.of ℤ k) f := by
  rw [singularCochainComplexIntChainsHom_def, singularCochainComplexIntChainsHom_def]
  refine RingHom.linearYonedaObjMap_naturality _ ?_ _
  ext p : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f]
  exact (SSetPair.chainComplexMap_f_intCastChainMap (toSSetPair.map f) p).symm

/-- The comparison of relative cochains commutes with the maps to the cochains of the ambient
space, followed there by `TopCat.singularCochainComplexIntChainsHom`. -/
theorem singularCochainComplexIntChainsHom_comp_linearYonedaFunctor_map :
    ((ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).mapHomologicalComplex _).map
        ((ChainComplex.linearYonedaFunctor k (ModuleCat.of k k)).map
          (P.singularChainComplexπ (ModuleCat.of k k)).op) ≫
      P.fst.singularCochainComplexIntChainsHom k =
    P.singularCochainComplexIntChainsHom k ≫
      (ChainComplex.linearYonedaFunctor ℤ (ModuleCat.of ℤ k)).map
        (P.singularChainComplexπ (ModuleCat.of ℤ (ULift.{w} ℤ))).op := by
  ext p ψ : 3
  -- Both sides apply to `ψ` the comparisons and the maps to ambient cochains, which act on a
  -- cochain by precomposition; the restriction of scalars of a morphism is that morphism.
  exact (singularChainComplexπ_f_comp_singularCochainComplexIntChainsHom_f k P p ψ).symm

/-- `TopPair.singularCochainComplexIntChainsHom_comp_linearYonedaFunctor_map` followed by a further
morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the middle object of the composite is spelled
-- differently as the target of the first morphism and the source of the second, so the
-- generated form keeps the left side as `(_ ≫ _) ≫ h`.
theorem singularCochainComplexIntChainsHom_comp_linearYonedaFunctor_map_assoc
    {Z : CochainComplex (ModuleCat.{w} ℤ) ℕ} (h : _ ⟶ Z) :
    ((ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).mapHomologicalComplex _).map
        ((ChainComplex.linearYonedaFunctor k (ModuleCat.of k k)).map
          (P.singularChainComplexπ (ModuleCat.of k k)).op) ≫
      P.fst.singularCochainComplexIntChainsHom k ≫ h =
    P.singularCochainComplexIntChainsHom k ≫
      (ChainComplex.linearYonedaFunctor ℤ (ModuleCat.of ℤ k)).map
        (P.singularChainComplexπ (ModuleCat.of ℤ (ULift.{w} ℤ))).op ≫ h :=
  (Category.assoc _ _ _).symm.trans <|
    (eq_whisker (singularCochainComplexIntChainsHom_comp_linearYonedaFunctor_map
      k P) h).trans (Category.assoc _ _ _)

/-- The comparison of relative cochains is an isomorphism, by the four lemma applied to the
morphism of cochain sequences of the pair given by the comparisons of relative, ambient and
subspace cochains. -/
instance : IsIso (P.singularCochainComplexIntChainsHom k) := by
  let φ : (P.singularCochainComplexShortComplex (ModuleCat.of k k) k (ModuleCat.of k k)).map
        ((ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).mapHomologicalComplex _) ⟶
      P.singularCochainComplexShortComplex (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
        (ModuleCat.of ℤ k) :=
    { τ₁ := P.singularCochainComplexIntChainsHom k
      τ₂ := P.fst.singularCochainComplexIntChainsHom k
      τ₃ := P.snd.singularCochainComplexIntChainsHom k
      comm₁₂ := (P.singularCochainComplexIntChainsHom_comp_linearYonedaFunctor_map k).symm
      comm₂₃ := (TopCat.singularCochainComplexIntChainsHom_naturality k P.map).symm }
  have hS₁ := (P.shortExact_singularCochainComplexShortComplex (ModuleCat.of k k) k
    (ModuleCat.of k k)).map_of_exact
      ((ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).mapHomologicalComplex _)
  have hS₂ := P.shortExact_singularCochainComplexShortComplex (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
    (ModuleCat.of ℤ k)
  have : Epi φ.τ₁ := ShortComplex.epi_of_mono_of_epi_of_mono φ hS₁.exact hS₂.mono_f
    (inferInstanceAs (Epi (P.fst.singularCochainComplexIntChainsHom k)))
    (inferInstanceAs (Mono (P.snd.singularCochainComplexIntChainsHom k)))
  have := hS₁.mono_f
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (P.fst.singularCochainComplexIntChainsHom k))
  have : Mono φ.τ₁ := mono_of_mono_fac φ.comm₁₂
  exact isIso_of_mono_of_epi φ.τ₁

/-- The comparison of relative cochains is bijective in each degree. -/
theorem bijective_singularCochainComplexIntChainsHom_f (p : ℕ) :
    Function.Bijective ((P.singularCochainComplexIntChainsHom k).f p) :=
  ConcreteCategory.bijective_of_isIso ((P.singularCochainComplexIntChainsHom k).f p)

/-- **Relative cochains over `k` as integral relative cochains**: the `k`-linear relative cochains
`Hom_k(C(X, A; k), k)`, read as abelian groups, are the integral relative cochains
`Hom_ℤ(C(X, A; ℤ), k)`. A cochain `ψ` goes to `ψ` precomposed with the chain map
`SSetPair.intCastChainMap` casting integral coefficients to `k`
(`TopPair.singularCochainComplexIntChainsHom_f_apply`). -/
def singularCochainComplexIntChainsIso :
    ((ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).mapHomologicalComplex _).obj
        (P.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)) ≅
      P.singularCochainComplex (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ k) :=
  asIso (P.singularCochainComplexIntChainsHom k)

@[simp]
theorem singularCochainComplexIntChainsIso_hom :
    (P.singularCochainComplexIntChainsIso k).hom = P.singularCochainComplexIntChainsHom k :=
  (rfl)

/-! ### Cohomology -/

/-- **Cohomology of a pair over `k` from integral chains**: the singular cohomology of the pair
`P = (X, A)` computed from chains with coefficients in `k`, read as an abelian group, is the
singular cohomology of `P` computed from integral chains with values in `k`. It is the
comparison of the homology of the restricted complex with the restricted homology, followed by
the map induced by the comparison of relative cochains. -/
def singularCohomologyIntChainsIso (p : ℕ) :
    (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).obj
        (P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p) ≅
      P.singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ k) p :=
  (((ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).mapHomologicalComplexCompHomologyFunctorIso
      _ p).app (P.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k))).symm ≪≫
    HomologicalComplex.homologyMapIso (P.singularCochainComplexIntChainsIso k) p

/-- The comparison of cohomologies of a pair is the inverse of the comparison of the restricted
homology with the homology of the restricted complex, followed by the isomorphism induced by the
comparison of relative cochains. -/
theorem singularCohomologyIntChainsIso_def (p : ℕ) :
    P.singularCohomologyIntChainsIso k p =
      ((Functor.mapHomologicalComplexCompHomologyFunctorIso
          (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)) _ p).app
          (P.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k))).symm ≪≫
        HomologicalComplex.homologyMapIso (P.singularCochainComplexIntChainsIso k) p :=
  (rfl)

/-- The comparison of cohomologies of a pair is the comparison of the homology of the restricted
complex with the restricted homology, followed by the map induced by the comparison of relative
cochains. -/
theorem singularCohomologyIntChainsIso_hom (p : ℕ) :
    (P.singularCohomologyIntChainsIso k p).hom =
      (Functor.mapHomologicalComplexCompHomologyFunctorIso
          (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)) _ p).inv.app
          (P.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)) ≫
        HomologicalComplex.homologyMap (P.singularCochainComplexIntChainsHom k) p := by
  rw [singularCohomologyIntChainsIso_def, Iso.trans_hom, Iso.symm_hom, Iso.app_inv,
    HomologicalComplex.homologyMapIso_hom, singularCochainComplexIntChainsIso_hom]

variable {P} in
/-- **Naturality**: the comparison of cohomologies of pairs commutes with the maps induced by a
map of pairs. -/
@[reassoc]
theorem singularCohomologyIntChainsIso_hom_naturality {P' : TopPair.{w}} (f : P ⟶ P') (p : ℕ) :
    (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).map
        (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
          f p) ≫
      (P.singularCohomologyIntChainsIso k p).hom =
    (P'.singularCohomologyIntChainsIso k p).hom ≫
      TopPair.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{w} ℤ)) (k := ℤ)
        (M := ModuleCat.of ℤ k) f p := by
  rw [singularCohomologyIntChainsIso_hom, singularCohomologyIntChainsIso_hom, Category.assoc,
    TopPair.singularCohomologyMap, TopPair.singularCohomologyMap,
    ← HomologicalComplex.homologyMap_comp, ← singularCochainComplexIntChainsHom_naturality,
    HomologicalComplex.homologyMap_comp]
  exact (Functor.mapHomologicalComplexCompHomologyFunctorIso
    (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)) _ p).inv.naturality_assoc
      (singularCochainComplexMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k) f) _

/-- The comparison of cohomologies of a pair commutes with the maps from relative to absolute
cohomology: sending a class to the cohomology of the ambient space and comparing there by
`TopCat.singularCohomologyIntChainsIso` is comparing first and then sending the class to the
ambient space. -/
@[reassoc]
theorem singularCohomologyπ_singularCohomologyIntChainsIso_hom (p : ℕ) :
    (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).map
        (P.singularCohomologyπ (ModuleCat.of k k) k (ModuleCat.of k k) p) ≫
      (P.fst.singularCohomologyIntChainsIso k p).hom =
    (P.singularCohomologyIntChainsIso k p).hom ≫
      P.singularCohomologyπ (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ k) p := by
  rw [TopCat.singularCohomologyIntChainsIso_hom, singularCohomologyIntChainsIso_hom,
    Category.assoc]
  -- The maps to absolute cohomology are written through the cochain sequence of the pair, whose
  -- terms agree with the cochain complexes only up to unfolding, so the steps are given as terms.
  refine ((Functor.mapHomologicalComplexCompHomologyFunctorIso
    (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)) _ p).inv.naturality_assoc
      ((ChainComplex.linearYonedaFunctor k (ModuleCat.of k k)).map
        (P.singularChainComplexπ (ModuleCat.of k k)).op) _).trans ?_
  exact congrArg (_ ≫ ·) ((HomologicalComplex.homologyMap_comp _ _ _).symm.trans
    ((congrArg (HomologicalComplex.homologyMap · p)
      (singularCochainComplexIntChainsHom_comp_linearYonedaFunctor_map k P)).trans
        (HomologicalComplex.homologyMap_comp _ _ _)))

open HomologicalComplex in
/-- The comparison of cohomologies of a pair on the class of a cocycle `ψ` is the class of the
integral cocycle that the comparison of relative cochains gives. -/
@[reassoc, elementwise nosimp]
theorem map_homologyπ_singularCohomologyIntChainsIso_hom (p : ℕ) :
    (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).map
        ((P.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ p) ≫
      (P.singularCohomologyIntChainsIso k p).hom =
    (((P.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).sc p).mapCyclesIso
        (ModuleCat.restrictScalars.{w} (algebraMap ℤ k))).inv ≫
      HomologicalComplex.cyclesMap (P.singularCochainComplexIntChainsHom k) p ≫
        (P.singularCochainComplex (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
          (ModuleCat.of ℤ k)).homologyπ p := by
  rw [singularCohomologyIntChainsIso_hom,
    map_homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app_comp_homologyMap]

/-! ### Pairings with integral relative classes -/

/-- **Integral and `k`-linear pairings agree**: a class
`c ∈ Hᵖ(X, A; k)`, read through integral chains (`TopPair.singularCohomologyIntChainsIso`),
evaluates on an integral relative class `x ∈ Hₚ(X, A; ℤ)` to what `c` evaluates to on `x` cast
to `k` (`SSetPair.intCastHomologyMap`). -/
theorem singularKronecker_singularCohomologyIntChainsIso_hom (p : ℕ)
    (c : P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p) :
    P.singularKronecker ℤ p ((P.singularCohomologyIntChainsIso k p).hom c) =
      SSetPair.intCastHomologyMap k (toSSetPair.obj P) p ≫
        (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).map (P.singularKronecker k p c) ≫
          (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := k) k).hom := by
  -- A cocycle `ψ` representing `c`, taken in the restricted cycles.
  obtain ⟨ψ, rfl⟩ : ∃ ψ, (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).map
      ((P.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ p) ψ = c :=
    HomologicalComplex.moduleCat_homologyπ_surjective _ p c
  rw [map_homologyπ_singularCohomologyIntChainsIso_hom_apply]
  refine (cancel_epi ((P.singularChainComplex (ModuleCat.of ℤ (ULift.{w} ℤ))).homologyπ p)).1 ?_
  rw [singularKronecker_homologyπ,
    HomologicalComplex.mapCyclesIso_inv_comp_cyclesMap_comp_iCycles_apply]
  refine (congrArg (HomologicalComplex.iCycles _ p ≫ ·)
    (singularCochainComplexIntChainsHom_f_apply k P p _)).trans ?_
  rw [SSetPair.homologyπ_intCastHomologyMap_assoc, ← Functor.map_comp_assoc]
  -- The class over `k` is the restriction of scalars of the class map applied to `ψ`, the class of
  -- `ψ` only up to unfolding the restriction of scalars of a morphism, which `rw` does not see.
  erw [singularKronecker_homologyπ]
  -- Both sides cast a relative cycle to `k` and evaluate the cocycle on it; the cocycle appears
  -- read in the restricted cochains on one side and in the cochains on the other, the same
  -- morphism up to unfolding, so the comparison is stated for any morphism and applied as a term.
  have key (φ : (P.singularChainComplex (ModuleCat.of k k)).X p ⟶ ModuleCat.of k k) :
      (P.singularChainComplex (ModuleCat.of ℤ (ULift.{w} ℤ))).iCycles p ≫
          (SSetPair.intCastChainMap k (toSSetPair.obj P)).f p ≫
            (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).map φ ≫
              (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := k) k).hom =
        HomologicalComplex.cyclesMap (SSetPair.intCastChainMap k (toSSetPair.obj P)) p ≫
          (((P.singularChainComplex (ModuleCat.of k k)).sc p).mapCyclesIso
            (ModuleCat.restrictScalars.{w} (algebraMap ℤ k))).hom ≫
            (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).map
              ((P.singularChainComplex (ModuleCat.of k k)).iCycles p ≫ φ) ≫
                (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := k) k).hom := by
    rw [Functor.map_comp_assoc,
      HomologicalComplex.cyclesMap_comp_mapCyclesIso_hom_comp_map_iCycles_assoc]
  exact key _

/-- **Integral and `k`-linear pairings, on elements.** For a class `c ∈ Hᵖ(X, A; k)` and an
integral relative class `z`, the class `c` read through integral chains
(`TopPair.singularCohomologyIntChainsIso`) evaluates on `z` to what `c` evaluates to on the cast
of `z` to `k` (`SSetPair.intCastHomologyMap`). -/
theorem singularKronecker_singularCohomologyIntChainsIso_hom_apply (p : ℕ)
    (c : P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (z : P.singularHomology (C := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) p) :
    (P.singularKronecker ℤ p ((P.singularCohomologyIntChainsIso k p).hom c)).hom z =
      (P.singularKronecker k p c).hom
        ((SSetPair.intCastHomologyMap k (toSSetPair.obj P) p).hom z) := by
  rw [singularKronecker_singularCohomologyIntChainsIso_hom, ModuleCat.comp_apply,
    ModuleCat.comp_apply]
  -- The identification of `k` with the restricted `k`-module `k`, and the restriction of scalars
  -- of a morphism, are the identity on elements, but their evaluation lemmas are stated for the
  -- underlying types, which `rw` does not identify with the carriers here.
  erw [ModuleCat.restrictScalarsAlgebraMapIso_hom_apply, ModuleCat.restrictScalars.map_apply]

/-! ### Pairings with the class of a singular simplex -/

/-- **Integral and `k`-linear pairings on the class of a singular simplex.** For a class
`c ∈ Hᵖ⁺¹(X, A; k)` and a singular `(p + 1)`-simplex `s` of `X` whose faces lie in `A`, the
class `c` read through integral chains (`TopPair.singularCohomologyIntChainsIso`) evaluates on the
integral class of `s` to what `c` evaluates to on the class of `s` with coefficients in `k`. -/
theorem singularKronecker_singularCohomologyIntChainsIso_hom_relClass {p : ℕ}
    (c : P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) (p + 1))
    (s : (TopCat.toSSet.obj P.fst) _⦋p + 1⦌)
    (h : ∀ i, Set.range (P.fst.toSSetObjEquiv _ ((TopCat.toSSet.obj P.fst).δ i s)) ⊆
      Set.range P.map) :
    (P.singularKronecker ℤ (p + 1) ((P.singularCohomologyIntChainsIso k (p + 1)).hom c)).hom
        ((P.relClass (ModuleCat.of ℤ (ULift.{w} ℤ)) s h).hom 1) =
      (P.singularKronecker k (p + 1) c).hom ((P.relClass (ModuleCat.of k k) s h).hom 1) := by
  rw [singularKronecker_singularCohomologyIntChainsIso_hom_apply, ← ConcreteCategory.comp_apply,
    relClass_intCastHomologyMap, ModuleCat.comp_apply]
  rw [ModuleCat.uliftUnitToRestrictScalarsMax_apply, ULift.one_down, map_one]
  -- `1 : k` lies in the restricted `k`-module `k`, whose carrier is that of `k` only up to
  -- unfolding, so the evaluation of the restricted morphism is applied as a term.
  exact congrArg _ (ModuleCat.restrictScalars.map_apply _ _ _)

end TopPair

end
