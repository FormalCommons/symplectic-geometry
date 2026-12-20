/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.RestrictScalars
public import TauCeti.AlgebraicTopology.Cohomology.Basic
import SymplecticGeometry.Algebra.Homology.Additive
import TauCeti.AlgebraicTopology.Cohomology.Kronecker
import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic

/-!
# Cohomology over a commutative ring from integral chains

For a commutative ring `k` and a space `X`, in any universe `w`, the `k`-linear singular cochains
on chains with coefficients in `k`, read as abelian groups through the restriction of scalars `F`
along `ℤ → k`, are the integral cochains `Hom_ℤ(C(X; ℤ), k)` with values in the abelian group `k`.
Here integral chains have coefficients `ModuleCat.of ℤ (ULift ℤ)`, as those of Tau Ceti's
fundamental class. The chain map `SSet.intCastChainMap` that casts integral chains to `k`, and
its map on cycles `SSet.intCastCyclesMap`, are in `SimplicialSet/Homology/RestrictScalars.lean`.

* `TopCat.singularCochainComplexIntChainsHom`: the comparison of cochains, which precomposes a
  cochain `ψ` with `SSet.intCastChainMap` and identifies the values with the abelian group `k`
  (`TopCat.singularCochainComplexIntChainsHom_f_apply`). It is bijective in each degree
  (`TopCat.bijective_singularCochainComplexIntChainsHom_f`), since both kinds of cochains are
  determined by their values on simplices (Tau Ceti's `TauCeti.cochainValuesEquiv`).
* `TopCat.singularCochainComplexIntChainsIso`: the comparison as an isomorphism of cochain
  complexes. It takes a cochain `φ` to the integral cochain `a σ ↦ a φ(σ)`
  (`TopCat.singularCochainComplexIntChainsIso_hom_f_apply_ιChainComplex`), and commutes with the
  maps induced by continuous maps (`TopCat.singularCochainComplexIntChainsIso_hom_naturality`).
  On the integral chains of a simplicial set over the singular one, it is
  `TopCat.chainComplexMap_f_singularCochainComplexIntChainsIso_hom_f`.
* `TopCat.singularCohomologyIntChainsIso : F (Hᵖ(X; k)) ≅ Hᵖ(X; ℤ, k)`: the isomorphism of
  cohomology, the comparison of the homology of the restricted complex with the restricted
  homology followed by the map that the comparison of cochains induces
  (`TopCat.singularCohomologyIntChainsIso_hom`), natural under continuous maps
  (`TopCat.singularCohomologyIntChainsIso_hom_naturality`), and its value on the class of a
  cocycle (`TopCat.map_homologyπ_singularCohomologyIntChainsIso_hom`).
* `TopCat.injective_singularCohomologyMap_of_surjective`: when the abelian group `k` is
  injective, as for `ℚ` and `ℝ`, a map that is onto integral homology in degree `p` is injective
  on `Hᵖ(-; k)`, by the universal coefficient theorem `TopCat.singularKronecker_bijective` for
  integral chains with values in `k`.

The proof of `TopCat.bijective_singularCochainComplexIntChainsHom_f` adapts Tau Ceti's
`TopCat.bijective_restrictScalarsCochainMap_f`, which takes its rings in the universe of the space
and so applies to `ℤ` only in universe `0`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.1.
-/

public section

noncomputable section

open CategoryTheory Simplicial TauCeti

universe w

namespace TopCat

variable (k : Type w) [CommRing k] (X : TopCat.{w})

/-! ### Cochains -/

/-- The comparison of cochains: a `k`-linear cochain `ψ` of `X`, read as an element of an abelian
group, goes to the integral cochain obtained by precomposing `ψ` with the chain map
`SSet.intCastChainMap` that casts integral coefficients to `k`, and identifying the values with
the abelian group `k`. -/
def singularCochainComplexIntChainsHom :
    ((ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).mapHomologicalComplex _).obj
        (X.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)) ⟶
      X.singularCochainComplex (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ k) where
  f p := ModuleCat.ofHom (X := (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).obj
      ((X.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).X p))
    { toFun ψ := (SSet.intCastChainMap k (toSSet.obj X)).f p ≫
        (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).map ψ ≫
          (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := k) k).hom
      -- The identification of the values is additive and `ℤ`-linear, and an integer acts on the
      -- cochains over `k`, with scalars restricted, through its cast to `k`.
      map_add' ψ ψ' := by
        ext x
        exact map_add (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := k) k).hom.hom _ _
      map_smul' r ψ := by
        ext x
        simp only [ModuleCat.hom_comp, ModuleCat.hom_smul, LinearMap.comp_apply,
          LinearMap.smul_apply, RingHom.id_apply]
        erw [ModuleCat.restrictScalarsAlgebraMapIso_hom_apply,
          ModuleCat.restrictScalarsAlgebraMapIso_hom_apply, ModuleCat.restrictScalars.map_apply]
        exact algebraMap_smul k r _ }
  comm' i j _ := by
    ext ψ
    -- Both sides are the cochain `d ≫ θ ≫ F ψ ≫ e`, read through the definitional unfolding of
    -- the differentials of the two cochain complexes.
    have key (ψ' : ((toSSet.obj X).chainComplex (ModuleCat.of k k)).X i ⟶ ModuleCat.of k k) :
        ((toSSet.obj X).chainComplex (ModuleCat.of ℤ (ULift.{w} ℤ))).d j i ≫
            (SSet.intCastChainMap k (toSSet.obj X)).f i ≫
              (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).map ψ' ≫
                (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := k) k).hom =
          (SSet.intCastChainMap k (toSSet.obj X)).f j ≫
            (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).map
              (((toSSet.obj X).chainComplex (ModuleCat.of k k)).d j i ≫ ψ') ≫
                (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := k) k).hom := by
      rw [Functor.map_comp, Category.assoc, ← Category.assoc _ _ (_ ≫ _),
        ← (SSet.intCastChainMap k (toSSet.obj X)).comm, Functor.mapHomologicalComplex_obj_d,
        Category.assoc]
    exact key ψ

/-- **Restricting a cochain to integral chains.** The comparison of cochains takes a `k`-linear
cochain `ψ` of `X` to `ψ` precomposed with the chain map that casts the coefficients of integral
chains to `k` (`SSet.intCastChainMap`), with values identified with the abelian group `k`. -/
theorem singularCochainComplexIntChainsHom_f_apply (p : ℕ)
    (ψ : ((toSSet.obj X).chainComplex (ModuleCat.of k k)).X p ⟶ ModuleCat.of k k) :
    (X.singularCochainComplexIntChainsHom k).f p ψ =
      (SSet.intCastChainMap k (toSSet.obj X)).f p ≫
        (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).map ψ ≫
          (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := k) k).hom :=
  (rfl)

/-- The comparison of cochains takes a cochain `φ` to the integral cochain sending `a σ` to
`a φ(σ)`. -/
theorem singularCochainComplexIntChainsHom_f_apply_ιChainComplex {p : ℕ}
    (σ : (toSSet.obj X) _⦋p⦌)
    (φ : ((toSSet.obj X).chainComplex (ModuleCat.of k k)).X p ⟶ ModuleCat.of k k)
    (a : ULift.{w} ℤ) :
    ConcreteCategory.hom (X := ((toSSet.obj X).chainComplex (ModuleCat.of ℤ (ULift.{w} ℤ))).X p)
        (Y := ModuleCat.of ℤ k) ((X.singularCochainComplexIntChainsHom k).f p φ)
        ((toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ (ULift.{w} ℤ)) σ a) =
      (a.down : k) * φ ((toSSet.obj X).ιChainComplex (R := ModuleCat.of k k) σ 1) := by
  rw [singularCochainComplexIntChainsHom_f_apply]
  exact SSet.intCastChainMap_f_comp_apply _ σ φ a

/-- **Cochains over `k` are integral cochains**: the comparison of cochains is bijective in each
degree, as both kinds of cochains are determined by their values on simplices. -/
theorem bijective_singularCochainComplexIntChainsHom_f (p : ℕ) :
    Function.Bijective ((X.singularCochainComplexIntChainsHom k).f p) := by
  refine ⟨fun (φ φ' : ((toSSet.obj X).chainComplex (ModuleCat.of k k)).X p ⟶ ModuleCat.of k k) h ↦
    ?_, fun χ ↦ ?_⟩
  · apply (cochainValuesEquiv k (ModuleCat.of k k) (toSSet.obj X) p).injective
    funext σ
    -- Both cochains take the value of their comparisons on the simplex `σ` with coefficient `1`.
    have h₁ := X.singularCochainComplexIntChainsHom_f_apply_ιChainComplex k σ φ ⟨1⟩
    have h₂ := X.singularCochainComplexIntChainsHom_f_apply_ιChainComplex k σ φ' ⟨1⟩
    rw [h] at h₁
    have h₃ : φ ((toSSet.obj X).ιChainComplex (R := ModuleCat.of k k) σ 1) =
        φ' ((toSSet.obj X).ιChainComplex (R := ModuleCat.of k k) σ 1) := by
      simpa using h₁.symm.trans h₂
    exact (cochainValuesEquiv_apply k _ _ p φ σ).trans
      (h₃.trans (cochainValuesEquiv_apply k _ _ p φ' σ).symm)
  · -- The cochain over `k` with the values of `χ` on simplices with coefficient `1`.
    let χ' : ((toSSet.obj X).chainComplex (ModuleCat.of ℤ (ULift.{w} ℤ))).X p ⟶
      ModuleCat.of ℤ k := χ
    refine ⟨(cochainValuesEquiv k (ModuleCat.of k k) (toSSet.obj X) p).symm
      fun σ ↦ χ' ((toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ (ULift.{w} ℤ)) σ ⟨1⟩), ?_⟩
    refine SSet.chainComplex_hom_ext (fun σ ↦ ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_))
    have ha : a = a.down • (⟨1⟩ : ULift.{w} ℤ) := ULift.ext (by simp)
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      singularCochainComplexIntChainsHom_f_apply_ιChainComplex, cochainValuesEquiv_symm_apply]
    conv_rhs => rw [ha, map_zsmul, map_zsmul]
    rw [one_smul, zsmul_eq_mul]

instance : IsIso (X.singularCochainComplexIntChainsHom k) :=
  have (p : ℕ) : IsIso ((X.singularCochainComplexIntChainsHom k).f p) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      (X.bijective_singularCochainComplexIntChainsHom_f k p)
  HomologicalComplex.Hom.isIso_of_components _

/-- **Cochains over `k` as integral cochains**: the `k`-linear cochains `Hom_k(C(X; k), k)`,
read as abelian groups, are the integral cochains `Hom_ℤ(C(X; ℤ), k)`. A cochain `φ` goes to the
integral cochain `a σ ↦ a φ(σ)`
(`TopCat.singularCochainComplexIntChainsIso_hom_f_apply_ιChainComplex`). -/
def singularCochainComplexIntChainsIso :
    ((ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).mapHomologicalComplex _).obj
        (X.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)) ≅
      X.singularCochainComplex (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ k) :=
  asIso (X.singularCochainComplexIntChainsHom k)

theorem singularCochainComplexIntChainsIso_hom :
    (X.singularCochainComplexIntChainsIso k).hom = X.singularCochainComplexIntChainsHom k :=
  (rfl)

/-- **Restricting a cochain to integral chains.** Read through integral chains, a `k`-linear
cochain `ψ` of `X` is `ψ` precomposed with the chain map that casts the coefficients of integral
chains to `k` (`SSet.intCastChainMap`). -/
theorem singularCochainComplexIntChainsIso_hom_f_apply (p : ℕ)
    (ψ : ((toSSet.obj X).chainComplex (ModuleCat.of k k)).X p ⟶ ModuleCat.of k k) :
    (X.singularCochainComplexIntChainsIso k).hom.f p ψ =
      (SSet.intCastChainMap k (toSSet.obj X)).f p ≫
        (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).map ψ ≫
          (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := k) k).hom :=
  X.singularCochainComplexIntChainsHom_f_apply k p ψ

/-- The comparison of cochains takes a cochain `φ` to the integral cochain sending `a σ` to
`a φ(σ)`. -/
theorem singularCochainComplexIntChainsIso_hom_f_apply_ιChainComplex {p : ℕ}
    (σ : (toSSet.obj X) _⦋p⦌)
    (φ : ((toSSet.obj X).chainComplex (ModuleCat.of k k)).X p ⟶ ModuleCat.of k k)
    (a : ULift.{w} ℤ) :
    ConcreteCategory.hom (X := ((toSSet.obj X).chainComplex (ModuleCat.of ℤ (ULift.{w} ℤ))).X p)
        (Y := ModuleCat.of ℤ k) ((X.singularCochainComplexIntChainsIso k).hom.f p φ)
        ((toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ (ULift.{w} ℤ)) σ a) =
      (a.down : k) * φ ((toSSet.obj X).ιChainComplex (R := ModuleCat.of k k) σ 1) :=
  X.singularCochainComplexIntChainsHom_f_apply_ιChainComplex k σ φ a

variable {X} in
/-- The comparison of cochains commutes with the maps induced by a continuous map. -/
@[reassoc]
theorem singularCochainComplexIntChainsIso_hom_naturality {Y : TopCat.{w}} (f : X ⟶ Y) :
    ((ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).mapHomologicalComplex _).map
        (singularCochainComplexMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k) f) ≫
      (X.singularCochainComplexIntChainsIso k).hom =
    (Y.singularCochainComplexIntChainsIso k).hom ≫
      singularCochainComplexMap (R := ModuleCat.of ℤ (ULift.{w} ℤ)) (k := ℤ)
        (M := ModuleCat.of ℤ k) f := by
  ext p ψ : 3
  -- Both sides apply to `ψ` the maps of the comparison and of `f`, which act on a cochain by
  -- precomposition, the restriction of scalars of a morphism being that morphism.
  have key (ψ' : ((toSSet.obj Y).chainComplex (ModuleCat.of k k)).X p ⟶ ModuleCat.of k k) :
      (SSet.intCastChainMap k (toSSet.obj X)).f p ≫
        (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).map
          ((SSet.chainComplexMap (toSSet.map f) (ModuleCat.of k k)).f p ≫ ψ') ≫
            (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := k) k).hom =
      (SSet.chainComplexMap (toSSet.map f) (ModuleCat.of ℤ (ULift.{w} ℤ))).f p ≫
        (SSet.intCastChainMap k (toSSet.obj Y)).f p ≫
          (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).map ψ' ≫
            (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := k) k).hom := by
    rw [Functor.map_comp, SSet.chainComplexMap_f_intCastChainMap_assoc, Category.assoc]
  exact key ψ

variable {X} in
/-- **Restricting a cochain to integral chains of a simplicial set over `X`.** For a map
`j : S ⟶ toSSet X` of simplicial sets and a `k`-linear cochain `ψ` of `X`, the cochain `ψ` read
through integral chains, on the image under `j` of a chain of `S` with coefficients `ULift ℤ`, is
`ψ` on the image under `j` of that chain with its coefficients cast to `k`
(`SSet.intCastChainMap`). -/
theorem chainComplexMap_f_singularCochainComplexIntChainsIso_hom_f {S : SSet.{w}}
    (j : S ⟶ toSSet.obj X) (p : ℕ)
    (ψ : ((toSSet.obj X).chainComplex (ModuleCat.of k k)).X p ⟶ ModuleCat.of k k) :
    (SSet.chainComplexMap j (ModuleCat.of ℤ (ULift.{w} ℤ))).f p ≫
        (X.singularCochainComplexIntChainsIso k).hom.f p ψ =
      (SSet.intCastChainMap k S).f p ≫
        (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).map
            ((SSet.chainComplexMap j (ModuleCat.of k k)).f p ≫ ψ) ≫
          (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := k) k).hom := by
  rw [singularCochainComplexIntChainsIso_hom_f_apply,
    SSet.chainComplexMap_f_intCastChainMap_assoc, Functor.map_comp, Category.assoc]

/-! ### Cohomology -/

/-- **Cohomology over `k` from integral chains**: singular cohomology computed from chains with
coefficients in `k`, read as an abelian group, is singular cohomology computed from integral
chains with values in `k`. It is the comparison of the homology of the restricted complex with
the restricted homology, followed by the map induced by the comparison of cochains. -/
def singularCohomologyIntChainsIso (p : ℕ) :
    (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).obj
        (X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p) ≅
      X.singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ k) p :=
  (((ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).mapHomologicalComplexCompHomologyFunctorIso
      _ p).app (X.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k))).symm ≪≫
    HomologicalComplex.homologyMapIso (X.singularCochainComplexIntChainsIso k) p

/-- The comparison of cohomologies is the inverse of the comparison of the restricted homology
with the homology of the restricted complex, followed by the isomorphism induced by the
comparison of cochains. -/
theorem singularCohomologyIntChainsIso_def (p : ℕ) :
    X.singularCohomologyIntChainsIso k p =
      ((Functor.mapHomologicalComplexCompHomologyFunctorIso
          (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)) _ p).app
          (X.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k))).symm ≪≫
        HomologicalComplex.homologyMapIso (X.singularCochainComplexIntChainsIso k) p :=
  (rfl)

/-- The comparison of cohomologies is the comparison of the homology of the restricted complex
with the restricted homology, followed by the map induced by the comparison of cochains. -/
theorem singularCohomologyIntChainsIso_hom (p : ℕ) :
    (X.singularCohomologyIntChainsIso k p).hom =
      ((ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).mapHomologicalComplexCompHomologyFunctorIso
          _ p).inv.app (X.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)) ≫
        HomologicalComplex.homologyMap (X.singularCochainComplexIntChainsIso k).hom p := by
  rw [singularCohomologyIntChainsIso_def, Iso.trans_hom, Iso.symm_hom, Iso.app_inv,
    HomologicalComplex.homologyMapIso_hom]

open HomologicalComplex in
/-- The comparison of cohomologies on the class of a cocycle `φ` is the class of the integral
cocycle `a σ ↦ a φ(σ)`. -/
@[reassoc, elementwise]
theorem map_homologyπ_singularCohomologyIntChainsIso_hom (p : ℕ) :
    (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).map
        ((X.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ p) ≫
      (X.singularCohomologyIntChainsIso k p).hom =
    (((X.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).sc p).mapCyclesIso
        (ModuleCat.restrictScalars.{w} (algebraMap ℤ k))).inv ≫
      HomologicalComplex.cyclesMap (X.singularCochainComplexIntChainsIso k).hom p ≫
        (X.singularCochainComplex (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
          (ModuleCat.of ℤ k)).homologyπ p := by
  rw [singularCohomologyIntChainsIso_hom,
    map_homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app_comp_homologyMap]

variable {X} in
/-- The comparison of cohomologies commutes with the maps induced by a continuous map. -/
@[reassoc]
theorem singularCohomologyIntChainsIso_hom_naturality {Y : TopCat.{w}} (f : X ⟶ Y) (p : ℕ) :
    (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).map
        (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
          f p) ≫
      (X.singularCohomologyIntChainsIso k p).hom =
    (Y.singularCohomologyIntChainsIso k p).hom ≫
      TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{w} ℤ)) (k := ℤ)
        (M := ModuleCat.of ℤ k) f p := by
  rw [singularCohomologyIntChainsIso_hom, singularCohomologyIntChainsIso_hom, Category.assoc,
    TopCat.singularCohomologyMap, TopCat.singularCohomologyMap,
    ← HomologicalComplex.homologyMap_comp, ← singularCochainComplexIntChainsIso_hom_naturality,
    HomologicalComplex.homologyMap_comp]
  exact (Functor.mapHomologicalComplexCompHomologyFunctorIso
    (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)) _ p).inv.naturality_assoc
      (singularCochainComplexMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k) f) _

variable {X} in
open AlgebraicTopology in
/-- **Injectivity on cohomology over `k` from surjectivity on integral homology.** Let `k` be a
commutative ring whose underlying abelian group is an injective `ℤ`-module, such as `ℚ` or `ℝ`.
If a continuous map `f : X ⟶ Y` induces a surjection `Hₚ(X; ℤ) → Hₚ(Y; ℤ)`, for homology with
the integral coefficients `ULift ℤ`, then it induces an injection `Hᵖ(Y; k) → Hᵖ(X; k)`. -/
theorem injective_singularCohomologyMap_of_surjective [Injective (ModuleCat.of ℤ k)]
    {Y : TopCat.{w}} (f : X ⟶ Y) (p : ℕ)
    (hf : Function.Surjective
      (((singularHomologyFunctor (ModuleCat.{w} ℤ) p).obj (ModuleCat.of ℤ (ULift.{w} ℤ))).map
        f)) :
    Function.Injective
      (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
        f p) := by
  -- Read through integral chains, a class is determined by its Kronecker pairings, as the
  -- values `k` are injective.
  have key : ∀ c : Y.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p,
      ((singularHomologyFunctor (ModuleCat.{w} ℤ) p).obj (ModuleCat.of ℤ (ULift.{w} ℤ))).map f ≫
        Y.singularKronecker ℤ p ((Y.singularCohomologyIntChainsIso k p).hom c) =
      X.singularKronecker ℤ p ((X.singularCohomologyIntChainsIso k p).hom
        (TopCat.singularCohomologyMap f p c)) := fun c => by
    rw [← singularKronecker_naturality]
    exact congrArg _
      (congrArg (fun φ => φ c) (singularCohomologyIntChainsIso_hom_naturality k f p)).symm
  intro a b hab
  refine (ConcreteCategory.bijective_of_isIso (Y.singularCohomologyIntChainsIso k p).hom).1 ?_
  refine (Y.singularKronecker_bijective (R := ModuleCat.of ℤ (ULift.{w} ℤ))
    (M := ModuleCat.of ℤ k) ℤ p).1 ?_
  ext z
  obtain ⟨y, rfl⟩ := hf z
  have h := congrArg (fun φ => φ y) ((key a).trans (hab ▸ key b).symm)
  simpa using h

end TopCat

end
