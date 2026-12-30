/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.RestrictScalars
public import TauCeti.AlgebraicTopology.Singular.Coefficients.RestrictScalars
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic

/-!
# Tau Ceti's singular change of coefficient ring as a simplicial one

For a homomorphism `f : R →+* k` of commutative rings and a map `c : T ⟶ f^* k` of
`R`-modules, Tau Ceti's comparison of singular chains `TopCat.restrictScalarsChainMap f c` of a
space `X` is the change of coefficients `SSet.restrictScalarsChainMap f c` on the singular
simplicial set of `X` (`TopCat.restrictScalarsChainMap_eq_sSet_restrictScalarsChainMap`). This
lets results about the simplicial change of coefficients apply to Tau Ceti's comparison.

On a single simplex, `TopCat.restrictScalarsChainMap_f_simplexChain` says that the change of
coefficients `SSet.restrictScalarsChainMap` along a ring homomorphism `f` sends a simplex with
coefficient `a` to the same simplex with coefficient `f a`. It commutes with the chain maps
of singular chains induced by continuous maps
(`TopCat.restrictScalarsChainMap_f_singularChains_map_f`).

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.A.
-/

public section

open CategoryTheory TauCeti
open scoped MonoidalCategory Simplicial

namespace TopCat

universe w

/-- The change of coefficients along a ring homomorphism `f : R →+* S`
(`SSet.restrictScalarsChainMap` along `ModuleCat.unitToRestrictScalars f`) sends the chain of a
singular simplex `σ` with coefficient `a` to the chain of `σ` with coefficient `f a`. -/
-- Not a simp lemma: `Functor.mapHomologicalComplex_obj_X` rewrites its left side.
theorem restrictScalarsChainMap_f_simplexChain {R S : Type w} [Ring R] [Ring S]
    (f : R →+* S) {X : TopCat.{w}} {n : ℕ} (σ : (toSSet.obj X) _⦋n⦌) (a : R) :
    (SSet.restrictScalarsChainMap f (ModuleCat.unitToRestrictScalars f) (toSSet.obj X)).f n
      (simplexChain σ a) = simplexChain σ (f a) := by
  rw [simplexChain, SSet.restrictScalarsChainMap_f_ιChainComplex,
    ModuleCat.unitToRestrictScalars_apply]

/-- The change of coefficients along a ring homomorphism `f : R →+* S`
(`SSet.restrictScalarsChainMap` along `ModuleCat.unitToRestrictScalars f`) commutes with the chain
maps of singular chains induced by a continuous map `h : X ⟶ Y`. -/
-- `SSet.chainComplexMap_f_restrictScalarsChainMap_apply` for `toSSet.map h`, stated with Tau Ceti's
-- `singularChains`, through which a `rw` with the simplicial form does not match.
theorem restrictScalarsChainMap_f_singularChains_map_f {R S : Type w} [Ring R] [Ring S]
    (f : R →+* S) {X Y : TopCat.{w}} (h : X ⟶ Y) (n : ℕ) (c : ((singularChains R).obj X).X n) :
    (SSet.restrictScalarsChainMap f (ModuleCat.unitToRestrictScalars f) (toSSet.obj Y)).f n
        (((singularChains R).map h).f n c) =
      ((singularChains S).map h).f n
        ((SSet.restrictScalarsChainMap f (ModuleCat.unitToRestrictScalars f) (toSSet.obj X)).f n
          c) :=
  SSet.chainComplexMap_f_restrictScalarsChainMap_apply f _ (toSSet.map h) n c

variable (X : TopCat.{w}) {R k : Type w} [CommRing R] [CommRing k] (f : R →+* k)
  {T : ModuleCat.{w} R} (c : T ⟶ (ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{w} k)))

/-- Tau Ceti's comparison of singular chains `TopCat.restrictScalarsChainMap f c` is the change of
coefficients `SSet.restrictScalarsChainMap f c` on the singular simplicial set of `X`. -/
theorem restrictScalarsChainMap_eq_sSet_restrictScalarsChainMap :
    X.restrictScalarsChainMap f c = SSet.restrictScalarsChainMap f c (toSSet.obj X) := by
  ext n : 1
  refine SSet.chainComplex_hom_ext fun σ ↦ ?_
  rw [SSet.ιChainComplex_restrictScalarsChainMap_f, ιChainComplex_restrictScalarsChainMap_f]

end TopCat

end
