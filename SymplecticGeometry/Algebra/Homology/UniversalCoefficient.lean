/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Algebra.Homology.UniversalCoefficient.Basic
import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Cohomology of `Hom(X, Y)` depends only on the homology of `X`

Let `X` and `X'` be chain complexes indexed by `ℕ` in a `k`-linear abelian category, whose
cycles are projective and split off the terms, as for degreewise projective complexes over a
hereditary ring such as `ℤ`. If their homology objects are isomorphic in each degree, then the
cohomology modules of the cochain complexes `Hom(X, Y)` and `Hom(X', Y)`
(`ChainComplex.linearYonedaObj`) are isomorphic in each degree, for every object `Y`.

In degree `0` both are `Hom(H₀, Y)` by the Kronecker map
(`TauCeti.ChainComplex.kronecker_bijective_of_isIso`). In degree `n + 1` the universal
coefficient theorem, Tau Ceti's `TauCeti.ChainComplex.universalCoefficientEquiv`, splits each as
`Ext¹(Hₙ, Y) × Hom(Hₙ₊₁, Y)`, and the isomorphisms of homology act on both factors. The splitting
is not natural, so neither is the resulting isomorphism: it is not induced by a chain map.

## Main declarations

* `ChainComplex.linearYonedaObjHomologyLinearEquivOfHomologyIso`: the `k`-linear equivalence
  `Hⁿ(Hom(X, Y)) ≃ₗ[k] Hⁿ(Hom(X', Y))` built from isomorphisms `Hⱼ(X) ≅ Hⱼ(X')` for all `j`.
* `ChainComplex.kronecker_linearYonedaObjHomologyLinearEquivOfHomologyIso`: it commutes with the
  Kronecker maps, up to the inverse of the isomorphism in degree `n`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.1, Theorem 3.2.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Abelian

universe w

namespace ChainComplex

variable {C : Type*} [Category* C] [Abelian C] {k : Type*} [CommRing k] [Linear k C]
  [HasExt.{w} C] {X X' : ChainComplex C ℕ} (Y : C)
  [∀ j, Projective (X.cycles j)] [∀ j, IsSplitMono (X.iCycles j)]
  [∀ j, Projective (X'.cycles j)] [∀ j, IsSplitMono (X'.iCycles j)]

variable (k) in
/-- **The cohomology of `Hom(X, Y)` depends only on the homology of `X`.** Let `X` and `X'` be
chain complexes indexed by `ℕ` in a `k`-linear abelian category whose cycles are projective and
split off the terms. Isomorphisms `Hⱼ(X) ≅ Hⱼ(X')` for all `j` give a `k`-linear equivalence
`Hⁿ(Hom(X, Y)) ≃ₗ[k] Hⁿ(Hom(X', Y))` for every object `Y`. It goes through the splittings of the
universal coefficient sequences (`TauCeti.ChainComplex.universalCoefficientEquiv`), so it is not
natural, and in degree `n` it uses only the isomorphisms in degrees `n` and `n - 1`. -/
def linearYonedaObjHomologyLinearEquivOfHomologyIso (e : ∀ j, X.homology j ≅ X'.homology j) :
    ∀ n : ℕ, (X.linearYonedaObj k Y).homology n ≃ₗ[k] (X'.linearYonedaObj k Y).homology n
  | 0 =>
    (LinearEquiv.ofBijective _ (TauCeti.ChainComplex.kronecker_bijective_of_isIso (k := k)
        (X := X) (Y := Y) 0)).trans <|
      (Linear.homCongr k (e 0) (Iso.refl Y)).trans
        (LinearEquiv.ofBijective _ (TauCeti.ChainComplex.kronecker_bijective_of_isIso (k := k)
          (X := X') (Y := Y) 0)).symm
  | n + 1 =>
    (TauCeti.ChainComplex.universalCoefficientEquiv.{w} k X Y rfl).trans <|
      ((TauCeti.extLinearEquivOfIso k (e n) (Iso.refl Y) 1).prodCongr
          (Linear.homCongr k (e (n + 1)) (Iso.refl Y))).trans
        (TauCeti.ChainComplex.universalCoefficientEquiv.{w} k X' Y rfl).symm

/-- The equivalence `linearYonedaObjHomologyLinearEquivOfHomologyIso` commutes with the Kronecker
maps: the Kronecker map sends the image of a class `x` of `Hⁿ(Hom(X, Y))` to the Kronecker map of
`x` precomposed with the inverse of the isomorphism `Hₙ(X) ≅ Hₙ(X')`. -/
@[simp]
theorem kronecker_linearYonedaObjHomologyLinearEquivOfHomologyIso
    (e : ∀ j, X.homology j ≅ X'.homology j) (n : ℕ) (x : (X.linearYonedaObj k Y).homology n) :
    TauCeti.ChainComplex.kronecker k X' Y n
        (linearYonedaObjHomologyLinearEquivOfHomologyIso k Y e n x) =
      (e n).inv ≫ TauCeti.ChainComplex.kronecker k X Y n x := by
  cases n with
  | zero => simp [linearYonedaObjHomologyLinearEquivOfHomologyIso, Linear.homCongr_apply]
  | succ n =>
    rw [← TauCeti.ChainComplex.universalCoefficientEquiv_apply_snd.{w} (k := k) (X := X') (Y := Y)
        rfl,
      ← TauCeti.ChainComplex.universalCoefficientEquiv_apply_snd.{w} (k := k) (X := X) (Y := Y)
        rfl]
    simp [linearYonedaObjHomologyLinearEquivOfHomologyIso, Linear.homCongr_apply]

end ChainComplex

end
