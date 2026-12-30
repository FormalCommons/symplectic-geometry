/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.Pushforward
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Zero

/-!
# The augmentation of a pushed-forward cap product in degree zero

For a topological pair `P = (X, Z)`, a map `p₀ : X ⟶ Y`, a commutative ring `K` and a relative
cocycle `φ` of degree `n` of `P` with values in `K`, Tau Ceti's chain map
`TopPair.pushforwardCapChainMap` sends a relative `n`-chain `x` to the `0`-chain `p₀_*(x ⌢ φ)` of
`Y`. This file shows that the augmentation of that `0`-chain, the map `C₀(Y; K) ⟶ K` sending each
singular `0`-simplex to `1`, is `φ x`
(`TopPair.pushforwardCapChainMap_f_comp_homology₀ε`).

The proof follows that of Tau Ceti's `TopPair.capChain_comp_homology₀ε`
(`Cohomology/Cap/Kronecker.lean`), which is the same statement without the push-forward and with
the cap product taken along the right unitors. The push-forward is moved out of the action by
`TauCeti.ChainComplex.capChain_naturality`, as in the proof of Tau Ceti's
`TopPair.pushforwardCap_eq_cap`; it does not change the augmentation
(`SSet.chainComplexMap_f_comp_constCochain`); and on the coefficients `K`, the tensor unit, the
left and right unitors agree.

## Main results

* `TopPair.pushforwardCapChainMap_f_comp_homology₀ε`: `ε(p₀_*(x ⌢ φ)) = φ x` for a relative chain
  `x` of degree `n` and a relative cocycle `φ` of degree `n`.
* `TopPair.pushforwardCapChainMap_f_comp_homology₀ε_of_eq`: the same in a degree `m` that is
  equal to `n` but not syntactically, such as `2` for `finrank ℝ ℂ`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1 (the augmentation)
  and Section 3.3 (the cap product).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory HomologicalComplex ComplexShape

universe w

namespace TopPair

variable {K : Type w} [CommRing K] (P : TopPair.{w}) {Y : TopCat.{w}} (p₀ : P.fst ⟶ Y) (n : ℕ)

/-- **The augmentation of `p₀_*(x ⌢ φ)` is `φ x`.** For a relative cocycle `φ` of degree `n` of
the pair `P` with values in `K` and a map `p₀ : X ⟶ Y`, the component in degree `n` of
`TopPair.pushforwardCapChainMap`, read in the singular `0`-chains of `Y`, followed by the
augmentation `H₀(Y; K) ⟶ K` of the class of a `0`-chain, is `φ`. -/
theorem pushforwardCapChainMap_f_comp_homology₀ε
    (φ : (P.singularChainComplex (ModuleCat.of K K)).X n ⟶ ModuleCat.of K K)
    (hφ : (P.singularChainComplex (ModuleCat.of K K)).d (n + 1) n ≫ φ = 0) :
    (P.pushforwardCapChainMap p₀ (ModuleCat.of K K) n φ hφ).f n ≫
        (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of K K)).extendXIso
          (embeddingDownAdd n) (by rw [embeddingDownAdd_f]; omega)).hom ≫
        ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of K K)).cycles₀Iso.inv ≫
        ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of K K)).homologyπ 0 ≫
        (TopCat.toSSet.obj Y).homology₀ε (ModuleCat.of K K) =
      φ := by
  -- Move the push-forward out of the action of the cap product.
  have hnat := TauCeti.ChainComplex.capChain_naturality (k := K)
    (P.alexanderWhitneyDiagonal (λ_ (ModuleCat.of K K)).inv)
    ((TopCat.toSSet.obj P.fst).chainComplexPairing (λ_ (ModuleCat.of K K)).hom ≫
      SSet.chainComplexMap (TopCat.toSSet.map p₀) (ModuleCat.of K K))
    (P.alexanderWhitneyDiagonal (λ_ (ModuleCat.of K K)).inv)
    ((TopCat.toSSet.obj P.fst).chainComplexPairing (λ_ (ModuleCat.of K K)).hom)
    (𝟙 _) (𝟙 _) (𝟙 _) (SSet.chainComplexMap (TopCat.toSSet.map p₀) (ModuleCat.of K K))
    (by simp) (by simp) n 0 n rfl φ
  simp only [HomologicalComplex.id_f, Category.id_comp] at hnat
  rw [pushforwardCapChainMap_def,
    TauCeti.ChainComplex.capChainMap_f_comp_extendXIso_hom_assoc _ _ hφ 0 n rfl, mul_zero,
    pow_zero, one_smul, ← hnat, Category.assoc]
  -- The push-forward does not change the augmentation.
  rw [SSet.homologyπ_homology₀ε, iCyclesIso_inv_hom_id_assoc,
    SSet.chainComplexMap_f_comp_constCochain]
  -- Tau Ceti's statement without the push-forward, along the right unitors.
  have h := P.capChain_comp_homology₀ε K n rfl (R := ModuleCat.of K K) φ
  rw [SSet.homologyπ_homology₀ε, iCyclesIso_inv_hom_id_assoc] at h
  -- On the tensor unit `K`, the left and right unitors agree.
  have hinv : (λ_ (ModuleCat.of K K)).inv = (ρ_ (ModuleCat.of K K)).inv := unitors_inv_equal
  have hhom : (λ_ (ModuleCat.of K K)).hom = (ρ_ (ModuleCat.of K K)).hom := unitors_equal
  rw [hinv, hhom]
  -- The tensor unit of `ModuleCat K` is `ModuleCat.of K K` by definition, so `h` closes the goal.
  exact h

/-- `TopPair.pushforwardCapChainMap_f_comp_homology₀ε` in a degree `m` equal to `n`: the component
of `TopPair.pushforwardCapChainMap` in degree `m`, followed by the augmentation of the class of a
`0`-chain of `Y`, is `φ` after the identification of the relative chains in degrees `m` and `n`. -/
theorem pushforwardCapChainMap_f_comp_homology₀ε_of_eq
    (φ : (P.singularChainComplex (ModuleCat.of K K)).X n ⟶ ModuleCat.of K K)
    (hφ : (P.singularChainComplex (ModuleCat.of K K)).d (n + 1) n ≫ φ = 0) (m : ℕ) (hm : m = n) :
    (P.pushforwardCapChainMap p₀ (ModuleCat.of K K) n φ hφ).f m ≫
        (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of K K)).extendXIso
          (embeddingDownAdd n) (by rw [embeddingDownAdd_f]; omega)).hom ≫
        ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of K K)).cycles₀Iso.inv ≫
        ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of K K)).homologyπ 0 ≫
        (TopCat.toSSet.obj Y).homology₀ε (ModuleCat.of K K) =
      ((P.singularChainComplex (ModuleCat.of K K)).XIsoOfEq hm).hom ≫ φ := by
  subst hm
  rw [XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp]
  exact P.pushforwardCapChainMap_f_comp_homology₀ε p₀ m φ hφ

end TopPair

end
