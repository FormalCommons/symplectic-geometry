/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.TripleAcyclicModels
public import TauCeti.AlgebraicTopology.SimplicialSet.Shuffle
import all TauCeti.AlgebraicTopology.SimplicialSet.Shuffle
import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Basic

/-!
# The triple shuffle chain

For natural numbers `p`, `q` and `r`, the triple shuffle chain
`SSet.tripleShuffleChain T p q r n h` is a chain of degree `n = p + q + r` on
`(Δ[p] × Δ[q]) × Δ[r]` with coefficients in `T`.  It plays for three factors the role that Tau
Ceti's `SSet.shuffleChain` plays for two: it is built by recursion on the first step of a monotone
lattice path from `(0, 0, 0)` to `(p, q, r)`.  The chain of `(Δ[0] × Δ[0]) × Δ[0]` is its only
vertex; otherwise one takes the triple shuffle chains of one dimension less, pushes each of them
along the zeroth face map of the factor whose index went down, applies the cone from the vertex
`((0, 0), 0)` (`SSet.stdSimplex.tripleProdConeChain`), and adds the results with the signs `1`,
`(-1)^p` and `(-1)^(p + q)`, leaving out the terms whose index is zero.

The main result, `SSet.ιTripleTensorChainComplex_shuffle_whiskerRight_comp_shuffle_f`, computes
the first of the two iterated shuffle maps of `SSet.shuffleAssocHomotopy` on the
models: shuffling the first two factors and then the result with the third sends the summand of
the triple of top simplices of `Δ[p]`, `Δ[q]` and `Δ[r]` to the triple shuffle chain.  The proof
goes by induction on `p + q + r`, through the recursion of `SSet.shuffleChain`.  Its key step is
that a simplex of `Δ[p] × Δ[q]` whose vertex `0` is `(0, 0)` carries the cone from `(0, 0)` on
`Δ[a] × Δ[c]` to the cone from `((0, 0), 0)` on `(Δ[p] × Δ[q]) × Δ[c]`
(`SSet.stdSimplex.yonedaEquiv_symm_whiskerRight_app_prodCone`).  So the shuffle map of
`Δ[p] × Δ[q]` and `Δ[r]`, applied to a cone and the top simplex of `Δ[r]`, unfolds by one step of
the recursion of the shuffle chain into cones of the shuffle maps of one dimension less.

The second main result,
`SSet.ιTripleTensorChainComplex_associator_whiskerLeft_shuffle_comp_shuffle_f`, computes the other
iterated shuffle map on the models: the associator of chain complexes, then shuffling the last two
factors and then the first factor with the result, sends the same summand to the triple shuffle
chain, through the coefficient associator and moved along the associator
`(Δ[p] × Δ[q]) × Δ[r] ≅ Δ[p] × (Δ[q] × Δ[r])`.  The associator of chain complexes has no sign on
the summands (`HomologicalComplex.ι_ι_associator_hom`).  The proof goes by induction on
`p + q + r` as well, now through the recursion of the shuffle chain of `Δ[q] ⊗ Δ[r]` and of that
of `Δ[p]` with a simplex of `Δ[q] ⊗ Δ[r]`.  Its key step is that a simplex of `Δ[q] × Δ[r]` whose
vertex `0` is `(0, 0)` carries the cone from `(0, 0)` on `Δ[p] × Δ[a]` to the cone from
`(0, (0, 0))` on `Δ[p] × (Δ[q] × Δ[r])`, which the associator identifies with the cone from
`((0, 0), 0)` (`SSet.stdSimplex.whiskerLeft_yonedaEquiv_symm_app_prodCone`).

The definition of the triple shuffle chain and its naturality in the coefficient object follow
Tau Ceti's `SSet.shuffleChain` and `SSet.shuffleChain_chainComplexFunctor_map_app_f`; the lemma
on cones `SSet.stdSimplex.yonedaEquiv_symm_whiskerRight_app_prodCone` and its analogue for the
second factor apply Tau Ceti's `SSet.stdSimplex.map_cone` to each component, and their
chain-level forms adapt
`SSet.stdSimplex.chainComplexMap_f_prodConeChain`.  Tau Ceti's module does not
expose the definition of the cone `SSet.stdSimplex.prodCone`, whose vertex `0` both key steps
read; this file imports it with `import all` for that reason.

## Main definitions and results

* `SSet.tripleShuffleChain`: the triple shuffle chain of `(Δ[p] ⊗ Δ[q]) ⊗ Δ[r]`, with its
  recursion `SSet.tripleShuffleChain_zero_zero_zero`, `SSet.tripleShuffleChain_succ_zero_zero`,
  `SSet.tripleShuffleChain_zero_succ_zero`, `SSet.tripleShuffleChain_zero_zero_succ`,
  `SSet.tripleShuffleChain_succ_succ_zero`, `SSet.tripleShuffleChain_succ_zero_succ`,
  `SSet.tripleShuffleChain_zero_succ_succ` and `SSet.tripleShuffleChain_succ_succ_succ`, and its
  naturality in the coefficient object, `SSet.tripleShuffleChain_chainComplexFunctor_map_app_f`.
* `SSet.ιTripleTensorChainComplex_shuffle_whiskerRight_comp_shuffle_f`: the iterated shuffle map
  `(shuffle ▷ _) ≫ shuffle` on the summand of the triple of top simplices is the triple shuffle
  chain.
* `SSet.ιTripleTensorChainComplex_associator_whiskerLeft_shuffle_comp_shuffle_f`: the iterated
  shuffle map `(α_ _ _ _).hom ≫ (_ ◁ shuffle) ≫ shuffle` on the same summand is the triple shuffle
  chain, moved along the associators.

## References

* [S. Eilenberg and S. Mac Lane, *On the groups `H(Π, n)`, I*][EilenbergMacLane1953Groups],
  Ann. of Math. 58 (1953).
* [S. Eilenberg and J. A. Zilber, *On products of complexes*][EilenbergZilber1953],
  Amer. J. Math. 75 (1953).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial HomologicalComplex

universe w v u

namespace SSet

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

namespace stdSimplex

/-- Let `y` be an `a`-simplex of `Δ[p] ⊗ Δ[q]` whose vertex `0` is `(0, 0)`.  Then the map
`Δ[a] ⊗ Δ[c] ⟶ (Δ[p] ⊗ Δ[q]) ⊗ Δ[c]` given by `y` on the first factor sends the cone from
`(0, 0)` to the cone from `((0, 0), 0)`. -/
lemma yonedaEquiv_symm_whiskerRight_app_prodCone {p q a c m : ℕ}
    (y : ((Δ[p] : SSet.{w}) ⊗ Δ[q]) _⦋a⦌)
    (h₁ : y.1 0 = 0) (h₂ : y.2 0 = 0) (x : ((Δ[a] : SSet.{w}) ⊗ Δ[c]) _⦋m⦌) :
    (yonedaEquiv.symm y ▷ (Δ[c] : SSet.{w})).app _ (prodCone x) =
      tripleProdCone ((yonedaEquiv.symm y ▷ (Δ[c] : SSet.{w})).app _ x) := by
  rw [tripleProdCone_def]
  exact Prod.ext (Prod.ext (map_cone (objEquiv y.1) h₁ x.1) (map_cone (objEquiv y.2) h₂ x.1)) rfl

section Chain

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (T : C)

/-- The chain-level form of `SSet.stdSimplex.yonedaEquiv_symm_whiskerRight_app_prodCone`. -/
@[reassoc]
lemma prodConeChain_chainComplexMap_yonedaEquiv_symm_whiskerRight {p q a c : ℕ}
    (y : ((Δ[p] : SSet.{w}) ⊗ Δ[q]) _⦋a⦌) (h₁ : y.1 0 = 0) (h₂ : y.2 0 = 0) (m : ℕ) :
    prodConeChain a c T m ≫
        (chainComplexMap (yonedaEquiv.symm y ▷ (Δ[c] : SSet.{w})) T).f (m + 1) =
      (chainComplexMap (yonedaEquiv.symm y ▷ (Δ[c] : SSet.{w})) T).f m ≫
        tripleProdConeChain p q c T m := by
  ext x
  rw [ιChainComplex_prodConeChain_assoc, ι_chainComplexMap_f, ι_chainComplexMap_f_assoc,
    ιChainComplex_tripleProdConeChain, yonedaEquiv_symm_whiskerRight_app_prodCone y h₁ h₂]

end Chain

/-- Let `y` be an `a`-simplex of `Δ[q] ⊗ Δ[r]` whose vertex `0` is `(0, 0)`.  Then the map
`Δ[p] ⊗ Δ[a] ⟶ Δ[p] ⊗ (Δ[q] ⊗ Δ[r])` given by `y` on the second factor sends the cone from
`(0, 0)` to the cone from `(0, (0, 0))`, which is the cone from `((0, 0), 0)` moved along the
associator. -/
lemma whiskerLeft_yonedaEquiv_symm_app_prodCone {p q r a m : ℕ}
    (y : ((Δ[q] : SSet.{w}) ⊗ Δ[r]) _⦋a⦌)
    (h₁ : y.1 0 = 0) (h₂ : y.2 0 = 0) (x : ((Δ[p] : SSet.{w}) ⊗ Δ[a]) _⦋m⦌) :
    ((Δ[p] : SSet.{w}) ◁ yonedaEquiv.symm y).app _ (prodCone x) =
      (α_ (Δ[p] : SSet.{w}) Δ[q] Δ[r]).hom.app _ (tripleProdCone
        ((α_ (Δ[p] : SSet.{w}) Δ[q] Δ[r]).inv.app _
          (((Δ[p] : SSet.{w}) ◁ yonedaEquiv.symm y).app _ x))) := by
  rw [tripleProdCone_def]
  exact Prod.ext rfl
    (Prod.ext (map_cone (objEquiv y.1) h₁ x.2) (map_cone (objEquiv y.2) h₂ x.2))

section Chain

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (T : C)

/-- The chain-level form of `SSet.stdSimplex.whiskerLeft_yonedaEquiv_symm_app_prodCone`. -/
@[reassoc]
lemma prodConeChain_chainComplexMap_whiskerLeft_yonedaEquiv_symm {p q r a : ℕ}
    (y : ((Δ[q] : SSet.{w}) ⊗ Δ[r]) _⦋a⦌) (h₁ : y.1 0 = 0) (h₂ : y.2 0 = 0) (m : ℕ) :
    prodConeChain p a T m ≫
        (chainComplexMap ((Δ[p] : SSet.{w}) ◁ yonedaEquiv.symm y) T).f (m + 1) =
      (chainComplexMap ((Δ[p] : SSet.{w}) ◁ yonedaEquiv.symm y) T).f m ≫
        (chainComplexMap (α_ (Δ[p] : SSet.{w}) Δ[q] Δ[r]).inv T).f m ≫
          tripleProdConeChain p q r T m ≫
            (chainComplexMap (α_ (Δ[p] : SSet.{w}) Δ[q] Δ[r]).hom T).f (m + 1) := by
  ext x
  rw [ιChainComplex_prodConeChain_assoc, ι_chainComplexMap_f, ι_chainComplexMap_f_assoc,
    ι_chainComplexMap_f_assoc, ιChainComplex_tripleProdConeChain_assoc, ι_chainComplexMap_f,
    whiskerLeft_yonedaEquiv_symm_app_prodCone y h₁ h₂]

end Chain

end stdSimplex
section TripleShuffleChain

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (T : C)

open stdSimplex

/-- The unique vertex of `(Δ[0] ⊗ Δ[0]) ⊗ Δ[0]`. -/
private def tripleVertex : (((Δ[0] : SSet.{w}) ⊗ Δ[0]) ⊗ Δ[0]) _⦋0⦌ :=
  ((yonedaEquiv (𝟙 _), yonedaEquiv (𝟙 _)), yonedaEquiv (𝟙 _))

private lemma eq_tripleVertex (x : (((Δ[0] : SSet.{w}) ⊗ Δ[0]) ⊗ Δ[0]) _⦋0⦌) :
    x = tripleVertex :=
  Prod.ext (Prod.ext (stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)
    (stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))
    (stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)

/-- **The triple shuffle chain** of `(Δ[p] ⊗ Δ[q]) ⊗ Δ[r]` with coefficients in `T`, a chain of
degree `n = p + q + r`.  It is defined by recursion on the first step of a monotone lattice path
from `(0, 0, 0)` to `(p, q, r)`, as Tau Ceti's `SSet.shuffleChain` is for two factors: the triple
shuffle chain of `(Δ[0] ⊗ Δ[0]) ⊗ Δ[0]` is its unique vertex
(`SSet.tripleShuffleChain_zero_zero_zero`), and otherwise it is the sum of three terms, each the
cone from `((0, 0), 0)` (`SSet.stdSimplex.tripleProdConeChain`) on a triple shuffle chain of one
dimension less, pushed along the zeroth face map in the first, second or third factor, with the
signs `1`, `(-1)^p` and `(-1)^(p + q)`; a term is absent when the corresponding index is zero. -/
def tripleShuffleChain : (p q r n : ℕ) → p + q + r = n →
    (T ⟶ ((((Δ[p] : SSet.{w}) ⊗ Δ[q]) ⊗ Δ[r]).chainComplex T).X n)
  | 0, 0, 0, 0, _ => (((Δ[0] : SSet.{w}) ⊗ Δ[0]) ⊗ Δ[0]).ιChainComplex tripleVertex
  | p + 1, 0, 0, n + 1, _ => tripleShuffleChain p 0 0 n (by omega) ≫
      (chainComplexMap ((stdSimplex.δ 0 ▷ (Δ[0] : SSet.{w})) ▷ (Δ[0] : SSet.{w})) T).f n ≫
        tripleProdConeChain (p + 1) 0 0 T n
  | 0, q + 1, 0, n + 1, _ => tripleShuffleChain 0 q 0 n (by omega) ≫
      (chainComplexMap (((Δ[0] : SSet.{w}) ◁ stdSimplex.δ 0) ▷ (Δ[0] : SSet.{w})) T).f n ≫
        tripleProdConeChain 0 (q + 1) 0 T n
  | 0, 0, r + 1, n + 1, _ => tripleShuffleChain 0 0 r n (by omega) ≫
      (chainComplexMap (((Δ[0] : SSet.{w}) ⊗ Δ[0]) ◁ stdSimplex.δ 0) T).f n ≫
        tripleProdConeChain 0 0 (r + 1) T n
  | p + 1, q + 1, 0, n + 1, _ =>
      tripleShuffleChain p (q + 1) 0 n (by omega) ≫
          (chainComplexMap ((stdSimplex.δ 0 ▷ (Δ[q + 1] : SSet.{w})) ▷ (Δ[0] : SSet.{w})) T).f n ≫
            tripleProdConeChain (p + 1) (q + 1) 0 T n +
        (-1 : ℤ) ^ (p + 1) • tripleShuffleChain (p + 1) q 0 n (by omega) ≫
          (chainComplexMap (((Δ[p + 1] : SSet.{w}) ◁ stdSimplex.δ 0) ▷ (Δ[0] : SSet.{w})) T).f
              n ≫
            tripleProdConeChain (p + 1) (q + 1) 0 T n
  | p + 1, 0, r + 1, n + 1, _ =>
      tripleShuffleChain p 0 (r + 1) n (by omega) ≫
          (chainComplexMap ((stdSimplex.δ 0 ▷ (Δ[0] : SSet.{w})) ▷ (Δ[r + 1] : SSet.{w})) T).f n ≫
            tripleProdConeChain (p + 1) 0 (r + 1) T n +
        (-1 : ℤ) ^ (p + 1) • tripleShuffleChain (p + 1) 0 r n (by omega) ≫
          (chainComplexMap (((Δ[p + 1] : SSet.{w}) ⊗ Δ[0]) ◁ stdSimplex.δ 0) T).f n ≫
            tripleProdConeChain (p + 1) 0 (r + 1) T n
  | 0, q + 1, r + 1, n + 1, _ =>
      tripleShuffleChain 0 q (r + 1) n (by omega) ≫
          (chainComplexMap (((Δ[0] : SSet.{w}) ◁ stdSimplex.δ 0) ▷ (Δ[r + 1] : SSet.{w})) T).f
              n ≫
            tripleProdConeChain 0 (q + 1) (r + 1) T n +
        (-1 : ℤ) ^ (q + 1) • tripleShuffleChain 0 (q + 1) r n (by omega) ≫
          (chainComplexMap (((Δ[0] : SSet.{w}) ⊗ Δ[q + 1]) ◁ stdSimplex.δ 0) T).f n ≫
            tripleProdConeChain 0 (q + 1) (r + 1) T n
  | p + 1, q + 1, r + 1, n + 1, _ =>
      tripleShuffleChain p (q + 1) (r + 1) n (by omega) ≫
          (chainComplexMap ((stdSimplex.δ 0 ▷ (Δ[q + 1] : SSet.{w})) ▷ (Δ[r + 1] : SSet.{w}))
              T).f n ≫
            tripleProdConeChain (p + 1) (q + 1) (r + 1) T n +
        (-1 : ℤ) ^ (p + 1) • tripleShuffleChain (p + 1) q (r + 1) n (by omega) ≫
          (chainComplexMap (((Δ[p + 1] : SSet.{w}) ◁ stdSimplex.δ 0) ▷ (Δ[r + 1] : SSet.{w}))
              T).f n ≫
            tripleProdConeChain (p + 1) (q + 1) (r + 1) T n +
        (-1 : ℤ) ^ (p + 1 + (q + 1)) • tripleShuffleChain (p + 1) (q + 1) r n (by omega) ≫
          (chainComplexMap (((Δ[p + 1] : SSet.{w}) ⊗ Δ[q + 1]) ◁ stdSimplex.δ 0) T).f n ≫
            tripleProdConeChain (p + 1) (q + 1) (r + 1) T n
  | 0, 0, 0, _ + 1, h | _ + 1, _, _, 0, h | 0, _ + 1, _, 0, h | 0, 0, _ + 1, 0, h =>
      absurd h (by omega)

variable {T} in
/-- The triple shuffle chain is natural in the coefficient object. -/
@[reassoc]
lemma tripleShuffleChain_chainComplexFunctor_map_app_f {T' : C} (u : T ⟶ T') :
    ∀ (p q r n : ℕ) (h : p + q + r = n), tripleShuffleChain T p q r n h ≫
        (((chainComplexFunctor C).map u).app (((Δ[p] : SSet.{w}) ⊗ Δ[q]) ⊗ Δ[r])).f n =
      u ≫ tripleShuffleChain T' p q r n h
  | 0, 0, 0, 0, _ => by
    rw [tripleShuffleChain, tripleShuffleChain, SSet.ιChainComplex_chainComplexFunctor_map_app_f]
  | p + 1, 0, 0, n + 1, _ => by
    simp only [tripleShuffleChain, Category.assoc,
      tripleProdConeChain_chainComplexFunctor_map_app_f,
      chainComplexMap_f_chainComplexFunctor_map_app_f_assoc,
      reassoc_of% (tripleShuffleChain_chainComplexFunctor_map_app_f u p 0 0 n (by omega))]
  | 0, q + 1, 0, n + 1, _ => by
    simp only [tripleShuffleChain, Category.assoc,
      tripleProdConeChain_chainComplexFunctor_map_app_f,
      chainComplexMap_f_chainComplexFunctor_map_app_f_assoc,
      reassoc_of% (tripleShuffleChain_chainComplexFunctor_map_app_f u 0 q 0 n (by omega))]
  | 0, 0, r + 1, n + 1, _ => by
    simp only [tripleShuffleChain, Category.assoc,
      tripleProdConeChain_chainComplexFunctor_map_app_f,
      chainComplexMap_f_chainComplexFunctor_map_app_f_assoc,
      reassoc_of% (tripleShuffleChain_chainComplexFunctor_map_app_f u 0 0 r n (by omega))]
  | p + 1, q + 1, 0, n + 1, _ => by
    simp only [tripleShuffleChain, Category.assoc, Preadditive.add_comp, Preadditive.zsmul_comp,
      Preadditive.comp_add, Preadditive.comp_zsmul,
      tripleProdConeChain_chainComplexFunctor_map_app_f,
      chainComplexMap_f_chainComplexFunctor_map_app_f_assoc,
      reassoc_of% (tripleShuffleChain_chainComplexFunctor_map_app_f u p (q + 1) 0 n (by omega)),
      reassoc_of% (tripleShuffleChain_chainComplexFunctor_map_app_f u (p + 1) q 0 n (by omega))]
  | p + 1, 0, r + 1, n + 1, _ => by
    simp only [tripleShuffleChain, Category.assoc, Preadditive.add_comp, Preadditive.zsmul_comp,
      Preadditive.comp_add, Preadditive.comp_zsmul,
      tripleProdConeChain_chainComplexFunctor_map_app_f,
      chainComplexMap_f_chainComplexFunctor_map_app_f_assoc,
      reassoc_of% (tripleShuffleChain_chainComplexFunctor_map_app_f u p 0 (r + 1) n (by omega)),
      reassoc_of% (tripleShuffleChain_chainComplexFunctor_map_app_f u (p + 1) 0 r n (by omega))]
  | 0, q + 1, r + 1, n + 1, _ => by
    simp only [tripleShuffleChain, Category.assoc, Preadditive.add_comp, Preadditive.zsmul_comp,
      Preadditive.comp_add, Preadditive.comp_zsmul,
      tripleProdConeChain_chainComplexFunctor_map_app_f,
      chainComplexMap_f_chainComplexFunctor_map_app_f_assoc,
      reassoc_of% (tripleShuffleChain_chainComplexFunctor_map_app_f u 0 q (r + 1) n (by omega)),
      reassoc_of% (tripleShuffleChain_chainComplexFunctor_map_app_f u 0 (q + 1) r n (by omega))]
  | p + 1, q + 1, r + 1, n + 1, _ => by
    simp only [tripleShuffleChain, Category.assoc, Preadditive.add_comp, Preadditive.zsmul_comp,
      Preadditive.comp_add, Preadditive.comp_zsmul,
      tripleProdConeChain_chainComplexFunctor_map_app_f,
      chainComplexMap_f_chainComplexFunctor_map_app_f_assoc,
      reassoc_of% (tripleShuffleChain_chainComplexFunctor_map_app_f u p (q + 1) (r + 1) n
        (by omega)),
      reassoc_of% (tripleShuffleChain_chainComplexFunctor_map_app_f u (p + 1) q (r + 1) n
        (by omega)),
      reassoc_of% (tripleShuffleChain_chainComplexFunctor_map_app_f u (p + 1) (q + 1) r n
        (by omega))]
  | 0, 0, 0, _ + 1, h | _ + 1, _, _, 0, h | 0, _ + 1, _, 0, h | 0, 0, _ + 1, 0, h =>
      absurd h (by omega)

/-- The triple shuffle chain of `(Δ[0] ⊗ Δ[0]) ⊗ Δ[0]` is its unique vertex. -/
lemma tripleShuffleChain_zero_zero_zero (h : 0 + 0 + 0 = 0)
    (x : (((Δ[0] : SSet.{w}) ⊗ Δ[0]) ⊗ Δ[0]) _⦋0⦌) :
    tripleShuffleChain T 0 0 0 0 h = (((Δ[0] : SSet.{w}) ⊗ Δ[0]) ⊗ Δ[0]).ιChainComplex x := by
  rw [tripleShuffleChain, eq_tripleVertex x]
/-- The triple shuffle chain of `(Δ[p + 1] ⊗ Δ[0]) ⊗ Δ[0]` is the cone on that of
`(Δ[p] ⊗ Δ[0]) ⊗ Δ[0]`, pushed along the zeroth face of `Δ[p + 1]`. -/
lemma tripleShuffleChain_succ_zero_zero (p n : ℕ) (h : p + 1 + 0 + 0 = n + 1) :
    tripleShuffleChain T (p + 1) 0 0 (n + 1) h = tripleShuffleChain T p 0 0 n (by omega) ≫
      (chainComplexMap ((stdSimplex.δ 0 ▷ (Δ[0] : SSet.{w})) ▷ (Δ[0] : SSet.{w})) T).f n ≫
        tripleProdConeChain (p + 1) 0 0 T n := by
  rw [tripleShuffleChain]

/-- The triple shuffle chain of `(Δ[0] ⊗ Δ[q + 1]) ⊗ Δ[0]` is the cone on that of
`(Δ[0] ⊗ Δ[q]) ⊗ Δ[0]`, pushed along the zeroth face of `Δ[q + 1]`. -/
lemma tripleShuffleChain_zero_succ_zero (q n : ℕ) (h : 0 + (q + 1) + 0 = n + 1) :
    tripleShuffleChain T 0 (q + 1) 0 (n + 1) h = tripleShuffleChain T 0 q 0 n (by omega) ≫
      (chainComplexMap (((Δ[0] : SSet.{w}) ◁ stdSimplex.δ 0) ▷ (Δ[0] : SSet.{w})) T).f n ≫
        tripleProdConeChain 0 (q + 1) 0 T n := by
  rw [tripleShuffleChain]

/-- The triple shuffle chain of `(Δ[0] ⊗ Δ[0]) ⊗ Δ[r + 1]` is the cone on that of
`(Δ[0] ⊗ Δ[0]) ⊗ Δ[r]`, pushed along the zeroth face of `Δ[r + 1]`. -/
lemma tripleShuffleChain_zero_zero_succ (r n : ℕ) (h : 0 + 0 + (r + 1) = n + 1) :
    tripleShuffleChain T 0 0 (r + 1) (n + 1) h = tripleShuffleChain T 0 0 r n (by omega) ≫
      (chainComplexMap (((Δ[0] : SSet.{w}) ⊗ Δ[0]) ◁ stdSimplex.δ 0) T).f n ≫
        tripleProdConeChain 0 0 (r + 1) T n := by
  rw [tripleShuffleChain]

/-- The triple shuffle chain of `(Δ[p + 1] ⊗ Δ[q + 1]) ⊗ Δ[0]`: the cones on the triple shuffle
chains of one dimension less in the first and in the second factor, with the sign
`(-1)^(p + 1)` on the second. -/
lemma tripleShuffleChain_succ_succ_zero (p q n : ℕ) (h : p + 1 + (q + 1) + 0 = n + 1) :
    tripleShuffleChain T (p + 1) (q + 1) 0 (n + 1) h =
      tripleShuffleChain T p (q + 1) 0 n (by omega) ≫
          (chainComplexMap ((stdSimplex.δ 0 ▷ (Δ[q + 1] : SSet.{w})) ▷ (Δ[0] : SSet.{w})) T).f n ≫
            tripleProdConeChain (p + 1) (q + 1) 0 T n +
        (-1 : ℤ) ^ (p + 1) • tripleShuffleChain T (p + 1) q 0 n (by omega) ≫
          (chainComplexMap (((Δ[p + 1] : SSet.{w}) ◁ stdSimplex.δ 0) ▷ (Δ[0] : SSet.{w})) T).f
              n ≫
            tripleProdConeChain (p + 1) (q + 1) 0 T n := by
  rw [tripleShuffleChain]

/-- The triple shuffle chain of `(Δ[p + 1] ⊗ Δ[0]) ⊗ Δ[r + 1]`: the cones on the triple shuffle
chains of one dimension less in the first and in the third factor, with the sign `(-1)^(p + 1)`
on the second. -/
lemma tripleShuffleChain_succ_zero_succ (p r n : ℕ) (h : p + 1 + 0 + (r + 1) = n + 1) :
    tripleShuffleChain T (p + 1) 0 (r + 1) (n + 1) h =
      tripleShuffleChain T p 0 (r + 1) n (by omega) ≫
          (chainComplexMap ((stdSimplex.δ 0 ▷ (Δ[0] : SSet.{w})) ▷ (Δ[r + 1] : SSet.{w})) T).f n ≫
            tripleProdConeChain (p + 1) 0 (r + 1) T n +
        (-1 : ℤ) ^ (p + 1) • tripleShuffleChain T (p + 1) 0 r n (by omega) ≫
          (chainComplexMap (((Δ[p + 1] : SSet.{w}) ⊗ Δ[0]) ◁ stdSimplex.δ 0) T).f n ≫
            tripleProdConeChain (p + 1) 0 (r + 1) T n := by
  rw [tripleShuffleChain]

/-- The triple shuffle chain of `(Δ[0] ⊗ Δ[q + 1]) ⊗ Δ[r + 1]`: the cones on the triple shuffle
chains of one dimension less in the second and in the third factor, with the sign `(-1)^(q + 1)`
on the second. -/
lemma tripleShuffleChain_zero_succ_succ (q r n : ℕ) (h : 0 + (q + 1) + (r + 1) = n + 1) :
    tripleShuffleChain T 0 (q + 1) (r + 1) (n + 1) h =
      tripleShuffleChain T 0 q (r + 1) n (by omega) ≫
          (chainComplexMap (((Δ[0] : SSet.{w}) ◁ stdSimplex.δ 0) ▷ (Δ[r + 1] : SSet.{w})) T).f
              n ≫
            tripleProdConeChain 0 (q + 1) (r + 1) T n +
        (-1 : ℤ) ^ (q + 1) • tripleShuffleChain T 0 (q + 1) r n (by omega) ≫
          (chainComplexMap (((Δ[0] : SSet.{w}) ⊗ Δ[q + 1]) ◁ stdSimplex.δ 0) T).f n ≫
            tripleProdConeChain 0 (q + 1) (r + 1) T n := by
  rw [tripleShuffleChain]

/-- The triple shuffle chain of `(Δ[p + 1] ⊗ Δ[q + 1]) ⊗ Δ[r + 1]`: the cones on the triple
shuffle chains of one dimension less in each of the three factors, with the signs `1`,
`(-1)^(p + 1)` and `(-1)^(p + 1 + (q + 1))`. -/
lemma tripleShuffleChain_succ_succ_succ (p q r n : ℕ) (h : p + 1 + (q + 1) + (r + 1) = n + 1) :
    tripleShuffleChain T (p + 1) (q + 1) (r + 1) (n + 1) h =
      tripleShuffleChain T p (q + 1) (r + 1) n (by omega) ≫
          (chainComplexMap ((stdSimplex.δ 0 ▷ (Δ[q + 1] : SSet.{w})) ▷ (Δ[r + 1] : SSet.{w}))
              T).f n ≫
            tripleProdConeChain (p + 1) (q + 1) (r + 1) T n +
        (-1 : ℤ) ^ (p + 1) • tripleShuffleChain T (p + 1) q (r + 1) n (by omega) ≫
          (chainComplexMap (((Δ[p + 1] : SSet.{w}) ◁ stdSimplex.δ 0) ▷ (Δ[r + 1] : SSet.{w}))
              T).f n ≫
            tripleProdConeChain (p + 1) (q + 1) (r + 1) T n +
        (-1 : ℤ) ^ (p + 1 + (q + 1)) • tripleShuffleChain T (p + 1) (q + 1) r n (by omega) ≫
          (chainComplexMap (((Δ[p + 1] : SSet.{w}) ⊗ Δ[q + 1]) ◁ stdSimplex.δ 0) T).f n ≫
            tripleProdConeChain (p + 1) (q + 1) (r + 1) T n := by
  rw [tripleShuffleChain]

end TripleShuffleChain

section Shuffle

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C]
  [∀ (X : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft X)]
  [∀ (X : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight X)]

open stdSimplex

/-- The shuffle map of `K` and `Δ[r]` on the chains of `K` of degree `m` and the top simplex of
`Δ[r]`.  Its value on a chain `c : A ⟶ (K.chainComplex R).X m` is `(c ▷ T) ≫ shuffleTop …`. -/
private def shuffleTop (K : SSet.{w}) (R T : C) (m r n : ℕ) (h : m + r = n) :
    (K.chainComplex R).X m ⊗ T ⟶ ((K ⊗ Δ[r]).chainComplex (R ⊗ T)).X n :=
  ((K.chainComplex R).X m ◁ (Δ[r] : SSet.{w}).ιChainComplex (yonedaEquiv (𝟙 _))) ≫
    ιTensorObj (K.chainComplex R) ((Δ[r] : SSet.{w}).chainComplex T) m r n h ≫
      (shuffle K Δ[r] R T).f n

@[reassoc]
private lemma chainComplexMap_whiskerRight_shuffleTop {K K' : SSet.{w}} (f : K ⟶ K') (R T : C)
    (m r n : ℕ) (h : m + r = n) :
    ((chainComplexMap f R).f m ▷ T) ≫ shuffleTop K' R T m r n h =
      shuffleTop K R T m r n h ≫ (chainComplexMap (f ▷ (Δ[r] : SSet.{w})) (R ⊗ T)).f n := by
  have := congrArg (fun φ ↦ ιTensorObj (K.chainComplex R) ((Δ[r] : SSet.{w}).chainComplex T)
    m r n h ≫ φ.f n) (shuffle_naturality R T f (𝟙 (Δ[r] : SSet.{w})))
  simp only [HomologicalComplex.comp_f, ι_whiskerRight_assoc, chainComplexMap_id,
    tensorHom_id] at this
  rw [shuffleTop, shuffleTop, Category.assoc, Category.assoc, ← this, whisker_exchange_assoc]

@[reassoc]
private lemma ιChainComplex_whiskerRight_shuffleTop {K : SSet.{w}} (R T : C) {m : ℕ} (x : K _⦋m⦌)
    (r n : ℕ) (h : m + r = n) :
    (K.ιChainComplex (R := R) x ▷ T) ≫ shuffleTop K R T m r n h =
      shuffleChain (R ⊗ T) m r n h ≫
        (chainComplexMap (yonedaEquiv.symm x ▷ (Δ[r] : SSet.{w})) (R ⊗ T)).f n := by
  rw [shuffleTop, ← tensorHom_def_assoc, ιChainComplex_tensorHom_ιChainComplex_shuffle_f,
    Equiv.symm_apply_apply, tensorHom_id]

/-- The shuffle map with the top simplex of `Δ[0]` commutes with the cones. -/
private lemma whiskerRight_shuffleTop_of_eq_prodConeChain_zero {p q : ℕ} {R T A : C} {m : ℕ}
    (c : A ⟶ (((Δ[p] : SSet.{w}) ⊗ Δ[q]).chainComplex R).X m)
    (d : A ⟶ (((Δ[p] : SSet.{w}) ⊗ Δ[q]).chainComplex R).X (m + 1))
    (hd : d = c ≫ prodConeChain p q R m) (h : m + 1 + 0 = m + 1) :
    (d ▷ T) ≫ shuffleTop _ R T (m + 1) 0 (m + 1) h =
      (c ▷ T) ≫ shuffleTop _ R T m 0 m (add_zero m) ≫ tripleProdConeChain p q 0 (R ⊗ T) m := by
  subst hd
  rw [comp_whiskerRight, Category.assoc]
  congr 1
  refine chainComplexX_whiskerRight_hom_ext fun x ↦ ?_
  rw [← comp_whiskerRight_assoc, ιChainComplex_prodConeChain,
    ιChainComplex_whiskerRight_shuffleTop, ιChainComplex_whiskerRight_shuffleTop_assoc,
    shuffleChain_succ_zero, Category.assoc, Category.assoc,
    prodConeChain_chainComplexMap_yonedaEquiv_symm_whiskerRight _ _ rfl rfl,
    chainComplexMap_f_comp_assoc,
    ← comp_whiskerRight, stdSimplex.δ_comp_yonedaEquiv_symm, δ_zero_prodCone]

/-- The shuffle map with the top simplex of `Δ[r + 1]` on a cone: the cone on the shuffle map
of the chain, plus `(-1)^(m + 1)` times the cone on the shuffle map with the top simplex of
`Δ[r]`, pushed along the zeroth face of `Δ[r + 1]`. -/
private lemma whiskerRight_shuffleTop_of_eq_prodConeChain_succ {p q : ℕ} {R T A : C} {m : ℕ}
    (c : A ⟶ (((Δ[p] : SSet.{w}) ⊗ Δ[q]).chainComplex R).X m)
    (d : A ⟶ (((Δ[p] : SSet.{w}) ⊗ Δ[q]).chainComplex R).X (m + 1))
    (hd : d = c ≫ prodConeChain p q R m) (r n : ℕ) (h : m + 1 + (r + 1) = n + 1) :
    (d ▷ T) ≫ shuffleTop _ R T (m + 1) (r + 1) (n + 1) h =
      (c ▷ T) ≫ shuffleTop _ R T m (r + 1) n (by omega) ≫
          tripleProdConeChain p q (r + 1) (R ⊗ T) n +
        (-1 : ℤ) ^ (m + 1) • (d ▷ T) ≫ shuffleTop _ R T (m + 1) r n (by omega) ≫
          (chainComplexMap (((Δ[p] : SSet.{w}) ⊗ Δ[q]) ◁ stdSimplex.δ 0) (R ⊗ T)).f n ≫
            tripleProdConeChain p q (r + 1) (R ⊗ T) n := by
  subst hd
  simp only [comp_whiskerRight, Category.assoc]
  rw [← Preadditive.comp_zsmul, ← Preadditive.comp_add]
  congr 1
  refine chainComplexX_whiskerRight_hom_ext fun x ↦ ?_
  rw [Preadditive.comp_add, Preadditive.comp_zsmul]
  simp only [← comp_whiskerRight_assoc, ιChainComplex_prodConeChain]
  simp only [ιChainComplex_whiskerRight_shuffleTop, ιChainComplex_whiskerRight_shuffleTop_assoc]
  rw [shuffleChain_succ_succ, Preadditive.add_comp, Preadditive.zsmul_comp]
  simp only [Category.assoc]
  rw [prodConeChain_chainComplexMap_yonedaEquiv_symm_whiskerRight _ _ rfl rfl]
  simp only [chainComplexMap_f_comp_assoc]
  rw [← comp_whiskerRight, stdSimplex.δ_comp_yonedaEquiv_symm, δ_zero_prodCone, whisker_exchange]

/-- The shuffle map of the unique vertex of `Δ[0] ⊗ Δ[0]` with the top simplex of `Δ[r]` is the
triple shuffle chain of `(Δ[0] ⊗ Δ[0]) ⊗ Δ[r]`. -/
private lemma shuffleChain_zero_zero_whiskerRight_shuffleTop {R T : C} (hm : 0 + 0 = 0) :
    ∀ (r n : ℕ) (h : 0 + r = n) (h' : 0 + 0 + r = n),
      (shuffleChain R 0 0 0 hm ▷ T) ≫ shuffleTop _ R T 0 r n h =
        tripleShuffleChain (R ⊗ T) 0 0 r n h'
  | 0, n, h, h' => by
    obtain rfl : n = 0 := by omega
    rw [shuffleChain_zero_zero _ _ (yonedaEquiv (𝟙 _), yonedaEquiv (𝟙 _)),
      ιChainComplex_whiskerRight_shuffleTop,
      shuffleChain_zero_zero _ _ (yonedaEquiv (𝟙 _), yonedaEquiv (𝟙 _)),
      ι_chainComplexMap_f, tripleShuffleChain_zero_zero_zero]
  | r + 1, n, h, h' => by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [shuffleChain_zero_zero _ _ (yonedaEquiv (𝟙 _), yonedaEquiv (𝟙 _)),
      ιChainComplex_whiskerRight_shuffleTop, shuffleChain_zero_succ, Category.assoc,
      Category.assoc,
      prodConeChain_chainComplexMap_yonedaEquiv_symm_whiskerRight _ _
        (Subsingleton.elim (α := Fin 1) _ _) (Subsingleton.elim (α := Fin 1) _ _),
      chainComplexMap_f_comp_assoc, whisker_exchange, ← chainComplexMap_f_comp_assoc,
      ← ιChainComplex_whiskerRight_shuffleTop_assoc R T _ r n (by omega),
      ← shuffleChain_zero_zero R hm,
      reassoc_of% (shuffleChain_zero_zero_whiskerRight_shuffleTop hm r n (by omega) (by omega)),
      tripleShuffleChain_zero_zero_succ]

/-- The shuffle map of the shuffle chain of `Δ[p] ⊗ Δ[q]` with the top simplex of `Δ[r]` is the
triple shuffle chain of `(Δ[p] ⊗ Δ[q]) ⊗ Δ[r]`. -/
private lemma shuffleChain_whiskerRight_shuffleTop {R T : C} :
    ∀ (p q m : ℕ) (hm : p + q = m) (r n : ℕ) (h : m + r = n) (h' : p + q + r = n),
      (shuffleChain R p q m hm ▷ T) ≫ shuffleTop _ R T m r n h =
        tripleShuffleChain (R ⊗ T) p q r n h'
  | 0, 0, 0, hm, r, n, h, h' => shuffleChain_zero_zero_whiskerRight_shuffleTop hm r n h h'
  | p + 1, 0, m + 1, hm, r, n, h, h' => by
    obtain rfl : p = m := by omega
    have hd := shuffleChain_succ_zero R p p hm
    rw [← Category.assoc] at hd
    cases r with
    | zero =>
      obtain rfl : n = p + 1 := by omega
      rw [whiskerRight_shuffleTop_of_eq_prodConeChain_zero _ _ hd, comp_whiskerRight_assoc,
        chainComplexMap_whiskerRight_shuffleTop_assoc,
        reassoc_of% (shuffleChain_whiskerRight_shuffleTop p 0 p (by omega) 0 p (by omega)
          (by omega)),
        tripleShuffleChain_succ_zero_zero]
    | succ r =>
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [whiskerRight_shuffleTop_of_eq_prodConeChain_succ _ _ hd, comp_whiskerRight_assoc,
        chainComplexMap_whiskerRight_shuffleTop_assoc,
        reassoc_of% (shuffleChain_whiskerRight_shuffleTop p 0 p (by omega) (r + 1) n (by omega)
          (by omega)),
        reassoc_of% (shuffleChain_whiskerRight_shuffleTop (p + 1) 0 (p + 1) hm r n (by omega)
          (by omega)),
        tripleShuffleChain_succ_zero_succ]
  | 0, q + 1, m + 1, hm, r, n, h, h' => by
    obtain rfl : q = m := by omega
    have hd := shuffleChain_zero_succ R q q hm
    rw [← Category.assoc] at hd
    cases r with
    | zero =>
      obtain rfl : n = q + 1 := by omega
      rw [whiskerRight_shuffleTop_of_eq_prodConeChain_zero _ _ hd, comp_whiskerRight_assoc,
        chainComplexMap_whiskerRight_shuffleTop_assoc,
        reassoc_of% (shuffleChain_whiskerRight_shuffleTop 0 q q (by omega) 0 q (by omega)
          (by omega)),
        tripleShuffleChain_zero_succ_zero]
    | succ r =>
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [whiskerRight_shuffleTop_of_eq_prodConeChain_succ _ _ hd, comp_whiskerRight_assoc,
        chainComplexMap_whiskerRight_shuffleTop_assoc,
        reassoc_of% (shuffleChain_whiskerRight_shuffleTop 0 q q (by omega) (r + 1) n (by omega)
          (by omega)),
        reassoc_of% (shuffleChain_whiskerRight_shuffleTop 0 (q + 1) (q + 1) hm r n (by omega)
          (by omega)),
        tripleShuffleChain_zero_succ_succ]
  | p + 1, q + 1, m + 1, hm, r, n, h, h' => by
    have hd := shuffleChain_succ_succ R p q m hm
    rw [← Category.assoc, ← Category.assoc, ← Preadditive.zsmul_comp,
      ← Preadditive.add_comp] at hd
    cases r with
    | zero =>
      obtain rfl : n = m + 1 := by omega
      rw [whiskerRight_shuffleTop_of_eq_prodConeChain_zero _ _ hd,
        MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, zsmul_whiskerRight,
        Preadditive.zsmul_comp, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
        chainComplexMap_whiskerRight_shuffleTop_assoc,
        chainComplexMap_whiskerRight_shuffleTop_assoc,
        reassoc_of% (shuffleChain_whiskerRight_shuffleTop p (q + 1) m (by omega) 0 m (by omega)
          (by omega)),
        reassoc_of% (shuffleChain_whiskerRight_shuffleTop (p + 1) q m (by omega) 0 m (by omega)
          (by omega)),
        tripleShuffleChain_succ_succ_zero]
    | succ r =>
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have hs : (-1 : ℤ) ^ (m + 1) = (-1 : ℤ) ^ (p + 1 + (q + 1)) := by rw [hm]
      rw [whiskerRight_shuffleTop_of_eq_prodConeChain_succ _ _ hd,
        MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, zsmul_whiskerRight,
        Preadditive.zsmul_comp, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
        chainComplexMap_whiskerRight_shuffleTop_assoc,
        chainComplexMap_whiskerRight_shuffleTop_assoc,
        reassoc_of% (shuffleChain_whiskerRight_shuffleTop p (q + 1) m (by omega) (r + 1) n
          (by omega) (by omega)),
        reassoc_of% (shuffleChain_whiskerRight_shuffleTop (p + 1) q m (by omega) (r + 1) n
          (by omega) (by omega)),
        reassoc_of% (shuffleChain_whiskerRight_shuffleTop (p + 1) (q + 1) (m + 1) hm r n
          (by omega) (by omega)),
        tripleShuffleChain_succ_succ_succ, hs]
  | 0, 0, _ + 1, hm, _, _, _, _ | _ + 1, _, 0, hm, _, _, _, _ | 0, _ + 1, 0, hm, _, _, _, _ =>
    absurd hm (by omega)
termination_by p q _ _ r => p + q + r

/-- **The first iterated shuffle map on the models.**  Shuffling the first two factors, then the
result with the third, sends the summand of the triple of top simplices of `Δ[p]`, `Δ[q]` and
`Δ[r]` to the triple shuffle chain of `(Δ[p] ⊗ Δ[q]) ⊗ Δ[r]`. -/
theorem ιTripleTensorChainComplex_shuffle_whiskerRight_comp_shuffle_f (R S T : C)
    (p q r n : ℕ) (h : p + q + r = n) :
    ιTripleTensorChainComplex (yonedaEquiv (𝟙 (Δ[p] : SSet.{w})))
        (yonedaEquiv (𝟙 (Δ[q] : SSet.{w}))) (yonedaEquiv (𝟙 (Δ[r] : SSet.{w}))) n h ≫
      ((shuffle Δ[p] Δ[q] R S ▷ (Δ[r] : SSet.{w}).chainComplex T) ≫
        shuffle ((Δ[p] : SSet.{w}) ⊗ Δ[q]) Δ[r] (R ⊗ S) T).f n =
      tripleShuffleChain ((R ⊗ S) ⊗ T) p q r n h := by
  rw [← shuffleChain_whiskerRight_shuffleTop (R := R ⊗ S) p q (p + q) rfl r n h h, shuffleTop,
    ← tensorHom_def_assoc, ιTripleTensorChainComplex_def, HomologicalComplex.comp_f]
  simp only [Category.assoc, ι_whiskerRight_assoc]
  rw [← comp_whiskerRight_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    ← Category.assoc, ιChainComplex_tensorHom_ιChainComplex_shuffle_f]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, id_tensorHom_id, chainComplexMap_id, id_f,
    Category.comp_id, Category.assoc]

/-- The shuffle map of `Δ[p]` and `K` on the top simplex of `Δ[p]` and the chains of `K` of degree
`m`.  Its value on a chain `c : A ⟶ (K.chainComplex S).X m` is `(R ◁ c) ≫ topShuffle …`. -/
private def topShuffle (K : SSet.{w}) (R S : C) (p m n : ℕ) (h : p + m = n) :
    R ⊗ (K.chainComplex S).X m ⟶ (((Δ[p] : SSet.{w}) ⊗ K).chainComplex (R ⊗ S)).X n :=
  ((Δ[p] : SSet.{w}).ιChainComplex (yonedaEquiv (𝟙 _)) ▷ (K.chainComplex S).X m) ≫
    ιTensorObj ((Δ[p] : SSet.{w}).chainComplex R) (K.chainComplex S) p m n h ≫
      (shuffle Δ[p] K R S).f n

@[reassoc]
private lemma whiskerLeft_chainComplexMap_topShuffle {K K' : SSet.{w}} (f : K ⟶ K') (R S : C)
    (p m n : ℕ) (h : p + m = n) :
    (R ◁ (chainComplexMap f S).f m) ≫ topShuffle K' R S p m n h =
      topShuffle K R S p m n h ≫ (chainComplexMap ((Δ[p] : SSet.{w}) ◁ f) (R ⊗ S)).f n := by
  have := congrArg (fun φ ↦ ιTensorObj ((Δ[p] : SSet.{w}).chainComplex R) (K.chainComplex S)
    p m n h ≫ φ.f n) (shuffle_naturality R S (𝟙 (Δ[p] : SSet.{w})) f)
  simp only [HomologicalComplex.comp_f, chainComplexMap_id, id_tensorHom,
    ι_whiskerLeft_assoc] at this
  rw [topShuffle, topShuffle, Category.assoc, Category.assoc, ← this, whisker_exchange_assoc]

@[reassoc]
private lemma whiskerLeft_ιChainComplex_topShuffle {K : SSet.{w}} (R S : C) {m : ℕ} (y : K _⦋m⦌)
    (p n : ℕ) (h : p + m = n) :
    (R ◁ K.ιChainComplex (R := S) y) ≫ topShuffle K R S p m n h =
      shuffleChain (R ⊗ S) p m n h ≫
        (chainComplexMap ((Δ[p] : SSet.{w}) ◁ yonedaEquiv.symm y) (R ⊗ S)).f n := by
  rw [topShuffle, whisker_exchange_assoc, ← tensorHom_def_assoc,
    ιChainComplex_tensorHom_ιChainComplex_shuffle_f, Equiv.symm_apply_apply, id_tensorHom]

/-- The shuffle map with the top simplex of `Δ[0]` commutes with the cones, up to the
associator. -/
private lemma whiskerLeft_topShuffle_of_eq_prodConeChain_zero {q r : ℕ} {R S A : C} {m : ℕ}
    (c : A ⟶ (((Δ[q] : SSet.{w}) ⊗ Δ[r]).chainComplex S).X m)
    (d : A ⟶ (((Δ[q] : SSet.{w}) ⊗ Δ[r]).chainComplex S).X (m + 1))
    (hd : d = c ≫ prodConeChain q r S m) (h : 0 + (m + 1) = m + 1) :
    (R ◁ d) ≫ topShuffle _ R S 0 (m + 1) (m + 1) h =
      (R ◁ c) ≫ topShuffle _ R S 0 m m (zero_add m) ≫
        (chainComplexMap (α_ (Δ[0] : SSet.{w}) Δ[q] Δ[r]).inv (R ⊗ S)).f m ≫
          tripleProdConeChain 0 q r (R ⊗ S) m ≫
            (chainComplexMap (α_ (Δ[0] : SSet.{w}) Δ[q] Δ[r]).hom (R ⊗ S)).f (m + 1) := by
  subst hd
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  congr 1
  refine chainComplexX_whiskerLeft_hom_ext fun x ↦ ?_
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ιChainComplex_prodConeChain,
    whiskerLeft_ιChainComplex_topShuffle, whiskerLeft_ιChainComplex_topShuffle_assoc,
    shuffleChain_zero_succ, Category.assoc, Category.assoc,
    prodConeChain_chainComplexMap_whiskerLeft_yonedaEquiv_symm _ _ rfl rfl,
    chainComplexMap_f_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
    stdSimplex.δ_comp_yonedaEquiv_symm, δ_zero_prodCone]

/-- The shuffle map with the top simplex of `Δ[p + 1]` on a cone: the cone on the shuffle map
with the top simplex of `Δ[p]`, pushed along the zeroth face of `Δ[p + 1]`, plus `(-1)^(p + 1)`
times the cone on the shuffle map of the chain, all up to the associator. -/
private lemma whiskerLeft_topShuffle_of_eq_prodConeChain_succ {q r : ℕ} {R S A : C} {m : ℕ}
    (c : A ⟶ (((Δ[q] : SSet.{w}) ⊗ Δ[r]).chainComplex S).X m)
    (d : A ⟶ (((Δ[q] : SSet.{w}) ⊗ Δ[r]).chainComplex S).X (m + 1))
    (hd : d = c ≫ prodConeChain q r S m) (p n : ℕ) (h : p + 1 + (m + 1) = n + 1) :
    (R ◁ d) ≫ topShuffle _ R S (p + 1) (m + 1) (n + 1) h =
      (R ◁ d) ≫ topShuffle _ R S p (m + 1) n (by omega) ≫
          (chainComplexMap (stdSimplex.δ 0 ▷ ((Δ[q] : SSet.{w}) ⊗ Δ[r])) (R ⊗ S)).f n ≫
            (chainComplexMap (α_ (Δ[p + 1] : SSet.{w}) Δ[q] Δ[r]).inv (R ⊗ S)).f n ≫
              tripleProdConeChain (p + 1) q r (R ⊗ S) n ≫
                (chainComplexMap (α_ (Δ[p + 1] : SSet.{w}) Δ[q] Δ[r]).hom (R ⊗ S)).f (n + 1) +
        (-1 : ℤ) ^ (p + 1) • (R ◁ c) ≫ topShuffle _ R S (p + 1) m n (by omega) ≫
            (chainComplexMap (α_ (Δ[p + 1] : SSet.{w}) Δ[q] Δ[r]).inv (R ⊗ S)).f n ≫
              tripleProdConeChain (p + 1) q r (R ⊗ S) n ≫
                (chainComplexMap (α_ (Δ[p + 1] : SSet.{w}) Δ[q] Δ[r]).hom (R ⊗ S)).f (n + 1) := by
  subst hd
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← Preadditive.comp_zsmul, ← Preadditive.comp_add]
  congr 1
  refine chainComplexX_whiskerLeft_hom_ext fun x ↦ ?_
  rw [Preadditive.comp_add, Preadditive.comp_zsmul]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ιChainComplex_prodConeChain]
  simp only [whiskerLeft_ιChainComplex_topShuffle, whiskerLeft_ιChainComplex_topShuffle_assoc]
  rw [shuffleChain_succ_succ, Preadditive.add_comp, Preadditive.zsmul_comp]
  simp only [Category.assoc]
  rw [prodConeChain_chainComplexMap_whiskerLeft_yonedaEquiv_symm _ _ rfl rfl]
  simp only [chainComplexMap_f_comp_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
    δ_zero_prodCone, whisker_exchange_assoc]

/-- The shuffle map of the top simplex of `Δ[p]` with the unique vertex of `Δ[0] ⊗ Δ[0]` is the
triple shuffle chain of `(Δ[p] ⊗ Δ[0]) ⊗ Δ[0]`, moved along the associator. -/
private lemma whiskerLeft_shuffleChain_zero_zero_topShuffle {R S : C} (hm : 0 + 0 = 0) :
    ∀ (p n : ℕ) (h : p + 0 = n) (h' : p + 0 + 0 = n),
      (R ◁ shuffleChain S 0 0 0 hm) ≫ topShuffle _ R S p 0 n h =
        tripleShuffleChain (R ⊗ S) p 0 0 n h' ≫
          (chainComplexMap (α_ (Δ[p] : SSet.{w}) Δ[0] Δ[0]).hom (R ⊗ S)).f n
  | 0, n, h, h' => by
    obtain rfl : n = 0 := by omega
    rw [shuffleChain_zero_zero _ _ (yonedaEquiv (𝟙 _), yonedaEquiv (𝟙 _)),
      whiskerLeft_ιChainComplex_topShuffle,
      shuffleChain_zero_zero _ _ (yonedaEquiv (𝟙 _), yonedaEquiv (𝟙 _)),
      ι_chainComplexMap_f, tripleShuffleChain_zero_zero_zero _ _
        ((yonedaEquiv (𝟙 _), yonedaEquiv (𝟙 _)), yonedaEquiv (𝟙 _)), ι_chainComplexMap_f]
    -- both vertices are the triple of the unique vertices of `Δ[0]`, by definition
    congr 1
  | p + 1, n, h, h' => by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [shuffleChain_zero_zero _ _ (yonedaEquiv (𝟙 _), yonedaEquiv (𝟙 _)),
      whiskerLeft_ιChainComplex_topShuffle, shuffleChain_succ_zero, Category.assoc,
      Category.assoc,
      prodConeChain_chainComplexMap_whiskerLeft_yonedaEquiv_symm _ _
        (Subsingleton.elim (α := Fin 1) _ _) (Subsingleton.elim (α := Fin 1) _ _),
      chainComplexMap_f_comp_assoc, ← whisker_exchange, ← chainComplexMap_f_comp_assoc,
      ← whiskerLeft_ιChainComplex_topShuffle_assoc R S _ p n (by omega),
      ← shuffleChain_zero_zero S hm,
      reassoc_of% (whiskerLeft_shuffleChain_zero_zero_topShuffle hm p n (by omega) (by omega)),
      chainComplexMap_conj_f_assoc _ _ _ (associator_naturality_left _ _ _),
      tripleShuffleChain_succ_zero_zero, Category.assoc, Category.assoc]

/-- The shuffle map of the top simplex of `Δ[p]` with the shuffle chain of `Δ[q] ⊗ Δ[r]` is the
triple shuffle chain of `(Δ[p] ⊗ Δ[q]) ⊗ Δ[r]`, moved along the associator. -/
private lemma whiskerLeft_shuffleChain_topShuffle {R S : C} :
    ∀ (q r m : ℕ) (hm : q + r = m) (p n : ℕ) (h : p + m = n) (h' : p + q + r = n),
      (R ◁ shuffleChain S q r m hm) ≫ topShuffle _ R S p m n h =
        tripleShuffleChain (R ⊗ S) p q r n h' ≫
          (chainComplexMap (α_ (Δ[p] : SSet.{w}) Δ[q] Δ[r]).hom (R ⊗ S)).f n
  | 0, 0, 0, hm, p, n, h, h' => whiskerLeft_shuffleChain_zero_zero_topShuffle hm p n h h'
  | q + 1, 0, m + 1, hm, p, n, h, h' => by
    obtain rfl : q = m := by omega
    have hd := shuffleChain_succ_zero S q q hm
    rw [← Category.assoc] at hd
    cases p with
    | zero =>
      obtain rfl : n = q + 1 := by omega
      rw [whiskerLeft_topShuffle_of_eq_prodConeChain_zero _ _ hd,
        MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_chainComplexMap_topShuffle_assoc,
        reassoc_of% (whiskerLeft_shuffleChain_topShuffle q 0 q (by omega) 0 q (by omega)
          (by omega)),
        tripleShuffleChain_zero_succ_zero]
      simp only [Category.assoc,
        chainComplexMap_conj_f_assoc _ _ _ (associator_naturality_middle _ _ _)]
    | succ p =>
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [whiskerLeft_topShuffle_of_eq_prodConeChain_succ _ _ hd,
        MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_chainComplexMap_topShuffle_assoc,
        reassoc_of% (whiskerLeft_shuffleChain_topShuffle (q + 1) 0 (q + 1) hm p n (by omega)
          (by omega)),
        reassoc_of% (whiskerLeft_shuffleChain_topShuffle q 0 q (by omega) (p + 1) n (by omega)
          (by omega)),
        tripleShuffleChain_succ_succ_zero]
      simp only [Preadditive.add_comp, Preadditive.zsmul_comp, Category.assoc,
        chainComplexMap_conj_f_assoc _ _ _ (associator_naturality_left _ _ _),
        chainComplexMap_conj_f_assoc _ _ _ (associator_naturality_middle _ _ _)]
  | 0, r + 1, m + 1, hm, p, n, h, h' => by
    obtain rfl : r = m := by omega
    have hd := shuffleChain_zero_succ S r r hm
    rw [← Category.assoc] at hd
    cases p with
    | zero =>
      obtain rfl : n = r + 1 := by omega
      rw [whiskerLeft_topShuffle_of_eq_prodConeChain_zero _ _ hd,
        MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_chainComplexMap_topShuffle_assoc,
        reassoc_of% (whiskerLeft_shuffleChain_topShuffle 0 r r (by omega) 0 r (by omega)
          (by omega)),
        tripleShuffleChain_zero_zero_succ]
      simp only [Category.assoc,
        chainComplexMap_conj_f_assoc _ _ _ (associator_naturality_right _ _ _)]
    | succ p =>
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [whiskerLeft_topShuffle_of_eq_prodConeChain_succ _ _ hd,
        MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_chainComplexMap_topShuffle_assoc,
        reassoc_of% (whiskerLeft_shuffleChain_topShuffle 0 (r + 1) (r + 1) hm p n (by omega)
          (by omega)),
        reassoc_of% (whiskerLeft_shuffleChain_topShuffle 0 r r (by omega) (p + 1) n (by omega)
          (by omega)),
        tripleShuffleChain_succ_zero_succ]
      simp only [Preadditive.add_comp, Preadditive.zsmul_comp, Category.assoc,
        chainComplexMap_conj_f_assoc _ _ _ (associator_naturality_left _ _ _),
        chainComplexMap_conj_f_assoc _ _ _ (associator_naturality_right _ _ _)]
  | q + 1, r + 1, m + 1, hm, p, n, h, h' => by
    have hd := shuffleChain_succ_succ S q r m hm
    rw [← Category.assoc, ← Category.assoc, ← Preadditive.zsmul_comp,
      ← Preadditive.add_comp] at hd
    cases p with
    | zero =>
      obtain rfl : n = m + 1 := by omega
      rw [whiskerLeft_topShuffle_of_eq_prodConeChain_zero _ _ hd,
        MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, whiskerLeft_zsmul,
        Preadditive.zsmul_comp, MonoidalCategory.whiskerLeft_comp_assoc,
        MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_chainComplexMap_topShuffle_assoc,
        whiskerLeft_chainComplexMap_topShuffle_assoc,
        reassoc_of% (whiskerLeft_shuffleChain_topShuffle q (r + 1) m (by omega) 0 m (by omega)
          (by omega)),
        reassoc_of% (whiskerLeft_shuffleChain_topShuffle (q + 1) r m (by omega) 0 m (by omega)
          (by omega)),
        tripleShuffleChain_zero_succ_succ]
      simp only [Preadditive.add_comp, Preadditive.zsmul_comp, Category.assoc,
        chainComplexMap_conj_f_assoc _ _ _ (associator_naturality_middle _ _ _),
        chainComplexMap_conj_f_assoc _ _ _ (associator_naturality_right _ _ _)]
    | succ p =>
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [whiskerLeft_topShuffle_of_eq_prodConeChain_succ _ _ hd,
        MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, whiskerLeft_zsmul,
        Preadditive.zsmul_comp, MonoidalCategory.whiskerLeft_comp_assoc,
        MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_chainComplexMap_topShuffle_assoc,
        whiskerLeft_chainComplexMap_topShuffle_assoc,
        reassoc_of% (whiskerLeft_shuffleChain_topShuffle (q + 1) (r + 1) (m + 1) hm p n
          (by omega) (by omega)),
        reassoc_of% (whiskerLeft_shuffleChain_topShuffle q (r + 1) m (by omega) (p + 1) n
          (by omega) (by omega)),
        reassoc_of% (whiskerLeft_shuffleChain_topShuffle (q + 1) r m (by omega) (p + 1) n
          (by omega) (by omega)),
        tripleShuffleChain_succ_succ_succ, pow_add (-1 : ℤ) (p + 1) (q + 1), mul_smul]
      simp only [Preadditive.add_comp, Preadditive.zsmul_comp, Category.assoc, smul_add, add_assoc,
        chainComplexMap_conj_f_assoc _ _ _ (associator_naturality_left _ _ _),
        chainComplexMap_conj_f_assoc _ _ _ (associator_naturality_middle _ _ _),
        chainComplexMap_conj_f_assoc _ _ _ (associator_naturality_right _ _ _)]
  | 0, 0, _ + 1, hm, _, _, _, _ | _ + 1, _, 0, hm, _, _, _, _ | 0, _ + 1, 0, hm, _, _, _, _ =>
    absurd hm (by omega)
termination_by q r _ _ p => p + q + r

/-- **The second iterated shuffle map on the models.**  The associator of chain complexes,
followed by shuffling the last two factors and then the first factor with the result, sends the
summand of the triple of top simplices of `Δ[p]`, `Δ[q]` and `Δ[r]` to the triple shuffle chain of
`(Δ[p] ⊗ Δ[q]) ⊗ Δ[r]`, through the coefficient associator and moved along the associator of the
simplicial sets. -/
theorem ιTripleTensorChainComplex_associator_whiskerLeft_shuffle_comp_shuffle_f (R S T : C)
    (p q r n : ℕ) (h : p + q + r = n) :
    ιTripleTensorChainComplex (yonedaEquiv (𝟙 (Δ[p] : SSet.{w})))
        (yonedaEquiv (𝟙 (Δ[q] : SSet.{w}))) (yonedaEquiv (𝟙 (Δ[r] : SSet.{w}))) n h ≫
      ((α_ _ _ _).hom ≫ ((Δ[p] : SSet.{w}).chainComplex R ◁ shuffle Δ[q] Δ[r] S T) ≫
        shuffle (Δ[p] : SSet.{w}) ((Δ[q] : SSet.{w}) ⊗ Δ[r]) R (S ⊗ T)).f n =
      (α_ R S T).hom ≫ tripleShuffleChain (R ⊗ (S ⊗ T)) p q r n h ≫
        (chainComplexMap (α_ (Δ[p] : SSet.{w}) Δ[q] Δ[r]).hom (R ⊗ (S ⊗ T))).f n := by
  rw [← whiskerLeft_shuffleChain_topShuffle (R := R) (S := S ⊗ T) q r (q + r) rfl p n (by omega) h,
    ιTripleTensorChainComplex_def, HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  simp only [Category.assoc]
  rw [ι_ι_associator_hom_assoc _ _ _ p q r (p + q) (q + r) n rfl rfl h (by omega),
    associator_naturality_assoc, ι_whiskerLeft_assoc, tensorHom_comp_whiskerLeft_assoc,
    tensorHom_comp_whiskerLeft_assoc, Category.assoc,
    ιChainComplex_tensorHom_ιChainComplex_shuffle_f, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, id_tensorHom_id, chainComplexMap_id, id_f, Category.comp_id, topShuffle,
    whisker_exchange_assoc, ← tensorHom_def_assoc]

end Shuffle

end SSet

end
