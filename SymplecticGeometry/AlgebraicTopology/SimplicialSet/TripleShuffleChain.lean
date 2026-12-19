/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.TripleAcyclicModels
public import TauCeti.AlgebraicTopology.SimplicialSet.Shuffle
import all TauCeti.AlgebraicTopology.SimplicialSet.Shuffle

/-!
# The triple shuffle chain

DOC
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
lemma whiskerRight_app_prodCone {p q a c m : ℕ} (y : ((Δ[p] : SSet.{w}) ⊗ Δ[q]) _⦋a⦌)
    (h₁ : y.1 0 = 0) (h₂ : y.2 0 = 0) (x : ((Δ[a] : SSet.{w}) ⊗ Δ[c]) _⦋m⦌) :
    (yonedaEquiv.symm y ▷ (Δ[c] : SSet.{w})).app _ (prodCone x) =
      tripleProdCone ((yonedaEquiv.symm y ▷ (Δ[c] : SSet.{w})).app _ x) := by
  rw [tripleProdCone_def]
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · ext j
    cases j using Fin.cases with
    | zero => exact congrArg Fin.val h₁
    | succ j => rfl
  · ext j
    cases j using Fin.cases with
    | zero => exact congrArg Fin.val h₂
    | succ j => rfl

section Chain

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (T : C)

/-- The chain-level form of `SSet.stdSimplex.whiskerRight_app_prodCone`. -/
@[reassoc]
lemma prodConeChain_chainComplexMap_whiskerRight {p q a c : ℕ}
    (y : ((Δ[p] : SSet.{w}) ⊗ Δ[q]) _⦋a⦌) (h₁ : y.1 0 = 0) (h₂ : y.2 0 = 0) (m : ℕ) :
    prodConeChain a c T m ≫
        (chainComplexMap (yonedaEquiv.symm y ▷ (Δ[c] : SSet.{w})) T).f (m + 1) =
      (chainComplexMap (yonedaEquiv.symm y ▷ (Δ[c] : SSet.{w})) T).f m ≫
        tripleProdConeChain p q c T m := by
  ext x
  rw [ιChainComplex_prodConeChain_assoc, ι_chainComplexMap_f, ι_chainComplexMap_f_assoc,
    ιChainComplex_tripleProdConeChain, whiskerRight_app_prodCone y h₁ h₂]

variable {T} in
/-- The cone on the simplicial chains of `(Δ[a] ⊗ Δ[b]) ⊗ Δ[c]` is natural in the coefficient
object. -/
@[reassoc]
lemma tripleProdConeChain_chainComplexFunctor_map_app_f (a b c : ℕ) {T' : C} (u : T ⟶ T')
    (m : ℕ) :
    tripleProdConeChain a b c T m ≫
        (((chainComplexFunctor C).map u).app (((Δ[a] : SSet.{w}) ⊗ Δ[b]) ⊗ Δ[c])).f (m + 1) =
      (((chainComplexFunctor C).map u).app (((Δ[a] : SSet.{w}) ⊗ Δ[b]) ⊗ Δ[c])).f m ≫
        tripleProdConeChain a b c T' m := by
  ext x
  rw [ιChainComplex_tripleProdConeChain_assoc, SSet.ιChainComplex_chainComplexFunctor_map_app_f,
    SSet.ιChainComplex_chainComplexFunctor_map_app_f_assoc, ιChainComplex_tripleProdConeChain]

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

/-- The top simplex of the model `Δ[r]`. -/
private abbrev topSimplex (r : ℕ) : (Δ[r] : SSet.{w}) _⦋r⦌ := yonedaEquiv (𝟙 _)

/-- The shuffle map of `K` and `Δ[r]` applied to a chain `c` of `K` of degree `m` and the top
simplex of `Δ[r]`. -/
private def shuffleTop {K : SSet.{w}} {R T A : C} {m : ℕ} (c : A ⟶ (K.chainComplex R).X m)
    (r n : ℕ) (h : m + r = n) : A ⊗ T ⟶ ((K ⊗ Δ[r]).chainComplex (R ⊗ T)).X n :=
  (c ⊗ₘ (Δ[r] : SSet.{w}).ιChainComplex (topSimplex r)) ≫
    ιTensorObj (K.chainComplex R) ((Δ[r] : SSet.{w}).chainComplex T) m r n h ≫
      (shuffle K Δ[r] R T).f n

private lemma shuffleTop_comp {K : SSet.{w}} {R T A A' : C} {m : ℕ} (a : A' ⟶ A)
    (c : A ⟶ (K.chainComplex R).X m) (r n : ℕ) (h : m + r = n) :
    shuffleTop (T := T) (a ≫ c) r n h = (a ▷ T) ≫ shuffleTop c r n h := by
  rw [shuffleTop, shuffleTop, ← Category.assoc, ← Category.assoc, ← Category.assoc,
    ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]

private lemma shuffleTop_add {K : SSet.{w}} {R T A : C} {m : ℕ}
    (c c' : A ⟶ (K.chainComplex R).X m) (r n : ℕ) (h : m + r = n) :
    shuffleTop (T := T) (c + c') r n h = shuffleTop c r n h + shuffleTop c' r n h := by
  rw [shuffleTop, shuffleTop, shuffleTop, MonoidalPreadditive.add_tensor, Preadditive.add_comp]

private lemma shuffleTop_zsmul {K : SSet.{w}} {R T A : C} {m : ℕ} (k : ℤ)
    (c : A ⟶ (K.chainComplex R).X m) (r n : ℕ) (h : m + r = n) :
    shuffleTop (T := T) (k • c) r n h = k • shuffleTop c r n h := by
  rw [shuffleTop, shuffleTop, zsmul_tensorHom, Preadditive.zsmul_comp]

private lemma shuffleTop_chainComplexMap {K K' : SSet.{w}} {R T A : C} {m : ℕ}
    (c : A ⟶ (K.chainComplex R).X m) (f : K ⟶ K') (r n : ℕ) (h : m + r = n) :
    shuffleTop (T := T) (c ≫ (chainComplexMap f R).f m) r n h =
      shuffleTop c r n h ≫ (chainComplexMap (f ▷ (Δ[r] : SSet.{w})) (R ⊗ T)).f n := by
  have := congrArg (fun φ ↦ ιTensorObj (K.chainComplex R) ((Δ[r] : SSet.{w}).chainComplex T)
    m r n h ≫ φ.f n) (shuffle_naturality R T f (𝟙 (Δ[r] : SSet.{w})))
  simp only [HomologicalComplex.comp_f, ι_whiskerRight_assoc, chainComplexMap_id,
    tensorHom_id] at this
  rw [shuffleTop, shuffleTop, Category.assoc, Category.assoc, ← this, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.comp_id]

private lemma shuffleTop_ιChainComplex {K : SSet.{w}} {R T : C} {m : ℕ} (x : K _⦋m⦌)
    (r n : ℕ) (h : m + r = n) :
    shuffleTop (T := T) (K.ιChainComplex (R := R) x) r n h =
      shuffleChain (R ⊗ T) m r n h ≫
        (chainComplexMap (yonedaEquiv.symm x ▷ (Δ[r] : SSet.{w})) (R ⊗ T)).f n := by
  rw [shuffleTop, ιChainComplex_tensorHom_ιChainComplex_shuffle_f, Equiv.symm_apply_apply,
    tensorHom_id]

end Shuffle

end SSet

end
