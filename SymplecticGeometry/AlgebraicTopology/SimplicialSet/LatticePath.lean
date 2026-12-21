/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Shuffle
import all TauCeti.AlgebraicTopology.SimplicialSet.Shuffle
public import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.Staircase.Basic
import SymplecticGeometry.AlgebraicTopology.SimplicialSet.StdSimplex
import SymplecticGeometry.Data.Fin.Finset

/-!
# The shuffle chain as a signed sum of lattice paths

Tau Ceti defines the shuffle chain `SSet.shuffleChain T p q n h` of `Δ[p] ⊗ Δ[q]` by recursion on
the first step of a lattice path from `(0, 0)` to `(p, q)`. This file unwinds the recursion.

A set `c : Finset (Fin n)` of `p` positions, with `p + q = n`, is a `(p, q)`-shuffle: the steps
of a lattice path that go in the first factor. After `k` steps the path stands at
`(staircaseFst c k, staircaseSnd c k)`, in the notation of
`IntervalDiagram/Staircase/Basic.lean`, and these two monotone maps `Fin (n + 1) → Fin (p + 1)`
and `Fin (n + 1) → Fin (q + 1)` are the components of an `n`-simplex
`SSet.stdSimplex.latticePath c hc h` of `Δ[p] ⊗ Δ[q]`. The main result,
`SSet.shuffleChain_eq_sum`, says that the shuffle chain is the sum over all `(p, q)`-shuffles `c`
of these simplices, each with the sign of Tau Ceti's shuffle permutation `c.shufflePerm`.

The proof is an induction along the recursion of the shuffle chain. The cone from `(0, 0)` on a
lattice path pushed along `δ 0` in the first factor is the lattice path with one more first step
in that factor (`SSet.stdSimplex.prodCone_whiskerRight_latticePath`), and likewise for the second
factor (`SSet.stdSimplex.prodCone_whiskerLeft_latticePath`). The shuffles of `n + 1` positions
split by whether their first step goes in the first factor, and the signs of the two parts come
from `TauCeti.IntervalDiagram.sign_shufflePerm_insert_map_succAboveEmb_eq_staircaseSnd` and
`TauCeti.IntervalDiagram.sign_shufflePerm_map_succAboveEmb_eq_staircaseFst`: a first step in the
second factor passes the `p` steps in the first factor, which gives the sign `(-1) ^ p` of the
recursion. Tau Ceti's module does not expose the definition of the cone
`SSet.stdSimplex.prodCone`, whose components the key steps read; this file imports it with
`import all` for that reason.

The closed form generalizes Tau Ceti's `SSet.shuffleChain_right_interval`, the case `q = 1`,
which Tau Ceti's module docstring for the shuffle chain states in words for all `p` and `q`, and
the proof follows the same route. The two cone lemmas generalize Tau Ceti's
`SSet.stdSimplex.prodCone_horizontal_prism` and `SSet.stdSimplex.prodCone_vertical_top`, with the
same proof, and the case split of the induction follows that of
`SSet.shuffleChain_chainComplexMap_braiding`.

## Main definitions and results

* `SSet.stdSimplex.latticePath`: the simplex of `Δ[p] ⊗ Δ[q]` of a `(p, q)`-shuffle, with its
  components `SSet.stdSimplex.latticePath_fst_apply` and `SSet.stdSimplex.latticePath_snd_apply`.
* `SSet.shuffleChain_eq_sum`: the shuffle chain is the signed sum of the lattice paths.

## References

* [S. Eilenberg and S. Mac Lane, *On the groups `H(Π, n)`, I*][EilenbergMacLane1953Groups],
  Ann. of Math. 58 (1953).
* [S. Eilenberg and J. A. Zilber, *On products of complexes*][EilenbergZilber1953],
  Amer. J. Math. 75 (1953).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial Finset TauCeti.IntervalDiagram

universe w v u

namespace SSet

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

namespace stdSimplex

variable {n p q : ℕ}

/-- The `n`-simplex of `Δ[p] ⊗ Δ[q]` of the `(p, q)`-shuffle `c`, a set of `p` positions of
`Fin n` with `p + q = n`: its `k`-th vertex is `(staircaseFst c k, staircaseSnd c k)`, the point
that the lattice path from `(0, 0)` to `(p, q)` whose steps in the first factor are the positions
of `c` reaches after `k` steps. -/
def latticePath (c : Finset (Fin n)) (hc : #c = p) (h : p + q = n) :
    ((Δ[p] : SSet.{w}) ⊗ Δ[q]) _⦋n⦌ :=
  (objMk ⟨fun k ↦ ⟨staircaseFst c k, Nat.lt_succ_of_le ((staircaseFst_le_card c k).trans_eq hc)⟩,
      fun _ _ hkl ↦ Fin.mk_le_mk.2 (monotone_staircaseFst c hkl)⟩,
    objMk ⟨fun k ↦ ⟨staircaseSnd c k, Nat.lt_succ_of_le
        ((staircaseSnd_le_card_compl c (Nat.lt_succ_iff.1 k.isLt)).trans_eq
          (card_compl_of_card_eq hc h.symm))⟩,
      fun _ _ hkl ↦ Fin.mk_le_mk.2 (monotone_staircaseSnd c hkl)⟩)

@[simp]
lemma latticePath_fst_apply (c : Finset (Fin n)) (hc : #c = p) (h : p + q = n)
    (k : Fin (n + 1)) : ((latticePath.{w} c hc h).1 k : ℕ) = staircaseFst c k :=
  (rfl)

@[simp]
lemma latticePath_snd_apply (c : Finset (Fin n)) (hc : #c = p) (h : p + q = n)
    (k : Fin (n + 1)) : ((latticePath.{w} c hc h).2 k : ℕ) = staircaseSnd c k :=
  (rfl)

/-- The cone from `(0, 0)` on the lattice path of `c`, pushed along the zeroth face in the first
factor, is the lattice path of `c` with a first step inserted in the first factor. -/
lemma prodCone_whiskerRight_latticePath (c : Finset (Fin n)) (hc : #c = p) (h : p + q = n) :
    prodCone ((stdSimplex.δ 0 ▷ (Δ[q] : SSet.{w})).app _ (latticePath c hc h)) =
      latticePath (insert 0 (c.map (0 : Fin (n + 1)).succAboveEmb))
        (by rw [card_insert_map_succAboveEmb, hc]) (by omega) := by
  refine Prod.ext (stdSimplex.ext _ _ fun k ↦ Fin.ext ?_) (stdSimplex.ext _ _ fun k ↦ Fin.ext ?_)
  all_goals
    cases k using Fin.cases with
    | zero => simp [prodCone]
    | succ k =>
      simp [prodCone, staircaseFst_insert_map_succAboveEmb, staircaseSnd_insert_map_succAboveEmb]

/-- The cone from `(0, 0)` on the lattice path of `c`, pushed along the zeroth face in the second
factor, is the lattice path of `c` with a first step inserted in the second factor. -/
lemma prodCone_whiskerLeft_latticePath (c : Finset (Fin n)) (hc : #c = p) (h : p + q = n) :
    prodCone (((Δ[p] : SSet.{w}) ◁ stdSimplex.δ 0).app _ (latticePath c hc h)) =
      latticePath (c.map (0 : Fin (n + 1)).succAboveEmb) (by rw [card_map, hc])
        (by omega : p + (q + 1) = n + 1) := by
  refine Prod.ext (stdSimplex.ext _ _ fun k ↦ Fin.ext ?_) (stdSimplex.ext _ _ fun k ↦ Fin.ext ?_)
  all_goals
    cases k using Fin.cases with
    | zero => simp [prodCone]
    | succ k => simp [prodCone, staircaseFst_map_succAboveEmb, staircaseSnd_map_succAboveEmb]

end stdSimplex

/-! ### The closed form -/

section ShuffleChain

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (T : C)

open stdSimplex

/-- The signed sum of the lattice paths of the `(p, q)`-shuffles, a chain of `Δ[p] ⊗ Δ[q]` of
degree `n = p + q`. -/
private def pathSum (p q n : ℕ) (h : p + q = n) :
    T ⟶ (((Δ[p] : SSet.{w}) ⊗ Δ[q]).chainComplex T).X n :=
  ∑ c : {c : Finset (Fin n) // #c = p}, (Equiv.Perm.sign c.val.shufflePerm : ℤ) •
    ((Δ[p] : SSet.{w}) ⊗ Δ[q]).ιChainComplex (latticePath c.val c.property h)

/-- The cone on the signed sum of the lattice paths of the `(p, q)`-shuffles, pushed along the
zeroth face in the first factor, is the signed sum of the lattice paths of the
`(p + 1, q)`-shuffles whose first step is in the first factor. -/
private lemma pathSum_whiskerRight_prodConeChain (p q n : ℕ) (h : p + q = n) :
    pathSum T p q n h ≫ (chainComplexMap (stdSimplex.δ 0 ▷ (Δ[q] : SSet.{w})) T).f n ≫
        prodConeChain (p + 1) q T n =
      ∑ c : {c : Finset (Fin (n + 1)) // #c = p + 1}, if 0 ∈ c.val then
        (Equiv.Perm.sign c.val.shufflePerm : ℤ) •
          ((Δ[p + 1] : SSet.{w}) ⊗ Δ[q]).ιChainComplex (latticePath c.val c.property (by omega))
        else 0 := by
  let g (c : Finset (Fin (n + 1))) :
      T ⟶ (((Δ[p + 1] : SSet.{w}) ⊗ Δ[q]).chainComplex T).X (n + 1) :=
    if hc : #c = p + 1 then (Equiv.Perm.sign c.shufflePerm : ℤ) •
      ((Δ[p + 1] : SSet.{w}) ⊗ Δ[q]).ιChainComplex (latticePath c hc (by omega)) else 0
  trans ∑ c : {c : Finset (Fin (n + 1)) // #c = p + 1}, if 0 ∈ c.val then g c.val else 0
  swap
  · exact Finset.sum_congr rfl fun c _ ↦ by simp [g, c.property]
  rw [← Finset.sum_subtype_card_insert_map_succAboveEmb, pathSum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Preadditive.zsmul_comp, ι_chainComplexMap_f_assoc, ιChainComplex_prodConeChain,
    prodCone_whiskerRight_latticePath]
  simp [g, c.property, sign_shufflePerm_insert_map_succAboveEmb_eq_staircaseSnd]

/-- The cone on the signed sum of the lattice paths of the `(p, q)`-shuffles, pushed along the
zeroth face in the second factor, is `(-1) ^ p` times the signed sum of the lattice paths of the
`(p, q + 1)`-shuffles whose first step is in the second factor. -/
private lemma pathSum_whiskerLeft_prodConeChain (p q n : ℕ) (h : p + q = n) :
    pathSum T p q n h ≫ (chainComplexMap ((Δ[p] : SSet.{w}) ◁ stdSimplex.δ 0) T).f n ≫
        prodConeChain p (q + 1) T n =
      (-1 : ℤ) ^ p • ∑ c : {c : Finset (Fin (n + 1)) // #c = p}, if 0 ∈ c.val then 0 else
        (Equiv.Perm.sign c.val.shufflePerm : ℤ) •
          ((Δ[p] : SSet.{w}) ⊗ Δ[q + 1]).ιChainComplex
            (latticePath c.val c.property (by omega)) := by
  let g (c : Finset (Fin (n + 1))) :
      T ⟶ (((Δ[p] : SSet.{w}) ⊗ Δ[q + 1]).chainComplex T).X (n + 1) :=
    if hc : #c = p then (Equiv.Perm.sign c.shufflePerm : ℤ) •
      ((Δ[p] : SSet.{w}) ⊗ Δ[q + 1]).ιChainComplex (latticePath c hc (by omega)) else 0
  trans (-1 : ℤ) ^ p • ∑ c : {c : Finset (Fin (n + 1)) // #c = p}, if 0 ∈ c.val then 0 else g c.val
  swap
  · exact congrArg _ (Finset.sum_congr rfl fun c _ ↦ by simp [g, c.property])
  rw [← Finset.sum_subtype_card_map_succAboveEmb, pathSum, Preadditive.sum_comp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Preadditive.zsmul_comp, ι_chainComplexMap_f_assoc, ιChainComplex_prodConeChain,
    prodCone_whiskerLeft_latticePath]
  simp [g, c.property, smul_smul, sign_shufflePerm_map_succAboveEmb_eq_staircaseFst, ← mul_assoc,
    ← mul_pow]

private lemma shuffleChain_eq_pathSum :
    ∀ (p q n : ℕ) (h : p + q = n), shuffleChain T p q n h = pathSum.{w} T p q n h
  | 0, 0, 0, h => by
    rw [shuffleChain_zero_zero T h (latticePath ∅ rfl h), pathSum,
      Fintype.sum_subsingleton _ ⟨∅, rfl⟩]
    simp [Subsingleton.elim (Finset.shufflePerm (∅ : Finset (Fin 0))) 1]
  | p + 1, 0, n + 1, h => by
    rw [shuffleChain_succ_zero, shuffleChain_eq_pathSum p 0 n, pathSum_whiskerRight_prodConeChain,
      pathSum]
    refine Finset.sum_congr rfl fun c _ ↦ ite_eq_left ?_
    rw [Finset.eq_univ_of_card c.val (by simp only [c.property, Fintype.card_fin]; omega)]
    exact Finset.mem_univ _
  | 0, q + 1, n + 1, h => by
    rw [shuffleChain_zero_succ, shuffleChain_eq_pathSum 0 q n, pathSum_whiskerLeft_prodConeChain,
      pathSum, pow_zero, one_smul]
    refine Finset.sum_congr rfl fun c _ ↦ ite_eq_right ?_
    rw [Finset.card_eq_zero.1 c.property]
    exact Finset.notMem_empty _
  | p + 1, q + 1, n + 1, h => by
    rw [shuffleChain_succ_succ, shuffleChain_eq_pathSum p (q + 1) n,
      shuffleChain_eq_pathSum (p + 1) q n, pathSum_whiskerRight_prodConeChain,
      pathSum_whiskerLeft_prodConeChain, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
      one_smul, pathSum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> simp
  | 0, 0, _ + 1, h | _ + 1, _, 0, h | 0, _ + 1, 0, h => absurd h (by omega)

/-- **The shuffle chain as a signed sum of lattice paths.** The shuffle chain of `Δ[p] ⊗ Δ[q]`, of
degree `n = p + q`, is the sum over the `(p, q)`-shuffles `c`, the sets of `p` positions of
`Fin n`, of the lattice path simplex of `c` with the sign of the shuffle permutation of `c`:
`(-1) ^ N`, where `N` counts the pairs of a step in the second factor followed by a step in the
first (`Finset.sign_shufflePerm_eq_neg_one_pow`). -/
theorem shuffleChain_eq_sum (p q n : ℕ) (h : p + q = n) :
    shuffleChain T p q n h =
      ∑ c : {c : Finset (Fin n) // #c = p}, (Equiv.Perm.sign c.val.shufflePerm : ℤ) •
        ((Δ[p] : SSet.{w}) ⊗ Δ[q]).ιChainComplex (latticePath c.val c.property h) :=
  shuffleChain_eq_pathSum T p q n h

end ShuffleChain

end SSet

end
