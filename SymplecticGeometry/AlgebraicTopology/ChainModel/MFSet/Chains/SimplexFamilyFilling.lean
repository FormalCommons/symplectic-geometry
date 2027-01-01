/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.SimplexFamily
import SymplecticGeometry.AlgebraicTopology.Singular.PointChains

/-!
# Fillings of a family of chains of one degree higher on the standard simplices

Let `B` be a topological space and let `P` assign to every map `f : C(PLCell.simplex n, B)` a
singular `(n + 1)`-chain `P f` of the standard `n`-simplex, compatible with the faces as the
singular simplices are: `d (P f) = ∑ i, (-1) ^ i • (dⁱ)_* P (f ∘ dⁱ)`, with
`dⁱ = PLCell.simplexFacetIncl i`. Read on the singular simplices of the spaces over `B`, such a
family is a natural chain map of degree one. Since the standard simplices are contractible, it is
naturally null-homotopic, and this file gives the values of the null-homotopy on the standard
simplices: chains `D f` in degree `n + 2`
(`SymplecticGeometry.MFSet.simplexFillingChain`), chosen by induction on `n`, with
`d (D f) = P f` in dimension `0` and `d (D f) = P f - ∑ i, (-1) ^ i • (dⁱ)_* D (f ∘ dⁱ)` in
positive dimension.

The construction is the method of acyclic models [EilenbergMacLane1953Acyclic]: it adapts the
choice of the elements of Tau Ceti's `TauCeti.AcyclicModels.MultiModelPresentation.homotopy`
(`TauCeti/Algebra/Homology/AcyclicModels.lean`), for the presentation
`SymplecticGeometry.MFSet.simplexOverModelPresentation` of the singular chains of the spaces over
`B`, to the chain map of degree one given by `P` in place of the difference of two chain maps of
degree zero. The faces `∑ i, (-1) ^ i • (dⁱ)_* D (f ∘ dⁱ)` are the image of the boundary of the
identity simplex under the map `TauCeti.AcyclicModels.MultiModelPresentation.extend` of the
chains of the previous degree, so that `TauCeti.AcyclicModels.MultiModelPresentation.d_extend`
shows that the chain to be filled is a cycle; in degree `n + 1 ≥ 1` of the contractible simplex it
is then a boundary (`SymplecticGeometry.MFSet.isAcyclicOnMulti_simplexOverModelPresentation`).
In dimension `0`, `P f` is a cycle since the differential of the singular chains of a point out of
degree `1` vanishes (`SymplecticGeometry.pointSingularChains_d_one_zero`).

Such fillings appear in the comparison of the equivariant chains of a circle MF-set with the
singular chains of its orbit space [Pardon2016, §8.7, proof of Lemma 8.7.10], where `P f` is the
fundamental chain of the total cell of a simplex pushed forward to the simplex
(`SymplecticGeometry.CircleMFSet.projectedFundamentalChain`); nothing here depends on circle
MF-sets.

## Main definitions

* `SymplecticGeometry.MFSet.simplexFillingChain`: the chains `D f`.

## Main results

* `SymplecticGeometry.MFSet.d_simplexFillingChain_zero`,
  `SymplecticGeometry.MFSet.d_simplexFillingChain_succ`: the boundaries of the chains `D f`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
* [S. Eilenberg and S. Mac Lane, *Acyclic models*, Amer. J. Math. 75 (1953),
  189–199][EilenbergMacLane1953Acyclic]
-/

public section

noncomputable section

open CategoryTheory TauCeti AcyclicModels
open scoped Simplicial

namespace SymplecticGeometry.MFSet

universe u

variable {R : Type u} [Ring R] {B : Type u} [TopologicalSpace B]
  (P : ∀ {n : ℕ}, C(PLCell.simplex.{u} n, B) →
    ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).X (n + 1))
  (hP : ∀ {n : ℕ} (f : C(PLCell.simplex.{u} (n + 1), B)),
      ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} (n + 1)))).d (n + 2) (n + 1) (P f) =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          ((singularChains R).map (TopCat.ofHom (PLCell.simplexFacetIncl.{u} i))).f (n + 1)
            (P (f.comp (PLCell.simplexFacetIncl i))))

/-- The map `TauCeti.AcyclicModels.MultiModelPresentation.extend` of
`SymplecticGeometry.MFSet.simplexOverModelPresentation` determined by chains `t f` of the models
sends the generator of the model of degree `n` at `f` to `t f`. -/
theorem simplexOverModelPresentation_extend_gen
    {G : Over (TopCat.of B) ⥤ ChainComplex (ModuleCat.{u} R) ℕ} {m n : ℕ}
    (t : ∀ f, (G.obj ((simplexOverModelPresentation R B).model n f)).X m)
    (f : C(PLCell.simplex.{u} n, B)) :
    (simplexOverModelPresentation R B).extend t ((simplexOverModelPresentation R B).model n f)
      ((simplexOverModelPresentation R B).gen n f) = t f := by
  refine (simplexOverModelPresentation_extend_simplexChain
    (X := (simplexOverModelPresentation R B).model n f)
    t (identitySimplex n) 1).trans ?_
  rw [one_smul]
  have key : ∀ (φ : C(PLCell.simplex.{u} n, PLCell.simplex.{u} n)) (_ : φ = ContinuousMap.id _),
      (G.map (simplexOverHom ((simplexOverModelPresentation R B).model n f) φ)).f m
        (t (((simplexOverModelPresentation R B).model n f).hom.hom.comp φ)) = t f := by
    rintro _ rfl
    have h : simplexOverHom ((simplexOverModelPresentation R B).model n f)
        (ContinuousMap.id (PLCell.simplex.{u} n)) = 𝟙 _ :=
      -- the underlying map is `TopCat.ofHom (ContinuousMap.id _)`, which is the identity
      Over.OverMorphism.ext (simplexOverHom_left _ _)
    -- the model at `f` is the standard simplex, so `rw` does not see the identity map of `G` here
    rw [h]
    erw [CategoryTheory.Functor.map_id]
    rfl
  exact key _ simplicialGenerator_val_identitySimplex

/-- The chains `P f`, as chains of the models of degree `n` of
`SymplecticGeometry.MFSet.simplexOverModelPresentation`. -/
private def fillingModelChain (n : ℕ) (f : C(PLCell.simplex.{u} n, B)) :
    ((Over.forget (TopCat.of B) ⋙ singularChains R).obj
      ((simplexOverModelPresentation R B).model n f)).X (n + 1) :=
  P f

/-- The chains of the models chosen degree by degree: a chain whose boundary is `P f` in degree
`0`, and `P f` minus the image of the boundary of the generator under the map determined by the
chains of the previous degree in positive degree. -/
private def fillingGen (n : ℕ) (f : C(PLCell.simplex.{u} n, B)) :
    ((Over.forget (TopCat.of B) ⋙ singularChains R).obj
      ((simplexOverModelPresentation R B).model n f)).X (n + 2) :=
  match n, f with
  | 0, f => Function.invFun
      (fun b => ((Over.forget (TopCat.of B) ⋙ singularChains R).obj
        ((simplexOverModelPresentation R B).model 0 f)).d 2 1 b) (fillingModelChain P 0 f)
  | n + 1, f => Function.invFun
      (fun b => ((Over.forget (TopCat.of B) ⋙ singularChains R).obj
        ((simplexOverModelPresentation R B).model (n + 1) f)).d (n + 3) (n + 2) b)
      (fillingModelChain P (n + 1) f - (simplexOverModelPresentation R B).extend (fillingGen n)
        ((simplexOverModelPresentation R B).model (n + 1) f)
        (((Over.forget (TopCat.of B) ⋙ singularChains R).obj
          ((simplexOverModelPresentation R B).model (n + 1) f)).d (n + 1) n
          ((simplexOverModelPresentation R B).gen (n + 1) f)))

include hP in
/-- The boundary relation of `P`, on the generator of the model of degree `n + 1` at `f`: the
boundary of `P f` is the image of the boundary of the generator under the map determined by the
chains `P` of degree `n`. -/
private theorem d_fillingModelChain (n : ℕ) (f : C(PLCell.simplex.{u} (n + 1), B)) :
    ((Over.forget (TopCat.of B) ⋙ singularChains R).obj
        ((simplexOverModelPresentation R B).model (n + 1) f)).d (n + 2) (n + 1)
        (fillingModelChain P (n + 1) f) =
      (simplexOverModelPresentation R B).extend (fillingModelChain P n)
        ((simplexOverModelPresentation R B).model (n + 1) f)
        (((Over.forget (TopCat.of B) ⋙ singularChains R).obj
          ((simplexOverModelPresentation R B).model (n + 1) f)).d (n + 1) n
          ((simplexOverModelPresentation R B).gen (n + 1) f)) := by
  rw [simplexOverModelPresentation_gen]
  erw [singularChains_d_simplexChain]
  rw [map_sum]
  erw [fillingModelChain, hP]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, simplexOverModelPresentation_extend_simplexChain, one_smul]
  simp only [Functor.comp_map, Over.forget_map, simplexOverHom_left, fillingModelChain]
  -- the model at `f` is the standard simplex over `B` through `f`, read through `Over.forget`
  erw [simplicialGenerator_val_δ, simplicialGenerator_val_identitySimplex]
  exact congrArg (fun g : C(PLCell.simplex.{u} n, PLCell.simplex.{u} (n + 1)) =>
    (-1 : ℤ) ^ (i : ℕ) • ((singularChains R).map (TopCat.ofHom g)).f (n + 1) (P (f.comp g)))
    (ContinuousMap.id_comp _).symm

/-- The natural transformation `x ↦ Pₙ x - Dₙ₋₁ (∂ x)` on the chains of degree `n + 1`, where
`Pₙ₊₁` and `Dₙ` are the maps determined by the chains `P` and the chosen chains: the boundaries
prescribed for the chains chosen in degree `n + 1` are its values on the generators. -/
private def fillingTarget (n : ℕ) :
    (Over.forget (TopCat.of B) ⋙ singularChains R) ⋙ HomologicalComplex.eval _ _ (n + 1) ⟶
      (Over.forget (TopCat.of B) ⋙ singularChains R) ⋙ HomologicalComplex.eval _ _ (n + 2) :=
  (simplexOverModelPresentation R B).extendNatTrans (fillingModelChain P (n + 1)) -
    (Over.forget (TopCat.of B) ⋙ singularChains R).whiskerLeft
        (HomologicalComplex.dNatTrans _ _ (n + 1) n) ≫
      (simplexOverModelPresentation R B).extendNatTrans (fillingGen P n)

private theorem fillingTarget_app_apply (n : ℕ) (X : Over (TopCat.of B))
    (x : ((Over.forget (TopCat.of B) ⋙ singularChains R).obj X).X (n + 1)) :
    (fillingTarget P n).app X x =
      (simplexOverModelPresentation R B).extend (fillingModelChain P (n + 1)) X x -
        (simplexOverModelPresentation R B).extend (fillingGen P n) X
          (((Over.forget (TopCat.of B) ⋙ singularChains R).obj X).d (n + 1) n x) := by
  simp [fillingTarget]

/-- In degree `0`, the chosen chains have the boundaries `P f`. -/
private theorem d_fillingGen_zero (f : C(PLCell.simplex.{u} 0, B)) :
    ((Over.forget (TopCat.of B) ⋙ singularChains R).obj
        ((simplexOverModelPresentation R B).model 0 f)).d 2 1 (fillingGen P 0 f) =
      fillingModelChain P 0 f := by
  rw [fillingGen.eq_1]
  refine Function.invFun_eq ((isAcyclicOnMulti_simplexOverModelPresentation R B)
    |>.exists_d_eq_of_d_eq_zero 0 f 0 _ ?_)
  exact pointSingularChains_d_one_zero (R := R) (P := TopCat.of (PLCell.simplex.{u} 0)) _

/-- The maps determined by the chains chosen in degree `0` send a chain `x` to a chain whose
boundary is the image of `x` under the map determined by the chains `P`. -/
private theorem d_extend_fillingGen_zero (X : Over (TopCat.of B))
    (x : ((Over.forget (TopCat.of B) ⋙ singularChains R).obj X).X 0) :
    ((Over.forget (TopCat.of B) ⋙ singularChains R).obj X).d 2 1
        ((simplexOverModelPresentation R B).extend (fillingGen P 0) X x) =
      (simplexOverModelPresentation R B).extend (fillingModelChain P 0) X x := by
  refine ((simplexOverModelPresentation R B).d_extend (m := 2) (m' := 1) _
    ((simplexOverModelPresentation R B).extendNatTrans (fillingModelChain P 0)) (fun f => ?_) X
    x).trans ?_
  · rw [MultiModelPresentation.extendNatTrans_app, ModuleCat.ofHom_apply, d_fillingGen_zero P,
      simplexOverModelPresentation_extend_gen]
  · rw [MultiModelPresentation.extendNatTrans_app, ModuleCat.ofHom_apply]

include hP in
/-- In positive degree, the chosen chains have the prescribed boundaries. -/
private theorem d_fillingGen_succ (n : ℕ) :
    ∀ f : C(PLCell.simplex.{u} (n + 1), B),
      ((Over.forget (TopCat.of B) ⋙ singularChains R).obj
          ((simplexOverModelPresentation R B).model (n + 1) f)).d (n + 3) (n + 2)
          (fillingGen P (n + 1) f) =
        (fillingTarget P n).app ((simplexOverModelPresentation R B).model (n + 1) f)
          ((simplexOverModelPresentation R B).gen (n + 1) f) := by
  induction n with
  | zero =>
    intro f
    rw [fillingGen.eq_2, fillingTarget_app_apply, simplexOverModelPresentation_extend_gen]
    refine Function.invFun_eq ((isAcyclicOnMulti_simplexOverModelPresentation R B)
      |>.exists_d_eq_of_d_eq_zero 1 f 1 _ ?_)
    rw [map_sub, d_fillingModelChain P hP, d_extend_fillingGen_zero P, sub_self]
  | succ n ih =>
    intro f
    rw [fillingGen.eq_2, fillingTarget_app_apply, simplexOverModelPresentation_extend_gen]
    refine Function.invFun_eq ((isAcyclicOnMulti_simplexOverModelPresentation R B)
      |>.exists_d_eq_of_d_eq_zero (n + 2) f (n + 2) _ ?_)
    rw [map_sub, d_fillingModelChain P hP,
      (simplexOverModelPresentation R B).d_extend _ (fillingTarget P n) ih,
      fillingTarget_app_apply, HomologicalComplex.d_comp_d_apply, map_zero, sub_zero, sub_self]

/-- **The filling chains of a family of chains of one degree higher** on the standard simplices
over `B`: for `f : C(PLCell.simplex n, B)`, a singular `(n + 2)`-chain `D f` of the standard
`n`-simplex, chosen by induction on `n`, such that `d (D f) = P f` in dimension `0`
(`SymplecticGeometry.MFSet.d_simplexFillingChain_zero`) and
`d (D f) = P f - ∑ i, (-1) ^ i • (dⁱ)_* D (f ∘ dⁱ)` in positive dimension
(`SymplecticGeometry.MFSet.d_simplexFillingChain_succ`), when `P` satisfies the boundary relation
of singular simplices. These are the values on the identity simplices of a natural
null-homotopy of the chain map of degree one given by `P`. -/
def simplexFillingChain {n : ℕ} (f : C(PLCell.simplex.{u} n, B)) :
    ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).X (n + 2) :=
  fillingGen P n f

/-- **The boundary of the filling chains in dimension `0`**: for `f : C(PLCell.simplex 0, B)`,
the boundary of `simplexFillingChain P f` is `P f`. -/
theorem d_simplexFillingChain_zero (f : C(PLCell.simplex.{u} 0, B)) :
    ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} 0))).d 2 1
        (simplexFillingChain P f) = P f :=
  d_fillingGen_zero P f

include hP in
/-- **The boundary of the filling chains** in dimension `n + 1`: if `P` satisfies the boundary
relation of singular simplices, the boundary of `simplexFillingChain P f` is
`P f - ∑ i, (-1) ^ i • (dⁱ)_* simplexFillingChain P (f ∘ dⁱ)`, where
`dⁱ = PLCell.simplexFacetIncl i`. -/
theorem d_simplexFillingChain_succ {n : ℕ} (f : C(PLCell.simplex.{u} (n + 1), B)) :
    ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} (n + 1)))).d (n + 3) (n + 2)
        (simplexFillingChain P f) =
      P f - ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        ((singularChains R).map (TopCat.ofHom (PLCell.simplexFacetIncl.{u} i))).f (n + 2)
          (simplexFillingChain P (f.comp (PLCell.simplexFacetIncl i))) := by
  have h := d_fillingGen_succ P hP n f
  rw [fillingTarget_app_apply, simplexOverModelPresentation_extend_gen,
    simplexOverModelPresentation_gen] at h
  refine h.trans (congrArg (P f - ·) ?_)
  erw [singularChains_d_simplexChain]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, simplexOverModelPresentation_extend_simplexChain, one_smul]
  simp only [Functor.comp_map, Over.forget_map, simplexOverHom_left]
  -- the model at `f` is the standard simplex over `B` through `f`, read through `Over.forget`
  erw [simplicialGenerator_val_δ, simplicialGenerator_val_identitySimplex]
  exact congrArg (fun g : C(PLCell.simplex.{u} n, PLCell.simplex.{u} (n + 1)) =>
    (-1 : ℤ) ^ (i : ℕ) • ((singularChains R).map (TopCat.ofHom g)).f (n + 2)
      (simplexFillingChain P (f.comp g))) (ContinuousMap.id_comp _)

end SymplecticGeometry.MFSet

end
