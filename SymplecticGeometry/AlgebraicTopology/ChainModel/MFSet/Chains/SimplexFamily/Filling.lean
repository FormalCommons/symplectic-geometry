/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.SimplexFamily.Basic
import SymplecticGeometry.Algebra.Homology.AcyclicModels.NullHomotopy
import SymplecticGeometry.AlgebraicTopology.Singular.PointChains

/-!
# Fillings of a family of chains of one degree higher on the standard simplices

Let `B` be a topological space and let `P` assign to every map `f : C(PLCell.simplex n, B)` a
singular `(n + 1)`-chain `P f` of the standard `n`-simplex, compatible with the faces as the
singular simplices are: `d (P f) = ∑ i, (-1) ^ i • (dⁱ)_* P (f ∘ dⁱ)`, with
`dⁱ = PLCell.simplexFacetIncl i`. Read on the singular simplices of the spaces over `B`, such a
family is a natural chain map of degree one, and since the standard simplices are contractible
it is null-homotopic. This file chooses what would be the values of such a null-homotopy on the
identity simplices of the standard simplices: chains `D f` in degree `n + 2`
(`SymplecticGeometry.MFSet.simplexFillingChain`), chosen by induction on `n`, with
`d (D f) = P f` in dimension `0` and `d (D f) = P f - ∑ i, (-1) ^ i • (dⁱ)_* D (f ∘ dⁱ)` in
positive dimension.

The construction is the method of acyclic models [EilenbergMacLane1953Acyclic]: the chains `P`
determine a natural map of degree one on the presentation
`SymplecticGeometry.MFSet.simplexOverModelPresentation` of the singular chains of the spaces over
`B`, and `D f` is the element that
`TauCeti.AcyclicModels.MultiModelPresentation.nullHomotopyGen` chooses for it on the identity
simplex, which exists since the standard simplices are acyclic
(`SymplecticGeometry.MFSet.isAcyclicOnMulti_simplexOverModelPresentation`). The faces
`∑ i, (-1) ^ i • (dⁱ)_* D (f ∘ dⁱ)` are the image of the boundary of the identity simplex under
the map `TauCeti.AcyclicModels.MultiModelPresentation.extend` of the chains of the previous degree.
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

/-- The chains `P f`, as chains of the models of degree `n` of
`SymplecticGeometry.MFSet.simplexOverModelPresentation`. -/
private def fillingModelChain (n : ℕ) (f : C(PLCell.simplex.{u} n, B)) :
    ((Over.forget (TopCat.of B) ⋙ singularChains R).obj
      ((simplexOverModelPresentation R B).model n f)).X (n + 1) :=
  P f

/-- The natural map of degree one determined by the chains `P`, from the singular chains of the
spaces over `B` to the singular chains of one degree higher. -/
private def fillingNatTrans (n : ℕ) :
    (Over.forget (TopCat.of B) ⋙ singularChains R) ⋙ HomologicalComplex.eval _ _ n ⟶
      (Over.forget (TopCat.of B) ⋙ singularChains R) ⋙ HomologicalComplex.eval _ _ (n + 1) :=
  (simplexOverModelPresentation R B).extendNatTrans (fillingModelChain P n)

private theorem fillingNatTrans_app_apply (n : ℕ) (X : Over (TopCat.of B))
    (x : ((Over.forget (TopCat.of B) ⋙ singularChains R).obj X).X n) :
    (fillingNatTrans P n).app X x =
      (simplexOverModelPresentation R B).extend (fillingModelChain P n) X x := by
  rw [fillingNatTrans, MultiModelPresentation.extendNatTrans_app, ModuleCat.ofHom_apply]

/-- On the generator of the model of degree `n` at `f`, the natural map determined by `P` takes
the value `P f`. -/
private theorem fillingNatTrans_app_gen (n : ℕ) (f : C(PLCell.simplex.{u} n, B)) :
    (fillingNatTrans P n).app ((simplexOverModelPresentation R B).model n f)
        ((simplexOverModelPresentation R B).gen n f) =
      fillingModelChain P n f := by
  rw [fillingNatTrans_app_apply, simplexOverModelPresentation_extend_gen]

/-- In degree `0`, the chains `P f` are cycles, since the differential of the singular chains of a
point out of degree `1` vanishes. -/
private theorem d_fillingNatTrans_app_gen_zero (f : C(PLCell.simplex.{u} 0, B)) :
    ((Over.forget (TopCat.of B) ⋙ singularChains R).obj
        ((simplexOverModelPresentation R B).model 0 f)).d 1 0
        ((fillingNatTrans P 0).app ((simplexOverModelPresentation R B).model 0 f)
          ((simplexOverModelPresentation R B).gen 0 f)) = 0 := by
  rw [fillingNatTrans_app_gen]
  exact pointSingularChains_d_one_zero (R := R) (P := TopCat.of (PLCell.simplex.{u} 0)) _

include hP in
/-- The natural map determined by `P` commutes with the differentials on the generators. -/
private theorem d_fillingNatTrans_app_gen_succ (n : ℕ) (f : C(PLCell.simplex.{u} (n + 1), B)) :
    ((Over.forget (TopCat.of B) ⋙ singularChains R).obj
        ((simplexOverModelPresentation R B).model (n + 1) f)).d (n + 2) (n + 1)
        ((fillingNatTrans P (n + 1)).app ((simplexOverModelPresentation R B).model (n + 1) f)
          ((simplexOverModelPresentation R B).gen (n + 1) f)) =
      (fillingNatTrans P n).app ((simplexOverModelPresentation R B).model (n + 1) f)
        (((Over.forget (TopCat.of B) ⋙ singularChains R).obj
          ((simplexOverModelPresentation R B).model (n + 1) f)).d (n + 1) n
          ((simplexOverModelPresentation R B).gen (n + 1) f)) := by
  rw [fillingNatTrans_app_gen, fillingNatTrans_app_apply]
  simp only [fillingModelChain]
  -- the model at `f` and its generator are, by definition, the standard simplex over `B` through
  -- `f` and its identity simplex; rewriting the model would also change the types around it
  exact (hP f).trans (simplexOverModelPresentation_extend_d_gen _ f).symm

/-- **The filling chains of a family of chains of one degree higher** on the standard simplices
over `B`: for `f : C(PLCell.simplex n, B)`, a singular `(n + 2)`-chain `D f` of the standard
`n`-simplex, chosen by induction on `n`, such that `d (D f) = P f` in dimension `0`
(`SymplecticGeometry.MFSet.d_simplexFillingChain_zero`) and
`d (D f) = P f - ∑ i, (-1) ^ i • (dⁱ)_* D (f ∘ dⁱ)` in positive dimension
(`SymplecticGeometry.MFSet.d_simplexFillingChain_succ`), when `P` satisfies the boundary relation
of singular simplices. -/
def simplexFillingChain {n : ℕ} (f : C(PLCell.simplex.{u} n, B)) :
    ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).X (n + 2) :=
  (simplexOverModelPresentation R B).nullHomotopyGen (fillingNatTrans P) n f

/-- **The boundary of the filling chains in dimension `0`**: for `f : C(PLCell.simplex 0, B)`,
the boundary of `simplexFillingChain P f` is `P f`. -/
theorem d_simplexFillingChain_zero (f : C(PLCell.simplex.{u} 0, B)) :
    ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} 0))).d 2 1
        (simplexFillingChain P f) = P f :=
  ((simplexOverModelPresentation R B).d_nullHomotopyGen_zero (fillingNatTrans P)
    (isAcyclicOnMulti_simplexOverModelPresentation R B).exists_d_eq_of_d_eq_zero
    (d_fillingNatTrans_app_gen_zero P) f).trans
    (fillingNatTrans_app_gen P 0 f)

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
  have h := (simplexOverModelPresentation R B).d_nullHomotopyGen_succ_add (fillingNatTrans P)
    (isAcyclicOnMulti_simplexOverModelPresentation R B).exists_d_eq_of_d_eq_zero
    (d_fillingNatTrans_app_gen_zero P)
    (d_fillingNatTrans_app_gen_succ P hP) n f
  rw [fillingNatTrans_app_gen, fillingModelChain] at h
  -- as in `d_fillingNatTrans_app_gen_succ`, the model at `f` and its generator are the standard
  -- simplex over `B` through `f` and its identity simplex, by definition
  refine eq_sub_of_add_eq (Eq.trans ?_ h)
  congr 1
  exact (simplexOverModelPresentation_extend_d_gen _ f).symm

end SymplecticGeometry.MFSet

end
