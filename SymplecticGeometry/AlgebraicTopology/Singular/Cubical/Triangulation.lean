/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Triangulation.Comparison

/-!
# The ordered triangulation of degenerate cycles

Tau Ceti's natural homotopy `TauCeti.orderedTriangulationHomotopy` relates the ordered
triangulation `TauCeti.orderedTriangulationNatTrans` of raw cubical chains to the normalization
followed by the acyclic-models comparison. The normalization kills degenerate cubes, so on the raw
chain of a degenerate cube that is a cycle the triangulation is the boundary of the homotopy
(`TauCeti.orderedTriangulationNatTrans_app_f_eq_d_of_isDegenerate`). In even degree the
triangulation of a cube is its ordered chain, without a sign
(`TauCeti.orderedTriangulationNatTrans_app_f_rawCubicalChainOfCube_of_even`).
-/

public section

open CategoryTheory

universe u

namespace TauCeti

variable {k : Type u} [Ring k] {X : TopCat.{u}} {n : ℕ}

/-- In even degree `n`, the ordered triangulation of the raw chain of an `n`-cube is the ordered
chain of the cube. -/
theorem orderedTriangulationNatTrans_app_f_rawCubicalChainOfCube_of_even (hn : Even n)
    (c : SingularCube X n) :
    ((orderedTriangulationNatTrans k).app X).f n (rawCubicalChainOfCube c) =
      (SingularCube.orderedChain c (ModuleCat.of k k)).hom 1 := by
  rw [orderedTriangulationNatTrans_app_f_rawCubicalChainOfCube, hn.neg_one_pow]
  -- The scalar action is the module structure of the chains, which `one_smul` does not
  -- synthesize, so the instance is left to unification.
  exact @one_smul k _ _ ?_ _

/-- **The triangulation of a degenerate cycle is a boundary**: if a degenerate cube `c` has a raw
cubical chain that is a cycle, its ordered triangulation is the boundary of the natural homotopy
`orderedTriangulationHomotopy` applied to that chain. -/
theorem orderedTriangulationNatTrans_app_f_eq_d_of_isDegenerate {c : SingularCube X (n + 1)}
    (hc : c.IsDegenerate)
    (hd : ((rawCubicalChainComplex k).obj X).d (n + 1) n (rawCubicalChainOfCube c) = 0) :
    ((orderedTriangulationNatTrans k).app X).f (n + 1) (rawCubicalChainOfCube c) =
      ((singularChains k).obj X).d (n + 2) (n + 1)
        ((orderedTriangulationHomotopy k X).hom (n + 1) (n + 2) (rawCubicalChainOfCube c)) := by
  have h := ConcreteCategory.congr_hom ((orderedTriangulationHomotopy k X).comm (n + 1))
    (rawCubicalChainOfCube c)
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel (n + 2) (n + 1) from rfl)] at h
  simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.comp_apply, hd, map_zero,
    zero_add, NatTrans.comp_app, HomologicalComplex.comp_f,
    rawCubicalChainComplexπ_app_f_rawCubicalChainOfCube,
    NormalizedCubicalChain.ofCube_eq_zero (R := k) hc, add_zero] at h
  exact h

end TauCeti
