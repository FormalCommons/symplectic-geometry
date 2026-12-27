/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Triangulation.Comparison
public import TauCeti.AlgebraicTopology.Singular.Cubical.Triangulation.CoordinateClass
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Cube.Pair

/-!
# Ordered triangulations: degenerate cycles, naturality, cubes agreeing on the boundary

Tau Ceti's natural homotopy `TauCeti.orderedTriangulationHomotopy` relates the ordered
triangulation `TauCeti.orderedTriangulationNatTrans` of raw cubical chains to the normalization
followed by the acyclic-models comparison. The normalization kills degenerate cubes, so on the raw
chain of a degenerate cube that is a cycle the triangulation is the boundary of the homotopy
(`TauCeti.orderedTriangulationNatTrans_app_f_eq_d_of_isDegenerate`). In even degree the
triangulation of a cube is its ordered chain, without a sign
(`TauCeti.orderedTriangulationNatTrans_app_f_rawCubicalChainOfCube_of_even`).

The relative cycle `TopPair.orderedCycleOfCube` of the ordered triangulation of a cube is natural
in maps of pairs (`TopPair.cyclesMap_orderedCycleOfCube`), so the map of pairs
`TauCeti.cubeBoundaryPairHom c hc` defined by a cube `c` carries the coordinate cube class
`TauCeti.coordinateCubeClass` to the class of the ordered triangulation of `c`
(`TauCeti.singularHomologyMap_cubeBoundaryPairHom_coordinateCubeClass`). These two follow the
proofs of Tau Ceti's cubical versions, `TopPair.cyclesMap_cubicalCycleOfCube` and
`TauCeti.homologyMap_cubeBoundaryPairHom_cubeBoundaryPairCycle`.

Two cubes `c c'` that agree on the boundary of the cube have the same faces
(`TauCeti.SingularCube.face_eq_of_eqOn_boundary`), so by Tau Ceti's
`TauCeti.SingularCube.orderedChain_boundary` their ordered triangulations have the same boundary
(`TauCeti.SingularCube.orderedChain_comp_d_eq_of_eqOn_boundary`) and their difference is a
cycle (`TauCeti.SingularCube.d_orderedChain_sub_orderedChain_of_eqOn_boundary`). If `c` sends the
boundary into the subspace of a pair and `c'` lies in that subspace, the class of this cycle maps
to the relative class of `c`
(`TopPair.singularHomologyπ_moduleCatKerHomologyClass_orderedChain_sub`).
-/

public section

open CategoryTheory Set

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

namespace SingularCube

variable {C : Type*} [Category C] [Preadditive C] [Limits.HasCoproducts.{u} C]

/-- Two cubes that agree on the boundary of the cube have the same faces. -/
theorem face_eq_of_eqOn_boundary {c c' : SingularCube X (n + 1)}
    (h : EqOn c c' (Cube.boundary (Fin (n + 1)))) (i : Fin (n + 1)) {t : unitInterval}
    (ht : t = 0 ∨ t = 1) : face i t c = face i t c' := by
  ext x
  rw [face_apply, face_apply]
  exact h ⟨i, by simpa using ht⟩

/-- **Two cubes that agree on the boundary have the same boundary**: if `c = c'` on the boundary
of the cube, their ordered triangulations `TauCeti.SingularCube.orderedChain` have the same image
under the boundary map, in every coefficient object. -/
theorem orderedChain_comp_d_eq_of_eqOn_boundary {c c' : SingularCube X (n + 1)}
    (h : EqOn c c' (Cube.boundary (Fin (n + 1)))) (M : C) :
    orderedChain c M ≫ ((TopCat.toSSet.obj X).chainComplex M).d (n + 1) n =
      orderedChain c' M ≫ ((TopCat.toSSet.obj X).chainComplex M).d (n + 1) n := by
  rw [orderedChain_boundary, orderedChain_boundary]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [face_eq_of_eqOn_boundary h i (.inr rfl), face_eq_of_eqOn_boundary h i (.inl rfl)]

/-- If `c = c'` on the boundary of the cube, the difference of their ordered triangulations with
coefficients in a ring `k` is a singular cycle. -/
theorem d_orderedChain_sub_orderedChain_of_eqOn_boundary {c c' : SingularCube X (n + 1)}
    (h : EqOn c c' (Cube.boundary (Fin (n + 1)))) :
    ((singularChains k).obj X).d (n + 1) n ((orderedChain c (ModuleCat.of k k)).hom 1 -
      (orderedChain c' (ModuleCat.of k k)).hom 1) = 0 := by
  have h' := ConcreteCategory.congr_hom
    (orderedChain_comp_d_eq_of_eqOn_boundary h (ModuleCat.of k k)) (1 : k)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h'
  -- `singularChains k` is the chain complex of `TopCat.toSSet` with coefficients `k`, by
  -- definition.
  exact (map_sub _ _ _).trans (sub_eq_zero.2 h')

end SingularCube

end TauCeti

namespace TopPair

open TauCeti

variable {k : Type u} [Ring k]

/-- The map on relative cycles induced by a map of pairs `f` sends the ordered triangulation cycle
of a cube `c` to that of `f ∘ c`. -/
theorem cyclesMap_orderedCycleOfCube {P P' : TopPair.{u}} (f : P ⟶ P') {m : ℕ}
    (c : SingularCube P.fst (m + 1))
    (hc : MapsTo c (Cube.boundary (Fin (m + 1))) (range P.map))
    (hfc : MapsTo ((Hom.fst f).hom.comp c) (Cube.boundary (Fin (m + 1))) (range P'.map)) :
    HomologicalComplex.cyclesMap (P.singularChainComplexMap f (ModuleCat.of k k)) (m + 1)
        (orderedCycleOfCube k c hc) =
      orderedCycleOfCube k ((Hom.fst f).hom.comp c) hfc := by
  apply (P'.singularChainComplex (ModuleCat.of k k)).moduleCat_iCycles_injective
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, iCycles_orderedCycleOfCube,
    iCycles_orderedCycleOfCube, orderedChainOfCube_def, orderedChainOfCube_def,
    ← SingularCube.orderedChain_naturality]
  have h := ConcreteCategory.congr_hom
    (congrArg (fun φ ↦ φ.f (m + 1)) (singularRelπ_naturality k f))
    ((SingularCube.orderedChain c (ModuleCat.of k k)).hom 1)
  simp only [HomologicalComplex.comp_f] at h
  -- `h` states the map of ambient chains as `(singularChains k).map`, the goal as
  -- `SSet.chainComplexMap (TopCat.toSSet.map _)`; the two are the same chain map by definition.
  exact h.symm

/-- Let `c` and `c'` be cubes of the ambient space of `P` that agree on the boundary of the cube,
where `c` sends the boundary into the subspace and `c'` takes all its values there. The map
`H(X) → H(X, A)` sends the class of the cycle `orderedChain c - orderedChain c'` to the class of
the relative cycle `TopPair.orderedCycleOfCube` of `c`: the chain of `c'` vanishes in relative
chains. -/
theorem singularHomologyπ_moduleCatKerHomologyClass_orderedChain_sub {P : TopPair.{u}} {m : ℕ}
    {c c' : SingularCube P.fst (m + 1)} (h : EqOn c c' (Cube.boundary (Fin (m + 1))))
    (hc : MapsTo c (Cube.boundary (Fin (m + 1))) (range P.map)) (hc' : range c' ⊆ range P.map) :
    (P.singularHomologyπ (ModuleCat.of k k) (m + 1)).hom
        (((singularChains k).obj P.fst).moduleCatKerHomologyClass (by simp)
          ⟨(SingularCube.orderedChain c (ModuleCat.of k k)).hom 1 -
            (SingularCube.orderedChain c' (ModuleCat.of k k)).hom 1,
            SingularCube.d_orderedChain_sub_orderedChain_of_eqOn_boundary h⟩) =
      (P.singularChainComplex (ModuleCat.of k k)).homologyπ (m + 1)
        (orderedCycleOfCube k c hc) := by
  -- `TopPair.singularHomologyπ` is the map on homology of the quotient map of chains, which
  -- `rw` does not see through the abbreviation.
  erw [HomologicalComplex.homologyMap_moduleCatKerHomologyClass]
  rw [HomologicalComplex.moduleCatKerHomologyClass_apply]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk, iCycles_orderedCycleOfCube]
  have hb := orderedChainOfCube_eq_zero (k := k) hc'
  rw [orderedChainOfCube_def, singularRelπ_eq] at hb ⊢
  exact (map_sub _ _ _).trans ((congrArg (_ - ·) hb).trans (sub_zero _))

end TopPair

namespace TauCeti

variable {k : Type u} [Ring k]

/-- The map of pairs `(Iᵐ⁺¹, ∂Iᵐ⁺¹) ⟶ P` defined by a cube `c` of the ambient space of `P` that
sends the boundary of the cube into the subspace carries the coordinate cube class to the class of
the ordered triangulation cycle of `c`. -/
theorem singularHomologyMap_cubeBoundaryPairHom_coordinateCubeClass {P : TopPair.{u}} {m : ℕ}
    (c : SingularCube P.fst (m + 1)) (hc : MapsTo c (Cube.boundary (Fin (m + 1))) (range P.map)) :
    TopPair.singularHomologyMap (cubeBoundaryPairHom c hc) (ModuleCat.of k k) (m + 1)
        (coordinateCubeClass k m) =
      (P.singularChainComplex (ModuleCat.of k k)).homologyπ (m + 1)
        (TopPair.orderedCycleOfCube k c hc) := by
  -- The cube `c ∘ upCube` is `c`.
  have hcid := cubeBoundaryPairHom_fst_comp_upCube c hc
  rw [coordinateCubeClass_def, TopPair.singularHomologyMap, SSetPair.homologyMap,
    ← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]
  exact congrArg _ ((TopPair.cyclesMap_orderedCycleOfCube _ _ _ (by rw [hcid]; exact hc)).trans
    (by simp only [hcid]))

end TauCeti
