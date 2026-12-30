/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.FundamentalChain
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.Circle.OrbitCycle
public import TauCeti.AlgebraicTopology.Singular.Circle
import SymplecticGeometry.AlgebraicTopology.Singular.Circle.Basic
import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic

/-!
# The homology class of the standard generator of the model circle

The model circle `SymplecticGeometry.PLCell.circle` is `AddCircle 1`, triangulated by the boundary
of the standard `2`-simplex through `OrderedTriangulation.addCircleHomeomorph`, which sends the
edge from the vertex `j` to the vertex `j + 1` affinely onto the arc `[j/3, (j+1)/3]`. The
standard generator `SymplecticGeometry.PLCell.circleOrientation` of the orientation module of its
stratum is the `1`-cycle `[0,1] + [1,2] - [0,2]`. This file computes the homology class of its
fundamental singular chain, pushed forward to `Circle` along `AddCircle.toCircle`: it is
`-(Circle.singularHomologyOneIso _).inv`, minus the generator of `H₁(Circle)` that Tau Ceti fixes,
which is the complex orientation of the circle
(`Circle.singularHomologyOneIso_inv_eq_complexOrientation`). So the sign `ε` with
`[w₀] = ε • generator` is `-1`.

The proof reads each edge as a path: the affine singular simplex of the edge, carried to `Circle`,
is the singular `1`-simplex `TauCeti.TopCat.simplex₁ (Circle.exp ∘ θ)` of an explicit lift `θ` to
`ℝ`, namely `t ↦ 2πt/3` on `[0,1]`, `t ↦ 2π(1 + t)/3` on `[1,2]` and `t ↦ -2πt/3` on `[0,2]`
(the vertex `0` of Mathlib's standard `1`-simplex is the first vertex of the edge). These three
lifts close up after one counterclockwise turn, and `Circle.liftCycles_simplex₁_exp_comp_homologyπ`
gives the class of such a cycle. The sign agrees with
`AddCircle.ιHomology₁_circuitSimplex_comp_map_toCircle`, by which the circuit `t ↦ [t]` of
`AddCircle 1`, which the generator runs along, is carried to minus the generator.

The singular cycle `SymplecticGeometry.orbitCycle` of the orbit of `1` under the action of
`Circle` on itself also lifts the universe and casts the coefficients; with coefficients
`ULift ℤ` in universe `0` neither changes anything, which is checked on single simplices with
Tau Ceti's `TauCeti.singularChains_addMonoidHom_ext`.

## Main results

* `SymplecticGeometry.PLCell.liftCycles_toCircle_fundamentalSingularChain_circleOrientation`:
  the class in `H₁(Circle; ULift ℤ)` of the fundamental singular chain of the standard generator,
  pushed forward along `AddCircle.toCircle`, is `-(Circle.singularHomologyOneIso _).inv`.
* `SymplecticGeometry.PLCell.fundamentalChain_circleOrientation`: the fundamental chain of the
  standard generator is `[0,1] + [1,2] - [0,2]` in `circle.triangulation.K`, with the edges
  `AbstractSimplicialComplex.RealizationCell.edge`.
* `SymplecticGeometry.orbitCycle_one`: the singular cycle
  `orbitCycle (TopCat.of Circle) (ULift ℤ) 1 w` of the orbit of `1` is that pushforward, so its
  class is the same (`SymplecticGeometry.liftCycles_orbitCycle_one_circleOrientation`).

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), §2.1, the map from simplicial to
  singular chains, and §2.A, `H₁` and loops.
-/

public section

noncomputable section

open CategoryTheory TauCeti AbstractSimplicialComplex Convexity Real
open scoped unitInterval

namespace SymplecticGeometry.PLCell

open OrderedTriangulation

/-! ### The edges of the model circle as paths -/

/-- The edge `{a, b}` with `a < b`, read in the circle and carried to `Circle`, is the path
`Circle.exp ∘ θ`, if its point with weights `w` is the point of the edge from the vertex
`addCircleVertex k` to the next one with weight `u t` on the next vertex, where
`t = StdSimplex.homeomorphI w`, and `θ t = 2π (k + u t)/3`. -/
private theorem toCircle_addCircleHomeomorph_affineSimplexMap
    {c : RealizationCell circle.triangulation.K 1} {a b : Fin 3} (hc : c.val.val = {a, b})
    (hab : a < b) (k : ℤ) (u : I → ℝ) (hu : ∀ t, u t ∈ Set.Icc (0 : ℝ) 1)
    (hpt : ∀ w : StdSimplex ℝ (Fin 2),
      Pi.single a (w.weights 0) + Pi.single b (w.weights 1) =
        addCircleEdgePoint (addCircleVertex k) (u (StdSimplex.homeomorphI w)))
    (θ : C(I, ℝ)) (hθ : ∀ t, θ t = 2 * π * ((k + u t) / 3)) (w : StdSimplex ℝ (Fin 2)) :
    AddCircle.toCircle (addCircleHomeomorph (c.affineSimplexMap w)) =
      Circle.exp (θ (StdSimplex.homeomorphI w)) := by
  rw [addCircleHomeomorph_eq_of_coe_eq_addCircleEdgePoint (hu _)
    (by rw [RealizationCell.affineSimplexMap_apply_val_of_val_val_eq_pair hc hab w,
      FunLike.coe_add, Finsupp.coe_single, Finsupp.coe_single, hpt w]),
    AddCircle.toCircle_apply_mk, hθ]
  congr 1
  ring

/-- The lift to `ℝ` of the path along the edge `[0,1]`, carried to `Circle`. -/
private def liftPath₀₁ : C(I, ℝ) := ⟨fun t ↦ 2 * π * ((t : ℝ) / 3), by fun_prop⟩

/-- The lift to `ℝ` of the path along the edge `[1,2]`, carried to `Circle`. -/
private def liftPath₁₂ : C(I, ℝ) := ⟨fun t ↦ 2 * π * ((1 + t) / 3), by fun_prop⟩

/-- The lift to `ℝ` of the path along the edge `[0,2]`, carried to `Circle`. -/
private def liftPath₀₂ : C(I, ℝ) := ⟨fun t ↦ 2 * π * (-t / 3), by fun_prop⟩

private theorem toCircle_addCircleHomeomorph_affineSimplexMap₀₁
    {c : RealizationCell circle.triangulation.K 1}
    (hc : c.val.val = ({0, 1} : Finset (Fin (1 + 2)))) (w : StdSimplex ℝ (Fin 2)) :
    AddCircle.toCircle (addCircleHomeomorph (c.affineSimplexMap w)) =
      Circle.exp (liftPath₀₁ (StdSimplex.homeomorphI w)) :=
  toCircle_addCircleHomeomorph_affineSimplexMap hc (by decide) 0 (fun t ↦ t)
    (fun t ↦ t.property) (fun w ↦ by
      have hv : addCircleVertex 0 = 0 := Fin.ext (by have := natCast_val_addCircleVertex 0; omega)
      have hw : w.weights 0 = 1 - w.weights 1 := eq_sub_of_add_eq (by simp)
      rw [addCircleEdgePoint_def, hv]
      funext j
      fin_cases j <;> simp [StdSimplex.homeomorphI_apply_coe, hw])
    liftPath₀₁ (fun t ↦ by simp [liftPath₀₁]) w

private theorem toCircle_addCircleHomeomorph_affineSimplexMap₁₂
    {c : RealizationCell circle.triangulation.K 1}
    (hc : c.val.val = ({1, 2} : Finset (Fin (1 + 2)))) (w : StdSimplex ℝ (Fin 2)) :
    AddCircle.toCircle (addCircleHomeomorph (c.affineSimplexMap w)) =
      Circle.exp (liftPath₁₂ (StdSimplex.homeomorphI w)) :=
  toCircle_addCircleHomeomorph_affineSimplexMap hc (by decide) 1 (fun t ↦ t)
    (fun t ↦ t.property) (fun w ↦ by
      have hv : addCircleVertex 1 = 1 := Fin.ext (by have := natCast_val_addCircleVertex 1; omega)
      have hw : w.weights 0 = 1 - w.weights 1 := eq_sub_of_add_eq (by simp)
      rw [addCircleEdgePoint_def, hv]
      funext j
      fin_cases j <;> simp [StdSimplex.homeomorphI_apply_coe, hw])
    liftPath₁₂ (fun t ↦ by simp [liftPath₁₂]) w

private theorem toCircle_addCircleHomeomorph_affineSimplexMap₀₂
    {c : RealizationCell circle.triangulation.K 1}
    (hc : c.val.val = ({0, 2} : Finset (Fin (1 + 2)))) (w : StdSimplex ℝ (Fin 2)) :
    AddCircle.toCircle (addCircleHomeomorph (c.affineSimplexMap w)) =
      Circle.exp (liftPath₀₂ (StdSimplex.homeomorphI w)) :=
  toCircle_addCircleHomeomorph_affineSimplexMap hc (by decide) (-1)
    (fun t ↦ 1 - t) (fun t ↦ (unitInterval.symm t).property) (fun w ↦ by
      have hv : addCircleVertex (-1) = 2 :=
        Fin.ext (by have := natCast_val_addCircleVertex (-1); omega)
      have hw : w.weights 0 = 1 - w.weights 1 := eq_sub_of_add_eq (by simp)
      rw [addCircleEdgePoint_def, hv]
      funext j
      fin_cases j <;> simp [StdSimplex.homeomorphI_apply_coe, hw])
    liftPath₀₂ (fun t ↦ by simp [liftPath₀₂]; ring) w

/-! ### The fundamental singular chain of the standard generator -/

/-- The map `AddCircle.toCircle` from the model circle to `Circle`. -/
private abbrev toCircleHom : TopCat.of circle ⟶ TopCat.of Circle :=
  TopCat.ofHom ⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩

/-- The singular chain of an edge, carried to `Circle`, is the singular `1`-simplex of a path
`Circle.exp ∘ θ` that agrees with it pointwise. -/
private theorem singularChains_map_ιChainComplex (c : RealizationCell circle.triangulation.K 1)
    (θ : C(I, ℝ)) (h : ∀ w : StdSimplex ℝ (Fin 2),
      AddCircle.toCircle (addCircleHomeomorph (c.affineSimplexMap w)) =
        Circle.exp (θ (StdSimplex.homeomorphI w))) (a : ULift.{0} ℤ) :
    (((singularChains (ULift.{0} ℤ)).map
        (TopCat.ofHom circle.triangulation.e.toContinuousMap ≫ toCircleHom)).f 1).hom
      (((TopCat.toSSet.obj (TopCat.of (Realization circle.triangulation.K))).ιChainComplex
        (R := ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ)) c.affineSingularSimplex).hom a) =
    ((TopCat.toSSet.obj (TopCat.of Circle)).ιChainComplex
        (R := ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ))
        (TopCat.simplex₁ (Circle.exp.comp θ))).hom a := by
  have hσ : (TopCat.toSSet.map (TopCat.ofHom circle.triangulation.e.toContinuousMap ≫
      toCircleHom)).app _ c.affineSingularSimplex = TopCat.simplex₁ (Circle.exp.comp θ) := by
    apply ((TopCat.of Circle).toSSetObjEquiv _).injective
    rw [TopCat.toSSetObjEquiv_toSSet_map_app, RealizationCell.toSSetObjEquiv_affineSingularSimplex,
      TopCat.toSSetObjEquiv_simplex₁]
    ext w
    exact congrArg Subtype.val (h w)
  have key : (TopCat.toSSet.obj (TopCat.of (Realization circle.triangulation.K))).ιChainComplex
        (R := ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ)) c.affineSingularSimplex ≫
      ((singularChains (ULift.{0} ℤ)).map
        (TopCat.ofHom circle.triangulation.e.toContinuousMap ≫ toCircleHom)).f 1 =
      (TopCat.toSSet.obj (TopCat.of Circle)).ιChainComplex
        (TopCat.simplex₁ (Circle.exp.comp θ)) := by
    rw [← hσ]
    exact SSet.ι_chainComplexMap_f _ _ _ _ _
  exact congr(($key).hom a)

/-- The fundamental chain of the standard generator is `[0,1] + [1,2] - [0,2]`, read in the
triangulating complex `circle.triangulation.K`. -/
theorem fundamentalChain_circleOrientation :
    circle.fundamentalChain ⊤ circleOrientation =
      Finsupp.single (RealizationCell.edge (a := 0) (b := 1)
          (mem_standardSuccSimplexBoundary_iff.mpr (by decide)) (by decide)) 1 +
        Finsupp.single (RealizationCell.edge (a := 1) (b := 2)
          (mem_standardSuccSimplexBoundary_iff.mpr (by decide)) (by decide)) 1 -
        Finsupp.single (RealizationCell.edge (a := 0) (b := 2)
          (mem_standardSuccSimplexBoundary_iff.mpr (by decide)) (by decide)) 1 := by
  refine OrderedSimplicialChain.toFinsetFinsupp_injective ?_
  ext s
  rw [toFinsetFinsupp_fundamentalChain, map_sub, map_add,
    OrderedSimplicialChain.toFinsetFinsupp_single, OrderedSimplicialChain.toFinsetFinsupp_single,
    OrderedSimplicialChain.toFinsetFinsupp_single, RealizationCell.edge_val_val,
    RealizationCell.edge_val_val, RealizationCell.edge_val_val, sub_apply, add_apply]
  by_cases h₀₁ : s = ({0, 1} : Finset (Fin (1 + 2)))
  · subst h₀₁
    rw [toFinsetFinsupp_circleOrientation_apply_zero_one]
    simp +decide
  by_cases h₁₂ : s = ({1, 2} : Finset (Fin (1 + 2)))
  · subst h₁₂
    rw [toFinsetFinsupp_circleOrientation_apply_one_two]
    simp +decide
  by_cases h₀₂ : s = ({0, 2} : Finset (Fin (1 + 2)))
  · subst h₀₂
    rw [toFinsetFinsupp_circleOrientation_apply_zero_two]
    simp +decide
  rw [toFinsetFinsupp_circleOrientation_apply_of_ne h₀₁ h₁₂ h₀₂, Finsupp.single_eq_of_ne h₀₁,
    Finsupp.single_eq_of_ne h₁₂, Finsupp.single_eq_of_ne h₀₂]
  simp

/-- The fundamental singular chain of the standard generator, carried to `Circle`, is the sum
of the singular `1`-simplices of the paths `Circle.exp ∘ θ` along the three edges, with the
signs of `[0,1] + [1,2] - [0,2]`. -/
private theorem singularChains_map_fundamentalSingularChain_circleOrientation :
    ((singularChains (ULift.{0} ℤ)).map toCircleHom).f 1
        (circle.fundamentalSingularChain ⊤ circleOrientation) =
      ((TopCat.toSSet.obj (TopCat.of Circle)).ιChainComplex
          (R := ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ))
          (TopCat.simplex₁ (Circle.exp.comp liftPath₀₁)) +
        (TopCat.toSSet.obj (TopCat.of Circle)).ιChainComplex
          (TopCat.simplex₁ (Circle.exp.comp liftPath₁₂)) -
        (TopCat.toSSet.obj (TopCat.of Circle)).ιChainComplex
          (TopCat.simplex₁ (Circle.exp.comp liftPath₀₂))).hom 1 := by
  have hchain : Finsupp.mapRange (ULift.ringEquiv.symm : ℤ ≃+* ULift.{0} ℤ).toRingHom
      (map_zero _) (circle.fundamentalChain ⊤ circleOrientation) =
      Finsupp.single (RealizationCell.edge (a := 0) (b := 1)
          (mem_standardSuccSimplexBoundary_iff.mpr (by decide)) (by decide)) 1 +
        Finsupp.single (RealizationCell.edge (a := 1) (b := 2)
          (mem_standardSuccSimplexBoundary_iff.mpr (by decide)) (by decide)) 1 -
        Finsupp.single (RealizationCell.edge (a := 0) (b := 2)
          (mem_standardSuccSimplexBoundary_iff.mpr (by decide)) (by decide)) 1 := by
    rw [fundamentalChain_circleOrientation, Finsupp.mapRange_sub (map_sub _),
      Finsupp.mapRange_add (map_add _), Finsupp.mapRange_single, Finsupp.mapRange_single,
      Finsupp.mapRange_single, map_one]
  rw [fundamentalSingularChain_apply, hchain]
  -- The singular chains of a space are the chains of its singular simplicial set, and the
  -- affine singular chains land in the latter; `erw` matches the two.
  erw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, ← Functor.map_comp]
  rw [map_sub, map_add, affineSingularChainLinearMap_single, affineSingularChainLinearMap_single,
    affineSingularChainLinearMap_single]
  erw [map_sub, map_add,
    singularChains_map_ιChainComplex _ _
      (toCircle_addCircleHomeomorph_affineSimplexMap₀₁ (RealizationCell.edge_val_val _ _)),
    singularChains_map_ιChainComplex _ _
      (toCircle_addCircleHomeomorph_affineSimplexMap₁₂ (RealizationCell.edge_val_val _ _)),
    singularChains_map_ιChainComplex _ _
      (toCircle_addCircleHomeomorph_affineSimplexMap₀₂ (RealizationCell.edge_val_val _ _))]
  simp only [ModuleCat.hom_add, ModuleCat.hom_sub, LinearMap.add_apply, LinearMap.sub_apply]
  -- The two sides differ only in the additive structure, that of the singular chains on the left
  -- and that of the chains of the singular simplicial set on the right.
  rfl

/-! ### The homology class -/

/-- **The homology class of the standard generator of the model circle.** The fundamental
singular chain of the standard generator `[0,1] + [1,2] - [0,2]` of the orientation module of
the model circle, pushed forward to `Circle` along `AddCircle.toCircle`, is a `1`-cycle whose
class in `H₁(Circle; ULift ℤ)` is minus the generator `(Circle.singularHomologyOneIso _).inv`,
the complex orientation of the circle. Here the class is the composite of the map
`a ↦ a • x` from the coefficients to the cycles with the projection to homology. -/
theorem liftCycles_toCircle_fundamentalSingularChain_circleOrientation :
    ((singularChains (ULift.{0} ℤ)).obj (TopCat.of Circle)).liftCycles
        (ConcreteCategory.ofHom (C := ModuleCat (ULift.{0} ℤ)) (X := ModuleCat.of _ (ULift.{0} ℤ))
          (Y := ((singularChains (ULift.{0} ℤ)).obj (TopCat.of Circle)).X 1)
          (LinearMap.toSpanSingleton (ULift.{0} ℤ)
          (((singularChains (ULift.{0} ℤ)).obj (TopCat.of Circle)).X 1)
          (((singularChains (ULift.{0} ℤ)).map
            (TopCat.ofHom ⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩)).f 1
            (circle.fundamentalSingularChain ⊤ circleOrientation))))
        0 (by simp) (by
          refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
          rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
            LinearMap.toSpanSingleton_apply_one, ModuleCat.hom_zero, LinearMap.zero_apply]
          exact singularChains_d_map_fundamentalSingularChain toCircleHom circleOrientation) ≫
      ((singularChains (ULift.{0} ℤ)).obj (TopCat.of Circle)).homologyπ 1 =
    -(Circle.singularHomologyOneIso (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ))).inv := by
  have h := Circle.liftCycles_simplex₁_exp_comp_homologyπ
    (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ)) liftPath₁₂ liftPath₀₂ liftPath₀₁
    (by simp [liftPath₀₁, liftPath₀₂]) (by simp [liftPath₀₁, liftPath₁₂])
    (by simp [liftPath₁₂, liftPath₀₂]; ring)
  refine Eq.trans ?_ h
  congr 2
  rw [sub_add_eq_add_sub, add_comm ((TopCat.toSSet.obj (TopCat.of Circle)).ιChainComplex
    (R := ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ)) (TopCat.simplex₁ (Circle.exp.comp liftPath₁₂)))]
  ext
  rw [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply_one,
    singularChains_map_fundamentalSingularChain_circleOrientation]
  -- The two sides differ only in how the chains of `Circle` are written, as singular chains on
  -- the left and as chains of the singular simplicial set on the right.
  rfl


end SymplecticGeometry.PLCell

/-! ### The singular cycle of the orbit of `1` -/

namespace SymplecticGeometry

open PLCell

/-- The singular cycle of the orbit of `1` under the action of `Circle` on itself, with
coefficients `ULift ℤ`, is the fundamental singular chain of the model circle pushed forward along
`AddCircle.toCircle`: the change of universe and of coefficients in `orbitCycle` does nothing
here, and the orbit map of `1` is `AddCircle.toCircle`. -/
theorem orbitCycle_one (w : circle.orientation ⊤) :
    orbitCycle (TopCat.of Circle) (ULift.{0} ℤ) 1 w =
      ((singularChains (ULift.{0} ℤ)).map
        (TopCat.ofHom ⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩)).f 1
        (circle.fundamentalSingularChain ⊤ w) := by
  rw [orbitCycle_apply]
  -- Both sides are additive in the chain of the model circle; compare them on simplices.
  have h := singularChains_addMonoidHom_ext (R := ULift.{0} ℤ) ULift.ringEquiv
    (f := (((singularChains (ULift.{0} ℤ)).map
      (circleOrbitMap (1 : TopCat.of Circle))).f 1).hom.toAddMonoidHom.comp
        (TopCat.uliftIntCastChainsHom.{0, 0} (ULift.{0} ℤ) (TopCat.of circle) 1))
    (g := (((singularChains (ULift.{0} ℤ)).map
      (TopCat.ofHom ⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩)).f 1).hom.toAddMonoidHom)
    (fun s ↦ by
      simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
        TopCat.uliftIntCastChainsHom_simplexChain, singularChains_map_f_simplexChain]
      congr 1
      apply ((TopCat.of Circle).toSSetObjEquiv _).injective
      refine ContinuousMap.ext fun x ↦ ?_
      rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app, ContinuousMap.comp_apply,
        circleOrbitMap_apply, smul_eq_mul, mul_one, TopCat.toSSetUliftIso_inv_app_apply,
        Equiv.apply_symm_apply, ContinuousMap.comp_apply, Equiv.symm_apply_apply,
        TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app, ContinuousMap.comp_apply]
      -- Both sides are `AddCircle.toCircle` at the point of the simplex: on the left that point is
      -- lifted along `TopCat.uliftFunctorObjHomeo`, which is `ULift.up`, and lowered again.
      rfl)
  exact DFunLike.congr_fun h _

/-- **The homology class of the orbit cycle of the standard generator.** The singular cycle
`orbitCycle (TopCat.of Circle) (ULift ℤ) 1 circleOrientation` of the orbit of `1` under the
action of `Circle` on itself has class `-(Circle.singularHomologyOneIso _).inv` in
`H₁(Circle; ULift ℤ)`, minus the complex orientation of the circle. This is
`PLCell.liftCycles_toCircle_fundamentalSingularChain_circleOrientation` through
`orbitCycle_one`. -/
theorem liftCycles_orbitCycle_one_circleOrientation :
    ((singularChains (ULift.{0} ℤ)).obj (TopCat.of Circle)).liftCycles
        (ConcreteCategory.ofHom (C := ModuleCat (ULift.{0} ℤ)) (X := ModuleCat.of _ (ULift.{0} ℤ))
          (Y := ((singularChains (ULift.{0} ℤ)).obj (TopCat.of Circle)).X 1)
          (LinearMap.toSpanSingleton (ULift.{0} ℤ)
          (((singularChains (ULift.{0} ℤ)).obj (TopCat.of Circle)).X 1)
          (orbitCycle (TopCat.of Circle) (ULift.{0} ℤ) 1 circleOrientation)))
        0 (by simp) (by
          refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
          rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
            LinearMap.toSpanSingleton_apply_one, ModuleCat.hom_zero, LinearMap.zero_apply]
          exact singularChains_d_orbitCycle 1 circleOrientation) ≫
      ((singularChains (ULift.{0} ℤ)).obj (TopCat.of Circle)).homologyπ 1 =
    -(Circle.singularHomologyOneIso (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ))).inv := by
  rw [← liftCycles_toCircle_fundamentalSingularChain_circleOrientation]
  simp only [orbitCycle_one]

end SymplecticGeometry
