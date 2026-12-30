/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.FundamentalChain
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Basic
public import TauCeti.AlgebraicTopology.Singular.Circle
import SymplecticGeometry.AlgebraicTopology.Singular.Circle.Basic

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

## Main results

* `SymplecticGeometry.PLCell.liftCycles_toCircle_fundamentalSingularChain_circleOrientation`:
  the class in `H₁(Circle; ULift ℤ)` of the fundamental singular chain of the standard generator,
  pushed forward along `AddCircle.toCircle`, is `-(Circle.singularHomologyOneIso _).inv`.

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

/-- The edge of the triangulated circle with vertex set `s`. -/
private def circleCell (s : Finset (Fin (1 + 2))) (hs : s.Nonempty ∧ s ⊂ Finset.univ)
    (hc : s.card = 2) : RealizationCell circle.triangulation.K 1 :=
  ⟨⟨s, mem_standardSuccSimplexBoundary_iff.mpr hs⟩, hc⟩

/-- The edge `[0,1]` of the triangulated circle. -/
private def circleCell₀₁ : RealizationCell circle.triangulation.K 1 :=
  circleCell {0, 1} (by decide) (by decide)

/-- The edge `[1,2]` of the triangulated circle. -/
private def circleCell₁₂ : RealizationCell circle.triangulation.K 1 :=
  circleCell {1, 2} (by decide) (by decide)

/-- The edge `[0,2]` of the triangulated circle. -/
private def circleCell₀₂ : RealizationCell circle.triangulation.K 1 :=
  circleCell {0, 2} (by decide) (by decide)

private theorem circleCell₀₁_val_val : circleCell₀₁.val.val = ({0, 1} : Finset (Fin (1 + 2))) :=
  (rfl)

private theorem circleCell₁₂_val_val : circleCell₁₂.val.val = ({1, 2} : Finset (Fin (1 + 2))) :=
  (rfl)

private theorem circleCell₀₂_val_val : circleCell₀₂.val.val = ({0, 2} : Finset (Fin (1 + 2))) :=
  (rfl)

/-- The vertices of an edge `{a, b}` with `a < b`, in increasing order, are `a` and `b`. -/
private theorem vertexEmbedding_of_val_val_eq_pair {c : RealizationCell circle.triangulation.K 1}
    {a b : Fin 3} (h : c.val.val = {a, b}) (hab : a < b) :
    c.vertexEmbedding 0 = a ∧ c.vertexEmbedding 1 = b := by
  have h0 := c.vertexEmbedding_mem 0
  have h1 := c.vertexEmbedding_mem 1
  have hlt := c.strictMono_vertexEmbedding (show (0 : Fin 2) < 1 by decide)
  rw [h] at h0 h1
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1] at hlt ⊢ <;>
    first | exact ⟨rfl, rfl⟩ | exact absurd hlt (lt_irrefl _) | exact absurd hab (not_lt.2 hlt.le)

/-- On an edge, the barycentric coordinate of the image of `w` at the `i`-th vertex is the
weight of `w` at `i`. -/
private theorem coe_affineSimplexMap_apply {c : RealizationCell circle.triangulation.K 1}
    (w : StdSimplex ℝ (Fin 2)) (i : Fin 2) :
    ((c.affineSimplexMap w).val : Fin 3 → ℝ) (c.vertexEmbedding i) = w.weights i := by
  rw [RealizationCell.affineSimplexMap_apply_val, StdSimplex.weights_map]
  exact Finsupp.mapDomain_apply_of_injective c.vertexEmbedding.injective _ _

/-- On an edge, the barycentric coordinate of every point at the third vertex is `0`. -/
private theorem coe_affineSimplexMap_apply_of_ne {c : RealizationCell circle.triangulation.K 1}
    (w : StdSimplex ℝ (Fin 2)) {j : Fin 3} (h0 : c.vertexEmbedding 0 ≠ j)
    (h1 : c.vertexEmbedding 1 ≠ j) :
    ((c.affineSimplexMap w).val : Fin 3 → ℝ) j = 0 := by
  rw [RealizationCell.affineSimplexMap_apply_val, StdSimplex.weights_map]
  refine Finsupp.mapDomain_of_notMem_range _ _ ?_
  rintro ⟨i, rfl⟩
  fin_cases i <;> simp_all

/-- A point `y` of the realization goes to `x` in the circle if each affine lift
`addCircleLift j`, at a vertex `j` where the coordinate of `y` is positive, gives `x`. -/
private theorem addCircleHomeomorph_eq_of_forall
    {y : Realization (standardSuccSimplexBoundary 1)} {x : ℝ}
    (h : ∀ j : Fin 3, 0 < (y.val : Fin 3 → ℝ) j →
      ((addCircleLift j y.val : ℝ) : AddCircle (1 : ℝ)) = x) :
    addCircleHomeomorph y = x := by
  obtain ⟨j, hj⟩ := (standardSuccSimplexBoundary 1).exists_mem_openStarRealization y
  rw [addCircleHomeomorph_apply y ((mem_openStarRealization _).mp hj)]
  exact h j ((mem_openStarRealization _).mp hj)

/-- The lift to `ℝ` of the path along the edge `[0,1]`, carried to `Circle`. -/
private def liftPath₀₁ : C(I, ℝ) := ⟨fun t ↦ 2 * π * ((t : ℝ) / 3), by fun_prop⟩

/-- The lift to `ℝ` of the path along the edge `[1,2]`, carried to `Circle`. -/
private def liftPath₁₂ : C(I, ℝ) := ⟨fun t ↦ 2 * π * ((1 + t) / 3), by fun_prop⟩

/-- The lift to `ℝ` of the path along the edge `[0,2]`, carried to `Circle`. -/
private def liftPath₀₂ : C(I, ℝ) := ⟨fun t ↦ 2 * π * (-t / 3), by fun_prop⟩

private theorem toCircle_addCircleHomeomorph_affineSimplexMap₀₁ (w : StdSimplex ℝ (Fin 2)) :
    AddCircle.toCircle (addCircleHomeomorph (circleCell₀₁.affineSimplexMap w)) =
      Circle.exp (liftPath₀₁ (StdSimplex.homeomorphI w)) := by
  obtain ⟨h0, h1⟩ := vertexEmbedding_of_val_val_eq_pair (c := circleCell₀₁) (a := 0) (b := 1) rfl
    (by decide)
  have y0 := coe_affineSimplexMap_apply (c := circleCell₀₁) w 0
  have y1 := coe_affineSimplexMap_apply (c := circleCell₀₁) w 1
  have y2 := coe_affineSimplexMap_apply_of_ne (c := circleCell₀₁) w (j := 2)
    (by rw [h0]; decide) (by rw [h1]; decide)
  rw [h0] at y0
  rw [h1] at y1
  have hw : w.weights 0 + w.weights 1 = 1 := by simp
  rw [addCircleHomeomorph_eq_of_forall (x := w.weights 1 / 3), AddCircle.toCircle_apply_mk]
  · simp [liftPath₀₁, StdSimplex.homeomorphI_apply_coe]
  · intro j hj
    fin_cases j
    all_goals
      simp only [addCircleLift_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Fin.reduceAdd, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat] at hj ⊢
    · rw [y1, y2]; congr 1; ring
    · rw [y2, y0]; congr 1; linarith
    · rw [y2] at hj; exact absurd hj (lt_irrefl 0)

private theorem toCircle_addCircleHomeomorph_affineSimplexMap₁₂ (w : StdSimplex ℝ (Fin 2)) :
    AddCircle.toCircle (addCircleHomeomorph (circleCell₁₂.affineSimplexMap w)) =
      Circle.exp (liftPath₁₂ (StdSimplex.homeomorphI w)) := by
  obtain ⟨h0, h1⟩ := vertexEmbedding_of_val_val_eq_pair (c := circleCell₁₂) (a := 1) (b := 2) rfl
    (by decide)
  have y1 := coe_affineSimplexMap_apply (c := circleCell₁₂) w 0
  have y2 := coe_affineSimplexMap_apply (c := circleCell₁₂) w 1
  have y0 := coe_affineSimplexMap_apply_of_ne (c := circleCell₁₂) w (j := 0)
    (by rw [h0]; decide) (by rw [h1]; decide)
  rw [h0] at y1
  rw [h1] at y2
  have hw : w.weights 0 + w.weights 1 = 1 := by simp
  rw [addCircleHomeomorph_eq_of_forall (x := (1 + w.weights 1) / 3), AddCircle.toCircle_apply_mk]
  · simp [liftPath₁₂, StdSimplex.homeomorphI_apply_coe]
  · intro j hj
    fin_cases j
    all_goals
      simp only [addCircleLift_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Fin.reduceAdd, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat] at hj ⊢
    · rw [y0] at hj; exact absurd hj (lt_irrefl 0)
    · rw [y2, y0]; congr 1; ring
    · rw [y0, y1]; congr 1; linarith

private theorem toCircle_addCircleHomeomorph_affineSimplexMap₀₂ (w : StdSimplex ℝ (Fin 2)) :
    AddCircle.toCircle (addCircleHomeomorph (circleCell₀₂.affineSimplexMap w)) =
      Circle.exp (liftPath₀₂ (StdSimplex.homeomorphI w)) := by
  obtain ⟨h0, h1⟩ := vertexEmbedding_of_val_val_eq_pair (c := circleCell₀₂) (a := 0) (b := 2) rfl
    (by decide)
  have y0 := coe_affineSimplexMap_apply (c := circleCell₀₂) w 0
  have y2 := coe_affineSimplexMap_apply (c := circleCell₀₂) w 1
  have y1 := coe_affineSimplexMap_apply_of_ne (c := circleCell₀₂) w (j := 1)
    (by rw [h0]; decide) (by rw [h1]; decide)
  rw [h0] at y0
  rw [h1] at y2
  have hw : w.weights 0 + w.weights 1 = 1 := by simp
  rw [addCircleHomeomorph_eq_of_forall (x := -w.weights 1 / 3), AddCircle.toCircle_apply_mk]
  · simp [liftPath₀₂, StdSimplex.homeomorphI_apply_coe]
  · intro j hj
    fin_cases j
    all_goals
      simp only [addCircleLift_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Fin.reduceAdd, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat] at hj ⊢
    · rw [y1, y2]; congr 1; ring
    · rw [y1] at hj; exact absurd hj (lt_irrefl 0)
    · rw [y0, y1, show (2 + w.weights 0 - 0) / 3 = -w.weights 1 / 3 + 1 by linarith,
        AddCircle.coe_add_period]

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
triangulating complex. -/
private theorem fundamentalChain_circleOrientation :
    circle.fundamentalChain ⊤ circleOrientation =
      Finsupp.single circleCell₀₁ 1 + Finsupp.single circleCell₁₂ 1 -
        Finsupp.single circleCell₀₂ 1 := by
  refine OrderedSimplicialChain.toFinsetFinsupp_injective ?_
  ext s
  rw [toFinsetFinsupp_fundamentalChain, map_sub, map_add,
    OrderedSimplicialChain.toFinsetFinsupp_single, OrderedSimplicialChain.toFinsetFinsupp_single,
    OrderedSimplicialChain.toFinsetFinsupp_single, circleCell₀₁_val_val, circleCell₁₂_val_val,
    circleCell₀₂_val_val, sub_apply, add_apply]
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
      Finsupp.single circleCell₀₁ 1 + Finsupp.single circleCell₁₂ 1 -
        Finsupp.single circleCell₀₂ 1 := by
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
    singularChains_map_ιChainComplex _ _ toCircle_addCircleHomeomorph_affineSimplexMap₀₁,
    singularChains_map_ιChainComplex _ _ toCircle_addCircleHomeomorph_affineSimplexMap₁₂,
    singularChains_map_ιChainComplex _ _ toCircle_addCircleHomeomorph_affineSimplexMap₀₂]
  simp only [ModuleCat.hom_add, ModuleCat.hom_sub, LinearMap.add_apply, LinearMap.sub_apply]
  -- The two sides differ only in the additive structure, that of the singular chains on the left
  -- and that of the chains of the singular simplicial set on the right.
  rfl


/-! ### The homology class -/

/-- The fundamental singular chain of the standard generator of the orientation module of the
model circle, pushed forward to `Circle` along `AddCircle.toCircle`, is a cycle. -/
theorem d_toCircle_fundamentalSingularChain (w : circle.orientation ⊤) :
    ((singularChains (ULift.{0} ℤ)).obj (TopCat.of Circle)).d 1 0
      (((singularChains (ULift.{0} ℤ)).map
        (TopCat.ofHom ⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩)).f 1
        (circle.fundamentalSingularChain ⊤ w)) = 0 := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.Hom.comm, ModuleCat.comp_apply]
  exact (congrArg _ (d_circle_fundamentalSingularChain w)).trans (map_zero _)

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
          exact d_toCircle_fundamentalSingularChain circleOrientation) ≫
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
