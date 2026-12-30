/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.Circle.OrbitCycle
public import SymplecticGeometry.AlgebraicTopology.Singular.PairHomotopy
public import TauCeti.Topology.Algebra.MulAction.ULift
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Homotopy.Affine

/-!
# The model relative cycle of $(\mathbb C, \mathbb C \setminus 0)$ over the unit circle

This file builds, for a ring `R` and an element `w` of the orientation module of the model circle
`SymplecticGeometry.PLCell.circle`, a relative singular `2`-cycle $z^{\mathbb C}_R(w)$ of the pair
$(\mathbb C, \mathbb C \setminus 0)$, written `TopPair.ofSubset ({0}ᶜ)` on `ULift ℂ`. It is the
model, over a single fibre, of `circleChains.thomFibreCycle` in
`Circle/Chains/ThomFibreCycle.lean`: the total space $E(Y)$ becomes the unit circle $S$ (the space
`ULift Circle`, on which `Circle` acts by multiplication), the base $B(Y)$ a point, and the
Borel line bundle the line `ULift ℂ`. Namely
$$z^{\mathbb C}_R(w) = -H_1(a) + c_* \beta,$$
where

* $a$ is the orbit cycle `SymplecticGeometry.orbitCycle _ R 1 w` of the point `1` of $S$, read in
  the relative chains of $(S, \emptyset)$;
* $H$ is the chain homotopy (`TopPair.Homotopy.singularChainComplexMap`) of the straight-line
  homotopy $(t, z) \mapsto t z$ (`circleChains.unitCircleHomotopy`, built from Mathlib's
  `ContinuousMap.Homotopy.affine`), a homotopy of maps of pairs
  $(S, \emptyset) \to (\mathbb C, \mathbb C \setminus 0)$ from the constant map at `0`, which
  factors through the point (`circleChains.unitCircleToPoint`, then
  `circleChains.pointToZero`), to the inclusion `circleChains.unitCircleIncl`;
* $\beta$ is the `2`-chain `SymplecticGeometry.orbitCyclePointChain` of the point, read in the
  relative chains of $(\mathrm{pt}, \emptyset)$, and $c$ is `circleChains.pointToZero`.

It is additive in `w` (`circleChains.modelThomCycle`). It is a relative cycle
(`circleChains.d_modelThomCycle`): by Hatcher's homotopy formula, in the form
`TopPair.Homotopy.d_neg_hom_add_singularChainComplexMap_f`, its boundary is the image of the
orbit cycle under the inclusion of $S$, which lands in $\mathbb C \setminus 0$ and so induces zero
on relative chains (`circleChains.singularChainComplexMap_unitCircleIncl`). It
commutes with a change of coefficients along a ring homomorphism
(`circleChains.restrictScalarsChainMap_f_modelThomCycle`), term by term as
`circleChains.restrictScalarsChainMap_f_thomFibreCycle` does.

## Main definitions

* `SymplecticGeometry.circleChains.unitCircleHomotopy`: the straight-line homotopy from the
  constant map at `0` to the inclusion of the unit circle, as maps of pairs.
* `SymplecticGeometry.circleChains.modelThomCycle R`: the relative `2`-chain $z^{\mathbb C}_R(w)$,
  as an additive map in `w`.

## Main results

* `SymplecticGeometry.circleChains.d_modelThomCycle`: it is a relative cycle.
* `SymplecticGeometry.circleChains.restrictScalarsChainMap_f_modelThomCycle`: it commutes with a
  change of coefficients.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1 (relative chains and
  the chain homotopy of a homotopy).
-/

public section

noncomputable section

universe u

namespace SymplecticGeometry.circleChains

open CategoryTheory TauCeti HomologicalComplex PLCell

/-- The inclusion of the unit circle into `ULift ℂ`, as a map of pairs from
$(S, \emptyset)$ to $(\mathbb C, \mathbb C \setminus 0)$. -/
def unitCircleIncl :
    TopPair.ofSubset (∅ : Set (TopCat.of (ULift.{u} Circle))) ⟶
      TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ))) :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨fun z ↦ ⟨(z.down : ℂ)⟩, by fun_prop⟩) (Set.mapsTo_empty _ _)

/-- The map of pairs from $(S, \emptyset)$ to the point with empty subspace. -/
def unitCircleToPoint :
    TopPair.ofSubset (∅ : Set (TopCat.of (ULift.{u} Circle))) ⟶
      TopPair.ofSubset (∅ : Set (TopCat.of PUnit.{u + 1})) :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩) (Set.mapsTo_empty _ _)

/-- The point `0` of `ULift ℂ`, as a map of pairs from the point with empty subspace to
$(\mathbb C, \mathbb C \setminus 0)$. -/
def pointToZero :
    TopPair.ofSubset (∅ : Set (TopCat.of PUnit.{u + 1})) ⟶
      TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ))) :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨fun _ ↦ 0, continuous_const⟩) (Set.mapsTo_empty _ _)

/-- On ambient spaces, the inclusion of the unit circle is `z ↦ z`. -/
@[simp]
theorem unitCircleIncl_fst :
    TopPair.Hom.fst unitCircleIncl.{u} = TopCat.ofHom ⟨fun z ↦ ⟨(z.down : ℂ)⟩, by fun_prop⟩ := by
  rw [unitCircleIncl, TopPair.ofSubsetMap_fst]

/-- On ambient spaces, the map to the point is constant. -/
@[simp]
theorem unitCircleToPoint_fst :
    TopPair.Hom.fst unitCircleToPoint.{u} =
      TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩ := by
  rw [unitCircleToPoint, TopPair.ofSubsetMap_fst]

/-- On ambient spaces, the map from the point is constant at `0`. -/
@[simp]
theorem pointToZero_fst :
    TopPair.Hom.fst pointToZero.{u} = TopCat.ofHom ⟨fun _ ↦ 0, continuous_const⟩ := by
  rw [pointToZero, TopPair.ofSubsetMap_fst]

/-- On ambient spaces, the inclusion of the unit circle sends `z` to `z`. -/
theorem unitCircleIncl_fst_apply
    (z : (TopPair.ofSubset (∅ : Set (TopCat.of (ULift.{u} Circle)))).fst) :
    TopPair.Hom.fst unitCircleIncl.{u} z = (⟨(z.down : ℂ)⟩ : ULift.{u} ℂ) := by
  rw [unitCircleIncl_fst]
  exact TopCat.ofHom_apply _ _

/-- On ambient spaces, the map to the point sends every point to the point. -/
theorem unitCircleToPoint_fst_apply
    (z : (TopPair.ofSubset (∅ : Set (TopCat.of (ULift.{u} Circle)))).fst) :
    TopPair.Hom.fst unitCircleToPoint.{u} z = PUnit.unit := by
  rw [unitCircleToPoint_fst]
  exact TopCat.ofHom_apply _ _

/-- On ambient spaces, the map from the point sends it to `0`. -/
theorem pointToZero_fst_apply (x : (TopPair.ofSubset (∅ : Set (TopCat.of PUnit.{u + 1}))).fst) :
    TopPair.Hom.fst pointToZero.{u} x = (0 : ULift.{u} ℂ) := by
  rw [pointToZero_fst]
  exact TopCat.ofHom_apply _ _

/-- **The straight-line homotopy from `0` to the unit circle**, $(t, z) \mapsto t z$, as a
homotopy of maps of pairs $(S, \emptyset) \to (\mathbb C, \mathbb C \setminus 0)$ from the
constant map at `0`, through the point, to the inclusion `unitCircleIncl`. It is Mathlib's
`ContinuousMap.Homotopy.affine`. -/
def unitCircleHomotopy :
    TopPair.Homotopy (unitCircleToPoint.{u} ≫ pointToZero) unitCircleIncl :=
  TopPair.Homotopy.ofHomotopyFst (ContinuousMap.Homotopy.affine (E := ULift.{u} ℂ) _ _)
    fun _ s ↦ s.property.elim

/-- On ambient spaces, the straight-line homotopy is Mathlib's affine homotopy from the
constant map at `0` to the inclusion. -/
@[simp]
theorem unitCircleHomotopy_fst :
    unitCircleHomotopy.{u}.fst = ContinuousMap.Homotopy.affine (E := ULift.{u} ℂ) _ _ := by
  rw [unitCircleHomotopy, TopPair.Homotopy.ofHomotopyFst_fst]

/-- On ambient spaces, the straight-line homotopy sends `(t, z)` to `t * z`. -/
theorem unitCircleHomotopy_fst_apply (p : unitInterval × ULift.{u} Circle) :
    unitCircleHomotopy.{u}.fst p = ⟨(p.1 : ℝ) * (p.2.down : ℂ)⟩ := by
  rw [unitCircleHomotopy, TopPair.Homotopy.ofHomotopyFst_fst_apply,
    ContinuousMap.Homotopy.affine_apply, AffineMap.lineMap_apply]
  rw [TopPair.Hom.fst_comp, TopCat.hom_comp, ContinuousMap.comp_apply, unitCircleIncl_fst_apply,
    unitCircleToPoint_fst_apply, pointToZero_fst_apply]
  refine ULift.ext ?_
  simp [Complex.real_smul]

/-- The inclusion of the unit circle induces zero on relative singular chains, since it lands
in $\mathbb C \setminus 0$. -/
theorem singularChainComplexMap_unitCircleIncl {C : Type*} [Category C] [Preadditive C]
    [Limits.HasCoproducts.{u} C] (M : C) :
    TopPair.singularChainComplexMap unitCircleIncl.{u} M = 0 :=
  TopPair.singularChainComplexMap_eq_zero_of_fac _ M
    (TopCat.ofHom ⟨fun z ↦ ⟨⟨(z.down : ℂ)⟩, by simp⟩, by fun_prop⟩)
    (by ext z; exact (unitCircleIncl_fst_apply z).symm)

variable (R : Type u) [Ring R]

/-- **The model relative cycle of $(\mathbb C, \mathbb C \setminus 0)$**: the relative singular
`2`-chain $-H_1(a) + c_* \beta$ of the pair `(ULift ℂ, ULift ℂ ∖ {0})`, where $a$ is the orbit
cycle `orbitCycle _ R 1 w` of the unit circle read in relative chains, $H$ the chain homotopy of
`unitCircleHomotopy`, $c$ the map `pointToZero`, and $\beta$ the chain `orbitCyclePointChain R _ w`
of the point read in relative chains. It is additive in `w`, and a relative cycle
(`d_modelThomCycle`). -/
def modelThomCycle :
    circle.orientation ⊤ →+
      ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularChainComplex
        (ModuleCat.of R R)).X 2 :=
  -(((unitCircleHomotopy.{u}.singularChainComplexMap
        (ModuleCat.of R R)).hom 1 2).hom.toAddMonoidHom.comp <|
      (((TopPair.ofSubset (∅ : Set (TopCat.of (ULift.{u} Circle)))).singularChainComplexπ
        (ModuleCat.of R R)).f 1).hom.toAddMonoidHom.comp
        (orbitCycle (TopCat.of (ULift.{u} Circle)) R ⟨1⟩)) +
    (((TopPair.singularChainComplexMap pointToZero.{u}
        (ModuleCat.of R R)).f 2).hom.toAddMonoidHom.comp <|
      (((TopPair.ofSubset (∅ : Set (TopCat.of PUnit.{u + 1}))).singularChainComplexπ
        (ModuleCat.of R R)).f 2).hom.toAddMonoidHom.comp
        (orbitCyclePointChain R (TopCat.of PUnit.{u + 1})))

variable {R}

theorem modelThomCycle_apply (w : circle.orientation ⊤) :
    modelThomCycle R w =
      -(unitCircleHomotopy.{u}.singularChainComplexMap (ModuleCat.of R R)).hom 1 2
          (((TopPair.ofSubset (∅ : Set (TopCat.of (ULift.{u} Circle)))).singularChainComplexπ
            (ModuleCat.of R R)).f 1 (orbitCycle (TopCat.of (ULift.{u} Circle)) R ⟨1⟩ w)) +
        (TopPair.singularChainComplexMap pointToZero.{u} (ModuleCat.of R R)).f 2
          (((TopPair.ofSubset (∅ : Set (TopCat.of PUnit.{u + 1}))).singularChainComplexπ
            (ModuleCat.of R R)).f 2 (orbitCyclePointChain R (TopCat.of PUnit.{u + 1}) w)) :=
  (rfl)

/-- **The model chain is a relative cycle**: the differential of the relative singular chains of
`(ULift ℂ, ULift ℂ ∖ {0})` sends `modelThomCycle R w` to zero. -/
theorem d_modelThomCycle (w : circle.orientation ⊤) :
    ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularChainComplex
      (ModuleCat.of R R)).d 2 1 (modelThomCycle R w) = 0 := by
  -- The image of the orbit cycle in the point, read in relative chains, by naturality of the
  -- quotient maps onto relative chains.
  have hn : ((TopPair.ofSubset (∅ : Set (TopCat.of PUnit.{u + 1}))).singularChainComplexπ
      (ModuleCat.of R R)).f 1
      (((singularChains R).map (TopPair.Hom.fst unitCircleToPoint.{u})).f 1
        (orbitCycle (TopCat.of (ULift.{u} Circle)) R ⟨1⟩ w)) =
      (TopPair.singularChainComplexMap unitCircleToPoint (ModuleCat.of R R)).f 1
        (((TopPair.ofSubset (∅ : Set (TopCat.of (ULift.{u} Circle)))).singularChainComplexπ
          (ModuleCat.of R R)).f 1 (orbitCycle (TopCat.of (ULift.{u} Circle)) R ⟨1⟩ w)) :=
    ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
      (TopPair.singularChainComplexπ_pair_naturality unitCircleToPoint (ModuleCat.of R R)) 1) _
  refine (TopPair.Homotopy.d_neg_hom_add_singularChainComplexMap_f (ModuleCat.of R R)
    unitCircleHomotopy (n := 1)
    (((TopPair.ofSubset (∅ : Set (TopCat.of (ULift.{u} Circle)))).singularChainComplexπ
      (ModuleCat.of R R)).f 1 (orbitCycle (TopCat.of (ULift.{u} Circle)) R ⟨1⟩ w))
    (((TopPair.ofSubset (∅ : Set (TopCat.of PUnit.{u + 1}))).singularChainComplexπ
      (ModuleCat.of R R)).f 2 (orbitCyclePointChain R (TopCat.of PUnit.{u + 1}) w))
    ((Hom.comm_apply _ 1 0 _).trans <| by
      exact (congrArg _ (singularChains_d_orbitCycle (Y := TopCat.of (ULift.{u} Circle)) (R := R)
        ⟨1⟩ w)).trans (map_zero _))
    ((Hom.comm_apply _ 2 1 _).trans ((congrArg _
      (singularChains_d_orbitCyclePointChain (Y := TopCat.of (ULift.{u} Circle)) (R := R)
        (P := TopCat.of PUnit.{u + 1})
        (TopPair.Hom.fst unitCircleToPoint.{u}) (⟨1⟩ : ULift.{u} Circle) w)).trans hn))).trans ?_
  rw [singularChainComplexMap_unitCircleIncl, zero_f]
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply]

/-- **The model cycle commutes with a change of coefficients**: the change of coefficients along a
ring homomorphism `f : R →+* S` (`SSetPair.restrictScalarsChainMap` along
`ModuleCat.unitToRestrictScalars f`) on the relative chains of `(ULift ℂ, ULift ℂ ∖ {0})` sends
`modelThomCycle R w` to `modelThomCycle S w`. -/
theorem restrictScalarsChainMap_f_modelThomCycle {S : Type u} [Ring S] (f : R →+* S)
    (w : circle.orientation ⊤) :
    (SSetPair.restrictScalarsChainMap f (ModuleCat.unitToRestrictScalars f)
      (TopPair.toSSetPair.obj (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))))).f 2
      (modelThomCycle R w) = modelThomCycle S w := by
  rw [modelThomCycle_apply, modelThomCycle_apply, map_add, map_neg,
    ← TopPair.Homotopy.restrictScalarsChainMap_f_comp_singularChainComplexMap_hom_apply]
  refine congrArg₂ (· + ·) (congrArg _ (congrArg _ ?_)) ?_
  · exact (SSetPair.chainComplexπ_f_restrictScalarsChainMap_f_apply f _
      (TopPair.toSSetPair.obj _) 1 _).trans
      (congrArg _
        (restrictScalarsChainMap_f_orbitCycle (Y := TopCat.of (ULift.{u} Circle)) f ⟨1⟩ w))
  · exact (SSetPair.chainComplexMap_f_restrictScalarsChainMap_apply f _
      (TopPair.toSSetPair.map _) 2 _).trans (congrArg _
      ((SSetPair.chainComplexπ_f_restrictScalarsChainMap_f_apply f _
        (TopPair.toSSetPair.obj _) 2 _).trans
        (congrArg _
          (restrictScalarsChainMap_f_orbitCyclePointChain (P := TopCat.of PUnit.{u + 1}) f w))))

end SymplecticGeometry.circleChains

end
