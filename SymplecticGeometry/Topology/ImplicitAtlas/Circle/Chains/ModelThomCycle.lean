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
public import Mathlib.Algebra.Homology.ConcreteCategory
public import SymplecticGeometry.Analysis.Complex.RadialProjection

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

The connecting map of the pair sends the class of $z^{\mathbb C}_R(w)$ in
$H_2(\mathbb C, \mathbb C \setminus 0; R)$ to the class of the orbit cycle $a$, read in
$\mathbb C \setminus 0$ along the inclusion `circleChains.unitCircleToCompl`, with sign `+1`
(`circleChains.singularHomologyδ_modelThomCycle`). The chain $-H(a) + c_* \beta$ on the ambient
space lifts $z^{\mathbb C}_R(w)$, and by the homotopy formula its boundary is the image of $a$;
Mathlib's description of the connecting map of a short exact sequence of complexes
(`CategoryTheory.ShortComplex.ShortExact.δ_apply`) takes the class of the boundary of a lift, with
no sign. Radial projection onto the unit circle (`circleChains.complRadialProjection`, which is
`Circle.radialProjection` read through `ULift`) is the identity on the unit circle, so after it
the class is that of $a$ in $H_1(S; R)$
(`circleChains.complRadialProjection_singularHomologyδ_modelThomCycle`).
The sign is fixed over every ring `R`, `ULift ℤ` included.

## Main definitions

* `SymplecticGeometry.circleChains.unitCircleHomotopy`: the straight-line homotopy from the
  constant map at `0` to the inclusion of the unit circle, as maps of pairs.
* `SymplecticGeometry.circleChains.modelThomCycle R`: the relative `2`-chain $z^{\mathbb C}_R(w)$,
  as an additive map in `w`.
* `SymplecticGeometry.circleChains.unitCircleToCompl`: the inclusion of the unit circle into
  $\mathbb C \setminus 0$.
* `SymplecticGeometry.circleChains.complRadialProjection`: radial projection of
  $\mathbb C \setminus 0$ onto the unit circle.

## Main results

* `SymplecticGeometry.circleChains.d_modelThomCycle`: it is a relative cycle.
* `SymplecticGeometry.circleChains.restrictScalarsChainMap_f_modelThomCycle`: it commutes with a
  change of coefficients.
* `SymplecticGeometry.circleChains.singularHomologyδ_modelThomCycle`: the connecting map sends its
  class to the class of the orbit cycle of the unit circle in $\mathbb C \setminus 0$.
* `SymplecticGeometry.circleChains.complRadialProjection_singularHomologyδ_modelThomCycle`: followed
  by radial projection, it sends the class to that of the orbit cycle in $H_1(S)$.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1 (relative chains and
  the chain homotopy of a homotopy, and the connecting map of a pair).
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

/-- The inclusion of the unit circle into $\mathbb C \setminus 0$, the subspace of the pair
`TopPair.ofSubset ({0}ᶜ)` on `ULift ℂ`. -/
def unitCircleToCompl :
    TopCat.of (ULift.{u} Circle) ⟶
      (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).snd :=
  TopCat.ofHom ⟨fun z ↦ ⟨⟨(z.down : ℂ)⟩, by simp⟩, by fun_prop⟩

/-- The inclusion of the unit circle into $\mathbb C \setminus 0$ sends `z` to `z`. -/
theorem unitCircleToCompl_apply (z : ULift.{u} Circle) :
    unitCircleToCompl.{u} z = ⟨⟨(z.down : ℂ)⟩, by simp⟩ :=
  TopCat.ofHom_apply _ _

/-- The inclusion of the unit circle into $\mathbb C \setminus 0$, followed by the inclusion of
$\mathbb C \setminus 0$ into `ULift ℂ`, is the inclusion `unitCircleIncl` on ambient spaces. -/
theorem unitCircleToCompl_comp_map :
    unitCircleToCompl.{u} ≫ (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).map =
      TopPair.Hom.fst unitCircleIncl.{u} := by
  ext z
  exact (unitCircleIncl_fst_apply z).symm

/-- The inclusion of the unit circle induces zero on relative singular chains, since it lands
in $\mathbb C \setminus 0$. -/
theorem singularChainComplexMap_unitCircleIncl {C : Type*} [Category C] [Preadditive C]
    [Limits.HasCoproducts.{u} C] (M : C) :
    TopPair.singularChainComplexMap unitCircleIncl.{u} M = 0 :=
  TopPair.singularChainComplexMap_eq_zero_of_fac _ M unitCircleToCompl unitCircleToCompl_comp_map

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


/-! ### The connecting map on the class of the model cycle -/

/-- The image of the orbit cycle of the unit circle in the singular chains of
$\mathbb C \setminus 0$ is a cycle. -/
theorem d_map_unitCircleToCompl_orbitCycle (w : circle.orientation ⊤) :
    ((singularChains R).obj (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).snd).d 1 0
      (((singularChains R).map unitCircleToCompl.{u}).f 1
        (orbitCycle (TopCat.of (ULift.{u} Circle)) R ⟨1⟩ w)) = 0 := by
  rw [Hom.comm_apply, singularChains_d_orbitCycle, map_zero]

/-- **The connecting map on the class of the model cycle.** The connecting map
$H_2(\mathbb C, \mathbb C \setminus 0; R) \to H_1(\mathbb C \setminus 0; R)$ of the pair
`(ULift ℂ, ULift ℂ ∖ {0})` (`TopPair.singularHomologyδ`) sends the class of the relative cycle
`modelThomCycle R w` to the class of the orbit cycle `orbitCycle _ R 1 w` of the unit circle,
read in $\mathbb C \setminus 0$ along `unitCircleToCompl`, with sign `+1`.

The chain $-H(a) + c_* \beta$, with $H$ the absolute chain homotopy of the straight-line homotopy,
lifts `modelThomCycle R w` to the chains of `ULift ℂ`, and by the homotopy formula its boundary is
the image $\iota_* a$ of the orbit cycle under the inclusion of the unit circle; the connecting map
of a short exact sequence of complexes sends the class of a relative cycle to the class of the
boundary of any lift (Mathlib's `CategoryTheory.ShortComplex.ShortExact.δ_apply`), with no sign. -/
theorem singularHomologyδ_modelThomCycle (w : circle.orientation ⊤) :
    (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularHomologyδ
        (ModuleCat.of R R) 2 1 rfl
      (((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularChainComplex
        (ModuleCat.of R R)).homologyπ 2
        (cyclesMk ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularChainComplex
          (ModuleCat.of R R)) (i := 2) (modelThomCycle R w) 1 (ChainComplex.next_nat_succ 1)
          (d_modelThomCycle w))) =
      ((singularChains R).obj
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).snd).homologyπ 1
        (cyclesMk ((singularChains R).obj
          (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).snd) (i := 1)
          (((singularChains R).map unitCircleToCompl.{u}).f 1
            (orbitCycle (TopCat.of (ULift.{u} Circle)) R ⟨1⟩ w)) 0 (ChainComplex.next_nat_succ 0)
          (d_map_unitCircleToCompl_orbitCycle w)) := by
  set P := TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))
  set a := orbitCycle (TopCat.of (ULift.{u} Circle)) R ⟨1⟩ w
  set β := orbitCyclePointChain R (TopCat.of PUnit.{u + 1}) w
  -- The lift of the model cycle to the absolute chains of `ULift ℂ`. The `show` reads the chain
  -- homotopy's value, a chain of `TopCat.toSSet.obj P.fst`, as a singular chain, so that the sum
  -- is formed in one module.
  set z : ((singularChains R).obj P.fst).X 2 :=
    -(show ((singularChains R).obj P.fst).X 2 from
      (unitCircleHomotopy.{u}.fst.toSSet.chainComplexMap (ModuleCat.of R R)).hom 1 2 a) +
    ((singularChains R).map (TopPair.Hom.fst pointToZero.{u})).f 2 β
  have hz : (P.singularChainComplexπ (ModuleCat.of R R)).f 2 z = modelThomCycle R w := by
    rw [modelThomCycle_apply]
    refine (map_add _ _ _).trans ?_
    refine congrArg₂ (· + ·) ((map_neg _ _).trans (congrArg _ ?_)) ?_
    · exact (ConcreteCategory.congr_hom (TopPair.Homotopy.singularChainComplexMap_hom
        unitCircleHomotopy.{u} (ModuleCat.of R R) 1 2) a).symm
    · exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
        (TopPair.singularChainComplexπ_pair_naturality pointToZero.{u} (ModuleCat.of R R)) 2) β
  -- The homotopy formula at the cycle `a`: `d H(a) = c_* (pt_* a) - ι_* a`.
  have hH : ((singularChains R).obj P.fst).d 2 1
      ((unitCircleHomotopy.{u}.fst.toSSet.chainComplexMap (ModuleCat.of R R)).hom 1 2 a) =
      ((singularChains R).map (TopPair.Hom.fst pointToZero.{u})).f 1
        (((singularChains R).map (TopPair.Hom.fst unitCircleToPoint.{u})).f 1 a) -
      ((singularChains R).map (TopPair.Hom.fst unitCircleIncl.{u})).f 1 a := by
    -- The second terms differ only in how the chain map of the inclusion is written, as
    -- `SSet.chainComplexMap` or as `(singularChains R).map`, which agree by definition.
    refine ((unitCircleHomotopy.{u}.fst.toSSet.chainComplexMap
      (ModuleCat.of R R)).d_hom_apply_of_d_eq_zero a
      (singularChains_d_orbitCycle (Y := TopCat.of (ULift.{u} Circle)) (R := R) ⟨1⟩ w)).trans
      (congrArg₂ _ ?_ rfl)
    rw [← TauCeti.singularChainComplexFunctor_obj_map, TopPair.Hom.fst_comp, Functor.map_comp,
      comp_f]
    exact ModuleCat.comp_apply _ _ _
  have hd : ((singularChains R).map P.map).f 1
      (((singularChains R).map unitCircleToCompl.{u}).f 1 a) =
      ((singularChains R).obj P.fst).d 2 1 z := by
    rw [map_add, map_neg, Hom.comm_apply]
    erw [hH, singularChains_d_orbitCyclePointChain (Y := TopCat.of (ULift.{u} Circle)) (R := R)
      (P := TopCat.of PUnit.{u + 1}) (TopPair.Hom.fst unitCircleToPoint.{u}) ⟨1⟩ w]
    rw [← ModuleCat.comp_apply, ← comp_f, ← Functor.map_comp, unitCircleToCompl_comp_map, neg_sub]
    exact (sub_add_cancel _ _).symm
  exact ((TopPair.toSSetPair.obj P).shortExact_chainComplexShortComplex (ModuleCat.of R R)).δ_apply
    2 1 rfl _ _ z hz _ hd 0 (ChainComplex.next_nat_succ 0)

/-- Radial projection $z \mapsto z / |z|$ of $\mathbb C \setminus 0$, the subspace of the pair
`TopPair.ofSubset ({0}ᶜ)` on `ULift ℂ`, onto the unit circle `ULift Circle`: the map
`Circle.radialProjection`, read through `ULift`. -/
def complRadialProjection :
    (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).snd ⟶
      TopCat.of (ULift.{u} Circle) :=
  TopCat.ofHom ⟨fun z ↦ ⟨Circle.radialProjection ⟨z.val.down, fun h ↦ z.property (ULift.ext h)⟩⟩,
    by fun_prop⟩

/-- Radial projection of $\mathbb C \setminus 0$ onto the unit circle is
`Circle.radialProjection`, read through `ULift`. -/
theorem complRadialProjection_apply
    (z : (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).snd) :
    complRadialProjection.{u} z =
      ⟨Circle.radialProjection ⟨z.val.down, fun h ↦ z.property (ULift.ext h)⟩⟩ :=
  TopCat.ofHom_apply _ _

/-- Radial projection is the identity on the unit circle. -/
@[simp]
theorem unitCircleToCompl_comp_complRadialProjection :
    unitCircleToCompl.{u} ≫ complRadialProjection.{u} = 𝟙 _ := by
  ext z
  rw [TopCat.comp_app, unitCircleToCompl_apply, complRadialProjection_apply, TopCat.id_app]
  simp

/-- **The connecting map on the class of the model cycle, followed by radial projection.** The
connecting map of the pair `(ULift ℂ, ULift ℂ ∖ {0})`, followed by radial projection onto the unit
circle (`complRadialProjection`), sends the class of the relative cycle `modelThomCycle R w` to
the class in $H_1(S; R)$ of the orbit cycle `orbitCycle _ R 1 w`, with sign `+1`. This is
`singularHomologyδ_modelThomCycle`, since radial projection is the identity on the unit circle. -/
theorem complRadialProjection_singularHomologyδ_modelThomCycle
    (w : circle.orientation ⊤) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) 1).obj (ModuleCat.of R R)).map
        complRadialProjection.{u}
      ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularHomologyδ
        (ModuleCat.of R R) 2 1 rfl
        (((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularChainComplex
          (ModuleCat.of R R)).homologyπ 2
          (cyclesMk ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularChainComplex
            (ModuleCat.of R R)) (i := 2) (modelThomCycle R w) 1 (ChainComplex.next_nat_succ 1)
            (d_modelThomCycle w)))) =
      ((singularChains R).obj (TopCat.of (ULift.{u} Circle))).homologyπ 1
        (cyclesMk ((singularChains R).obj (TopCat.of (ULift.{u} Circle))) (i := 1)
          (orbitCycle (TopCat.of (ULift.{u} Circle)) R ⟨1⟩ w) 0 (ChainComplex.next_nat_succ 0)
          (singularChains_d_orbitCycle _ w)) := by
  rw [singularHomologyδ_modelThomCycle, singularHomologyFunctor_obj_map_eq_homologyMap]
  refine ((ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom
    (homologyπ_naturality ((singularChains R).map complRadialProjection.{u}) 1) _)).trans
    ((ConcreteCategory.comp_apply _ _ _).trans (congrArg _ ?_))
  refine (ModuleCat.mono_iff_injective (iCycles _ 1)).1 inferInstance ?_
  rw [← ConcreteCategory.comp_apply, cyclesMap_i, ConcreteCategory.comp_apply]
  refine (congrArg _ (i_cyclesMk (C := ModuleCat R) _ _ _ _ _)).trans
    (Eq.trans ?_ (i_cyclesMk (C := ModuleCat R) _ _ _ _ _).symm)
  rw [← ConcreteCategory.comp_apply, ← comp_f, ← Functor.map_comp,
    unitCircleToCompl_comp_complRadialProjection, CategoryTheory.Functor.map_id, id_f]
  exact ConcreteCategory.id_apply _

end SymplecticGeometry.circleChains

end
