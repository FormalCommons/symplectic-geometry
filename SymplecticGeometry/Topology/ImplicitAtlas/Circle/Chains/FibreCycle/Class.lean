/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.ThomFibreCycle
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Borel.FreeOrbit

/-!
# The homology class of the comparison map on the cycle of a fibre circle

For a circle pair `P` with pair $(Y, \emptyset)$, a point $v$ of $E(Y)$ and an element `w` of the
orientation module of the model circle, the comparison map `circleChains.thomComparison R` sends
the cone cycle `circleChains.fibreCycle R P v w` of the fibre circle through $v$ to an element of
degree `-1` of `circleChains.baseChains R`, a singular `0`-chain of $B(Y)$. This file shows that
this element is homologous to $c(w)$ times the class of the point $\pi(v)$, for an integer $c(w)$
that depends neither on `P`, nor on `v`, nor on the ring `R`.

The integer is `circleChains.fibreCycleCoeff w`: the augmentation of the element over `ULift ℤ`
at the free orbit pair `CirclePair.freeOrbit` and its point $(1, e_0)$, where $e_0$ is the base
point `TauCeti.MilnorTotalSpace.basepoint` of $ES^1$. It is additive in `w`, so
$c(-w) = -c(w)$ (`circleChains.fibreCycleCoeff_neg`).

The proof has three steps. Write $v = (x, e)$.

* The orbit morphism `CirclePair.orbitMap P x` from the free orbit pair sends $(1, e)$ to $v$
  (`circleBorel.totalSpaceMap_orbitMap_freeOrbitPoint`), so by
  `circleChains.circleChains_map_fibreCycle` and the naturality of `thomComparison`, the element
  at $(P, v)$ is the image of the element at $(S^1, (1, e))$.
* The augmentation is natural (`circleChains.baseChains_map_f_comp_baseChainsAugmentation`), so
  the augmentation at $(P, v)$ is that at $(S^1, (1, e))$. The space $E(S^1)$ is path connected,
  so the cycles at $(1, e)$ and $(1, e_0)$ differ by a boundary
  (`circleChains.exists_d_eq_fibreCycle_sub`), which the augmentation kills; and the
  augmentation at $(1, e_0)$ is the cast of the one over `ULift ℤ`
  (`circleChains.baseChainsAugmentation_thomComparison_app_f_fibreCycle_eq_intCast`), that is,
  of $c(w)$.
* The Borel space of the free orbit pair is path connected, so there the element is homologous
  to its augmentation times the class of a point
  (`circleChains.exists_d_eq_sub_smul_baseChainsPointClass`); the map of the orbit morphism
  carries this to `P`, sending point classes to point classes
  (`circleChains.baseChainsPointClass_comp_baseChains_map_f`).

The integer is fixed over `ULift ℤ` rather than by a sign condition on one of the two generators
of the orientation module, because such a condition says nothing over a ring in which $2 = 0$.

## Main definitions

All names below are in the namespace `SymplecticGeometry`.

* `circleChains.fibreCycleCoeff`: the integer $c(w)$, additive in `w`.

## Main results

* `circleChains.thomComparison_app_f_fibreCycle_eq_baseChains_map_f_orbitMap`:
  the comparison map on the cycle of a fibre circle is the image of that at the free orbit pair.
* `circleChains.baseChainsAugmentation_thomComparison_app_f_fibreCycle_eq_fibreCycleCoeff`: the
  augmentation of the comparison map on the cycle of a fibre circle is the cast of $c(w)$.
* `circleChains.exists_d_eq_thomComparison_app_f_fibreCycle_sub`: the
  comparison map on the cycle of a fibre circle is homologous to $c(w)$ times the class of
  $\pi(v)$.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.1][Pardon2016] (equivariant homology
  through the Borel construction).
* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1 (the augmentation
  and the homology in degree `0` of a path-connected space).
-/

public section

noncomputable section

universe u

namespace SymplecticGeometry.circleChains

open CategoryTheory HomologicalComplex CirclePair circleBorel PLCell

attribute [local instance] CirclePair.mulAction CirclePair.continuousSMul

/-- The point $(1, e_0)$ of $E(S^1)$ for the free orbit pair, with $e_0$ the base point of
$ES^1$, at which `fibreCycleCoeff` is computed. -/
def fibreCycleCoeffPoint : (forget.obj (total.obj freeOrbit.{u})).fst :=
  freeOrbitPoint (TauCeti.MilnorTotalSpace.basepoint Circle)

lemma fibreCycleCoeffPoint_def :
    fibreCycleCoeffPoint.{u} = freeOrbitPoint (TauCeti.MilnorTotalSpace.basepoint Circle) :=
  (rfl)

/-- **The integer of the cycle of a fibre circle**: for `w` in the orientation module of the model
circle, the augmentation `baseChainsAugmentation` of the image under `thomComparison (ULift ℤ)` of
the cycle `fibreCycle (ULift ℤ) freeOrbit fibreCycleCoeffPoint w` of the free orbit pair, as an
integer. It is additive in `w`. Over every commutative ring and at every circle pair with empty
subspace and every point, the comparison map on the cycle of a fibre circle has augmentation the
cast of this integer (`baseChainsAugmentation_thomComparison_app_f_fibreCycle_eq_fibreCycleCoeff`)
and is homologous to it times the class of a point
(`exists_d_eq_thomComparison_app_f_fibreCycle_sub`). -/
def fibreCycleCoeff : circle.orientation ⊤ →+ ℤ :=
  (AddEquiv.ulift (α := ℤ)).toAddMonoidHom.comp <|
    (baseChainsAugmentation (ULift.{u} ℤ) freeOrbit).hom.toAddMonoidHom.comp <|
      (((thomComparison (ULift.{u} ℤ)).app freeOrbit).f (-1)).hom.toAddMonoidHom.comp
        (fibreCycle (ULift.{u} ℤ) freeOrbit fibreCycleCoeffPoint)

lemma fibreCycleCoeff_apply (w : circle.orientation ⊤) :
    fibreCycleCoeff.{u} w =
      (baseChainsAugmentation (ULift.{u} ℤ) freeOrbit
        (((thomComparison (ULift.{u} ℤ)).app freeOrbit).f (-1)
          (fibreCycle (ULift.{u} ℤ) freeOrbit fibreCycleCoeffPoint w))).down :=
  (rfl)

/-- $c(-w) = -c(w)$. -/
theorem fibreCycleCoeff_neg (w : circle.orientation ⊤) :
    fibreCycleCoeff.{u} (-w) = -fibreCycleCoeff.{u} w :=
  map_neg _ w

variable {K : Type u} [CommRing K] {P : CirclePair.{u}}

/-- **Reduction to the free orbit pair**: for a circle pair `P`, a point $v = (x, e)$ of $E(Y)$
and `w` in the orientation module of the model circle, the image under `thomComparison K` of
`fibreCycle K P v w` is the image, under the map of `baseChains K` along the orbit morphism
`orbitMap P x`, of the image under `thomComparison K` of the cycle of the fibre circle through
$(1, e)$ (`circleBorel.freeOrbitPoint e`) in the free orbit pair. -/
theorem thomComparison_app_f_fibreCycle_eq_baseChains_map_f_orbitMap (v : totalSpace P)
    (w : circle.orientation ⊤) :
    ((thomComparison K).app P).f (-1) (fibreCycle K P v w) =
      ((baseChains K).map (orbitMap P v.1)).f (-1)
        (((thomComparison K).app freeOrbit).f (-1)
          (fibreCycle K freeOrbit (freeOrbitPoint v.2.down) w)) := by
  -- The orbit morphism sends the cycle through `(1, e)` to the one through `v`.
  have h : ((circleChains K).map (orbitMap P v.1)).f (-1)
      (fibreCycle K freeOrbit (freeOrbitPoint v.2.down) w) = fibreCycle K P v w :=
    (circleChains_map_fibreCycle (freeOrbitPoint v.2.down) (orbitMap P v.1) w).trans
      (congrArg (fibreCycle K P · w) ((ConcreteCategory.congr_hom (total_map_fst _) _).trans
        (totalSpaceMap_orbitMap_freeOrbitPoint v)))
  rw [← h, ← ModuleCat.comp_apply, ← comp_f, (thomComparison K).naturality, comp_f,
    ModuleCat.comp_apply]

/-- At the free orbit pair, the augmentation of the comparison map on the cycle of a fibre circle
does not depend on the point: $E(S^1)$ is path connected, so two such cycles differ by a
boundary. -/
private lemma baseChainsAugmentation_thomComparison_app_f_fibreCycle_freeOrbit
    (v v' : totalSpace freeOrbit.{u}) (w : circle.orientation ⊤) :
    baseChainsAugmentation K freeOrbit
        (((thomComparison K).app freeOrbit).f (-1) (fibreCycle K freeOrbit v w)) =
      baseChainsAugmentation K freeOrbit
        (((thomComparison K).app freeOrbit).f (-1) (fibreCycle K freeOrbit v' w)) := by
  obtain ⟨x, hx⟩ := exists_d_eq_fibreCycle_sub (R := K) (PathConnectedSpace.joined v v') w
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← hx, ← Hom.comm_apply,
    d_comp_baseChainsAugmentation_apply]

/-- **The augmentation of the comparison map on the cycle of a fibre circle is $c(w)$**: for a
circle pair `P` with empty subspace, a point `v` of $E(Y)$, `w` in the orientation module of the
model circle and a commutative ring `K`, the augmentation `baseChainsAugmentation K P` of the
image under `thomComparison K` of `fibreCycle K P v w` is the cast of `fibreCycleCoeff w`. -/
theorem baseChainsAugmentation_thomComparison_app_f_fibreCycle_eq_fibreCycleCoeff
    [IsEmpty (forget.obj P).snd] (v : (forget.obj (total.obj P)).fst) (w : circle.orientation ⊤) :
    baseChainsAugmentation K P (((thomComparison K).app P).f (-1) (fibreCycle K P v w)) =
      (fibreCycleCoeff.{u} w : K) :=
  (congrArg (baseChainsAugmentation K P)
    (thomComparison_app_f_fibreCycle_eq_baseChains_map_f_orbitMap (v : totalSpace P) w)).trans <|
  (baseChains_map_f_comp_baseChainsAugmentation_apply _ _).trans <|
  (baseChainsAugmentation_thomComparison_app_f_fibreCycle_freeOrbit _ fibreCycleCoeffPoint w).trans
    (baseChainsAugmentation_thomComparison_app_f_fibreCycle_eq_intCast _ w)

/-- **The comparison map on the cycle of a fibre circle is $c(w)$ times a point**: for a circle
pair `P` with empty subspace, a point `v` of $E(Y)$, `w` in the orientation module of the model
circle and a commutative ring `K`, the image under `thomComparison K` of `fibreCycle K P v w`
differs from `fibreCycleCoeff w` times the class of the point $\pi(v)$ of $B(Y)$ by the
differential of an element of `(baseChains K).obj P` in degree `-2`. -/
theorem exists_d_eq_thomComparison_app_f_fibreCycle_sub [IsEmpty (forget.obj P).snd]
    (v : (forget.obj (total.obj P)).fst) (w : circle.orientation ⊤) :
    ∃ y : ((baseChains K).obj P).X (-2), ((baseChains K).obj P).d (-2) (-1) y =
      ((thomComparison K).app P).f (-1) (fibreCycle K P v w) -
        (fibreCycleCoeff.{u} w : K) • baseChainsPointClass K P (quotientMap P v) 1 := by
  let v' : totalSpace P := v
  have hx := thomComparison_app_f_fibreCycle_eq_baseChains_map_f_orbitMap (K := K) v' w
  have hc := baseChainsAugmentation_thomComparison_app_f_fibreCycle_eq_fibreCycleCoeff (K := K) v w
  obtain ⟨y, hy⟩ := exists_d_eq_sub_smul_baseChainsPointClass
    (((thomComparison K).app freeOrbit).f (-1)
      (fibreCycle K freeOrbit (freeOrbitPoint v'.2.down) w))
    (quotientMap freeOrbit (freeOrbitPoint v'.2.down))
  refine ⟨((baseChains K).map (orbitMap P v'.1)).f (-2) y, ?_⟩
  -- The point `(1, e)` goes to `v'` under the orbit morphism, hence its orbit to that of `v'`.
  have hb : baseSpaceMap (orbitMap P v'.1) (quotientMap freeOrbit (freeOrbitPoint v'.2.down)) =
      quotientMap P v' := by
    rw [baseSpaceMap_quotientMap_apply, totalSpaceMap_orbitMap_freeOrbitPoint]
  have hc' := (baseChains_map_f_comp_baseChainsAugmentation_apply _ _).symm.trans
    ((congrArg (baseChainsAugmentation K P) hx).symm.trans hc)
  rw [Hom.comm_apply, hy, map_sub, map_smul, baseChainsPointClass_comp_baseChains_map_f_apply, hb,
    hc', ← hx]

end SymplecticGeometry.circleChains

end
