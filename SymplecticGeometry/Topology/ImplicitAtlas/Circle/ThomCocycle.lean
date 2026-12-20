/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.LineBundle.Basic
public import TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv
import TauCeti.Topology.VectorBundle.Orientation.ThomClass
import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
import TauCeti.Topology.VectorBundle.Thom.Homology

/-!
# A natural Thom cocycle of the Borel line bundle

For a circle pair `P`, the Borel line bundle `SymplecticGeometry.circleBorel.lineBundle P` is a
complex line bundle over $B(Y)$, so a real vector bundle of rank `finrank ℝ (ULift ℂ) = 2`. This
file gives it a relative singular cocycle of that degree on its Thom pair
`TauCeti.thomPair (ULift ℂ) (lineBundle P)`, with coefficients in a commutative ring `K`, whose
class is a Thom class (`TauCeti.IsThomClass`), and which is natural in equivariant maps of circle
pairs as a cocycle, not only as a class.

An equivariant map `f : P ⟶ Q` induces the map of Borel line bundles
`SymplecticGeometry.circleBorel.lineBundleMap f`, a complex linear isomorphism on each fibre. As a
fibrewise real isomorphism it gives, by Tau Ceti's `TauCeti.thomPairMapOfFiberwise`, the map of
Thom pairs `SymplecticGeometry.circleBorel.thomPairMap f`, which respects identities and
composites; Thom classes pull back along it
(`TauCeti.IsThomClass.singularCohomologyMap_thomPairMap`, from Tau Ceti's
`TauCeti.IsThomClass.thomPairMapOfFiberwise`).

Cocycles representing a class are not unique, so choosing one for each circle pair would not be
natural. Instead one cocycle is chosen for the one-point circle pair
`SymplecticGeometry.CirclePair.point`, which is terminal: a Thom class there exists by Tau Ceti's
`TauCeti.VectorBundleOrientation.exists_isThomClass` for the orientation
`TauCeti.VectorBundleOrientation.complex` of a complex bundle, and it is the class of a cocycle
`SymplecticGeometry.circleBorel.pointThomCocycle K`. The Thom cocycle
`SymplecticGeometry.circleBorel.thomCocycle K P` is its pull-back along `thomPairMap` of the
morphism `SymplecticGeometry.CirclePair.toPoint P`. Its class is a Thom class since Thom classes
pull back to Thom classes, and it is natural on the nose
(`SymplecticGeometry.circleBorel.cyclesMap_thomCocycle`): for `f : P ⟶ Q`, the composite of `f`
with the morphism from `Q` to the point is the morphism from `P` to the point, and `thomPairMap`
respects composites.

The class of `thomCocycle K P` is a Thom class, but which one is a choice made once, at the point;
the Euler class (`TauCeti.eulerClass`) of the Borel line bundle that goes with these cocycles is
the Euler class of this class.

## Main definitions

* `SymplecticGeometry.circleBorel.thomPairMap`: the map of Thom pairs of Borel line bundles
  induced by an equivariant map of circle pairs.
* `SymplecticGeometry.circleBorel.thomCocycle`: the Thom cocycle of the Borel line bundle.

## Main results

* `SymplecticGeometry.circleBorel.isThomClass_thomCocycle`: its class is a Thom class.
* `SymplecticGeometry.circleBorel.cyclesMap_thomCocycle`: it is natural in equivariant maps, and
  `SymplecticGeometry.circleBorel.singularCochainComplexMap_f_iCycles_thomCocycle` says the same
  of the underlying cochains.
* `SymplecticGeometry.circleBorel.singularCohomologyMap_eulerClass_thomCocycle`: the Euler class
  of the Borel line bundle, taken of the class of the Thom cocycle, is natural in equivariant maps,
  by Tau Ceti's `TauCeti.eulerClass_thomPairMapOfFiberwise`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9 and §10 (the Thom class and its naturality under bundle maps).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.1][Pardon2016] (equivariant homology
  through the Borel construction).
-/

public section

noncomputable section

universe u

open Bundle CategoryTheory Module TauCeti

namespace SymplecticGeometry

namespace circleBorel

attribute [local instance] CirclePair.mulAction

-- The zero of the fibres of `lineBundle P`, which `thomPair` takes, is found through their
-- additive monoid, as in Tau Ceti's theorems on Thom pairs, which take `AddCommMonoid` and build
-- `Zero` from it, and not through the default path of `AddCommGroup`, which goes through
-- `NegZeroClass`. Applied to a cocycle stated with the default path, a theorem such as
-- `TauCeti.quasiIso_pushforwardCapChainMap_thomPair` has to find its `AddCommMonoid` argument
-- by unfolding the fibres, and times out; with this path it reads it off (see the `example` at
-- the end of the file).
attribute [local instance high] AddZero.toZero AddZeroClass.toAddZero AddMonoid.toAddZeroClass
  AddCommMonoid.toAddMonoid

variable {P Q R : CirclePair.{u}}

/-- **The map of Thom pairs of Borel line bundles** induced by an equivariant map of circle pairs
`f : P ⟶ Q`: the map `lineBundleMap f` from the Thom pair of `lineBundle P`, its total space
and the complement of its zero section, to that of `lineBundle Q` (`thomPairMap_fst_apply`). It
is Tau Ceti's map of Thom pairs of the fibrewise real isomorphisms `lineBundleMapEquiv f`. -/
def thomPairMap (f : P ⟶ Q) :
    thomPair (ULift.{u} ℂ) (lineBundle P) ⟶ thomPair (ULift.{u} ℂ) (lineBundle Q) :=
  thomPairMapOfFiberwise (E := lineBundle Q) (E' := lineBundle P) (F := ULift.{u} ℂ)
    (F' := ULift.{u} ℂ) (g := orbitSpaceMap f)
    (φ := fun b ↦ (lineBundleMapEquiv f b).restrictScalars ℝ) (continuous_lineBundleMapEquiv f)

/-- The map of Thom pairs of Borel line bundles is Tau Ceti's `thomPairMapOfFiberwise` of the
fibrewise real isomorphisms underlying `lineBundleMapEquiv f`. -/
theorem thomPairMap_def (f : P ⟶ Q) :
    thomPairMap f = thomPairMapOfFiberwise (E := lineBundle Q) (E' := lineBundle P)
      (F := ULift.{u} ℂ) (F' := ULift.{u} ℂ) (g := orbitSpaceMap f)
    (φ := fun b ↦ (lineBundleMapEquiv f b).restrictScalars ℝ) (continuous_lineBundleMapEquiv f) :=
  (rfl)

/-- On total spaces, the map of Thom pairs of Borel line bundles is `lineBundleMap f`. -/
@[simp]
theorem thomPairMap_fst_apply (f : P ⟶ Q) (v : TotalSpace (ULift.{u} ℂ) (lineBundle P)) :
    TopPair.Hom.fst (thomPairMap f) v = lineBundleMap f v := by
  rw [thomPairMap_def]
  exact (thomPairMapOfFiberwise_fst_apply _ v).trans
    (lineBundleMap_eq_lineBundleMapEquiv f v).symm

/-- The identity of a circle pair induces the identity of the Thom pair of its Borel line
bundle. -/
@[simp]
theorem thomPairMap_id : thomPairMap (𝟙 P) = 𝟙 _ :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun v ↦ by
    rw [thomPairMap_fst_apply, lineBundleMap_id, TopPair.Hom.fst_id, TopCat.id_app, id_eq])

/-- **Functoriality.** The map of Thom pairs induced by a composite of equivariant maps is the
composite of the induced maps. -/
theorem thomPairMap_comp (f : P ⟶ Q) (f' : Q ⟶ R) :
    thomPairMap (f ≫ f') = thomPairMap f ≫ thomPairMap f' :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun v ↦ by
    rw [TopPair.Hom.fst_comp, TopCat.comp_app, thomPairMap_fst_apply, thomPairMap_fst_apply,
      thomPairMap_fst_apply, lineBundleMap_comp, Function.comp_apply])

/-- **Thom classes pull back along the maps of Borel line bundles.** For an equivariant map of
circle pairs `f : P ⟶ Q`, the pull-back along `thomPairMap f` of a Thom class of the Borel line
bundle of `Q` is a Thom class of the Borel line bundle of `P`. -/
theorem _root_.TauCeti.IsThomClass.singularCohomologyMap_thomPairMap {C : Type*} [Category* C]
    [Limits.HasCoproducts.{u} C] [Abelian C] {R : C} {k : Type*} [Ring k] [Linear k C] {M : C}
    (f : P ⟶ Q) {c : (thomPair (ULift.{u} ℂ) (lineBundle Q)).singularCohomology R k M
      (finrank ℝ (ULift.{u} ℂ))}
    (hc : IsThomClass (ULift.{u} ℂ) (lineBundle Q) c) :
    IsThomClass (ULift.{u} ℂ) (lineBundle P)
      (TopPair.singularCohomologyMap (thomPairMap f) _ c) := by
  rw [thomPairMap_def]
  apply IsThomClass.thomPairMapOfFiberwise
  exact hc

variable (K : Type u) [CommRing K]

/-- The Borel line bundle of the one-point circle pair has a cocycle whose class is a Thom class:
a Thom class exists for the complex orientation (`TauCeti.VectorBundleOrientation.complex`), and
every class is the class of a cocycle. -/
private theorem exists_isThomClass_homologyπ_point :
    ∃ φ : ((thomPair (ULift.{u} ℂ) (lineBundle CirclePair.point)).singularCochainComplex
        (ModuleCat.of K K) K (ModuleCat.of K K)).cycles (finrank ℝ (ULift.{u} ℂ)),
      IsThomClass (ULift.{u} ℂ) (lineBundle CirclePair.point)
        (((thomPair (ULift.{u} ℂ) (lineBundle CirclePair.point)).singularCochainComplex
          (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ (finrank ℝ (ULift.{u} ℂ)) φ) := by
  obtain ⟨u, hu⟩ := VectorBundleOrientation.exists_isThomClass
    (by rw [Fintype.card_fin, finrank_real_eq_two_mul_finrank_complex])
    (VectorBundleOrientation.complex (ULift.{u} ℂ) (lineBundle CirclePair.point)) K
  obtain ⟨φ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ _ u
  exact ⟨φ, hu⟩

/-- A cocycle of the Thom pair of the Borel line bundle of the one-point circle pair, of degree
`finrank ℝ (ULift ℂ)`, that is `2`, whose class is a Thom class (`isThomClass_pointThomCocycle`).
It is chosen once; the cocycles `thomCocycle K P` of all circle pairs are its pull-backs. -/
def pointThomCocycle :
    ((thomPair (ULift.{u} ℂ) (lineBundle CirclePair.point)).singularCochainComplex
      (ModuleCat.of K K) K (ModuleCat.of K K)).cycles (finrank ℝ (ULift.{u} ℂ)) :=
  (exists_isThomClass_homologyπ_point K).choose

/-- The class of `pointThomCocycle K` is a Thom class of the Borel line bundle of the one-point
circle pair. -/
theorem isThomClass_pointThomCocycle :
    IsThomClass (ULift.{u} ℂ) (lineBundle CirclePair.point)
      (((thomPair (ULift.{u} ℂ) (lineBundle CirclePair.point)).singularCochainComplex
        (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ (finrank ℝ (ULift.{u} ℂ))
        (pointThomCocycle K)) :=
  (exists_isThomClass_homologyπ_point K).choose_spec

/-- **The Thom cocycle of the Borel line bundle** of a circle pair `P`, with coefficients in a
commutative ring `K`: the pull-back of `pointThomCocycle K` along the map of Thom pairs
`thomPairMap (CirclePair.toPoint P)` induced by the morphism to the one-point circle pair. It is a
cocycle of degree `finrank ℝ (ULift ℂ)`, that is `2`, whose class is a Thom class
(`isThomClass_thomCocycle`), and it is natural in equivariant maps on the nose
(`cyclesMap_thomCocycle`). -/
def thomCocycle (P : CirclePair.{u}) :
    ((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex
      (ModuleCat.of K K) K (ModuleCat.of K K)).cycles (finrank ℝ (ULift.{u} ℂ)) :=
  HomologicalComplex.cyclesMap
    (TopPair.singularCochainComplexMap (thomPairMap (CirclePair.toPoint P)))
    (finrank ℝ (ULift.{u} ℂ)) (pointThomCocycle K)

/-- The Thom cocycle of `P` is the pull-back of `pointThomCocycle K` along
`thomPairMap (CirclePair.toPoint P)`. -/
theorem thomCocycle_def (P : CirclePair.{u}) :
    thomCocycle K P = HomologicalComplex.cyclesMap
      (TopPair.singularCochainComplexMap (thomPairMap (CirclePair.toPoint P)))
      (finrank ℝ (ULift.{u} ℂ)) (pointThomCocycle K) :=
  (rfl)

/-- The Thom cocycle of the one-point circle pair is `pointThomCocycle K`. -/
@[simp]
theorem thomCocycle_point : thomCocycle K CirclePair.point = pointThomCocycle K := by
  rw [thomCocycle_def, CirclePair.toPoint_point, thomPairMap_id,
    TopPair.singularCochainComplexMap_id, HomologicalComplex.cyclesMap_id, ModuleCat.id_apply]

/-- **The class of the Thom cocycle is a Thom class** of the Borel line bundle. -/
theorem isThomClass_thomCocycle (P : CirclePair.{u}) :
    IsThomClass (ULift.{u} ℂ) (lineBundle P)
      (((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex
        (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ (finrank ℝ (ULift.{u} ℂ))
        (thomCocycle K P)) := by
  rw [thomCocycle_def, ← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyπ_naturality,
    ConcreteCategory.comp_apply]
  exact (isThomClass_pointThomCocycle K).singularCohomologyMap_thomPairMap _

/-- **Naturality of the Thom cocycle.** For an equivariant map of circle pairs `f : P ⟶ Q`, the
pull-back of the Thom cocycle of `Q` along the map of Thom pairs `thomPairMap f` is the Thom
cocycle of `P`. -/
@[simp]
theorem cyclesMap_thomCocycle (f : P ⟶ Q) :
    HomologicalComplex.cyclesMap (TopPair.singularCochainComplexMap (thomPairMap f))
      (finrank ℝ (ULift.{u} ℂ)) (thomCocycle K Q) = thomCocycle K P := by
  rw [thomCocycle_def, thomCocycle_def, ← ConcreteCategory.comp_apply,
    ← HomologicalComplex.cyclesMap_comp, ← TopPair.singularCochainComplexMap_comp,
    ← thomPairMap_comp, CirclePair.comp_toPoint]

/-- **Naturality of the Thom cocycle, as a cochain.** For an equivariant map of circle pairs
`f : P ⟶ Q`, the cochain map induced by `thomPairMap f` sends the cochain underlying the Thom
cocycle of `Q` to that of `P`. -/
theorem singularCochainComplexMap_f_iCycles_thomCocycle (f : P ⟶ Q) :
    (TopPair.singularCochainComplexMap (thomPairMap f)).f (finrank ℝ (ULift.{u} ℂ))
        (((thomPair (ULift.{u} ℂ) (lineBundle Q)).singularCochainComplex
          (ModuleCat.of K K) K (ModuleCat.of K K)).iCycles _ (thomCocycle K Q)) =
      ((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex
        (ModuleCat.of K K) K (ModuleCat.of K K)).iCycles _ (thomCocycle K P) := by
  rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.cyclesMap_i, ConcreteCategory.comp_apply,
    cyclesMap_thomCocycle]

/-- **Naturality of the Euler class of the Thom cocycle.** For an equivariant map of circle pairs
`f : P ⟶ Q`, the pull-back along the map of Borel constructions `orbitSpaceMap f` of the Euler
class of the Borel line bundle of `Q`, taken of the class of `thomCocycle K Q`, is that of `P`,
taken of the class of `thomCocycle K P`. -/
theorem singularCohomologyMap_eulerClass_thomCocycle (f : P ⟶ Q) :
    TopCat.singularCohomologyMap (TopCat.ofHom (orbitSpaceMap f)) (finrank ℝ (ULift.{u} ℂ))
        (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) (ULift.{u} ℂ) (lineBundle Q) _
          (((thomPair (ULift.{u} ℂ) (lineBundle Q)).singularCochainComplex
            (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ _ (thomCocycle K Q))) =
      eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) (ULift.{u} ℂ) (lineBundle P) _
        (((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex
          (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ _ (thomCocycle K P)) := by
  have h := eulerClass_thomPairMapOfFiberwise (R := ModuleCat.of K K) (k := K)
    (M := ModuleCat.of K K) (E := lineBundle Q) (E' := lineBundle P) (F := ULift.{u} ℂ)
    (F' := ULift.{u} ℂ) (g := orbitSpaceMap f)
    (φ := fun b ↦ (lineBundleMapEquiv f b).restrictScalars ℝ) (continuous_lineBundleMapEquiv f)
    (finrank ℝ (ULift.{u} ℂ))
  rw [← thomPairMap_def] at h
  rw [← ConcreteCategory.comp_apply, ← h, ConcreteCategory.comp_apply, ← cyclesMap_thomCocycle K f,
    ← ConcreteCategory.comp_apply _ (HomologicalComplex.homologyπ _ _),
    ← HomologicalComplex.homologyπ_naturality, ConcreteCategory.comp_apply]

/-- The degree `finrank ℝ (ULift ℂ)` of the Thom cocycle is `2`. -/
example : finrank ℝ (ULift.{u} ℂ) = 2 := by simp

/-- The Thom cocycle has the type that Tau Ceti's homology Thom isomorphism at the chain level
takes: capping with it is a quasi-isomorphism. -/
example (P : CirclePair.{u}) :
    QuasiIso ((thomPair (ULift.{u} ℂ) (lineBundle P)).pushforwardCapChainMap
      (thomPairProj (ULift.{u} ℂ) (lineBundle P)) (ModuleCat.of K K) (finrank ℝ (ULift.{u} ℂ))
      (((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex (ModuleCat.of K K) K
        (ModuleCat.of K K)).iCycles (finrank ℝ (ULift.{u} ℂ)) (thomCocycle K P))
      (ChainComplex.d_comp_linearYonedaObj_iCycles _ _ (thomCocycle K P))) :=
  quasiIso_pushforwardCapChainMap_thomPair (thomCocycle K P) (isThomClass_thomCocycle K P)

end circleBorel

end SymplecticGeometry

end
