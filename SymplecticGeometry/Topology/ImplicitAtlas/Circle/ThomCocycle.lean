/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.LineBundle.Basic
public import TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv
public import SymplecticGeometry.Topology.VectorBundle.Orientation.ThomClass.IntCast
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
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
`SymplecticGeometry.CirclePair.point`, which is terminal. The class it represents is not a
choice: it is the canonical Thom class over `K`
(`TauCeti.VectorBundleOrientation.canonicalThomClassIntCast`, the image over `K` of the integral
canonical Thom class) of the complex orientation
`SymplecticGeometry.circleBorel.lineBundleOrientation`, which is Tau Ceti's
`TauCeti.VectorBundleOrientation.complex` reindexed to `Fin (finrank ℝ (ULift ℂ))`. Only the
cocycle `SymplecticGeometry.circleBorel.pointThomCocycle K` representing it is chosen. The Thom
cocycle `SymplecticGeometry.circleBorel.thomCocycle K P` is its pull-back along `thomPairMap` of
the morphism `SymplecticGeometry.CirclePair.toPoint P`. It is natural on the nose
(`SymplecticGeometry.circleBorel.cyclesMap_thomCocycle`): for `f : P ⟶ Q`, the composite of `f`
with the morphism from `Q` to the point is the morphism from `P` to the point, and `thomPairMap`
respects composites. Its class is again the canonical Thom class over `K` of the complex
orientation (`SymplecticGeometry.circleBorel.homologyπ_thomCocycle`), since the maps of Borel line
bundles are complex linear on fibres, so preserve the complex orientation
(`SymplecticGeometry.circleBorel.map_lineBundleMapEquiv_lineBundleOrientation`), and the
canonical Thom class pulls back along orientation-preserving bundle maps.

So the Euler class (`TauCeti.eulerClass`) of the Borel line bundle, taken of the class of the Thom
cocycle, is the image over `K` of Tau Ceti's integral Euler class `TauCeti.complexEulerClass` of
the complex line bundle (`SymplecticGeometry.circleBorel.eulerClass_thomCocycle`), by
`TauCeti.VectorBundleOrientation.eulerClass_canonicalThomClassIntCast`. In Milnor and Stasheff's
§14, the top Chern class of a complex bundle is defined as this Euler class, so for a line bundle
it is the first Chern class.

The cocycles `thomCocycle K P` for different rings `K` are chosen separately, but their values on
relative cycles that come from integral ones are determined by their common class: on the cast of
an integral relative cycle they take the cast of the value of the integral canonical Thom class, by
the Kronecker pairing (`TopPair.iCycles_apply_intCastChainMap_f_iCycles`). So the Thom cocycles
over `K` and over `ULift ℤ` agree on relative cycles over `ULift ℤ`, up to the change of
coefficients along `ULift ℤ →+* K`
(`TopPair.iCycles_apply_restrictScalarsChainMap_f_iCycles`, which holds for any two cocycles
representing the images of one integral class).

## Main definitions

* `SymplecticGeometry.circleBorel.thomPairMap`: the map of Thom pairs of Borel line bundles
  induced by an equivariant map of circle pairs.
* `SymplecticGeometry.circleBorel.lineBundleOrientation`: the complex orientation of the Borel
  line bundle, indexed by its real rank.
* `SymplecticGeometry.circleBorel.thomCocycle`: the Thom cocycle of the Borel line bundle.
* `SymplecticGeometry.circleBorel.lineBundleEulerClass`: the Euler class of the Borel line bundle,
  taken of the class of the Thom cocycle, as a class of the ambient space of the Borel pair.

## Main results

* `SymplecticGeometry.circleBorel.homologyπ_thomCocycle`: its class is the canonical Thom class
  over `K` of the complex orientation, that is, the image over `K` of the integral canonical Thom
  class (`SymplecticGeometry.circleBorel.homologyπ_thomCocycle_eq_singularCohomologyIntCast`); so
  it is a Thom class
  (`SymplecticGeometry.circleBorel.isThomClass_thomCocycle`).
* `SymplecticGeometry.circleBorel.cyclesMap_thomCocycle`: it is natural in equivariant maps, and
  `SymplecticGeometry.circleBorel.singularCochainComplexMap_f_iCycles_thomCocycle` says the same
  of the underlying cochains.
* `SymplecticGeometry.circleBorel.singularCohomologyMap_eulerClass_thomCocycle`: the Euler class
  of the Borel line bundle, taken of the class of the Thom cocycle, is natural in equivariant maps,
  by Tau Ceti's `TauCeti.eulerClass_thomPairMapOfFiberwise`.
* `SymplecticGeometry.circleBorel.eulerClass_thomCocycle`: that Euler class is the image over `K`
  of the integral Euler class `TauCeti.complexEulerClass` of the complex line bundle.
* `SymplecticGeometry.circleBorel.iCycles_thomCocycle_intCastChainMap_f_iCycles`: on an integral
  relative cycle cast to `K`, the Thom cocycle takes the cast of the value of the integral canonical
  Thom class.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9 and §10 (the Thom class and its naturality under bundle maps), §14 (the
  top Chern class of a complex bundle as the Euler class of its canonical orientation).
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

/-- **The complex orientation of the Borel line bundle**: Tau Ceti's canonical orientation
`TauCeti.VectorBundleOrientation.complex` of `lineBundle P` as a complex line bundle, reindexed
from `Fin (2 * finrank ℂ (ULift ℂ))` to `Fin (finrank ℝ (ULift ℂ))`, so that it orients the real
rank of the bundle, the degree of its Thom classes. -/
def lineBundleOrientation (P : CirclePair.{u}) :
    VectorBundleOrientation (ULift.{u} ℂ) (lineBundle P) (Fin (finrank ℝ (ULift.{u} ℂ))) :=
  VectorBundleOrientation.reindex (finCongr finrank_real_eq_two_mul_finrank_complex.symm)
    (VectorBundleOrientation.complex (ULift.{u} ℂ) (lineBundle P))

/-- The complex orientation of the Borel line bundle is Tau Ceti's canonical orientation of a
complex vector bundle, reindexed to `Fin (finrank ℝ (ULift ℂ))`. -/
theorem lineBundleOrientation_def (P : CirclePair.{u}) :
    lineBundleOrientation P =
      VectorBundleOrientation.reindex (finCongr finrank_real_eq_two_mul_finrank_complex.symm)
        (VectorBundleOrientation.complex (ULift.{u} ℂ) (lineBundle P)) :=
  (rfl)

/-- **The maps of Borel line bundles preserve the complex orientation.** For an equivariant map
of circle pairs `f : P ⟶ Q`, the real isomorphism underlying `lineBundleMapEquiv f b` carries the
complex orientation of the fibre of `lineBundle P` over `b` to that of the fibre of
`lineBundle Q` over `orbitSpaceMap f b`, since it is complex linear. -/
theorem map_lineBundleMapEquiv_lineBundleOrientation (f : P ⟶ Q)
    (b : MulAction.orbitRel.Quotient Circle (totalSpace P)) :
    Orientation.map (Fin (finrank ℝ (ULift.{u} ℂ)))
        ((lineBundleMapEquiv f b).restrictScalars ℝ).toLinearEquiv (lineBundleOrientation P b) =
      lineBundleOrientation Q (orbitSpaceMap f b) := by
  rw [lineBundleOrientation_def, lineBundleOrientation_def, VectorBundleOrientation.reindex_apply,
    VectorBundleOrientation.reindex_apply, Orientation.map_reindex]
  exact congrArg (Orientation.reindex ℝ _ _)
    (VectorBundleOrientation.map_complex_same (lineBundleMapEquiv f b).toLinearEquiv)

variable (K : Type u) [CommRing K]

/-- A cocycle of the Thom pair of the Borel line bundle of the one-point circle pair, of degree
`finrank ℝ (ULift ℂ)`, that is `2`, whose class is the Thom class over `K` of the complex
orientation (`homologyπ_pointThomCocycle`). It is chosen once; the cocycles `thomCocycle K P` of
all circle pairs are its pull-backs. -/
def pointThomCocycle :
    ((thomPair (ULift.{u} ℂ) (lineBundle CirclePair.point)).singularCochainComplex
      (ModuleCat.of K K) K (ModuleCat.of K K)).cycles (finrank ℝ (ULift.{u} ℂ)) :=
  (HomologicalComplex.moduleCat_homologyπ_surjective _ _
    ((lineBundleOrientation CirclePair.point).canonicalThomClassIntCast K rfl)).choose

/-- **The class of `pointThomCocycle K` is the Thom class of the complex orientation**: the
canonical Thom class over `K` (`TauCeti.VectorBundleOrientation.canonicalThomClassIntCast`) of
the complex orientation of the Borel line bundle of the one-point circle pair. -/
theorem homologyπ_pointThomCocycle :
    ((thomPair (ULift.{u} ℂ) (lineBundle CirclePair.point)).singularCochainComplex
        (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ (finrank ℝ (ULift.{u} ℂ))
        (pointThomCocycle K) =
      (lineBundleOrientation CirclePair.point).canonicalThomClassIntCast K rfl :=
  (HomologicalComplex.moduleCat_homologyπ_surjective _ _
    ((lineBundleOrientation CirclePair.point).canonicalThomClassIntCast K rfl)).choose_spec

/-- The class of `pointThomCocycle K` is a Thom class of the Borel line bundle of the one-point
circle pair. -/
theorem isThomClass_pointThomCocycle :
    IsThomClass (ULift.{u} ℂ) (lineBundle CirclePair.point)
      (((thomPair (ULift.{u} ℂ) (lineBundle CirclePair.point)).singularCochainComplex
        (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ (finrank ℝ (ULift.{u} ℂ))
        (pointThomCocycle K)) := by
  rw [homologyπ_pointThomCocycle]
  exact VectorBundleOrientation.isThomClass_canonicalThomClassIntCast K _ rfl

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

/-- **The class of the Thom cocycle is the Thom class of the complex orientation**: the canonical
Thom class over `K` (`TauCeti.VectorBundleOrientation.canonicalThomClassIntCast`) of the complex
orientation `lineBundleOrientation P` of the Borel line bundle. The maps of Thom pairs pull the
class of `pointThomCocycle K` back to it, since they preserve the complex orientation. -/
theorem homologyπ_thomCocycle (P : CirclePair.{u}) :
    ((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex
        (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ (finrank ℝ (ULift.{u} ℂ))
        (thomCocycle K P) =
      (lineBundleOrientation P).canonicalThomClassIntCast K rfl := by
  rw [thomCocycle_def, ← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyπ_naturality,
    ConcreteCategory.comp_apply, homologyπ_pointThomCocycle]
  rw [thomPairMap_def]
  exact
    VectorBundleOrientation.singularCohomologyMap_thomPairMapOfFiberwise_canonicalThomClassIntCast
    K _ rfl _ rfl _ fun b ↦ map_lineBundleMapEquiv_lineBundleOrientation _ b

/-- The class of the Thom cocycle over `K` is the image over `K`, under
`TopPair.singularCohomologyIntCast`, of the integral canonical Thom class of the complex
orientation. -/
theorem homologyπ_thomCocycle_eq_singularCohomologyIntCast (P : CirclePair.{u}) :
    ((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex
        (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ (finrank ℝ (ULift.{u} ℂ))
        (thomCocycle K P) =
      (thomPair (ULift.{u} ℂ) (lineBundle P)).singularCohomologyIntCast K _
        ((lineBundleOrientation P).canonicalThomClass rfl) :=
  (homologyπ_thomCocycle K P).trans (VectorBundleOrientation.canonicalThomClassIntCast_def ..)

/-- **The class of the Thom cocycle is a Thom class** of the Borel line bundle. -/
theorem isThomClass_thomCocycle (P : CirclePair.{u}) :
    IsThomClass (ULift.{u} ℂ) (lineBundle P)
      (((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex
        (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ (finrank ℝ (ULift.{u} ℂ))
        (thomCocycle K P)) := by
  rw [homologyπ_thomCocycle]
  exact VectorBundleOrientation.isThomClass_canonicalThomClassIntCast K _ rfl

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

/-- **The Euler class of the Thom cocycle is the Euler class of the complex line bundle.** The
Euler class (`TauCeti.eulerClass`, with coefficients `K`) of the Borel line bundle, taken of the
class of `thomCocycle K P`, is the image over `K` of Tau Ceti's integral Euler class
`TauCeti.complexEulerClass` of `lineBundle P` as a complex line bundle, read in the degree
`finrank ℝ (ULift ℂ) = 2` of the Thom cocycle. -/
theorem eulerClass_thomCocycle (P : CirclePair.{u}) :
    eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) (ULift.{u} ℂ) (lineBundle P) _
        (((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex
          (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ _ (thomCocycle K P)) =
      (by simp : 2 * 0 + 2 = finrank ℝ (ULift.{u} ℂ)) ▸
        ((TopCat.of (MulAction.orbitRel.Quotient Circle (totalSpace P))).singularCohomologyIntCast
          K (2 * 0 + 2) (complexEulerClass (ULift.{u} ℂ) (lineBundle P) (by simp)) :
          (TopCat.of (MulAction.orbitRel.Quotient Circle (totalSpace P))).singularCohomology
            (ModuleCat.of K K) K (ModuleCat.of K K) (2 * 0 + 2)) := by
  have h₁ : 2 * finrank ℂ (ULift.{u} ℂ) = 2 * 0 + 2 := by simp
  have h₂ : 2 * 0 + 2 = finrank ℝ (ULift.{u} ℂ) := by simp
  have ho : lineBundleOrientation P = VectorBundleOrientation.reindex (finCongr h₂)
      (VectorBundleOrientation.reindex (finCongr h₁)
        (VectorBundleOrientation.complex (ULift.{u} ℂ) (lineBundle P))) := by
    rw [lineBundleOrientation_def, ← VectorBundleOrientation.reindex_trans]
    rfl
  rw [homologyπ_thomCocycle]
  -- Transport the orientation to `Fin (2 * 0 + 2)`, where Tau Ceti's complex Euler class lives.
  have := VectorBundleOrientation.eulerClass_canonicalThomClassIntCast_reindex_finCongr K
    (VectorBundleOrientation.reindex (finCongr h₁)
      (VectorBundleOrientation.complex (ULift.{u} ℂ) (lineBundle P))) (by simp) h₂
  rw [← ho] at this
  rw [this, complexEulerClass_def,
    ← VectorBundleOrientation.eulerClass_canonicalThomClassIntCast K _ (n := 2 * 0 + 1)]

/-- **The Euler class of the Borel line bundle, on the Borel pair.** The Euler class
(`TauCeti.eulerClass`, with coefficients `K`) of the Borel line bundle, taken of the class of
`thomCocycle K P`, as a class in degree `finrank ℝ (ULift ℂ) = 2` of the cohomology of the ambient
space `(base.obj P).fst` of the Borel pair. Tau Ceti's class lies in the cohomology of `TopCat.of`
of the orbit space, which is that ambient space by definition (`base_obj_fst`). This definition
makes that identification once, so that the cap products of the Borel pair take the class without
unfolding `base`; `lineBundleEulerClass_def` gives it back as Tau Ceti's class. -/
def lineBundleEulerClass (P : CirclePair.{u}) :
    (base.obj P).fst.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K)
      (finrank ℝ (ULift.{u} ℂ)) :=
  eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) (ULift.{u} ℂ) (lineBundle P) _
    (((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex
      (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ _ (thomCocycle K P))

/-- `lineBundleEulerClass K P` is Tau Ceti's Euler class of the Borel line bundle, taken of the
class of `thomCocycle K P`. -/
theorem lineBundleEulerClass_def (P : CirclePair.{u}) :
    lineBundleEulerClass K P =
      eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) (ULift.{u} ℂ) (lineBundle P) _
        (((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex
          (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ _ (thomCocycle K P)) :=
  (rfl)

/-- **The Thom cocycle on integral relative cycles.** On an integral relative `2`-cycle `z` of the
Thom pair of the Borel line bundle, with its coefficients cast to `K`, the Thom cocycle over `K`
takes the cast to `K` of the value of the integral canonical Thom class of the complex
orientation on the class of `z`. So it does not depend on the choice made in
`pointThomCocycle K`. -/
theorem iCycles_thomCocycle_intCastChainMap_f_iCycles (P : CirclePair.{u})
    (z : ((thomPair (ULift.{u} ℂ) (lineBundle P)).singularChainComplex
      (ModuleCat.of ℤ (ULift.{u} ℤ))).cycles (finrank ℝ (ULift.{u} ℂ))) :
    (((thomPair (ULift.{u} ℂ) (lineBundle P)).singularCochainComplex
        (ModuleCat.of K K) K (ModuleCat.of K K)).iCycles _ (thomCocycle K P)).hom
        ((SSetPair.intCastChainMap K
          (TopPair.toSSetPair.obj (thomPair (ULift.{u} ℂ) (lineBundle P)))).f _
          (((thomPair (ULift.{u} ℂ) (lineBundle P)).singularChainComplex
            (ModuleCat.of ℤ (ULift.{u} ℤ))).iCycles _ z)) =
      ((((thomPair (ULift.{u} ℂ) (lineBundle P)).singularKronecker ℤ _
          ((lineBundleOrientation P).canonicalThomClass rfl)).hom
        (((thomPair (ULift.{u} ℂ) (lineBundle P)).singularChainComplex
          (ModuleCat.of ℤ (ULift.{u} ℤ))).homologyπ _ z)).down : K) :=
  TopPair.iCycles_apply_intCastChainMap_f_iCycles K _ _
    (homologyπ_thomCocycle_eq_singularCohomologyIntCast K P) z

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
