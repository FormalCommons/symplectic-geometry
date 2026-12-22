/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.PrestableMap.StableClasses
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import SymplecticGeometry.Geometry.Symplectic.StableMap.PrestableDomain
public import SymplecticGeometry.Geometry.Manifold.Immersion.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import SymplecticGeometry.LinearAlgebra.FiniteDimensional.SupRange
import TauCeti.Geometry.Manifold.MFDeriv.Coincidence
import TauCeti.Geometry.Manifold.ContMDiff.Sigma
import TauCeti.Geometry.Manifold.ModelTransport.Interior
import SymplecticGeometry.Geometry.Manifold.ModelTransport.Remodel
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Sum

/-!
# Stable maps, their moduli set, and divisors

Let `M` be a manifold with a family `Jfam : P → TauCeti.SmoothAlmostComplexStructure I M` of
almost complex structures over a parameter type `P`. A **stable map** of type `(g, n)` in the
class `β ∈ H₂(M; ℤ)` is a parameter `p : P` together with a `Jfam p`-holomorphic map `u` from a
connected marked nodal curve of arithmetic genus `g` with `n` ordered marks, whose automorphism
group is finite and whose class `u_*[C]` is `β`.

The curve is Tau Ceti's presentation by flag pairs, bundled as an object of
`TauCeti.NodalGluing.AuxiliaryMarkedCurve 𝓘(ℂ) ∞ (Fin n) Empty`: finitely many normalization
components `C i`, the flag pairs, and the marks, with no auxiliary marks. The conditions are
those of Tau Ceti's `TauCeti.effectiveClasses`, which this file bundles into a structure:

* finitely many components and flag pairs (here as `Fintype` and `DecidableEq` instances);
* every component is a Hausdorff, compact and connected complex manifold;
* the glued curve `TauCeti.NodalGluing.GluedCurve` is connected;
* `u` is a prestable map for `Jfam p` (`TauCeti.IsPrestableMap`): smooth and pseudoholomorphic
  on every component, with equal values at the two points of each node;
* the dual graph, with the genera `TauCeti.surfaceGenus (C i)` at its vertices, has arithmetic
  genus `g`;
* the isotropy group `TauCeti.NodalGluing.AuxiliaryAut.isotropy` of `u` is finite;
* the class `TauCeti.normalizationClass u` is `β`.

So the class of a stable map lies in `TauCeti.effectiveClasses (Jfam p) g n`
(`SymplecticGeometry.StableMap.class_mem_effectiveClasses`), and its curve satisfies the
conditions on the curve alone, `SymplecticGeometry.IsPrestableDomain g`, which stable domain
curves share (`SymplecticGeometry.StableMap.SmoothNodalMap.isPrestableDomain`).

All of these conditions but pseudoholomorphicity and finite isotropy involve no almost complex
structure. They make up the structure `SymplecticGeometry.StableMap.SmoothNodalMap I M g n β`: a
curve as above with a map `u` that is smooth on every component, agrees at the two points of
each flag pair, and has class `β`. A stable map extends it by the parameter `p`, the
`Jfam p`-holomorphicity of `u` on every component and the finiteness of the isotropy group,
and thickened maps (`SymplecticGeometry.StableMap.ThickenedMap`) extend it by their own data,
so that both share its fields and lemmas.

An arrow between two stable maps is an arrow of Tau Ceti's map groupoid
`(TauCeti.NodalGluing.AuxiliaryMarkedCurve.mapFunctor 𝓘(ℂ) ∞ (Fin n) Empty M).Elements` between
the underlying maps, where the two parameters agree. Such an arrow is an isomorphism `e` of the
nodal curves (a `TauCeti.NodalGluing.AuxiliaryIso`) that sends the mark labelled `i` to the mark
labelled `i` for each `i : Fin n`, and satisfies `u' ∘ e = u`; since there are no auxiliary marks,
it permutes no labels. The stable maps form the groupoid of these arrows (a
`CategoryTheory.InducedCategory` of `CategoryTheory.Discrete P` times the map groupoid), and the
**moduli set** `SymplecticGeometry.StableMap.moduli Jfam g n β` is its set of isomorphism classes,
the set $\overline{\mathcal M}^\beta_{g,n}$ of the parameter family. It comes with the parameter
`moduli.param` and the evaluation `moduli.eval` at the marks. The case of one structure is
`P = PUnit`. The topology of the moduli set is not defined here.

A **divisor** `D ⊆ M` (`SymplecticGeometry.StableMap.Divisor`) is a compact codimension-two
submanifold, possibly with boundary: a set and its boundary that are the image of a smooth
embedding of a compact manifold, of dimension `dim M - 2` if it is nonempty, and the image of
that manifold's boundary. The embedding is asked to exist and is not part of the data. The empty
set is a divisor of every `M` (`∅ : SymplecticGeometry.StableMap.Divisor I M`), of dimension zero
included. When `M` is Hausdorff and modelled on a finite-dimensional space without boundary, two
disjoint divisors without boundary have a union (`SymplecticGeometry.StableMap.Divisor.union`):
their parametrizing manifolds, re-modelled on the model vector space of one of them (Tau Ceti's
`TauCeti.BoundarylessModel`, then `SymplecticGeometry.Remodel` along a linear isomorphism), have
a disjoint sum, which the two embeddings together embed (`Manifold.IsSmoothEmbedding.sumElim`).
Near a point of one of the two divisors the union is that divisor, so a map is transverse to the
union exactly when it is transverse to both
(`SymplecticGeometry.StableMap.isTransverse_union_iff`).

A map `u` out of the normalization of a marked nodal curve is **transverse** to `D`
(`SymplecticGeometry.StableMap.IsTransverse`, Pardon's Definition 9.2.2) when it misses the
boundary of `D`, sends no flag point and no mark into `D`, and at every point `z` it sends into `D`
the real tangent image of `u` and the tangent space of `D` span the tangent space of `M`.
Tau Ceti's `TauCeti.IsTransverseAt` states this condition only for maps into a normed space, so it
is not used here. Transversality, and the set `SymplecticGeometry.StableMap.transversePoints u D`
of points sent into `D`, are invariant under arrows of the map groupoid. When the curve has
finitely many compact components and `u` is continuous, a transverse map sends only finitely
many points into `D` (`SymplecticGeometry.StableMap.finite_transversePoints`). Transversality asks
the spanning condition for every parametrization of `D`, but two parametrizations of `D` have the
same tangent image at points with the same value, so one parametrization suffices
(`SymplecticGeometry.StableMap.isTransverse_iff_of_range_eq`). Since `D` has
dimension `dim M - 2`, transversality makes the differentials of `u` and of a parametrization of
`D` injective with ranges meeting only in `0` at each coincidence
(`LinearMap.injective_of_sup_range_eq_top`, `LinearMap.disjoint_range_of_sup_range_eq_top`), and
Tau Ceti's `TauCeti.finite_setOf_apply_eq_apply_of_disjoint_range_mfderiv` then says that two
continuous maps of compact manifolds meeting in this way have finitely many coincidences.
For the same reason, at such a coincidence the real differential of `u`, followed by the quotient
map, identifies the tangent space of the normalization with the tangent space of `M` modulo that
of `D` (`SymplecticGeometry.StableMap.IsTransverse.mfderivEquivQuotient`, from
`LinearMap.equivQuotientOfCodisjointRange`).

The structures `Jfam p` are not asked to be smooth in `p` or tamed by a symplectic form: nothing
here uses it.

The curves have components in `Type`, so the moduli set is a set of isomorphism classes of curves
in that universe; every curve of the source is isomorphic to one of them.

## Main definitions

* `SymplecticGeometry.StableMap.SmoothNodalMap I M g n β`: smooth maps of class `β` from
  prestable domains of genus `g` with `n` ordered marks.
* `SymplecticGeometry.StableMap.SmoothNodalMap.toElements`: the underlying object of the map
  groupoid.
* `SymplecticGeometry.StableMap Jfam g n β`: stable maps of type `(g, n)` in the class `β`.
* The groupoid of stable maps, with `SymplecticGeometry.StableMap.homMk`,
  `SymplecticGeometry.StableMap.homMkOfAuxiliaryIso`, and the forgetful functor
  `SymplecticGeometry.StableMap.toElementsFunctor` to the map groupoid.
* `SymplecticGeometry.StableMap.moduli Jfam g n β`: the moduli set, with
  `SymplecticGeometry.StableMap.moduli.lift` and `SymplecticGeometry.StableMap.moduli.ind`.
* `SymplecticGeometry.StableMap.moduli.param`, `SymplecticGeometry.StableMap.moduli.eval`: the
  parameter of a class and the values at its marks.
* `SymplecticGeometry.StableMap.Divisor`: compact codimension-two submanifolds with boundary, with
  their parametrizations `SymplecticGeometry.StableMap.Divisor.Parametrization` and the divisor
  `SymplecticGeometry.StableMap.Divisor.Parametrization.toDivisor` that one realizes.
* The empty divisor `∅ : SymplecticGeometry.StableMap.Divisor I M`, which exists for every `M`.
* `SymplecticGeometry.StableMap.Divisor.union`: the union of two disjoint divisors without
  boundary.
* `SymplecticGeometry.StableMap.IsTransverse m u D`: transversality of a map to a divisor.
* `SymplecticGeometry.StableMap.transversePoints u D`: the points that `u` sends into `D`.
* `SymplecticGeometry.StableMap.IsTransverse.mfderivEquivQuotient`: at a point sent into a divisor,
  the real linear isomorphism from the tangent space of the normalization onto the tangent space
  of `M` modulo that of the divisor, induced by the differential of a transverse map.

## Main results

* `SymplecticGeometry.StableMap.SmoothNodalMap.isPrestableDomain`: the curve of a smooth map
  from a prestable domain, and so of a stable map, is a prestable domain.
* `SymplecticGeometry.StableMap.isPrestableMap`: the map of a stable map is a prestable map in
  the sense of Tau Ceti.
* `SymplecticGeometry.StableMap.class_mem_effectiveClasses`: the class of a stable map is
  effective.
* `SymplecticGeometry.StableMap.isIsomorphic_iff`: two stable maps are isomorphic exactly when
  their parameters agree and their underlying maps are isomorphic in the map groupoid.
* `SymplecticGeometry.StableMap.moduli.mk_eq_mk_iff`: two stable maps have the same class in the
  moduli set exactly when they are isomorphic.
* `SymplecticGeometry.StableMap.isTransverse_of_forall_notMem`: a map that misses a divisor is
  transverse to it.
* `SymplecticGeometry.StableMap.isTransverse_iff_of_range_eq`: transversality to a divisor can be
  checked on any one of its parametrizations.
* `SymplecticGeometry.StableMap.Divisor.Parametrization.boundary_toDivisor_eq_empty_iff`: the
  divisor of a parametrization has empty boundary exactly when the parametrizing manifold has none.
* `SymplecticGeometry.StableMap.Divisor.exists_carrier_eq_biUnion`: finitely many pairwise
  disjoint divisors without boundary have a union.
* `SymplecticGeometry.StableMap.isTransverse_union_iff`,
  `SymplecticGeometry.StableMap.IsTransverse.union`:
  transversality to a union of two disjoint divisors without boundary.
* `SymplecticGeometry.StableMap.isTransverse_iff_of_carrier_eq_biUnion`: transversality to a
  union of finitely many pairwise disjoint divisors without boundary.
* `SymplecticGeometry.StableMap.finite_transversePoints`: a continuous map from a curve with
  finitely many compact components that is transverse to a divisor meets it in finitely many
  points.
* `SymplecticGeometry.StableMap.isTransverse_comp_iff`,
  `SymplecticGeometry.StableMap.isTransverse_iff_of_hom`,
  `SymplecticGeometry.StableMap.transversePointsEquivOfHom`: invariance under isomorphisms of
  curves and arrows of the map groupoid.
* `SymplecticGeometry.StableMap.image_transversePoints_comp`: a surjective map `g` carries the
  points that `u ∘ g` sends into a divisor onto those that `u` sends into it.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 9.1.1–9.1.3, 9.2.1 and 9.2.2.
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.NodalGluing Set Module Manifold
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace SymplecticGeometry

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M P : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

variable (I M) in
/-- **A smooth map from a prestable domain** of genus `g` with `n` ordered marks, in the class
`β`: a nodal curve with `n` ordered marks and no auxiliary marks, presented by finitely many
Hausdorff compact connected Riemann surfaces glued at finitely many flag pairs into a connected
curve of arithmetic genus `g`, and a map `u` from its normalization to `M` that is smooth on every
component, takes the same value at the two points of every flag pair, and satisfies
`u_*[C] = β`. No almost complex structure enters: stable maps (`SymplecticGeometry.StableMap`)
and thickened maps (`SymplecticGeometry.StableMap.ThickenedMap`) extend it by their equations. -/
structure StableMap.SmoothNodalMap (g n : ℕ) (β : secondHomology M) where
  /-- The marked nodal curve. -/
  curve : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) Empty
  /-- The map, on the normalization of the curve. -/
  u : (Σ i, curve.X i) → M
  [fintypeIndex : Fintype curve.ι]
  [decidableEqIndex : DecidableEq curve.ι]
  [fintypeFlag : Fintype curve.Flag]
  [decidableEqFlag : DecidableEq curve.Flag]
  [t2Space (i : curve.ι) : T2Space (curve.X i)]
  [isManifold (i : curve.ι) : IsManifold 𝓘(ℂ) ∞ (curve.X i)]
  [compactSpace (i : curve.ι) : CompactSpace (curve.X i)]
  [connectedSpace (i : curve.ι) : ConnectedSpace (curve.X i)]
  [connectedSpace_gluedCurve : ConnectedSpace (GluedCurve curve.data)]
  /-- The map is smooth on every component. -/
  contMDiff (i : curve.ι) : ContMDiff 𝓘(ℝ, ℂ) I ∞ fun z : curve.X i ↦ u ⟨i, z⟩
  /-- The map takes the same value at the two points of every flag pair. -/
  apply_fstPoint (f : curve.Flag) : u (fstPoint curve.data f) = u (sndPoint curve.data f)
  /-- The curve has arithmetic genus `g`. -/
  genus_eq : (dualGraph (fun i ↦ surfaceGenus (curve.X i)) curve.marking).arithmeticGenus = g
  /-- The class of the map is `β`. -/
  class_eq : normalizationClass ⟨u, continuous_sigma fun i ↦ (contMDiff i).continuous⟩ = β

namespace StableMap.SmoothNodalMap

omit [IsManifold I ∞ M]

attribute [instance] fintypeIndex decidableEqIndex fintypeFlag decidableEqFlag t2Space isManifold
  compactSpace connectedSpace connectedSpace_gluedCurve

variable {g n : ℕ} {β : secondHomology M}

/-- The normalization of the curve of a smooth map from a prestable domain is nonempty, since it
maps onto the glued curve, which is connected, hence nonempty. -/
instance nonempty_sigma (x : SmoothNodalMap I M g n β) : Nonempty (Σ i, x.curve.X i) :=
  (nonempty_quotient_iff _).mp (inferInstance : Nonempty (GluedCurve x.curve.data))

/-- **The curve of a smooth map from a prestable domain is a prestable domain** of genus `g`: it
has finitely many components and flag pairs, Hausdorff, compact and connected complex manifolds
as components, a connected glued curve, and arithmetic genus `g`. -/
theorem isPrestableDomain (x : SmoothNodalMap I M g n β) : IsPrestableDomain g x.curve :=
  .mk x.genus_eq

/-- The map is continuous on the normalization. -/
theorem continuous_u (x : SmoothNodalMap I M g n β) : Continuous x.u :=
  continuous_sigma fun i ↦ (x.contMDiff i).continuous

/-- The map is smooth on the normalization, the components being read as real surfaces. -/
theorem contMDiff_u (x : SmoothNodalMap I M g n β) : ContMDiff 𝓘(ℝ, ℂ) I ∞ x.u :=
  contMDiff_sigma_iff.2 x.contMDiff

-- Exposed so that `x.toElements.obj` is `x.curve` by definition: the arrows of the map groupoid
-- between `x.toElements` and `y.toElements` are then isomorphisms of `x.curve` and `y.curve`.
-- Reducible so that `simp` identifies `x.toElements.obj` with `x.curve` when it closes a goal
-- whose two sides' types differ only there, as in
-- `SymplecticGeometry.StableMap.homToElements_homMkOfAuxiliaryIso_hom`.
/-- The underlying map out of a marked nodal curve, as an object of Tau Ceti's map groupoid. -/
@[expose, reducible] def toElements (x : SmoothNodalMap I M g n β) :
    (AuxiliaryMarkedCurve.mapFunctor.{0, 0, 0, 0} 𝓘(ℂ) ∞ (Fin n) Empty M).Elements :=
  Functor.elementsMk _ x.curve x.u

@[simp]
theorem toElements_obj (x : SmoothNodalMap I M g n β) : x.toElements.obj = x.curve :=
  (rfl)

@[simp]
theorem toElements_val (x : SmoothNodalMap I M g n β) : x.toElements.val = x.u :=
  (rfl)

/-- **An arrow of the map groupoid between smooth maps from prestable domains intertwines the
maps**: `y.u (e w) = x.u w` for the underlying isomorphism `e` of curves. Through
`homToElements`, this applies to the arrows of stable maps and of thickened maps. -/
@[simp]
theorem u_map_hom_apply {x y : SmoothNodalMap I M g n β} (f : x.toElements ⟶ y.toElements)
    (w : Σ i, x.curve.X i) :
    y.u (DFunLike.coe (F := AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking) f.hom w) =
      x.u w :=
  AuxiliaryMarkedCurve.val_hom_apply f w

end StableMap.SmoothNodalMap

/-- **A stable map** of type `(g, n)` in the class `β`, for a family `Jfam` of almost complex
structures on `M` over `P`: a smooth map `u` from a prestable domain of genus `g` with `n` ordered
marks, in the class `β` (`SymplecticGeometry.StableMap.SmoothNodalMap`), together with a
parameter `p`, such that `u` is `Jfam p`-holomorphic on every component and only finitely many
automorphisms of the marked curve intertwine `u`. -/
structure StableMap (Jfam : P → SmoothAlmostComplexStructure I M) (g n : ℕ)
    (β : secondHomology M) extends StableMap.SmoothNodalMap I M g n β where
  /-- The parameter of the stable map. -/
  p : P
  /-- The map is `Jfam p`-holomorphic on every component. -/
  isPseudoholomorphic (i : curve.ι) :
    IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (curve.X i)) (Jfam p)
      fun z : curve.X i ↦ u ⟨i, z⟩
  /-- Only finitely many automorphisms of the marked curve intertwine the map. -/
  finite_isotropy : Finite (AuxiliaryAut.isotropy 𝓘(ℂ) ∞ curve.marking u)

namespace StableMap

variable {Jfam : P → SmoothAlmostComplexStructure I M} {g n : ℕ} {β : secondHomology M}

/-- **The map of a stable map is a prestable map** for `Jfam p`: smooth and `Jfam p`-holomorphic
on every component, with equal values at the two points of each node. -/
theorem isPrestableMap (x : StableMap Jfam g n β) : IsPrestableMap (Jfam x.p) x.curve.data x.u :=
  ⟨x.contMDiff, x.isPseudoholomorphic, x.apply_fstPoint⟩

/-- **The class of a stable map is effective.** -/
theorem class_mem_effectiveClasses (x : StableMap Jfam g n β) :
    β ∈ effectiveClasses (Jfam x.p) g n := by
  simpa only [x.class_eq] using
    normalizationClass_mem_effectiveClasses x.isPrestableMap x.genus_eq x.finite_isotropy

/-! ### The groupoid of stable maps -/

/-- The stable maps as objects of the product of the discrete groupoid on `P` with the map
groupoid. -/
def toProd (x : StableMap Jfam g n β) :
    Discrete P × (AuxiliaryMarkedCurve.mapFunctor.{0, 0, 0, 0} 𝓘(ℂ) ∞ (Fin n) Empty M).Elements :=
  (⟨x.p⟩, x.toElements)

/-- **The groupoid of stable maps.** An arrow `x ⟶ y` is an arrow of the map groupoid from
`x.toElements` to `y.toElements`, which exists only when `x.p = y.p`. -/
instance : Groupoid.{0} (StableMap Jfam g n β) :=
  inferInstanceAs (Groupoid (InducedCategory _ (toProd (Jfam := Jfam) (g := g) (n := n) (β := β))))

variable {x y z : StableMap Jfam g n β}

/-- The underlying arrow of the map groupoid of an arrow of stable maps. Its isomorphism of
curves is a `TauCeti.NodalGluing.AuxiliaryIso`, so it sends the mark labelled `i` to the mark
labelled `i` for each `i : Fin n` (`TauCeti.NodalGluing.AuxiliaryIso.apply_inl`); since there
are no auxiliary marks, it permutes no labels. -/
def homToElements (f : x ⟶ y) : x.toElements ⟶ y.toElements :=
  (InducedCategory.Hom.hom f).2

@[simp]
theorem homToElements_id (x : StableMap Jfam g n β) : homToElements (𝟙 x) = 𝟙 x.toElements :=
  (rfl)

@[simp]
theorem homToElements_comp (f : x ⟶ y) (f' : y ⟶ z) :
    homToElements (f ≫ f') = homToElements f ≫ homToElements f' :=
  (rfl)

variable (Jfam g n β) in
-- Exposed so that the statements of `toElementsFunctor_obj` and `toElementsFunctor_map` see that
-- its object and arrow maps are `toElements` and `homToElements`, and reducible so that `simp`
-- identifies `(toElementsFunctor Jfam g n β).obj x` with `x.toElements` when it closes a goal.
/-- The forgetful functor from stable maps to Tau Ceti's map groupoid, which forgets the
parameter. -/
@[expose, reducible] def toElementsFunctor : StableMap Jfam g n β ⥤
    (AuxiliaryMarkedCurve.mapFunctor.{0, 0, 0, 0} 𝓘(ℂ) ∞ (Fin n) Empty M).Elements where
  obj x := x.toElements
  map f := homToElements f
  map_id := homToElements_id
  map_comp := homToElements_comp

@[simp]
theorem toElementsFunctor_obj (x : StableMap Jfam g n β) :
    (toElementsFunctor Jfam g n β).obj x = x.toElements :=
  (rfl)

@[simp]
theorem toElementsFunctor_map (f : x ⟶ y) :
    (toElementsFunctor Jfam g n β).map f = homToElements f :=
  (rfl)

@[simp]
theorem homToElements_inv (f : x ⟶ y) : homToElements (inv f) = inv (homToElements f) :=
  (toElementsFunctor Jfam g n β).map_inv f

/-- An arrow of stable maps preserves the parameter. -/
theorem p_eq_of_hom (f : x ⟶ y) : x.p = y.p :=
  Discrete.eq_of_hom (InducedCategory.Hom.hom f).1

/-- **Arrows of stable maps** from an arrow of the map groupoid between stable maps with the same
parameter. -/
def homMk (h : x.p = y.p) (f : x.toElements ⟶ y.toElements) : x ⟶ y :=
  InducedCategory.homMk ((Discrete.eqToHom h : Discrete.mk x.p ⟶ Discrete.mk y.p), f)

@[simp]
theorem homToElements_homMk (h : x.p = y.p) (f : x.toElements ⟶ y.toElements) :
    homToElements (homMk h f) = f :=
  (rfl)

/-- **Arrows of stable maps from isomorphisms of curves.** An isomorphism `e` of the marked curves
of two stable maps with the same parameter such that `y.u ∘ e = x.u` is an arrow `x ⟶ y`. -/
def homMkOfAuxiliaryIso (h : x.p = y.p)
    (e : AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking) (he : y.u ∘ e = x.u) : x ⟶ y :=
  homMk h (AuxiliaryMarkedCurve.mapHomMk (p := x.toElements) (q := y.toElements) e he)

/-- The isomorphism of curves underlying `homMkOfAuxiliaryIso h e he` is `e`. -/
@[simp]
theorem homToElements_homMkOfAuxiliaryIso_hom (h : x.p = y.p)
    (e : AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking) (he : y.u ∘ e = x.u) :
    (homToElements (homMkOfAuxiliaryIso h e he)).hom = e := by
  rw [homMkOfAuxiliaryIso, homToElements_homMk]
  exact AuxiliaryMarkedCurve.mapHomMk_hom (p := x.toElements) (q := y.toElements) e he

/-- Two arrows of stable maps are equal when their arrows of the map groupoid are. -/
@[ext]
theorem hom_ext {f f' : x ⟶ y} (h : homToElements f = homToElements f') :
    f = f' :=
  InducedCategory.hom_ext (Prod.ext (Subsingleton.elim _ _) h)

/-- Two stable maps are isomorphic exactly when they have the same parameter and isomorphic
underlying maps in the map groupoid. -/
theorem isIsomorphic_iff :
    IsIsomorphic x y ↔ x.p = y.p ∧ IsIsomorphic x.toElements y.toElements :=
  ⟨fun ⟨e⟩ ↦ ⟨p_eq_of_hom e.hom, ⟨(Groupoid.isoEquivHom _ _).symm (homToElements e.hom)⟩⟩,
    fun ⟨h, ⟨e⟩⟩ ↦ ⟨(Groupoid.isoEquivHom _ _).symm (homMk h e.hom)⟩⟩

/-! ### The moduli set -/

variable (Jfam g n β) in
/-- **The moduli set of stable maps** $\overline{\mathcal M}^\beta_{g,n}$ of the family `Jfam`:
the stable maps of type `(g, n)` in the class `β` up to isomorphism.

Milestone: *Thickened moduli spaces of stable maps* (`Q40JG`, `KS994@1`), the moduli space of
stable maps, as a set. -/
def moduli : Type 1 :=
  Quotient (isIsomorphicSetoid.{0} (StableMap Jfam g n β))

/-- The isomorphism class of a stable map. -/
def moduli.mk (x : StableMap Jfam g n β) : moduli Jfam g n β :=
  Quotient.mk _ x

/-- A function on stable maps that takes the same value on isomorphic stable maps, as a function
on the moduli set. -/
def moduli.lift {α : Sort*} (f : StableMap Jfam g n β → α)
    (hf : ∀ x y, IsIsomorphic x y → f x = f y) : moduli Jfam g n β → α :=
  Quotient.lift f hf

@[simp]
theorem moduli.lift_mk {α : Sort*} (f : StableMap Jfam g n β → α)
    (hf : ∀ x y, IsIsomorphic x y → f x = f y) (x : StableMap Jfam g n β) :
    moduli.lift f hf (moduli.mk x) = f x :=
  (rfl)

/-- **Induction on the moduli set**: a property that holds for the class of every stable map
holds for every element of the moduli set. -/
@[elab_as_elim, induction_eliminator]
theorem moduli.ind {motive : moduli Jfam g n β → Prop} (h : ∀ x, motive (moduli.mk x))
    (c : moduli Jfam g n β) : motive c :=
  Quotient.ind h c

theorem moduli.mk_surjective : Function.Surjective (moduli.mk : StableMap Jfam g n β → _) :=
  Quotient.mk_surjective

theorem moduli.mk_eq_mk_iff : moduli.mk x = moduli.mk y ↔ IsIsomorphic x y :=
  Quotient.eq (r := isIsomorphicSetoid.{0} (StableMap Jfam g n β))

/-- Isomorphic stable maps have the same class. -/
theorem moduli.mk_eq_mk_of_iso (e : x ≅ y) : moduli.mk x = moduli.mk y :=
  moduli.mk_eq_mk_iff.mpr ⟨e⟩

/-- The parameter of a class of stable maps. -/
def moduli.param : moduli Jfam g n β → P :=
  moduli.lift StableMap.p fun _ _ ⟨e⟩ ↦ p_eq_of_hom e.hom

@[simp]
theorem moduli.param_mk (x : StableMap Jfam g n β) : (moduli.mk x).param = x.p :=
  moduli.lift_mk _ _ x

/-- The values of a stable map at its marks, in the order of their labels. -/
def eval (x : StableMap Jfam g n β) : Fin n → M :=
  fun i ↦ x.u (x.curve.marking.point (.inl i))

@[simp]
theorem eval_apply (x : StableMap Jfam g n β) (i : Fin n) :
    x.eval i = x.u (x.curve.marking.point (.inl i)) :=
  (rfl)

/-- An arrow of stable maps preserves the values at the marks. -/
theorem eval_eq_of_hom (f : x ⟶ y) : x.eval = y.eval :=
  funext fun i ↦ (SmoothNodalMap.u_map_hom_apply (homToElements f) _).symm.trans
    (congrArg y.u (AuxiliaryIso.apply_inl (homToElements f).hom i))

/-- The values at the marks of a class of stable maps. -/
def moduli.eval : moduli Jfam g n β → (Fin n → M) :=
  moduli.lift StableMap.eval fun _ _ ⟨e⟩ ↦ eval_eq_of_hom e.hom

@[simp]
theorem moduli.eval_mk (x : StableMap Jfam g n β) : (moduli.mk x).eval = x.eval :=
  moduli.lift_mk _ _ x

/-! ### Divisors -/

section Divisors

omit [IsManifold I ∞ M]

/-- **A parametrized divisor**: a smooth embedding `ι : N → M` (a `TauCeti.SmoothEmbedding`) of a
compact smooth manifold `N`, possibly with boundary, modelled on a finite-dimensional real space
`F` with `dim F + 2 = dim E` if `N` is nonempty. Its image is a compact submanifold of `M` of
codimension two, whose boundary is the image of the boundary of `N`. An empty `N` may have a model
of any dimension, so the empty set is a divisor of every `M`, of dimension zero included.

The model `J` of `N` is any model with corners: Mathlib's half-space `𝓡∂ k` needs `k ≠ 0`, so it
does not cover the divisors of a surface, which are finite sets of points; the boundaryless
model `𝓘(ℝ, EuclideanSpace ℝ (Fin 0))` does. -/
structure Divisor.Parametrization (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M]
    [ChartedSpace H M] where
  /-- The model space of the parametrizing manifold. -/
  F : Type
  /-- The model of the parametrizing manifold, with its corners. -/
  G : Type
  /-- The parametrizing manifold. -/
  N : Type
  [normedAddCommGroup : NormedAddCommGroup F]
  [normedSpace : NormedSpace ℝ F]
  [finiteDimensional : FiniteDimensional ℝ F]
  [topologicalSpaceModel : TopologicalSpace G]
  /-- The model with corners of the parametrizing manifold. -/
  J : ModelWithCorners ℝ F G
  [topologicalSpace : TopologicalSpace N]
  [chartedSpace : ChartedSpace G N]
  [isManifold : IsManifold J ∞ N]
  [compactSpace : CompactSpace N]
  /-- The embedding. -/
  ι : SmoothEmbedding J I ∞ N M
  /-- The image has codimension two, unless it is empty. -/
  finrank_add_two : Nonempty N → finrank ℝ F + 2 = finrank ℝ E

attribute [instance] Divisor.Parametrization.normedAddCommGroup
  Divisor.Parametrization.normedSpace Divisor.Parametrization.finiteDimensional
  Divisor.Parametrization.topologicalSpaceModel Divisor.Parametrization.topologicalSpace
  Divisor.Parametrization.chartedSpace Divisor.Parametrization.isManifold
  Divisor.Parametrization.compactSpace

/-- The real dimension of `ℂ` and that of the model of the parametrizing manifold of a nonempty
divisor add up to that of the model of `M`. -/
theorem Divisor.Parametrization.finrank_real_complex_add_finrank
    (p : Divisor.Parametrization I M) (hN : Nonempty p.N) :
    finrank ℝ ℂ + finrank ℝ p.F = finrank ℝ E := by
  rw [Complex.finrank_real_complex, add_comm, p.finrank_add_two hN]

/-- **A divisor** `D ⊆ M`: a compact codimension-two submanifold, possibly with boundary, given
by its set `D.carrier` and its boundary `D.boundary`, which are the image of some smooth embedding
of a compact manifold and the image of the boundary of that manifold
(`SymplecticGeometry.StableMap.Divisor.Parametrization`). The embedding is not part of the data,
so that two divisors with the same set and boundary are equal
(`SymplecticGeometry.StableMap.Divisor.ext`). -/
@[ext]
structure Divisor (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
    where
  /-- The points of the divisor. -/
  carrier : Set M
  /-- The boundary of the divisor. -/
  boundary : Set M
  /-- Some parametrization has image the divisor and sends its boundary onto that of the
  divisor. -/
  exists_parametrization : ∃ p : Divisor.Parametrization I M,
    range p.ι = carrier ∧ p.ι '' p.J.boundary p.N = boundary

/-- The divisor that a parametrization `p` realizes: the image of `p.ι`, with boundary the image
of the boundary of the parametrizing manifold. -/
def Divisor.Parametrization.toDivisor (p : Divisor.Parametrization I M) : Divisor I M where
  carrier := range p.ι
  boundary := p.ι '' p.J.boundary p.N
  exists_parametrization := ⟨p, rfl, rfl⟩

@[simp]
theorem Divisor.Parametrization.carrier_toDivisor (p : Divisor.Parametrization I M) :
    p.toDivisor.carrier = range p.ι :=
  (rfl)

@[simp]
theorem Divisor.Parametrization.boundary_toDivisor (p : Divisor.Parametrization I M) :
    p.toDivisor.boundary = p.ι '' p.J.boundary p.N :=
  (rfl)

/-- The divisor that a parametrization realizes has empty boundary exactly when the parametrizing
manifold has no boundary. -/
theorem Divisor.Parametrization.boundary_toDivisor_eq_empty_iff (p : Divisor.Parametrization I M) :
    p.toDivisor.boundary = ∅ ↔ BoundarylessManifold p.J p.N := by
  rw [boundary_toDivisor, image_eq_empty, ModelWithCorners.Boundaryless.iff_boundary_eq_empty]

/-- The divisor that a parametrization by a manifold without boundary realizes has empty
boundary. -/
theorem Divisor.Parametrization.boundary_toDivisor_eq_empty (p : Divisor.Parametrization I M)
    [BoundarylessManifold p.J p.N] : p.toDivisor.boundary = ∅ :=
  p.boundary_toDivisor_eq_empty_iff.2 ‹_›

/-- **The empty divisor** `∅`: the divisor with empty carrier and empty boundary. It exists for
every `M`, of dimension zero included, since
`SymplecticGeometry.StableMap.Divisor.Parametrization.finrank_add_two` asks nothing of an empty
parametrizing manifold. -/
noncomputable instance Divisor.instEmptyCollection : EmptyCollection (Divisor I M) where
  emptyCollection :=
    letI := ChartedSpace.empty (EuclideanSpace ℝ (Fin 0)) Empty
    { carrier := ∅
      boundary := ∅
      exists_parametrization :=
        ⟨{ F := EuclideanSpace ℝ (Fin 0)
           G := EuclideanSpace ℝ (Fin 0)
           N := Empty
           J := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
           ι := .ofIsSmoothEmbedding Empty.elim (IsSmoothEmbedding.of_isEmpty _ _ _ _)
           finrank_add_two := fun ⟨x⟩ ↦ x.elim },
          range_eq_empty _, image_eq_empty.2 (eq_empty_of_isEmpty _)⟩ }

@[simp]
theorem Divisor.carrier_empty : (∅ : Divisor I M).carrier = ∅ :=
  (rfl)

@[simp]
theorem Divisor.boundary_empty : (∅ : Divisor I M).boundary = ∅ :=
  (rfl)

/-- The divisor that a parametrization realizes is empty exactly when the parametrizing manifold
is empty. -/
theorem Divisor.Parametrization.toDivisor_eq_empty_iff (p : Divisor.Parametrization I M) :
    p.toDivisor = ∅ ↔ IsEmpty p.N := by
  rw [Divisor.ext_iff, carrier_toDivisor, boundary_toDivisor, Divisor.carrier_empty,
    Divisor.boundary_empty, range_eq_empty_iff, and_iff_left_iff_imp]
  intro h
  exact image_eq_empty.2 (eq_empty_of_isEmpty _)

/-- A parametrization by an empty manifold realizes the empty divisor. -/
@[simp]
theorem Divisor.Parametrization.toDivisor_eq_empty (p : Divisor.Parametrization I M)
    [IsEmpty p.N] : p.toDivisor = ∅ :=
  p.toDivisor_eq_empty_iff.2 ‹_›

namespace Divisor

variable (D : Divisor I M)

/-- The boundary of a divisor is contained in it. -/
theorem boundary_subset_carrier : D.boundary ⊆ D.carrier := by
  obtain ⟨p, hc, hb⟩ := D.exists_parametrization
  rw [← hc, ← hb]
  exact image_subset_range _ _

/-- A divisor is compact. -/
theorem isCompact_carrier : IsCompact D.carrier := by
  obtain ⟨p, hc, -⟩ := D.exists_parametrization
  rw [← hc]
  exact isCompact_range (map_continuous p.ι)

/-- A divisor is empty exactly when its carrier is: its boundary lies in its carrier. -/
theorem carrier_eq_empty_iff : D.carrier = ∅ ↔ D = ∅ := by
  refine ⟨fun h ↦ Divisor.ext (h.trans carrier_empty.symm) ?_, fun h ↦ h ▸ carrier_empty⟩
  rw [boundary_empty, ← subset_empty_iff, ← h]
  exact D.boundary_subset_carrier

end Divisor

/-! ### Transversality to a divisor -/

variable {ι Flag L : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, ChartedSpace ℂ (X i)] {d : FlagPairData ι Flag X}

/-- **Transversality to a divisor** `u ⋔ D` of a map `u` out of the normalization of a nodal
curve presented by the flag-pair data `d` with marks `m` (Pardon's Definition 9.2.2): `u` misses
the boundary of `D`, and every point `z` that `u` sends into `D` is neither a flag point (a point
over a node) nor a mark, and the real tangent image of `u` at `z` and the tangent space of `D` at
`u z` together span the tangent space of `M` at `u z`. The tangent space of `D` at `u z` is read as
the image of the differential of any parametrization of `D` at any preimage of `u z`, and the
condition is asked for each of them.

Milestone: *Thickened moduli spaces of stable maps* (`Q40JG`, `KS994@1`), transversality of a
map to a divisor. -/
structure IsTransverse (m : Marking d L) (u : (Σ i, X i) → M) (D : Divisor I M) : Prop where
  /-- The map misses the boundary of the divisor. -/
  notMem_boundary (z : Σ i, X i) : u z ∉ D.boundary
  /-- No point mapped into the divisor is a flag point or a mark. -/
  notMem_flagPointSet_union_range (z : Σ i, X i) (hz : u z ∈ D.carrier) :
    z ∉ flagPointSet d ∪ range m.point
  /-- At a point mapped into the divisor, the tangent images of the map and of the divisor span
  the tangent space of `M`. -/
  range_mfderiv_sup_range_mfderiv (z : Σ i, X i) (p : Divisor.Parametrization I M)
    (hp : range p.ι = D.carrier) (y : p.N) (hy : p.ι y = u z) :
    (mfderiv 𝓘(ℝ, ℂ) I u z).range ⊔ (mfderiv p.J I p.ι y).range = ⊤

variable {m : Marking d L} {u : (Σ i, X i) → M} {D : Divisor I M}

/-- **A map that misses a divisor is transverse to it.** -/
theorem isTransverse_of_forall_notMem (h : ∀ z, u z ∉ D.carrier) : IsTransverse m u D where
  notMem_boundary z hz := h z (D.boundary_subset_carrier hz)
  notMem_flagPointSet_union_range z hz := (h z hz).elim
  range_mfderiv_sup_range_mfderiv z _ hp y hy := (h z (hp ▸ hy ▸ mem_range_self y)).elim

/-- **Every map is transverse to the empty divisor.** -/
@[simp]
theorem isTransverse_empty : IsTransverse m u (∅ : Divisor I M) :=
  isTransverse_of_forall_notMem fun _ ↦ notMem_empty _

/-- **Transversality can be checked on one parametrization.** For a parametrization `p` of `D`,
`u ⋔ D` exactly when `u` misses the boundary of `D`, sends no flag point and no mark into `D`,
and at every `z` and every `y` with `p.ι y = u z` the tangent images of `u` at `z` and of `p.ι`
at `y` span the tangent space of `M`: the tangent image of a parametrization at a point depends
only on the divisor (`Manifold.IsSmoothEmbedding.range_mfderiv_eq_of_range_eq`). -/
theorem isTransverse_iff_of_range_eq {p : Divisor.Parametrization I M}
    (hp : range p.ι = D.carrier) :
    IsTransverse m u D ↔ (∀ z, u z ∉ D.boundary) ∧
      (∀ z, u z ∈ D.carrier → z ∉ flagPointSet d ∪ range m.point) ∧
      ∀ z (y : p.N), p.ι y = u z →
        (mfderiv 𝓘(ℝ, ℂ) I u z).range ⊔ (mfderiv p.J I p.ι y).range = ⊤ := by
  refine ⟨fun h ↦ ⟨h.notMem_boundary, h.notMem_flagPointSet_union_range,
    fun z ↦ h.range_mfderiv_sup_range_mfderiv z p hp⟩, fun ⟨hb, hf, hs⟩ ↦ ⟨hb, hf, ?_⟩⟩
  intro z q hq y' hy'
  obtain ⟨y, hy⟩ : u z ∈ range p.ι := hp ▸ hq ▸ hy' ▸ mem_range_self y'
  -- the tangent spaces of `M` at `q.ι y'`, `p.ι y` and `u z` are all `E`
  exact (congrArg ((mfderiv 𝓘(ℝ, ℂ) I u z).range ⊔ ·)
    (q.ι.isSmoothEmbedding.range_mfderiv_eq_of_range_eq p.ι.isSmoothEmbedding
      (hq.trans hp.symm) (by simp) (hy'.trans hy.symm))).trans (hs z y hy)

/-- The points that a map `u` sends into a divisor `D`. For a map out of the normalization of a
curve with `u ⋔ D`, these are its transverse intersection points with `D`. -/
def transversePoints {α : Type*} (u : α → M) (D : Divisor I M) : Set α :=
  u ⁻¹' D.carrier

@[simp]
theorem mem_transversePoints {α : Type*} {u : α → M} {z : α} :
    z ∈ transversePoints u D ↔ u z ∈ D.carrier :=
  Iff.rfl

/-- A larger divisor receives more points of `u`. -/
theorem transversePoints_mono {α : Type*} {u : α → M} {D D' : Divisor I M}
    (h : D.carrier ⊆ D'.carrier) : transversePoints u D ⊆ transversePoints u D' :=
  preimage_mono h

/-- No point is sent into the empty divisor. -/
@[simp]
theorem transversePoints_empty {α : Type*} (u : α → M) :
    transversePoints u (∅ : Divisor I M) = ∅ := by
  ext z
  simp

/-- **A transverse map meets a divisor in finitely many points.** If `M` is Hausdorff, `u` is
continuous on the normalization of a curve with finitely many compact components and `u ⋔ D`,
then `u` sends only finitely many points into `D`. -/
theorem finite_transversePoints [Finite ι] [∀ i, CompactSpace (X i)] [T2Space M]
    (h : IsTransverse m u D) (hu : Continuous u) :
    (transversePoints u D).Finite := by
  obtain ⟨p, hc, -⟩ := D.exists_parametrization
  have hd (y : p.N) := p.finrank_real_complex_add_finrank ⟨y⟩
  have hs (z : Σ i, X i) (y : p.N) (hzy : u z = p.ι y) :=
    h.range_mfderiv_sup_range_mfderiv z p hc y hzy.symm
  refine ((finite_setOf_apply_eq_apply_of_disjoint_range_mfderiv hu (map_continuous p.ι)
    (fun z y hzy ↦ LinearMap.injective_of_sup_range_eq_top (hs z y hzy) (hd y).le)
    (fun z y hzy ↦ LinearMap.injective_of_sup_range_eq_top ((sup_comm _ _).trans (hs z y hzy))
      ((add_comm _ _).trans (hd y)).le)
    (fun z y hzy ↦ LinearMap.disjoint_range_of_sup_range_eq_top (hs z y hzy) (hd y).le)).image
    Prod.fst).subset fun z hz ↦ ?_
  obtain ⟨y, hy⟩ : u z ∈ range p.ι := hc ▸ hz
  exact ⟨(z, y), hy.symm, rfl⟩

/-- **The transversality isomorphism** at a point `z` that a map `u ⋔ D` sends into `D`: for a
parametrization `p` of `D` and a point `y` with `p.ι y = u z`, the real differential of `u` at
`z`, followed by the quotient map, is a real linear isomorphism from the tangent space of the
normalization at `z` onto the tangent space of `M` at `u z` modulo the image of the differential
of `p.ι` at `y`, the tangent space of `D`. -/
noncomputable def IsTransverse.mfderivEquivQuotient (h : IsTransverse m u D) {z : Σ i, X i}
    {p : Divisor.Parametrization I M} (hp : range p.ι = D.carrier) {y : p.N}
    (hy : p.ι y = u z) :
    TangentSpace 𝓘(ℝ, ℂ) z ≃ₗ[ℝ] TangentSpace I (u z) ⧸ (mfderiv p.J I p.ι y).range :=
  LinearMap.equivQuotientOfCodisjointRange
    (codisjoint_iff.mpr (h.range_mfderiv_sup_range_mfderiv z p hp y hy))
    -- the tangent spaces for `I`, `𝓘(ℝ, ℂ)` and `p.J` are `E`, `ℂ` and `p.F` by definition
    ((Nat.add_le_add_left (LinearMap.finrank_range_le (mfderiv p.J I p.ι y).toLinearMap) _).trans
      (p.finrank_real_complex_add_finrank ⟨y⟩).le)

@[simp]
theorem IsTransverse.mfderivEquivQuotient_apply (h : IsTransverse m u D) {z : Σ i, X i}
    {p : Divisor.Parametrization I M} (hp : range p.ι = D.carrier) {y : p.N}
    (hy : p.ι y = u z) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    h.mfderivEquivQuotient hp hy v = Submodule.Quotient.mk (mfderiv 𝓘(ℝ, ℂ) I u z v) :=
  LinearMap.equivQuotientOfCodisjointRange_apply _ _ v

/-- The inverse of the transversality isomorphism `IsTransverse.mfderivEquivQuotient` sends the
class of `mfderiv u z v` back to `v`. -/
@[simp]
theorem IsTransverse.mfderivEquivQuotient_symm_mk_mfderiv (h : IsTransverse m u D)
    {z : Σ i, X i} {p : Divisor.Parametrization I M} (hp : range p.ι = D.carrier) {y : p.N}
    (hy : p.ι y = u z) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    (h.mfderivEquivQuotient hp hy).symm (Submodule.Quotient.mk (mfderiv 𝓘(ℝ, ℂ) I u z v)) = v :=
  LinearMap.equivQuotientOfCodisjointRange_symm_mk_apply _ _ v

/-- The inverse of the transversality isomorphism `IsTransverse.mfderivEquivQuotient`, followed by
the differential of `u` at `z`, differs from the identity of the tangent space of `M` at `u z` by
a vector tangent to `D`: one of the image of the differential of `p.ι` at `y`. -/
theorem IsTransverse.mfderiv_mfderivEquivQuotient_symm_mk_sub_mem_range
    (h : IsTransverse m u D) {z : Σ i, X i} {p : Divisor.Parametrization I M}
    (hp : range p.ι = D.carrier) {y : p.N} (hy : p.ι y = u z) (w : TangentSpace I (u z)) :
    mfderiv 𝓘(ℝ, ℂ) I u z ((h.mfderivEquivQuotient hp hy).symm (Submodule.Quotient.mk w)) - w ∈
      (mfderiv p.J I p.ι y).range :=
  LinearMap.apply_equivQuotientOfCodisjointRange_symm_mk_sub_mem _ _ w

/-- A tangent vector `a` of the normalization at `z` whose image under the differential of `u`,
plus a vector `w` of the tangent space of `M` at `u z`, is tangent to `D` (it lies in the image
of the differential of `p.ι` at `y`) is minus the inverse of the transversality isomorphism
`IsTransverse.mfderivEquivQuotient` applied to the class of `w`. -/
theorem IsTransverse.eq_neg_mfderivEquivQuotient_symm_mk_of_add_mem (h : IsTransverse m u D)
    {z : Σ i, X i} {p : Divisor.Parametrization I M} (hp : range p.ι = D.carrier) {y : p.N}
    (hy : p.ι y = u z) {a : TangentSpace 𝓘(ℝ, ℂ) z} {w : TangentSpace I (u z)}
    (haw : mfderiv 𝓘(ℝ, ℂ) I u z a + w ∈ (mfderiv p.J I p.ι y).range) :
    a = -(h.mfderivEquivQuotient hp hy).symm (Submodule.Quotient.mk w) :=
  LinearMap.eq_neg_equivQuotientOfCodisjointRange_symm_mk_of_add_mem _ _ haw

/-! ### Invariance under isomorphisms of curves -/

section Invariance

variable {N R ι' Flag' : Type*} {X' : ι' → Type*}
  [∀ i, TopologicalSpace (X' i)] [∀ i, ChartedSpace ℂ (X' i)]
  {d' : FlagPairData ι' Flag' X'} {m : Marking d (N ⊕ R)} {m' : Marking d' (N ⊕ R)}

/-- Transversality is carried along an isomorphism `e` of marked nodal curves: if `u' ⋔ D`, then
`u' ∘ e ⋔ D`. -/
theorem IsTransverse.comp {u' : (Σ i, X' i) → M} (h : IsTransverse m' u' D)
    (e : AuxiliaryIso 𝓘(ℂ) ∞ m m') : IsTransverse m (u' ∘ e) D where
  notMem_boundary z := h.notMem_boundary (e z)
  notMem_flagPointSet_union_range z hz := by
    rintro (hf | ⟨l, rfl⟩)
    · exact h.notMem_flagPointSet_union_range (e z) hz
        (Or.inl ((e.apply_mem_flagPointSet_iff z).2 hf))
    · exact h.notMem_flagPointSet_union_range _ hz (Or.inr ⟨_, (e.apply_point l).symm⟩)
  range_mfderiv_sup_range_mfderiv z p hp y hy := by
    have he := (e.toIso.isLocalDiffeomorph_real z).range_mfderiv_comp (g := u') (I' := I) (by simp)
    rw [AuxiliaryIso.coe_toIso] at he
    rw [he]
    exact h.range_mfderiv_sup_range_mfderiv (e z) p hp y hy

/-- **Transversality is invariant under isomorphisms of marked nodal curves**: for an isomorphism
`e`, `u' ∘ e ⋔ D` exactly when `u' ⋔ D`. -/
theorem isTransverse_comp_iff {u' : (Σ i, X' i) → M} (e : AuxiliaryIso 𝓘(ℂ) ∞ m m') :
    IsTransverse m (u' ∘ e) D ↔ IsTransverse m' u' D := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp e⟩
  have h' := h.comp e.symm
  rwa [Function.comp_assoc, show ⇑e ∘ ⇑e.symm = id from funext e.apply_symm_apply,
    Function.comp_id] at h'

/-- The points that `u ∘ g` sends into a divisor are the preimage under `g` of those that `u`
sends into it. -/
theorem transversePoints_comp {α β : Type*} (u : β → M) (g : α → β) :
    transversePoints (u ∘ g) D = g ⁻¹' transversePoints u D :=
  (rfl)

/-- A surjective map `g` carries the set of points that `u ∘ g` sends into a divisor onto the set
of points that `u` sends into it. -/
theorem image_transversePoints_comp {α β : Type*} {u : β → M} {g : α → β}
    (hg : Function.Surjective g) : g '' transversePoints (u ∘ g) D = transversePoints u D := by
  rw [transversePoints_comp, Set.image_preimage_eq _ hg]

end Invariance

section MapGroupoid

variable {N R : Type*} {p q : (AuxiliaryMarkedCurve.mapFunctor 𝓘(ℂ) ∞ N R M).Elements}

/-- **Transversality is invariant under arrows of the map groupoid**: if `p ⟶ q`, then
`p.val ⋔ D` exactly when `q.val ⋔ D`. -/
theorem isTransverse_iff_of_hom (f : p ⟶ q) :
    IsTransverse p.obj.marking p.val D ↔ IsTransverse q.obj.marking q.val D := by
  rw [← AuxiliaryMarkedCurve.val_comp_hom f]
  exact isTransverse_comp_iff _

/-- An arrow `p ⟶ q` of the map groupoid restricts to a bijection between the points that `p.val`
and `q.val` send into a divisor. -/
def transversePointsEquivOfHom (f : p ⟶ q) :
    transversePoints p.val D ≃ transversePoints q.val D :=
  (EquivLike.toEquiv (F := AuxiliaryIso 𝓘(ℂ) ∞ p.obj.marking q.obj.marking) f.hom).subtypeEquiv
    fun z ↦ Iff.of_eq (congrArg (· ∈ D.carrier) (AuxiliaryMarkedCurve.val_hom_apply f z).symm)

@[simp]
theorem coe_transversePointsEquivOfHom_apply (f : p ⟶ q) (z : transversePoints p.val D) :
    (transversePointsEquivOfHom f z : Σ i, q.obj.X i) =
      DFunLike.coe (F := AuxiliaryIso 𝓘(ℂ) ∞ p.obj.marking q.obj.marking) f.hom
        (z : Σ i, p.obj.X i) :=
  (rfl)

end MapGroupoid

/-! ### Tangent images of a parametrization of a disjoint union -/

section DisjointUnion

variable [T2Space M] {D₁ D₂ : Divisor I M}

/-- At a point of `D₁`, a parametrization of `D₁` and a parametrization of the union of the
carriers of `D₁` and of a disjoint divisor `D₂` have the same tangent image: near that point, the
union is `D₁`. -/
theorem Divisor.range_mfderiv_eq_of_range_eq_union_left (h : Disjoint D₁.carrier D₂.carrier)
    {p r : Divisor.Parametrization I M} (hp : range p.ι = D₁.carrier)
    (hr : range r.ι = D₁.carrier ∪ D₂.carrier) {y : p.N} {y' : r.N} (hy : p.ι y = r.ι y') :
    (mfderiv p.J I p.ι y).range = (mfderiv r.J I r.ι y').range :=
  p.ι.isSmoothEmbedding.range_mfderiv_eq_of_range_eq_inter r.ι.isSmoothEmbedding
    D₂.isCompact_carrier.isClosed.isOpen_compl
    (by rw [hp, hr, union_inter_distrib_right, inter_compl_self, union_empty,
      inter_eq_left.2 h.subset_compl_right]) (by simp) hy

/-- At a point of `D₂`, a parametrization of `D₂` and a parametrization of the union of the
carriers of a disjoint divisor `D₁` and of `D₂` have the same tangent image. -/
theorem Divisor.range_mfderiv_eq_of_range_eq_union_right (h : Disjoint D₁.carrier D₂.carrier)
    {p r : Divisor.Parametrization I M} (hp : range p.ι = D₂.carrier)
    (hr : range r.ι = D₁.carrier ∪ D₂.carrier) {y : p.N} {y' : r.N} (hy : p.ι y = r.ι y') :
    (mfderiv p.J I p.ι y).range = (mfderiv r.J I r.ι y').range :=
  range_mfderiv_eq_of_range_eq_union_left h.symm hp (hr.trans (union_comm _ _)) hy

end DisjointUnion

end Divisors

/-! ### Unions of disjoint divisors without boundary -/

section DivisorUnion

variable [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space M]

/-- **Two disjoint parametrizations by manifolds without boundary parametrize their union.** If
`M` is Hausdorff and modelled on a finite-dimensional space without boundary, and `p` and `q`
parametrize disjoint images by manifolds without boundary, some parametrization by a manifold
without boundary has image the union of the two. It is the disjoint sum of the two parametrizing
manifolds, both re-modelled on the vector space `p.F` (Tau Ceti's
`TauCeti.BoundarylessModel`, and `SymplecticGeometry.Remodel` along a linear isomorphism of the
models, which have the same dimension when both manifolds are nonempty); if one of them is empty,
the other parametrization does. -/
theorem Divisor.Parametrization.exists_range_eq_union
    (p q : Divisor.Parametrization I M)
    [BoundarylessManifold p.J p.N] [BoundarylessManifold q.J q.N]
    (h : Disjoint (range p.ι) (range q.ι)) :
    ∃ r : Divisor.Parametrization I M,
      range r.ι = range p.ι ∪ range q.ι ∧ BoundarylessManifold r.J r.N := by
  rcases isEmpty_or_nonempty p.N with hp | ⟨⟨y₁⟩⟩
  · exact ⟨q, by rw [range_eq_empty (⇑p.ι), empty_union], ‹_›⟩
  rcases isEmpty_or_nonempty q.N with hq | ⟨⟨y₂⟩⟩
  · exact ⟨p, by rw [range_eq_empty (⇑q.ι), union_empty], ‹_›⟩
  have hpq : finrank ℝ q.F = finrank ℝ p.F := by
    have := p.finrank_add_two ⟨y₁⟩
    have := q.finrank_add_two ⟨y₂⟩
    omega
  let e : q.F ≃L[ℝ] p.F := .ofFinrankEq hpq
  have : IsManifold p.J 1 p.N := .of_le (n := ∞) (by simp)
  have : IsManifold q.J 1 q.N := .of_le (n := ∞) (by simp)
  let _ := BoundarylessModel.interiorChartedSpace p.J (M := p.N)
  let _ := BoundarylessModel.interiorChartedSpace q.J (M := q.N)
  let d₁ : BoundarylessModel p.J p.N ≃ₘ^∞⟮𝓘(ℝ, p.F), p.J⟯ p.N :=
    (BoundarylessModel.interiorDiffeomorph p.J ∞).symm
  let d₂ : Remodel e.toDiffeomorph (BoundarylessModel q.J q.N) ≃ₘ^∞⟮𝓘(ℝ, p.F), q.J⟯ q.N :=
    ((BoundarylessModel.interiorDiffeomorph q.J ∞).trans
      (remodelDiffeomorph e.toDiffeomorph _)).symm
  have h₁ := isSmoothEmbedding_comp_diffeomorph_of_boundaryless d₁ (by simp) p.ι.isSmoothEmbedding
  have h₂ := isSmoothEmbedding_comp_diffeomorph_of_boundaryless d₂ (by simp) q.ι.isSmoothEmbedding
  have hr₁ : range (p.ι ∘ d₁) = range p.ι := d₁.surjective.range_comp _
  have hr₂ : range (q.ι ∘ d₂) = range q.ι := d₂.surjective.range_comp _
  refine ⟨{ F := p.F
            G := p.F
            N := BoundarylessModel p.J p.N ⊕ Remodel e.toDiffeomorph (BoundarylessModel q.J q.N)
            J := 𝓘(ℝ, p.F)
            ι := .ofIsSmoothEmbedding _ (h₁.sumElim h₂
              (hr₁ ▸ (isCompact_range (map_continuous p.ι)).isClosed)
              (hr₂ ▸ (isCompact_range (map_continuous q.ι)).isClosed) (hr₁ ▸ hr₂ ▸ h))
            finrank_add_two := fun _ ↦ p.finrank_add_two ⟨y₁⟩ }, ?_, ?_⟩
  · rw [TauCeti.SmoothEmbedding.coe_ofIsSmoothEmbedding, Sum.elim_range, hr₁, hr₂]
  · exact inferInstanceAs (BoundarylessManifold 𝓘(ℝ, p.F) (_ ⊕ _))

/-- **The union of two disjoint divisors without boundary**, a divisor without boundary, when `M`
is Hausdorff and modelled on a finite-dimensional space without boundary. Divisors with boundary
are not covered: their parametrizing manifolds need not have a common model. -/
def Divisor.union (D₁ D₂ : Divisor I M) (h₁ : D₁.boundary = ∅) (h₂ : D₂.boundary = ∅)
    (h : Disjoint D₁.carrier D₂.carrier) : Divisor I M where
  carrier := D₁.carrier ∪ D₂.carrier
  boundary := ∅
  exists_parametrization := by
    obtain ⟨p, hpc, hpb⟩ := D₁.exists_parametrization
    obtain ⟨q, hqc, hqb⟩ := D₂.exists_parametrization
    have : BoundarylessManifold p.J p.N :=
      p.boundary_toDivisor_eq_empty_iff.1 (p.boundary_toDivisor.trans (hpb.trans h₁))
    have : BoundarylessManifold q.J q.N :=
      q.boundary_toDivisor_eq_empty_iff.1 (q.boundary_toDivisor.trans (hqb.trans h₂))
    obtain ⟨r, hr, _⟩ := p.exists_range_eq_union q (hpc ▸ hqc ▸ h)
    exact ⟨r, hr.trans (by rw [hpc, hqc]), r.boundary_toDivisor.symm.trans
      r.boundary_toDivisor_eq_empty⟩

namespace Divisor

variable {D₁ D₂ : Divisor I M} {h₁ : D₁.boundary = ∅} {h₂ : D₂.boundary = ∅}
  {h : Disjoint D₁.carrier D₂.carrier}

@[simp]
theorem carrier_union : (D₁.union D₂ h₁ h₂ h).carrier = D₁.carrier ∪ D₂.carrier :=
  (rfl)

@[simp]
theorem boundary_union : (D₁.union D₂ h₁ h₂ h).boundary = ∅ :=
  (rfl)

/-- The union of two disjoint divisors without boundary does not depend on their order. -/
theorem union_comm : D₁.union D₂ h₁ h₂ h = D₂.union D₁ h₂ h₁ h.symm := by
  ext1 <;> simp [Set.union_comm]

/-- **Finitely many pairwise disjoint divisors without boundary have a union**: a divisor without
boundary whose carrier is the union of their carriers. -/
theorem exists_carrier_eq_biUnion {α : Type*} (s : Finset α) (D : α → Divisor I M)
    (hb : ∀ i ∈ s, (D i).boundary = ∅) (hd : (s : Set α).PairwiseDisjoint fun i ↦ (D i).carrier) :
    ∃ D' : Divisor I M, D'.carrier = ⋃ i ∈ s, (D i).carrier ∧ D'.boundary = ∅ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp, boundary_empty⟩
  | insert a s ha ih =>
    obtain ⟨D', hc, hb'⟩ := ih (fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))
      (hd.subset (by simp))
    refine ⟨(D a).union D' (hb a (Finset.mem_insert_self a s)) hb' ?_, ?_, boundary_union⟩
    · rw [hc, disjoint_iUnion₂_right]
      exact fun i hi ↦ hd (by simp) (by simp [hi]) (ne_of_mem_of_not_mem hi ha).symm
    · rw [carrier_union, hc, Finset.set_biUnion_insert]

end Divisor

/-! ### Transversality to a union of divisors -/

variable {ι Flag L : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, ChartedSpace ℂ (X i)] {d : FlagPairData ι Flag X} {m : Marking d L}
  {u : (Σ i, X i) → M} {D₁ D₂ : Divisor I M}
  {h₁ : D₁.boundary = ∅} {h₂ : D₂.boundary = ∅} {h : Disjoint D₁.carrier D₂.carrier}

/-- The points sent into a union of disjoint divisors are those sent into one of them. -/
@[simp]
theorem transversePoints_union {α : Type*} (u : α → M) :
    transversePoints u (D₁.union D₂ h₁ h₂ h) = transversePoints u D₁ ∪ transversePoints u D₂ :=
  preimage_union

/-- **A map transverse to the union of two disjoint divisors without boundary is transverse to
the first.** -/
theorem IsTransverse.of_union_left (ht : IsTransverse m u (D₁.union D₂ h₁ h₂ h)) :
    IsTransverse m u D₁ where
  notMem_boundary z hz := (h₁ ▸ hz : u z ∈ (∅ : Set M))
  notMem_flagPointSet_union_range z hz :=
    ht.notMem_flagPointSet_union_range z (by rw [Divisor.carrier_union]; exact Or.inl hz)
  range_mfderiv_sup_range_mfderiv z p hp y hy := by
    obtain ⟨r, hr, -⟩ := (D₁.union D₂ h₁ h₂ h).exists_parametrization
    obtain ⟨y', hy'⟩ : u z ∈ range r.ι :=
      hr.trans Divisor.carrier_union ▸ Or.inl (hp ▸ hy ▸ mem_range_self y)
    rw [Divisor.range_mfderiv_eq_of_range_eq_union_left h hp hr (hy.trans hy'.symm)]
    exact ht.range_mfderiv_sup_range_mfderiv z r hr y' hy'

/-- **A map transverse to the union of two disjoint divisors without boundary is transverse to
the second.** -/
theorem IsTransverse.of_union_right (ht : IsTransverse m u (D₁.union D₂ h₁ h₂ h)) :
    IsTransverse m u D₂ := by
  rw [Divisor.union_comm] at ht
  exact ht.of_union_left

/-- **A map transverse to two disjoint divisors without boundary is transverse to their
union.** -/
theorem IsTransverse.union (ht₁ : IsTransverse m u D₁) (ht₂ : IsTransverse m u D₂) :
    IsTransverse m u (D₁.union D₂ h₁ h₂ h) where
  notMem_boundary z := by simp
  notMem_flagPointSet_union_range z hz := by
    rw [Divisor.carrier_union] at hz
    exact hz.elim (ht₁.notMem_flagPointSet_union_range z) (ht₂.notMem_flagPointSet_union_range z)
  range_mfderiv_sup_range_mfderiv z r hr y' hy' := by
    rcases (hy' ▸ hr.trans Divisor.carrier_union ▸ mem_range_self y' :
      u z ∈ D₁.carrier ∪ D₂.carrier) with hz | hz
    · obtain ⟨p, hp, -⟩ := D₁.exists_parametrization
      obtain ⟨y, hy⟩ : u z ∈ range p.ι := hp ▸ hz
      rw [← Divisor.range_mfderiv_eq_of_range_eq_union_left h hp hr (hy.trans hy'.symm)]
      exact ht₁.range_mfderiv_sup_range_mfderiv z p hp y hy
    · obtain ⟨p, hp, -⟩ := D₂.exists_parametrization
      obtain ⟨y, hy⟩ : u z ∈ range p.ι := hp ▸ hz
      rw [← Divisor.range_mfderiv_eq_of_range_eq_union_right h hp hr (hy.trans hy'.symm)]
      exact ht₂.range_mfderiv_sup_range_mfderiv z p hp y hy

/-- **A map is transverse to a union of disjoint divisors without boundary exactly when it is
transverse to each of them.** -/
theorem isTransverse_union_iff :
    IsTransverse m u (D₁.union D₂ h₁ h₂ h) ↔ IsTransverse m u D₁ ∧ IsTransverse m u D₂ :=
  ⟨fun ht ↦ ⟨ht.of_union_left, ht.of_union_right⟩, fun ⟨ht₁, ht₂⟩ ↦ ht₁.union ht₂⟩

/-- **A map is transverse to a union of finitely many pairwise disjoint divisors without boundary
exactly when it is transverse to each of them.** The union is any divisor `D'` without boundary
whose carrier is the union of their carriers, such as the one that
`SymplecticGeometry.StableMap.Divisor.exists_carrier_eq_biUnion` gives. -/
theorem isTransverse_iff_of_carrier_eq_biUnion {α : Type*} {s : Finset α} {D : α → Divisor I M}
    (hb : ∀ i ∈ s, (D i).boundary = ∅) (hd : (s : Set α).PairwiseDisjoint fun i ↦ (D i).carrier)
    {D' : Divisor I M} (hc : D'.carrier = ⋃ i ∈ s, (D i).carrier) (hb' : D'.boundary = ∅) :
    IsTransverse m u D' ↔ ∀ i ∈ s, IsTransverse m u (D i) := by
  classical
  induction s using Finset.induction_on generalizing D' with
  | empty =>
    rw [(Divisor.carrier_eq_empty_iff D').1 (by simpa using hc)]
    simp
  | insert a s ha ih =>
    have hb₀ : ∀ i ∈ s, (D i).boundary = ∅ := fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)
    have hd₀ := hd.subset (Finset.coe_subset.2 (Finset.subset_insert a s))
    obtain ⟨D'', hc'', hb''⟩ := Divisor.exists_carrier_eq_biUnion s D hb₀ hd₀
    have hdis : Disjoint (D a).carrier D''.carrier := by
      rw [hc'', disjoint_iUnion₂_right]
      exact fun i hi ↦ hd (by simp) (by simp [hi]) (ne_of_mem_of_not_mem hi ha).symm
    have hD' : D' = (D a).union D'' (hb a (Finset.mem_insert_self a s)) hb'' hdis :=
      Divisor.ext (by rw [hc, Divisor.carrier_union, hc'', Finset.set_biUnion_insert])
        (by rw [hb', Divisor.boundary_union])
    rw [hD', isTransverse_union_iff, ih hb₀ hd₀ hc'' hb'', Finset.forall_mem_insert]

end DivisorUnion

end StableMap

end SymplecticGeometry

end
