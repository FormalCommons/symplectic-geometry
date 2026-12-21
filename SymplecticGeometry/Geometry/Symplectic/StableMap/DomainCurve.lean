/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import SymplecticGeometry.Geometry.Symplectic.StableMap.PrestableDomain
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.FiniteAutomorphisms
public import Mathlib.Geometry.Manifold.Submersion
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.CategoryTheory.EqToHom
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Symplectic.AlmostComplex
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Geometry.Manifold.Complex.Analytic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Submersion.Basic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.ProdMap
import TauCeti.Geometry.Manifold.Distribution.Submersion
import TauCeti.LinearAlgebra.Complex.LinearPart
import TauCeti.Analysis.Complex.RiemannSurface.Genus
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv

/-!
# Stable domain curves

The domain of a stable map of type `(g, n)` is a marked nodal curve in Tau Ceti's presentation by
flag pairs: finitely many compact connected Riemann surfaces, finitely many flag pairs glued to
nodes, and pairwise distinct marks, `n` of them ordered and `r` auxiliary, bundled as an object of
`TauCeti.NodalGluing.AuxiliaryMarkedCurve 𝓘(ℂ) ∞ (Fin n) (Fin r)`. This file defines the set of
stable such curves up to isomorphism, families of nodal curves over a manifold, and the charts of
stable curves built on them.

A curve is *stable of genus `g`* (`SymplecticGeometry.IsStableDomainCurve g C`) when it is a
prestable domain of genus `g` (`SymplecticGeometry.IsPrestableDomain g C`: finitely many
components and flag pairs, Hausdorff, compact and connected complex manifolds as components, a
connected glued curve, and arithmetic genus `g` of the dual graph with the component genera
`TauCeti.surfaceGenus`) and every component `X i` satisfies `2 gᵢ - 2 + nᵢ > 0`, where `gᵢ` is
its genus and `nᵢ` the number of its special points. This is the combinatorial stability of
Deligne–Mumford and Knudsen, the stability `TauCeti.DualGraph.IsStable` of the dual graph
(`SymplecticGeometry.isStableDomainCurve_iff_isStable_dualGraph`). The domain of a stable map in
Tau Ceti's `TauCeti.effectiveClasses` need not be a stable curve: an unmarked sphere under a
nonconstant map is not.

The set `SymplecticGeometry.curveModuli g n r` is the quotient of the stable curves by
isomorphism in the groupoid `unorderedAuxiliaryIsomorphismGroupoid`, whose arrows may permute
the auxiliary marks. So it is the set of points of `\bar M_{g,n+r} / S_r`, and of
`\bar M_{g,n}` when `r = 0`.

Classically a curve is stable exactly when it has finitely many automorphisms fixing every mark.
Stability is stated combinatorially here because that equivalence needs analytic input in every
genus, not all of which is available. In genus `0` it is: a compact connected Riemann surface whose
genus `TauCeti.surfaceGenus` is zero is biholomorphic to the Riemann sphere
(`TauCeti.RiemannSurface.surfaceGenus_eq_zero_iff_nonempty_diffeomorph_onePoint`), so for curves
whose components all have genus `0` the two agree
(`SymplecticGeometry.IsPrestableDomain.isStableDomainCurve_iff_finite_ordered`, from
`TauCeti.NodalGluing.AuxiliaryAut.finite_ordered_iff_isStable_dualGraph`). Tau Ceti also has
uniformization in genus `1`
(`TauCeti.RiemannSurface.exists_zlattice_nonempty_diffeomorph_of_genus_eq_one`, whose genus
`TauCeti.HomologicalOrientation.genus_eq_surfaceGenus` identifies with `TauCeti.surfaceGenus`),
the finiteness of the automorphisms of a torus that fix a nonempty set
(`Diffeomorph.finite_fixingSubgroup_iff_nonempty`), the reduction of the finiteness for a nodal
curve to its components (`TauCeti.NodalGluing.AuxiliaryAut.finite_ordered_iff`), and the
equivalence for curves whose components are all tori (in the same namespace,
`finite_ordered_iff_forall_specialPoints_nonempty_of_complexTorus`).
Neither Tau Ceti nor the library has the equivalence for curves that mix components of genus `0`
and `1`, or the finiteness of the automorphisms of a compact Riemann surface (Hurwitz) in genus
at least `2`. In general, the
finiteness for a point of `curveModuli` follows from the properties of the Deligne–Mumford spaces
assumed in `SymplecticGeometry/Geometry/Symplectic/StableMap/DeligneMumford.lean`, since a chart
through it has a finite group whose stabilizers are the automorphism groups of the fibres.

The charts of the Deligne–Mumford spaces are families of such curves over manifolds. The
structure `SymplecticGeometry.NodalCurveFamily I B X Y` is the underlying geometric object, a
family of nodal curves over a real manifold `B`, without marks: a proper surjection of a
topological space `X` onto `B`, smooth off a closed set of nodes, finitely many in each fibre and
with the smooth points dense in each fibre, and with a smooth family of complex structures on the
fibres. The smooth locus is a manifold `Y` with an open embedding into `X`, of dimension
`dim B + 2`, on which the projection is a submersion. The complex structure of the fibres is a
complex structure on each kernel of the differential of the projection, which near each point is
the restriction of a smooth endomorphism field of the tangent bundle of `Y`. At each smooth point
the relative antilinear forms are the real linear maps on the vertical tangent space which are
antilinear for this complex structure (`SymplecticGeometry.NodalCurveFamily.antilinearForms`).
The trivial family `B × S` of a compact Riemann surface `S` is an example; its fibre structures
are the restrictions of the product field `ContMDiffSection.tangentProdMap` of the zero field of
`B` and the complex structure of `S`.

At each node the family has the local model `zw = t(b)` of a smoothed node
(`SymplecticGeometry.nodeModel`). It is the form, near a node, of the pullback along a map of
bases of a nodal family of [RobbinSalamon2006], §4. Their nodal families are holomorphic maps of
complex manifolds, so that there `t` is a holomorphic coordinate of the base; here `t` is any
smooth function on the base, and `z`, `w` are holomorphic on the fibres only. Without the model
a family could be changed in one fibre alone, by collapsing compact sets of that fibre, and the
topology that the charts induce on stable curves would not be Hausdorff. Tau Ceti has this model
as a complex analytic space over a complex base with a holomorphic parameter
(`TauCeti.ComplexAnalyticSpace.nodeChart`); the bases here are real manifolds and the families
smooth, so the model is stated as a set with a homeomorphism onto it.

## Main definitions

* `SymplecticGeometry.IsStableDomainCurve g C`: the curve `C` is a stable domain curve of
  arithmetic genus `g`.
* `SymplecticGeometry.curveModuli g n r`: the stable curves of genus `g` with `n` ordered and `r`
  auxiliary marks, up to isomorphism.
* `SymplecticGeometry.curveModuli.mk`: the class of a stable curve.
* `SymplecticGeometry.nodeModel V t`: the local model `zw = t b` of a smoothed node over `V`.
* `SymplecticGeometry.NodalCurveFamily I B X Y`: a family of nodal curves over a manifold `B`, with
  total space `X` and smooth locus `Y`, with this local model at its nodes.
* `SymplecticGeometry.NodalCurveFamily.fibre`, `SymplecticGeometry.NodalCurveFamily.nodes`,
  `SymplecticGeometry.NodalCurveFamily.smoothLocus`: the fibre over a point, the nodes and the
  smooth locus.
* `SymplecticGeometry.NodalCurveFamily.verticalSpace`: the vertical tangent space at a smooth
  point, the tangent space of the fibre; the field `NodalCurveFamily.verticalStructure` is its
  complex structure.
* `SymplecticGeometry.NodalCurveFamily.antilinearForms`: the relative antilinear forms at a smooth
  point, as a real vector space.
* `SymplecticGeometry.NodalCurveFamily.RelativeForms`: the families of real linear maps from the
  vertical tangent spaces to the tangent spaces of a manifold `M`, over `Y × M`;
  `NodalCurveFamily.smoothRelativeForms` are those that are locally restrictions of smooth
  sections of `Hom(TY, TM)` (Tau Ceti's `TauCeti.DomainDependentHomSection`), and
  `NodalCurveFamily.relativeFormsVanishingNear S` those that vanish on a neighbourhood of a set
  `S` of the total space.
* `SymplecticGeometry.NodalCurveFamily.trivial`: the trivial family of a compact Riemann surface.
* `SymplecticGeometry.CurveChart g n r`: a chart of stable curves, a family of stable curves of
  type `(g, n + r)` over a manifold of dimension `6g - 6 + 2(n + r)` with a finite group action.
* `SymplecticGeometry.CurveChart.classify`: the map from the base of a chart to `curveModuli`.
* `SymplecticGeometry.CurveChart.stabilizerToAut`: the automorphism of a fibre induced by an
  element of a stabilizer, as a homomorphism of groups; `CurveChart.stabilizerEquiv` is the
  resulting isomorphism of the stabilizer with the automorphism group.
* `SymplecticGeometry.CurveChart.markSet`: the marks of the fibres of a chart, as a set of points
  of its total space.
* `SymplecticGeometry.CurveChart.normalizationLift`: a chosen lift of the normalization of a
  fibre to the smooth locus, as in the field `exists_normalizationLift`; its differential is
  vertical off the flag points (`CurveChart.mfderiv_normalizationLift_mem_verticalSpace`), and
  `CurveChart.verticalDeriv` is that differential with values in the vertical tangent spaces,
  complex linear off the flag points (`CurveChart.isComplexLinear_verticalDeriv`).
  Both commute with the action of the group of the chart
  (`CurveChart.normalizationLift_fibreIso`, `CurveChart.coe_verticalDeriv_fibreIso`).
* The topology on `SymplecticGeometry.curveModuli g n r`: the final topology of the classifying
  maps of all charts.
* `SymplecticGeometry.CurveChart.classifyQuotient`: the injective map from the quotient of the
  base of a chart by its group to `curveModuli` induced by `classify`.
* `SymplecticGeometry.curveModuli.forgetStabilize`: the map
  `curveModuli g n r → curveModuli g n 0`, for `2 < 2g + n`, induced by
  `TauCeti.NodalGluing.AuxiliaryMarkedCurve.stabilize`, which forgets the auxiliary marks and
  contracts genus-zero tails and bridges until no contraction step applies.

## Main results

* `SymplecticGeometry.curveModuli.mk_eq_mk_iff`: two stable curves have the same class exactly
  when they are isomorphic in the groupoid.
* `SymplecticGeometry.curveModuli.mk_eq_mk_of_hom`: an arrow of the groupoid does not change the
  class.
* `SymplecticGeometry.curveModuli.ind`: induction on the classes.
* `SymplecticGeometry.IsStableDomainCurve.isPrestableDomain`: a stable domain curve of genus `g`
  is a prestable domain of genus `g`.
* `SymplecticGeometry.isStableDomainCurve_iff_isStable_dualGraph`: stability of a curve is the
  stability of its dual graph.
* `SymplecticGeometry.IsPrestableDomain.isStableDomainCurve_iff_finite_ordered`: for curves whose
  components all have genus `0`, stability is the finiteness of the automorphisms fixing every
  mark.
* `SymplecticGeometry.IsPrestableDomain.isStableDomainCurve_of_forall_not_contractionStep`: in the
  stable range, a prestable domain that admits no contraction step is stable, from the dual-graph
  statement `TauCeti.DualGraph.isStable_iff_forall_not_stabilizationStep`. Hence the stabilized
  curve is stable: forgetting the auxiliary marks and contracting until no step applies gives a
  curve whose components all satisfy `2 gᵢ - 2 + nᵢ > 0`
  (`IsPrestableDomain.two_mul_surfaceGenus_sub_two_add_ncard_pos_of_reflTransGen_forgetAuxiliary`).
* `SymplecticGeometry.IsPrestableDomain.isStableDomainCurve_stabilize`: in the stable range
  `2 < 2g + n`, the stabilization of a prestable domain of genus `g` is a stable domain curve of
  genus `g`.
* `SymplecticGeometry.curveModuli.forgetStabilize_mk`,
  `SymplecticGeometry.curveModuli.forgetStabilize_mk_eq_mk`: `curveModuli.forgetStabilize` sends
  the class of a stable curve to the class of any curve reached from it, with its auxiliary marks
  forgotten, by contraction steps and admitting no further step. It is well defined since
  isomorphic prestable domains have isomorphic stabilizations
  (`SymplecticGeometry.IsPrestableDomain.nonempty_stabilize_hom_stabilize`), and the order of the
  contractions does not matter (`SymplecticGeometry.IsPrestableDomain.nonempty_hom_stabilize`).
* `SymplecticGeometry.NodalCurveFamily.isClosed_nodes`,
  `SymplecticGeometry.NodalCurveFamily.isOpen_smoothLocus`: the nodes form a closed set, and the
  smooth locus is open.
* `SymplecticGeometry.NodalCurveFamily.finite_nodes_inter_fibre`,
  `SymplecticGeometry.NodalCurveFamily.fibre_subset_closure_smoothLocus_inter`: each fibre has
  finitely many nodes, and its smooth points are dense in it.
* `SymplecticGeometry.NodalCurveFamily.finrank_verticalSpace`: the vertical tangent spaces have
  real dimension two.
* `SymplecticGeometry.CurveChart.classify_eq_iff`: two points of the base of a chart have the same
  class exactly when they lie in one orbit.
* `SymplecticGeometry.CurveChart.bijective_stabilizerToAut`: the stabilizer of a point of the base
  is isomorphic, by `stabilizerToAut`, to the automorphism group of the curve over it, which is
  therefore finite (`CurveChart.finite_auxiliaryAut_fibre`), as is that of every curve isomorphic
  to it (`CurveChart.finite_auxiliaryAut_of_auxiliaryIso`).
* `SymplecticGeometry.CurveChart.smul_fibreHomeomorph_of_mem_stabilizer`: an element of the
  stabilizer of `b` acts on the fibre over `b` by the automorphism `stabilizerToAut b γ`.
* `SymplecticGeometry.CurveChart.exists_smul_fibreHomeomorph_eq`: every arrow from the curve over
  `b` to the curve over `b'` acts on the total space as an element of the group sending `b` to `b'`.
* `SymplecticGeometry.curveModuli.isOpen_iff`, `SymplecticGeometry.curveModuli.continuous_iff`:
  open sets of, and continuous maps out of, the stable curves are tested on the charts; in
  particular `SymplecticGeometry.CurveChart.continuous_classify`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], §9.1, Definition 9.2.1 and §9.3.
* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], §§3–4.
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.NodalGluing
open scoped Manifold ContDiff

namespace SymplecticGeometry

/-- **A stable domain curve of arithmetic genus `g`.** The marked nodal curve `C` is a prestable
domain of genus `g` (`SymplecticGeometry.IsPrestableDomain`: finitely many components and flag
pairs, Hausdorff, compact and connected complex manifolds as components, a connected glued curve,
and arithmetic genus `g`), and every component `X i` satisfies `2 gᵢ - 2 + nᵢ > 0`, where `gᵢ` is
its genus `TauCeti.surfaceGenus` and `nᵢ` the number of its special points, its flag points and
marks. This is the stability of Deligne–Mumford and Knudsen, the stability
`TauCeti.DualGraph.IsStable` of the dual graph (`isStableDomainCurve_iff_isStable_dualGraph`).
The domain of a stable map need not be a stable curve. -/
def IsStableDomainCurve {n r : ℕ} (g : ℕ)
    (C : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin r)) : Prop :=
  IsPrestableDomain g C ∧
    ∀ i, 0 < 2 * (surfaceGenus (C.X i) : ℤ) - 2 + (C.marking.specialPoints i).ncard

section IsStableDomainCurve

variable {g n r : ℕ} {C : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin r)}

/-- A curve is a stable domain curve of genus `g` exactly when it is a prestable domain of genus
`g` whose components all satisfy `2 gᵢ - 2 + nᵢ > 0`. -/
theorem isStableDomainCurve_iff : IsStableDomainCurve g C ↔
    IsPrestableDomain g C ∧
      ∀ i, 0 < 2 * (surfaceGenus (C.X i) : ℤ) - 2 + (C.marking.specialPoints i).ncard :=
  Iff.rfl

/-- **Stability of a domain curve is stability of its dual graph**: a curve is a stable domain
curve of genus `g` exactly when it is a prestable domain of genus `g` whose dual graph, with the
component genera `TauCeti.surfaceGenus`, is stable, for any choice of the finiteness and
decidability instances. -/
theorem isStableDomainCurve_iff_isStable_dualGraph [Fintype C.ι] [DecidableEq C.ι]
    [Fintype C.Flag] [DecidableEq C.Flag] [∀ i, ConnectedSpace (C.X i)]
    [ConnectedSpace (GluedCurve C.data)] : IsStableDomainCurve g C ↔
      IsPrestableDomain g C ∧ (dualGraph (fun i ↦ surfaceGenus (C.X i)) C.marking).IsStable := by
  simp only [isStableDomainCurve_iff, isStable_dualGraph_iff, Marking.specialPoints_def]

/-- **Building a stable domain curve** from instances on its components and its glued curve, the
genus and the stability of its dual graph. -/
theorem IsStableDomainCurve.mk [Fintype C.ι] [DecidableEq C.ι] [Fintype C.Flag]
    [DecidableEq C.Flag] [∀ i, T2Space (C.X i)] [∀ i, IsManifold 𝓘(ℂ) ∞ (C.X i)]
    [∀ i, CompactSpace (C.X i)] [∀ i, ConnectedSpace (C.X i)]
    [ConnectedSpace (GluedCurve C.data)]
    (hg : (dualGraph (fun i ↦ surfaceGenus (C.X i)) C.marking).arithmeticGenus = g)
    (hs : (dualGraph (fun i ↦ surfaceGenus (C.X i)) C.marking).IsStable) :
    IsStableDomainCurve g C :=
  isStableDomainCurve_iff_isStable_dualGraph.mpr ⟨.mk hg, hs⟩

/-- A stable domain curve of genus `g` is a prestable domain of genus `g`. -/
theorem IsStableDomainCurve.isPrestableDomain (h : IsStableDomainCurve g C) :
    IsPrestableDomain g C :=
  (isStableDomainCurve_iff.mp h).1

/-- Every component of a stable domain curve satisfies `2 gᵢ - 2 + nᵢ > 0`. -/
theorem IsStableDomainCurve.two_mul_surfaceGenus_sub_two_add_ncard_pos
    (h : IsStableDomainCurve g C) (i : C.ι) :
    0 < 2 * (surfaceGenus (C.X i) : ℤ) - 2 + (C.marking.specialPoints i).ncard :=
  (isStableDomainCurve_iff.mp h).2 i

/-- The dual graph of a stable domain curve is stable. -/
theorem IsStableDomainCurve.isStable_dualGraph [Fintype C.ι] [DecidableEq C.ι] [Fintype C.Flag]
    [DecidableEq C.Flag] [∀ i, ConnectedSpace (C.X i)] [ConnectedSpace (GluedCurve C.data)]
    (h : IsStableDomainCurve g C) :
    (dualGraph (fun i ↦ surfaceGenus (C.X i)) C.marking).IsStable :=
  (isStableDomainCurve_iff_isStable_dualGraph.mp h).2

/-- A stable domain curve of genus `g` with `n` ordered and `r` auxiliary marks has
`2g + n + r > 2`: summing `2 gᵢ - 2 + nᵢ > 0` over the components gives `2g - 2 + n + r > 0`
(`TauCeti.DualGraph.IsStable.two_mul_arithmeticGenus_sub_two_add_card_pos`). -/
theorem IsStableDomainCurve.two_lt_two_mul_add_add (h : IsStableDomainCurve g C) :
    2 < 2 * g + n + r := by
  obtain ⟨_, _, _, _, -, -, -, _, _, hg⟩ := isPrestableDomain_iff.mp h.isPrestableDomain
  have := h.isStable_dualGraph.two_mul_arithmeticGenus_sub_two_add_card_pos
  simp [hg] at this
  omega

/-- **For curves of genus-zero components, stability is the finiteness of the ordered
automorphisms**: a prestable domain whose components all have genus `TauCeti.surfaceGenus` zero
is a stable domain curve exactly when it has finitely many automorphisms fixing every mark. Each
component is then biholomorphic to the Riemann sphere
(`TauCeti.RiemannSurface.surfaceGenus_eq_zero_iff_nonempty_diffeomorph_onePoint`), and this is
`TauCeti.NodalGluing.AuxiliaryAut.finite_ordered_iff_isStable_dualGraph`. -/
theorem IsPrestableDomain.isStableDomainCurve_iff_finite_ordered (h : IsPrestableDomain g C)
    (hg : ∀ i, surfaceGenus (C.X i) = 0) :
    IsStableDomainCurve g C ↔ Finite (AuxiliaryAut.ordered 𝓘(ℂ) ∞ C.marking) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, -⟩ := isPrestableDomain_iff.mp h
  have e i : C.X i ≃ₘ^∞⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ :=
    (RiemannSurface.surfaceGenus_eq_zero_iff_nonempty_diffeomorph_onePoint.mp (hg i)).some
  rw [isStableDomainCurve_iff_isStable_dualGraph,
    AuxiliaryAut.finite_ordered_iff_isStable_dualGraph (by simp) e, and_iff_right h]

namespace IsPrestableDomain

/-- **A prestable domain admitting no contraction step is stable**, in the stable range: if `D` is
a prestable domain of genus `g` with finitely many marks, `2 < 2g + #marks`, and `D` admits no
contraction step, then every component of `D` satisfies `2 gᵢ - 2 + nᵢ > 0`. Its dual graph
admits no stabilization step (`AuxiliaryMarkedCurve.exists_contractionStep_iff`), so it is
stable (`TauCeti.DualGraph.isStable_iff_forall_not_stabilizationStep`). -/
theorem two_mul_surfaceGenus_sub_two_add_ncard_pos_of_forall_not_contractionStep
    {N R : Type} [Finite N] [Finite R] {D : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ N R}
    (h : IsPrestableDomain g D) (hr : 2 < 2 * g + Nat.card (N ⊕ R))
    (hD : ∀ D', ¬ AuxiliaryMarkedCurve.ContractionStep D D') (i : D.ι) :
    0 < 2 * (surfaceGenus (D.X i) : ℤ) - 2 + (D.marking.specialPoints i).ncard := by
  obtain ⟨_, _, _, _, -, -, -, _, _, hg⟩ := isPrestableDomain_iff.mp h
  have := Fintype.ofFinite N
  have := Fintype.ofFinite R
  have hs : (dualGraph (fun i ↦ surfaceGenus (D.X i)) D.marking).IsStable := by
    refine (DualGraph.isStable_iff_forall_not_stabilizationStep _ ?_).mpr fun G hG ↦ ?_
    · rw [hg, ← Nat.card_eq_fintype_card]
      omega
    · obtain ⟨D', hD'⟩ := AuxiliaryMarkedCurve.exists_contractionStep_iff.mpr ⟨G, hG⟩
      exact hD D' hD'
  rw [isStable_dualGraph_iff] at hs
  simpa only [Marking.specialPoints_def] using hs i

/-- **A prestable domain admitting no contraction step is a stable domain curve**, in the stable
range `2 < 2g + n + r`. -/
theorem isStableDomainCurve_of_forall_not_contractionStep
    (h : IsPrestableDomain g C) (hr : 2 < 2 * g + n + r)
    (hC : ∀ C', ¬ AuxiliaryMarkedCurve.ContractionStep C C') : IsStableDomainCurve g C :=
  ⟨h, h.two_mul_surfaceGenus_sub_two_add_ncard_pos_of_forall_not_contractionStep
    (by simpa [add_assoc] using hr) hC⟩

/-- **The stabilized curve is stable.** Let `C` be a prestable domain of genus `g` with finitely
many distinguished marks `N`, with `2 < 2g + #N`. Forget its auxiliary marks and contract
genus-zero tails and bridges until no step applies: every component of the resulting curve `D`
satisfies `2 gᵢ - 2 + nᵢ > 0`. With `IsPrestableDomain.of_reflTransGen_contractionStep`, which
gives that `D` is a prestable domain of genus `g`, this says that `D` is stable. -/
theorem two_mul_surfaceGenus_sub_two_add_ncard_pos_of_reflTransGen_forgetAuxiliary
    {N R : Type} [Finite N] {C : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ N R}
    {R' : Type} [IsEmpty R'] {D : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ N R'}
    (h : IsPrestableDomain g C)
    (hr : 2 < 2 * g + Nat.card N)
    (hs : Relation.ReflTransGen AuxiliaryMarkedCurve.ContractionStep (C.forgetAuxiliary R') D)
    (hD : ∀ D', ¬ AuxiliaryMarkedCurve.ContractionStep D D') (i : D.ι) :
    0 < 2 * (surfaceGenus (D.X i) : ℤ) - 2 + (D.marking.specialPoints i).ncard :=
  two_mul_surfaceGenus_sub_two_add_ncard_pos_of_forall_not_contractionStep
    (h.forgetAuxiliary.of_reflTransGen_contractionStep hs) (by simpa using hr) hD i

end IsPrestableDomain

end IsStableDomainCurve

/-- The stable domain curves of genus `g` with `n` ordered and `r` auxiliary marks, as a full
subcategory of the groupoid `unorderedAuxiliaryIsomorphismGroupoid`. -/
abbrev StableDomainCurve (g n r : ℕ) : Type 1 :=
  (ObjectProperty.FullSubcategory
    (IsStableDomainCurve (n := n) (r := r) g : ObjectProperty
      (AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin r))))

/-- **The stable domain curves up to isomorphism.** The stable domain curves of arithmetic genus
`g` with `n` ordered and `r` auxiliary marks, modulo the isomorphisms of
`unorderedAuxiliaryIsomorphismGroupoid`, which fix the ordered marks and may permute the
auxiliary ones. As a set, this is `\bar M_{g,n+r} / S_r`, and `\bar M_{g,n}` for `r = 0`. -/
def curveModuli (g n r : ℕ) : Type 1 :=
  Quotient (isIsomorphicSetoid (StableDomainCurve g n r))

namespace curveModuli

variable {g n r : ℕ} {C C' : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin r)}

/-- The class of a stable domain curve in `curveModuli g n r`. -/
def mk (C : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin r))
    (hC : IsStableDomainCurve g C) : curveModuli g n r :=
  Quotient.mk _ ⟨C, hC⟩

/-- **Induction on the classes**: a property of the classes that holds for the class of every
stable domain curve holds for all of them. -/
@[elab_as_elim]
theorem ind {motive : curveModuli g n r → Prop} (h : ∀ C hC, motive (mk C hC))
    (x : curveModuli g n r) : motive x :=
  Quotient.ind (fun C ↦ h C.obj C.property) x

/-- Every class is the class of a stable domain curve. -/
theorem exists_mk_eq (x : curveModuli g n r) :
    ∃ C hC, mk (g := g) C hC = x :=
  ind (fun C hC ↦ ⟨C, hC, rfl⟩) x

/-- **The classes of two stable domain curves agree exactly when the curves are isomorphic** in
the groupoid `unorderedAuxiliaryIsomorphismGroupoid`. -/
theorem mk_eq_mk_iff {hC : IsStableDomainCurve g C} {hC' : IsStableDomainCurve g C'} :
    mk C hC = mk C' hC' ↔ IsIsomorphic C C' := by
  refine Quotient.eq.trans ⟨fun ⟨e⟩ ↦ ⟨(ObjectProperty.ι _).mapIso e⟩, fun ⟨e⟩ ↦ ?_⟩
  exact ⟨(ObjectProperty.fullyFaithfulι _).preimageIso e⟩

/-- **An arrow of the groupoid does not change the class**: an isomorphism of marked nodal curves
which fixes the ordered marks and permutes the auxiliary ones identifies their classes. -/
theorem mk_eq_mk_of_hom (hC : IsStableDomainCurve g C) (hC' : IsStableDomainCurve g C')
    (e : C ⟶ C') : mk C hC = mk C' hC' :=
  mk_eq_mk_iff.mpr ⟨asIso e⟩

end curveModuli

section Stabilization

/-! ### Stabilization -/

variable {g n r : ℕ}

/-- **The stabilization of a prestable domain is stable**: if `C` is a prestable domain of genus
`g` with `2 < 2g + n`, then its stabilization `C.stabilize (Fin 0)` is a stable domain curve of
genus `g`. -/
theorem IsPrestableDomain.isStableDomainCurve_stabilize
    {C : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin r)} [Finite C.ι]
    (h : IsPrestableDomain g C) (hr : 2 < 2 * g + n) :
    IsStableDomainCurve g (C.stabilize (Fin 0)) :=
  (h.stabilize (R' := Fin 0)).isStableDomainCurve_of_forall_not_contractionStep (by simpa using hr)
    (C.not_contractionStep_stabilize (Fin 0))

namespace curveModuli

/-- **Forgetting the auxiliary marks and stabilizing**, on classes: the class of a stable curve
with `r` auxiliary marks goes to the class of its stabilization `C.stabilize (Fin 0)`,
a stable curve without auxiliary marks when `2 < 2g + n`. It is well defined since isomorphic
curves have isomorphic stabilizations
(`IsPrestableDomain.nonempty_stabilize_hom_stabilize`). -/
def forgetStabilize (hr : 2 < 2 * g + n) : curveModuli g n r → curveModuli g n 0 :=
  Quotient.lift
    (fun C : StableDomainCurve g n r ↦
      haveI := C.property.isPrestableDomain.finite_ι
      mk (C.obj.stabilize (Fin 0)) (C.property.isPrestableDomain.isStableDomainCurve_stabilize hr))
    fun C C' ⟨e⟩ ↦ by
      have := C.property.isPrestableDomain.finite_ι
      have := C'.property.isPrestableDomain.finite_ι
      obtain ⟨f⟩ := C.property.isPrestableDomain.nonempty_stabilize_hom_stabilize (R' := Fin 0)
        C'.property.isPrestableDomain (by simpa using hr) ((ObjectProperty.ι _).map e.hom)
      exact mk_eq_mk_of_hom _ _ f

/-- **The class of a curve after forgetting its auxiliary marks and stabilizing** is the class of
its stabilization. -/
theorem forgetStabilize_mk (hr : 2 < 2 * g + n)
    {C : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin r)} (hC : IsStableDomainCurve g C)
    [Finite C.ι] :
    forgetStabilize hr (mk C hC) =
      mk (C.stabilize (Fin 0)) (hC.isPrestableDomain.isStableDomainCurve_stabilize hr) :=
  (rfl)

/-- **The class after forgetting the auxiliary marks and stabilizing, by any order of the
contractions**: if `D` is reached from the stable curve `C`, with its auxiliary marks forgotten,
by finitely many contraction steps, and admits no further step, then `forgetStabilize` sends the
class of `C` to the class of `D`. -/
theorem forgetStabilize_mk_eq_mk (hr : 2 < 2 * g + n)
    {C : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin r)} (hC : IsStableDomainCurve g C)
    {D : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin 0)} (hDs : IsStableDomainCurve g D)
    (hD : Relation.ReflTransGen AuxiliaryMarkedCurve.ContractionStep (C.forgetAuxiliary (Fin 0)) D)
    (hD' : ∀ D', ¬ AuxiliaryMarkedCurve.ContractionStep D D') :
    forgetStabilize hr (mk C hC) = mk D hDs := by
  have := hC.isPrestableDomain.finite_ι
  obtain ⟨f⟩ := hC.isPrestableDomain.nonempty_hom_stabilize (by simpa using hr) hD hD'
  rw [forgetStabilize_mk]
  exact (mk_eq_mk_of_hom _ _ f).symm

end curveModuli

end Stabilization

section NodeModel

variable {B : Type*}

/-- **The local model of a smoothed node** over a set `V` of a base `B`, with smoothing
parameter `t : B → ℂ`: the points `(b, z, w)` of `B × ℂ × ℂ` with `b ∈ V`, `‖z‖ < 1`, `‖w‖ < 1`
and `z w = t b`. For `b ∈ V`, its fibre over `b` is the annulus `‖t b‖ < ‖z‖ < 1` (with
`w = t b / z`) when `0 < ‖t b‖ < 1`, two discs meeting in the node `(b, 0, 0)` when `t b = 0`,
and empty when `‖t b‖ ≥ 1`. -/
def nodeModel (V : Set B) (t : B → ℂ) : Set (B × ℂ × ℂ) :=
  {p | p.1 ∈ V ∧ ‖p.2.1‖ < 1 ∧ ‖p.2.2‖ < 1 ∧ p.2.1 * p.2.2 = t p.1}

/-- A point `(b, z, w)` lies in `nodeModel V t` if and only if `b ∈ V`, `‖z‖ < 1`, `‖w‖ < 1`
and `z w = t b`. -/
@[simp]
theorem mem_nodeModel_iff {V : Set B} {t : B → ℂ} {p : B × ℂ × ℂ} :
    p ∈ nodeModel V t ↔ p.1 ∈ V ∧ ‖p.2.1‖ < 1 ∧ ‖p.2.2‖ < 1 ∧ p.2.1 * p.2.2 = t p.1 :=
  Iff.rfl

end NodeModel

section NodalCurveFamily

open Bundle Manifold
open scoped TauCeti.ComplexManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]

variable (I B) in
/-- **A family of nodal curves over a manifold `B`**, with total space `X` and smooth locus `Y`.

The projection `proj : X → B` is proper and surjective. The smooth locus is a real manifold `Y`
modelled on `I.prod 𝓘(ℝ, ℂ)`, so of dimension `dim B + 2`, with an open embedding
`incl : Y → X`; the nodes are the points of `X` off its image (`NodalCurveFamily.nodes`, a
closed set). Each fibre has finitely many nodes, and its smooth points are dense in it. On `Y` the
projection is a smooth submersion, so the vertical tangent spaces, the kernels of its
differential, have real dimension two (`NodalCurveFamily.finrank_verticalSpace`): they are the
tangent spaces of the fibres.

The complex structure of the fibres is `verticalStructure`, a complex structure on each vertical
tangent space. It varies smoothly in the following sense: near each point of `Y` it is the
restriction to the vertical tangent spaces of an endomorphism field of the tangent bundle of `Y`
that is smooth there. Only these restrictions are data, so a family is determined by its
projection, its inclusion and its fibre structures. In the product `B × V`, Tau Ceti's block
structures (`TauCeti.ComplexStructureFamily.fiberBlock`) restrict in this way to their vertical
block.

At each node the family has the local model of a smoothed node (`exists_nodeChart`): a
neighbourhood of the node is homeomorphic over an open set `V` of `B` to `nodeModel V t`,
`zw = t b`, for a smooth `t`, by a map whose coordinates `z` and `w` are smooth on the smooth locus
and holomorphic on the fibres. This ties each fibre near its nodes to the nearby fibres, as in the
universal curve over the Deligne–Mumford space.

Hausdorffness and compactness of `X` are not fields; statements that need them take instance
arguments. -/
structure NodalCurveFamily (X : Type*) [TopologicalSpace X] (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (ModelProd H ℂ) Y] [IsManifold (I.prod 𝓘(ℝ, ℂ)) ∞ Y] where
  /-- The projection of the total space onto the base. -/
  proj : X → B
  /-- The projection is proper, so in particular continuous, with compact fibres. -/
  isProperMap_proj : IsProperMap proj
  /-- Every fibre is nonempty. -/
  surjective_proj : Function.Surjective proj
  /-- The inclusion of the smooth locus into the total space. -/
  incl : Y → X
  /-- The smooth locus is an open subset of the total space, with the subspace topology. -/
  isOpenEmbedding_incl : Topology.IsOpenEmbedding incl
  /-- Each fibre has finitely many nodes. -/
  finite_compl_range_inter_preimage : ∀ b, ((Set.range incl)ᶜ ∩ proj ⁻¹' {b}).Finite
  /-- The smooth points of each fibre are dense in it. -/
  preimage_subset_closure : ∀ b, proj ⁻¹' {b} ⊆ closure (Set.range incl ∩ proj ⁻¹' {b})
  /-- Off the nodes, the projection is a smooth submersion. -/
  isSubmersion_proj_comp_incl : IsSubmersion (I.prod 𝓘(ℝ, ℂ)) I ∞ (proj ∘ incl)
  /-- The complex structure of the fibres, on the vertical tangent spaces. -/
  verticalStructure : ∀ y : Y,
    AlmostComplexStructure (mfderiv (I.prod 𝓘(ℝ, ℂ)) I (proj ∘ incl) y).ker
  /-- The fibre structures vary smoothly: near each point of the smooth locus they are the
  restrictions of an endomorphism field of the tangent bundle which is smooth there. -/
  exists_contMDiffOn_restrict : ∀ y₀ : Y, ∃ U ∈ nhds y₀,
    ∃ J : ∀ y : Y, TangentSpace (I.prod 𝓘(ℝ, ℂ)) y →L[ℝ] TangentSpace (I.prod 𝓘(ℝ, ℂ)) y,
      ContMDiffOn (I.prod 𝓘(ℝ, ℂ)) ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, (E × ℂ) →L[ℝ] (E × ℂ))) ∞
        (fun y ↦ TotalSpace.mk' ((E × ℂ) →L[ℝ] (E × ℂ))
          (E := fun y : Y ↦ TangentSpace (I.prod 𝓘(ℝ, ℂ)) y →L[ℝ] TangentSpace (I.prod 𝓘(ℝ, ℂ)) y)
          y (J y)) U ∧
      ∀ y ∈ U, ∀ v : (mfderiv (I.prod 𝓘(ℝ, ℂ)) I (proj ∘ incl) y).ker,
        J y v = verticalStructure y v
  /-- Each node `x` has the local model of a smoothed node: a map `φ` over the base, from an open
  neighbourhood `U` of `x` onto `nodeModel V t` for an open set `V` and a smooth `t`, which is
  a homeomorphism there, sends `x` to `(proj x, 0, 0)` and exactly the nodes in `U` to points
  with `z = w = 0`, and whose coordinates `(z, w)` are smooth on the smooth locus and
  holomorphic on its fibres. -/
  exists_nodeChart : ∀ x, x ∉ Set.range incl → ∃ (U : Set X) (V : Set B) (t : B → ℂ)
      (φ : X → B × ℂ × ℂ), IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ ContMDiffOn I 𝓘(ℝ, ℂ) ∞ t V ∧
      Topology.IsEmbedding (U.domRestrict φ) ∧ φ '' U = nodeModel V t ∧
      (∀ x' ∈ U, (φ x').1 = proj x') ∧ φ x = (proj x, 0, 0) ∧
      (∀ x' ∈ U, x' ∉ Set.range incl ↔ (φ x').2 = 0) ∧
      ContMDiffOn (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞ (fun y ↦ (φ (incl y)).2) (incl ⁻¹' U) ∧
      ∀ y ∈ incl ⁻¹' U, TauCeti.IsComplexLinear (verticalStructure y).toLinearMap
        (DistribSMul.toLinearMap ℝ (ℂ × ℂ) Complex.I)
        ((mfderiv (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) (fun y ↦ (φ (incl y)).2) y).toLinearMap ∘ₗ
          (mfderiv (I.prod 𝓘(ℝ, ℂ)) I (proj ∘ incl) y).ker.subtype)

namespace NodalCurveFamily

variable {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (ModelProd H ℂ) Y] [IsManifold (I.prod 𝓘(ℝ, ℂ)) ∞ Y]
  (F : NodalCurveFamily I B X Y)

/-- The fibre of the family over a point `b` of the base. -/
def fibre (b : B) : Set X :=
  F.proj ⁻¹' {b}

theorem fibre_def (b : B) : F.fibre b = F.proj ⁻¹' {b} :=
  (rfl)

@[simp]
theorem mem_fibre_iff {b : B} {x : X} : x ∈ F.fibre b ↔ F.proj x = b :=
  Iff.rfl

/-- A point of the fibre over `b` projects to `b`. -/
@[simp]
theorem proj_coe_fibre {b : B} (x : F.fibre b) : F.proj x = b :=
  x.property

/-- The fibres of the family are compact. -/
theorem isCompact_fibre (b : B) : IsCompact (F.fibre b) :=
  F.isProperMap_proj.isCompact_preimage isCompact_singleton

/-- The fibres of the family are nonempty. -/
theorem nonempty_fibre (b : B) : (F.fibre b).Nonempty :=
  F.surjective_proj b

/-- The projection is continuous. -/
theorem continuous_proj : Continuous F.proj :=
  F.isProperMap_proj.continuous

/-- The smooth locus of the family, the image of `F.incl` in the total space. -/
def smoothLocus : Set X :=
  Set.range F.incl

theorem smoothLocus_def : F.smoothLocus = Set.range F.incl :=
  (rfl)

theorem mem_smoothLocus_iff {x : X} : x ∈ F.smoothLocus ↔ ∃ y, F.incl y = x :=
  Iff.rfl

/-- The smooth locus is open. -/
theorem isOpen_smoothLocus : IsOpen F.smoothLocus :=
  F.isOpenEmbedding_incl.isOpen_range

/-- The nodes of the family: the points of the total space off the smooth locus. -/
def nodes : Set X :=
  F.smoothLocusᶜ

theorem nodes_def : F.nodes = F.smoothLocusᶜ :=
  (rfl)

theorem mem_nodes_iff {x : X} : x ∈ F.nodes ↔ ∀ y, F.incl y ≠ x := by
  simp [nodes_def, smoothLocus_def]

/-- The set of nodes is closed. -/
theorem isClosed_nodes : IsClosed F.nodes :=
  F.isOpen_smoothLocus.isClosed_compl

/-- Each fibre has finitely many nodes. -/
theorem finite_nodes_inter_fibre (b : B) : (F.nodes ∩ F.fibre b).Finite := by
  rw [nodes_def, smoothLocus_def, fibre_def]
  exact F.finite_compl_range_inter_preimage b

/-- The smooth points of each fibre are dense in it. -/
theorem fibre_subset_closure_smoothLocus_inter (b : B) :
    F.fibre b ⊆ closure (F.smoothLocus ∩ F.fibre b) := by
  rw [smoothLocus_def, fibre_def]
  exact F.preimage_subset_closure b

/-- The vertical tangent space at a point `y` of the smooth locus: the kernel of the differential
of the projection. It is the tangent space at `y` of the fibre through `y`, and the space on which
`F.verticalStructure y` acts; it is reducible, so that the two types agree. -/
abbrev verticalSpace (y : Y) : Submodule ℝ (TangentSpace (I.prod 𝓘(ℝ, ℂ)) y) :=
  (mfderiv (I.prod 𝓘(ℝ, ℂ)) I (F.proj ∘ F.incl) y).ker

theorem verticalSpace_def (y : Y) :
    F.verticalSpace y = (mfderiv (I.prod 𝓘(ℝ, ℂ)) I (F.proj ∘ F.incl) y).ker :=
  (rfl)

theorem mem_verticalSpace_iff {y : Y} {v : TangentSpace (I.prod 𝓘(ℝ, ℂ)) y} :
    v ∈ F.verticalSpace y ↔ mfderiv (I.prod 𝓘(ℝ, ℂ)) I (F.proj ∘ F.incl) y v = 0 :=
  LinearMap.mem_ker

/-- The vertical tangent spaces have real dimension two: they are the kernels of the differential
of a submersion from a manifold of dimension `dim B + 2` to `B`. -/
theorem finrank_verticalSpace [FiniteDimensional ℝ E] (y : Y) :
    Module.finrank ℝ (F.verticalSpace y) = 2 := by
  have := (F.isSubmersion_proj_comp_incl.isContMDiffDistribution_ker_mfderiv
    (m := 0) (by simp)).finrank_eq y
  rw [Module.finrank_prod, Complex.finrank_real_complex, Nat.add_sub_cancel_left] at this
  exact this

/-- The relative antilinear forms at a point `y` of the smooth locus, with values in a real vector
space `W` with an endomorphism `J'` (a complex structure, in the cases of interest): the real
linear maps from the vertical tangent space at `y` to `W` which are antilinear for the complex
structure of the fibre and `J'`. They form a real vector space. -/
def antilinearForms (y : Y) {W : Type*} [AddCommGroup W] [Module ℝ W] (J' : W →ₗ[ℝ] W) :
    Submodule ℝ (F.verticalSpace y →ₗ[ℝ] W) :=
  complexAntilinearMaps (F.verticalStructure y).toLinearMap J'

theorem antilinearForms_def (y : Y) {W : Type*} [AddCommGroup W] [Module ℝ W] (J' : W →ₗ[ℝ] W) :
    F.antilinearForms y J' = complexAntilinearMaps (F.verticalStructure y).toLinearMap J' :=
  (rfl)

@[simp]
theorem mem_antilinearForms_iff {y : Y} {W : Type*} [AddCommGroup W] [Module ℝ W]
    {J' : W →ₗ[ℝ] W} {L : F.verticalSpace y →ₗ[ℝ] W} :
    L ∈ F.antilinearForms y J' ↔ ∀ v, L (F.verticalStructure y v) = -J' (L v) := by
  rw [antilinearForms_def, mem_complexAntilinearMaps]
  exact ⟨fun h v ↦ h.apply v, isComplexAntilinear_of_apply⟩

section RelativeForms

open scoped Topology

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  (I' : ModelWithCorners ℝ E' H') (M : Type*) [TopologicalSpace M] [ChartedSpace H' M]

/-- The relative forms of the family with values in the tangent bundle of a manifold `M`: the
families of real linear maps from the vertical tangent space at `y` to `T_x M`, for `(y, x)` in
`Y × M`. -/
abbrev RelativeForms : Type _ :=
  ∀ q : Y × M, F.verticalSpace q.1 →ₗ[ℝ] TangentSpace I' q.2

/-- **The relative forms vanishing near a set `S`** of the total space: those for which some
neighbourhood of `S` in the total space has the property that the form is zero at `(y, x)`, for
every `x`, whenever `F.incl y` lies in it.
Equivalently, the closure in the total space of the image of their support does not meet `S`. -/
def relativeFormsVanishingNear (S : Set X) : Submodule ℝ (F.RelativeForms I' M) where
  carrier := {η | ∀ᶠ x in 𝓝ˢ S, ∀ q : Y × M, F.incl q.1 = x → η q = 0}
  zero_mem' := by
    rw [Set.mem_ofPred_eq]
    exact .of_forall fun _ _ _ ↦ rfl
  add_mem' {η η'} hη hη' := by
    rw [Set.mem_ofPred_eq] at *
    exact (hη.and hη').mono fun x h q hq ↦ by simp [h.1 q hq, h.2 q hq]
  smul_mem' a {η} hη := by
    rw [Set.mem_ofPred_eq] at *
    exact hη.mono fun x h q hq ↦ by simp [h q hq]

variable {F I' M} in
theorem mem_relativeFormsVanishingNear_iff {S : Set X} {η : F.RelativeForms I' M} :
    η ∈ F.relativeFormsVanishingNear I' M S ↔
      ∀ᶠ x in 𝓝ˢ S, ∀ q : Y × M, F.incl q.1 = x → η q = 0 := by
  rw [← SetLike.mem_coe]
  exact Set.mem_ofPred_eq.to_iff

/-- A form vanishing near a set vanishes near every subset of it. -/
theorem relativeFormsVanishingNear_anti {S T : Set X} (h : S ⊆ T) :
    F.relativeFormsVanishingNear I' M T ≤ F.relativeFormsVanishingNear I' M S :=
  fun _ hη ↦ mem_relativeFormsVanishingNear_iff.mpr <|
    (mem_relativeFormsVanishingNear_iff.mp hη).filter_mono (nhdsSet_mono h)

variable [IsManifold I' ∞ M]

/-- **The smooth relative forms** with values in `TM`: the relative forms which near each point
of `Y × M` are the restrictions to the vertical tangent spaces of a smooth section of
`Hom(TY, TM)` over `Y × M`, a Tau Ceti `TauCeti.DomainDependentHomSection`. -/
def smoothRelativeForms : Submodule ℝ (F.RelativeForms I' M) where
  carrier := {η | ∀ q₀, ∃ A : DomainDependentHomSection I' M (I.prod 𝓘(ℝ, ℂ)) Y ⊤,
    ∀ᶠ q in 𝓝 q₀, ∀ v, η q v = A.tangentHom q v}
  zero_mem' q₀ := ⟨0, .of_forall fun q v ↦ by simp⟩
  add_mem' {η η'} hη hη' q₀ := by
    obtain ⟨A, hA⟩ := hη q₀
    obtain ⟨A', hA'⟩ := hη' q₀
    exact ⟨A + A', (hA.and hA').mono fun q h v ↦ by
      rw [Pi.add_apply, LinearMap.add_apply, h.1 v, h.2 v]
      simp⟩
  smul_mem' a {η} hη q₀ := by
    obtain ⟨A, hA⟩ := hη q₀
    exact ⟨a • A, hA.mono fun q h v ↦ by
      rw [Pi.smul_apply, LinearMap.smul_apply, h v]
      simp⟩

variable {F I' M} in
theorem mem_smoothRelativeForms_iff {η : F.RelativeForms I' M} :
    η ∈ F.smoothRelativeForms I' M ↔
      ∀ q₀, ∃ A : DomainDependentHomSection I' M (I.prod 𝓘(ℝ, ℂ)) Y ⊤,
        ∀ᶠ q in 𝓝 q₀, ∀ v, η q v = A.tangentHom q v :=
  Iff.rfl

/-- The restriction of a smooth section of `Hom(TY, TM)` over `Y × M` to the vertical tangent
spaces is a smooth relative form. -/
theorem restrict_mem_smoothRelativeForms
    (A : DomainDependentHomSection I' M (I.prod 𝓘(ℝ, ℂ)) Y ⊤) :
    (fun q ↦ (A.tangentHom q).toLinearMap.comp (F.verticalSpace q.1).subtype) ∈
      F.smoothRelativeForms I' M :=
  fun _ ↦ ⟨A, .of_forall fun _ _ ↦ rfl⟩

end RelativeForms

end NodalCurveFamily

section Trivial

variable [IsManifold I ∞ B] [FiniteDimensional ℝ E]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]

/-- The endomorphism field of `B × S` which is zero on the tangent vectors of `B` and the
complex structure of `S` on those of `S`. -/
private abbrev trivialEndomorphism :=
  (0 : ContMDiffSection I (E →L[ℝ] E) ∞
    (fun x : B ↦ TangentSpace I x →L[ℝ] TangentSpace I x)).tangentProdMap
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ S).toEndomorphism

/-- The field `trivialEndomorphism` is zero on the component in `B` of a tangent vector and
multiplication by `i` on its component in `S`. -/
private theorem trivialEndomorphism_apply (p : B × S) (v : TangentSpace (I.prod 𝓘(ℝ, ℂ)) p) :
    trivialEndomorphism (I := I) (B := B) (S := S) p v = ((0 : E), Complex.I • (v : E × ℂ).2) := by
  rw [ContMDiffSection.tangentProdMap_apply]
  -- The first component of `ContinuousLinearMap.prodMap 0 _` vanishes by definition.
  refine Prod.ext (rfl) ?_
  exact SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold_apply (M := S) p.2 _

/-- The complex structure of `S` on the vertical tangent spaces of `B × S → B`. -/
private def trivialVerticalStructure (p : B × S) :
    AlmostComplexStructure (mfderiv (I.prod 𝓘(ℝ, ℂ)) I Prod.fst p).ker where
  toLinearMap := (trivialEndomorphism (I := I) p).toLinearMap.restrict fun v _ ↦ by
    rw [mem_ker_mfderiv_fst_iff, ContinuousLinearMap.coe_coe, trivialEndomorphism_apply]
  square_neg := by
    ext ⟨v, hv⟩
    have h := mem_ker_mfderiv_fst_iff.1 hv
    simp only [LinearMap.comp_apply, LinearMap.restrict_apply, LinearMap.neg_apply,
      LinearMap.id_apply, NegMemClass.coe_neg, ContinuousLinearMap.coe_coe,
      trivialEndomorphism_apply]
    refine (trivialEndomorphism_apply (I := I) p _).trans ?_
    -- The negation of the tangent space of `B × S` is that of `E × ℂ` by definition only.
    refine Prod.ext ?_ ?_
    · change (0 : E) = -v.1
      rw [h]
      exact neg_zero.symm
    · change Complex.I • Complex.I • v.2 = -v.2
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]

/-- The complex structure `trivialVerticalStructure` is the restriction of
`trivialEndomorphism`. -/
private theorem trivialVerticalStructure_apply (p : B × S)
    (v : (mfderiv (I.prod 𝓘(ℝ, ℂ)) I Prod.fst p).ker) :
    (trivialVerticalStructure p v : TangentSpace (I.prod 𝓘(ℝ, ℂ)) p) =
      trivialEndomorphism (I := I) p v :=
  (rfl)

variable (I B S) in
/-- **The trivial family** `B × S → B` of a compact Riemann surface `S` over a manifold `B`: it has
no nodes, and the complex structure of every fibre is that of `S`. -/
def NodalCurveFamily.trivial [CompactSpace S] [Nonempty S] :
    NodalCurveFamily I B (B × S) (B × S) where
  proj := Prod.fst
  isProperMap_proj := isProperMap_fst_of_compactSpace
  surjective_proj := Prod.fst_surjective
  incl := id
  isOpenEmbedding_incl := .id
  finite_compl_range_inter_preimage b := by simp
  preimage_subset_closure b := by simpa using subset_closure
  isSubmersion_proj_comp_incl := isSubmersion_fst
  verticalStructure := trivialVerticalStructure
  exists_contMDiffOn_restrict _ := ⟨Set.univ, Filter.univ_mem, trivialEndomorphism,
    (trivialEndomorphism (I := I) (B := B) (S := S)).contMDiff.contMDiffOn,
    fun p _ v ↦ (trivialVerticalStructure_apply p v).symm⟩
  exists_nodeChart x hx := (hx ⟨x, rfl⟩).elim

variable [CompactSpace S] [Nonempty S]

@[simp]
theorem NodalCurveFamily.trivial_proj : (NodalCurveFamily.trivial I B S).proj = Prod.fst :=
  (rfl)

@[simp]
theorem NodalCurveFamily.trivial_incl : (NodalCurveFamily.trivial I B S).incl = id :=
  (rfl)

/-- The vertical tangent vectors of the trivial family are those with zero component in `B`. -/
theorem NodalCurveFamily.mem_trivial_verticalSpace_iff {p : B × S}
    {v : TangentSpace (I.prod 𝓘(ℝ, ℂ)) p} :
    v ∈ (NodalCurveFamily.trivial I B S).verticalSpace p ↔ (v : E × ℂ).1 = 0 :=
  mem_ker_mfderiv_fst_iff

/-- The complex structure of the fibres of the trivial family is that of `S`: on a vertical
tangent vector it is multiplication by `i` on the component in `S`. -/
theorem NodalCurveFamily.trivial_verticalStructure_apply (p : B × S)
    (v : (NodalCurveFamily.trivial I B S).verticalSpace p) :
    ((NodalCurveFamily.trivial I B S).verticalStructure p v :
        TangentSpace (I.prod 𝓘(ℝ, ℂ)) p) =
      ((0 : E), Complex.I • ((v : TangentSpace (I.prod 𝓘(ℝ, ℂ)) p) : E × ℂ).2) :=
  (trivialVerticalStructure_apply p v).trans (trivialEndomorphism_apply (I := I) p _)

/-- The trivial family has every point smooth. -/
@[simp]
theorem NodalCurveFamily.trivial_smoothLocus :
    (NodalCurveFamily.trivial I B S).smoothLocus = Set.univ := by
  rw [NodalCurveFamily.smoothLocus_def, NodalCurveFamily.trivial_incl, Set.range_id]

/-- The trivial family has no nodes. -/
@[simp]
theorem NodalCurveFamily.trivial_nodes : (NodalCurveFamily.trivial I B S).nodes = ∅ := by
  rw [NodalCurveFamily.nodes_def, NodalCurveFamily.trivial_smoothLocus, Set.compl_univ]

end Trivial

end NodalCurveFamily

section CurveChart

/-- The real dimension `6g - 6 + 2(n + r)` of the base of a chart of curves of genus `g` with
`n + r` marks, the real dimension of `\bar M_{g,n+r}`. Its truncation at zero only matters for
`2g + n + r ≤ 2`, where classically no curve is stable. -/
abbrev curveChartDim (g n r : ℕ) : ℕ :=
  6 * g + 2 * (n + r) - 6

/-- The model space `ℝ^(6g - 6 + 2(n + r))` of the base of a chart of curves. -/
abbrev CurveChartModel (g n r : ℕ) : Type :=
  EuclideanSpace ℝ (Fin (curveChartDim g n r))

/-- **A chart of stable curves** of genus `g` with `n` ordered and `r` auxiliary marks: Pardon's
family of stable curves over a manifold with the action of a finite group ([Pardon2016],
Definition 9.2.1, item 4, and §9.1). Pardon asks for an orbifold chart of `\bar M_{g,n+r} / S_r`
with the pullback of the universal curve. Here the family over `B` is given directly, and the
structure does not ask that the classifying map be open or induce a homeomorphism from the
quotient of `B` onto its image.

* The base `B` is a manifold of real dimension `6g - 6 + 2(n + r)` with a smooth action of a
  finite group `Γ`.
* `family` is a family of nodal curves over `B` (`SymplecticGeometry.NodalCurveFamily`), with a
  Hausdorff total space `X` and smooth locus `Y`.
* Over each `b` there is a stable curve `fibre b` of genus `g` and a homeomorphism
  `fibreHomeomorph b` from its glued curve onto the fibre of the family over `b`, matching the
  nodes. Off the flag points, the quotient map of the normalization followed by this
  homeomorphism factors through the smooth locus by a map that is real differentiable there
  (`exists_normalizationLift`), with a differential that is complex linear for the complex
  structure of the fibre. So the complex structure of `fibre b` is the one its fibre gets from
  the total space.
* The marks are smooth sections `markSection k` of the smooth locus over `B`, whose values at `b`
  are the images of the marks of `fibre b`.
* The action of `Γ` lifts to a continuous action on the total space, covers the action on `B`, is
  smooth on the smooth locus, and acts on fibres by the arrows
  `fibreIso γ b : fibre b ⟶ fibre (γ • b)` of the groupoid of curves with unordered auxiliary
  marks.
* Two fibres are isomorphic exactly when their points lie in one orbit, and the arrows induced by
  the stabilizer of `b` are exactly the automorphisms of `fibre b`, all of
  `TauCeti.NodalGluing.AuxiliaryAut`, which may permute the auxiliary marks. The action need not
  be effective.

The relative antilinear forms of the family are
`SymplecticGeometry.NodalCurveFamily.antilinearForms` on the smooth locus. The curves `fibre b`
are data rather than derived from the family: `classify` only uses their isomorphism classes. -/
structure CurveChart (g n r : ℕ) where
  /-- The finite group acting on the base. -/
  Γ : Type
  [group : Group Γ]
  [finite : Finite Γ]
  /-- The base of the chart. -/
  B : Type
  [topologicalSpaceB : TopologicalSpace B]
  [chartedSpaceB : ChartedSpace (CurveChartModel g n r) B]
  [isManifoldB : IsManifold 𝓘(ℝ, CurveChartModel g n r) ∞ B]
  [mulActionB : MulAction Γ B]
  /-- Every element of `Γ` acts smoothly on the base. -/
  contMDiff_smul : ∀ γ : Γ,
    ContMDiff 𝓘(ℝ, CurveChartModel g n r) 𝓘(ℝ, CurveChartModel g n r) ∞ (γ • · : B → B)
  /-- The total space of the family. -/
  X : Type
  [topologicalSpaceX : TopologicalSpace X]
  [t2SpaceX : T2Space X]
  /-- The smooth locus of the family. -/
  Y : Type
  [topologicalSpaceY : TopologicalSpace Y]
  [chartedSpaceY : ChartedSpace (ModelProd (CurveChartModel g n r) ℂ) Y]
  [isManifoldY : IsManifold (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) ∞ Y]
  /-- The family of nodal curves over the base. -/
  family : NodalCurveFamily 𝓘(ℝ, CurveChartModel g n r) B X Y
  /-- The curve over a point of the base. -/
  fibre : B → AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin r)
  /-- The curve over each point is stable of genus `g`. -/
  isStableDomainCurve_fibre : ∀ b, IsStableDomainCurve g (fibre b)
  /-- The glued curve of `fibre b` is the fibre of the family over `b`. -/
  fibreHomeomorph : ∀ b, GluedCurve (fibre b).data ≃ₜ family.fibre b
  /-- The homeomorphism matches the nodes of the glued curve with those of the family. -/
  fibreHomeomorph_mem_nodes_iff : ∀ b z,
    ((fibreHomeomorph b z : X) ∈ family.nodes ↔ z ∈ nodeSet (fibre b).data)
  /-- Off the flag points, the quotient map of the normalization of `fibre b` followed by
  `fibreHomeomorph b` factors through the smooth locus by a map `f` that is real differentiable
  there, whose differential takes vertical values and, as a map to the vertical tangent space,
  is complex linear (`TauCeti.IsComplexLinear`), from multiplication by `i` on the
  normalization to the complex structure of the fibre. Verticality also follows from the other
  conditions, since `f` stays in one fibre. Only the existence of `f` is asked: off the flag
  points it is determined, since `family.incl` is injective. -/
  exists_normalizationLift : ∀ b, ∃ f : (Σ i, (fibre b).X i) → Y,
    ∀ z ∉ flagPointSet (fibre b).data,
      family.incl (f z) = fibreHomeomorph b (Quotient.mk _ z) ∧
      MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) f z ∧
      ∃ hv : ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) f z v ∈
          family.verticalSpace (f z),
        TauCeti.IsComplexLinear (DistribSMul.toLinearMap ℝ ℂ Complex.I)
          (family.verticalStructure (f z)).toLinearMap
          (LinearMap.codRestrict _
            (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) f z :
              TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] _) hv)
  /-- The marks, as sections of the smooth locus over the base. -/
  markSection : Fin n ⊕ Fin r → B → Y
  /-- The marks are smooth. -/
  contMDiff_markSection : ∀ k,
    ContMDiff 𝓘(ℝ, CurveChartModel g n r) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) ∞
      (markSection k)
  /-- The value of a mark at `b` is the image of the corresponding mark of `fibre b`. -/
  incl_markSection : ∀ k b,
    family.incl (markSection k b) = fibreHomeomorph b (Quotient.mk _ ((fibre b).marking.point k))
  /-- The lift of the action to the total space. -/
  [mulActionX : MulAction Γ X]
  [continuousConstSMulX : ContinuousConstSMul Γ X]
  /-- The lifted action covers the action on the base. -/
  proj_smul : ∀ (γ : Γ) (x : X), family.proj (γ • x) = γ • family.proj x
  /-- Every element of `Γ` maps the smooth locus to itself, smoothly. -/
  exists_contMDiff_smul_incl : ∀ γ : Γ, ∃ f : Y → Y,
    ContMDiff (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) ∞ f ∧
    ∀ y, family.incl (f y) = γ • family.incl y
  /-- The isomorphism of fibres given by an element of `Γ`. -/
  fibreIso : ∀ (γ : Γ) (b : B), fibre b ⟶ fibre (γ • b)
  /-- The lifted action acts on the fibres by the isomorphisms `fibreIso`. -/
  smul_fibreHomeomorph : ∀ γ b z, γ • (fibreHomeomorph b z : X) =
    fibreHomeomorph (γ • b) ((fibreIso γ b).toIso.gluedCurveHomeomorph z)
  /-- Two fibres are isomorphic exactly when their points lie in one orbit. -/
  isIsomorphic_fibre_iff : ∀ b b', IsIsomorphic (fibre b) (fibre b') ↔ ∃ γ : Γ, γ • b = b'
  /-- The automorphisms of `fibre b` induced by the stabilizer of `b` are all of them, each
  once. -/
  bijective_fibreIso : ∀ b, Function.Bijective fun γ : MulAction.stabilizer Γ b ↦
    (fibreIso γ b ≫ eqToHom (congrArg fibre (MulAction.mem_stabilizer_iff.mp γ.property)) :
      AuxiliaryAut 𝓘(ℂ) ∞ (fibre b).marking)

namespace CurveChart

attribute [instance] group finite topologicalSpaceB chartedSpaceB isManifoldB mulActionB
  topologicalSpaceX t2SpaceX topologicalSpaceY chartedSpaceY isManifoldY mulActionX
  continuousConstSMulX

variable {g n r : ℕ} (c : CurveChart g n r)

/-- The curve of a chart over a point has finitely many components: it is a prestable domain
(`CurveChart.isStableDomainCurve_fibre`). -/
instance finite_ι_fibre (b : c.B) : Finite (c.fibre b).ι :=
  (c.isStableDomainCurve_fibre b).isPrestableDomain.finite_ι

/-- The curve of a chart over a point has finitely many flag pairs: it is a prestable domain
(`CurveChart.isStableDomainCurve_fibre`). -/
instance finite_flag_fibre (b : c.B) : Finite (c.fibre b).Flag :=
  (c.isStableDomainCurve_fibre b).isPrestableDomain.finite_flag

/-- The components of the normalization of a curve of a chart are Hausdorff: the curve is a
prestable domain (`CurveChart.isStableDomainCurve_fibre`). -/
instance t2Space_fibre (b : c.B) (i : (c.fibre b).ι) : T2Space ((c.fibre b).X i) :=
  (c.isStableDomainCurve_fibre b).isPrestableDomain.t2Space i

/-- The components of the normalization of a curve of a chart are compact: the curve is a
prestable domain (`CurveChart.isStableDomainCurve_fibre`). -/
instance compactSpace_fibre (b : c.B) (i : (c.fibre b).ι) : CompactSpace ((c.fibre b).X i) :=
  (c.isStableDomainCurve_fibre b).isPrestableDomain.compactSpace i

/-- **The components of the normalization of a curve of a chart are smooth complex
manifolds**: each is a complex curve (`CurveChart.isStableDomainCurve_fibre`). -/
instance isManifold_fibre (b : c.B) (i : (c.fibre b).ι) :
    IsManifold 𝓘(ℂ) ∞ ((c.fibre b).X i) :=
  (c.isStableDomainCurve_fibre b).isPrestableDomain.isManifold i

/-- **The components of the normalization of a curve of a chart are real manifolds**, of every
class `m`: each is a complex curve (`CurveChart.isStableDomainCurve_fibre`), hence a smooth real
surface, with the same charts. -/
instance isManifold_real_fibre (b : c.B) (i : (c.fibre b).ι) (m : WithTop ℕ∞) :
    IsManifold 𝓘(ℝ, ℂ) m ((c.fibre b).X i) :=
  IsManifold.restrictScalars_of_ne_zero m (by simp : (∞ : WithTop ℕ∞) ≠ 0) inferInstance

/-- **The classifying map** of a chart: a point of the base goes to the class of the curve over
it. -/
def classify (b : c.B) : curveModuli g n r :=
  curveModuli.mk (c.fibre b) (c.isStableDomainCurve_fibre b)

theorem classify_def (b : c.B) :
    c.classify b = curveModuli.mk (c.fibre b) (c.isStableDomainCurve_fibre b) :=
  (rfl)

/-- **Two points of the base have the same class exactly when they lie in one orbit** of the
group of the chart. -/
theorem classify_eq_iff {b b' : c.B} : c.classify b = c.classify b' ↔ ∃ γ : c.Γ, γ • b = b' :=
  curveModuli.mk_eq_mk_iff.trans (c.isIsomorphic_fibre_iff b b')

/-- The classifying map is constant on the orbits of the group of the chart. -/
@[simp]
theorem classify_smul (γ : c.Γ) (b : c.B) : c.classify (γ • b) = c.classify b :=
  c.classify_eq_iff.mpr ⟨γ⁻¹, inv_smul_smul γ b⟩

/-- **A lift of the action of `γ` to the smooth locus is smooth**: the inclusion of the smooth
locus is injective, so such a lift is the smooth map of `CurveChart.exists_contMDiff_smul_incl`. -/
theorem contMDiff_of_incl_eq_smul (γ : c.Γ) {f : c.Y → c.Y}
    (hf : ∀ y, c.family.incl (f y) = γ • c.family.incl y) :
    ContMDiff (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) ∞ f := by
  obtain ⟨f₀, hf₀, hf₀'⟩ := c.exists_contMDiff_smul_incl γ
  have : f = f₀ := funext fun y ↦
    c.family.isOpenEmbedding_incl.injective ((hf y).trans (hf₀' y).symm)
  exact this ▸ hf₀

/-- Transporting a point of the glued curve of `fibre b₁` along an equality `b₁ = b₂` does not
move its image in the total space. -/
private theorem coe_fibreHomeomorph_eqToHom {b₁ b₂ : c.B} (h : b₁ = b₂)
    (z : GluedCurve (c.fibre b₁).data) :
    (c.fibreHomeomorph b₂ ((eqToHom (congrArg c.fibre h)).toIso.gluedCurveHomeomorph z) : c.X) =
      c.fibreHomeomorph b₁ z := by
  subst h
  simp [AuxiliaryMarkedCurve.id_def]

/-- The arrow `fibreIso γ b`, for `γ` in the stabilizer of `b`, read as an automorphism of
`fibre b`, acts on the fibre over `b` as `γ` does. -/
private theorem smul_fibreHomeomorph_of_mem_stabilizer' (b : c.B)
    (γ : MulAction.stabilizer c.Γ b) (z : GluedCurve (c.fibre b).data) :
    (γ : c.Γ) • (c.fibreHomeomorph b z : c.X) = c.fibreHomeomorph b
      ((c.fibreIso γ b ≫ eqToHom (congrArg c.fibre (MulAction.mem_stabilizer_iff.mp γ.property)) :
        AuxiliaryAut 𝓘(ℂ) ∞ (c.fibre b).marking).toIso.gluedCurveHomeomorph z) := by
  rw [c.smul_fibreHomeomorph, AuxiliaryMarkedCurve.comp_def, AuxiliaryIso.toIso_trans,
    Iso.gluedCurveHomeomorph_trans, Homeomorph.trans_apply,
    c.coe_fibreHomeomorph_eqToHom (MulAction.mem_stabilizer_iff.mp γ.property)]

/-- An isomorphism of the nodal curve over `b` to itself, forgetting the marks, is determined by
its action on the fibre of the family over `b`. -/
theorem iso_ext {b : c.B} {e e' : Iso 𝓘(ℂ) ∞ (c.fibre b).data (c.fibre b).data}
    (h : ∀ z, (c.fibreHomeomorph b (e.gluedCurveHomeomorph z) : c.X) =
      c.fibreHomeomorph b (e'.gluedCurveHomeomorph z)) : e = e' :=
  Iso.gluedCurveHomeomorph_injective
    (c.isStableDomainCurve_fibre b).isPrestableDomain.dense_compl_flagPointSet <|
      Homeomorph.ext fun z ↦ (c.fibreHomeomorph b).injective (Subtype.ext (h z))

/-- An automorphism of the curve over `b` is determined by its action on the fibre of the
family over `b`. -/
theorem aut_ext {b : c.B} {e e' : AuxiliaryAut 𝓘(ℂ) ∞ (c.fibre b).marking}
    (h : ∀ z, (c.fibreHomeomorph b (e.toIso.gluedCurveHomeomorph z) : c.X) =
      c.fibreHomeomorph b (e'.toIso.gluedCurveHomeomorph z)) : e = e' :=
  AuxiliaryIso.toIso_injective (c.iso_ext h)

/-- **A map between fibres of a chart that fixes the total space lies over one point**: if a map
`f` from the normalization of the curve over `b` to that of the curve over `b'` sends each point
to itself in the total space, then `b' = b`. -/
theorem eq_of_fibreHomeomorph {b b' : c.B} (f : (Σ i, (c.fibre b).X i) → Σ i, (c.fibre b').X i)
    (hf : ∀ z, (c.fibreHomeomorph b' (Quotient.mk _ (f z)) : c.X) =
      c.fibreHomeomorph b (Quotient.mk _ z)) : b' = b := by
  obtain ⟨y, hy⟩ := c.family.nonempty_fibre b
  obtain ⟨q, -⟩ := (c.fibreHomeomorph b).surjective ⟨y, hy⟩
  obtain ⟨z, -⟩ := Quotient.exists_rep q
  have := congrArg c.family.proj (hf z)
  rwa [c.family.mem_fibre_iff.mp (c.fibreHomeomorph b' _).property,
    c.family.mem_fibre_iff.mp (c.fibreHomeomorph b _).property] at this

/-- **An arrow to a curve of a chart that fixes the total space acts as the identity**: if an
arrow `f` from the curve over `b`, with any marking `m`, to the curve over `b` with its own
marking sends each point to itself in the total space, then its isomorphism of curves is the
identity. -/
theorem toIso_eq_refl_of_fibreHomeomorph {b : c.B}
    {m : Marking (c.fibre b).data (Fin n ⊕ Fin r)} (f : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking)
    (hf : ∀ z, (c.fibreHomeomorph b (Quotient.mk _ (f z)) : c.X) =
      c.fibreHomeomorph b (Quotient.mk _ z)) : f.toIso = Iso.refl _ _ _ :=
  c.iso_ext fun q ↦ by
    obtain ⟨z, rfl⟩ := Quotient.exists_rep q
    simpa [Iso.gluedCurveHomeomorph_mk] using hf z

/-- **The automorphism of the curve over `b` induced by an element of the stabilizer of `b`**,
as a homomorphism of groups: the arrow `fibreIso γ b`, read as an automorphism of `fibre b`. -/
def stabilizerToAut (b : c.B) :
    MulAction.stabilizer c.Γ b →* AuxiliaryAut 𝓘(ℂ) ∞ (c.fibre b).marking :=
  MonoidHom.mk' (fun γ ↦
    c.fibreIso γ b ≫ eqToHom (congrArg c.fibre (MulAction.mem_stabilizer_iff.mp γ.property)))
    fun γ δ ↦ c.aut_ext fun z ↦ by
      rw [← c.smul_fibreHomeomorph_of_mem_stabilizer']
      simp [AuxiliaryAut.mul_def, ← c.smul_fibreHomeomorph_of_mem_stabilizer', mul_smul]

theorem stabilizerToAut_def (b : c.B) (γ : MulAction.stabilizer c.Γ b) :
    c.stabilizerToAut b γ =
      c.fibreIso γ b ≫ eqToHom (congrArg c.fibre (MulAction.mem_stabilizer_iff.mp γ.property)) :=
  (rfl)

/-- **An element of the stabilizer of `b` acts on the fibre over `b` by the automorphism
`stabilizerToAut b γ`** of the curve over `b`. -/
theorem smul_fibreHomeomorph_of_mem_stabilizer (b : c.B) (γ : MulAction.stabilizer c.Γ b)
    (z : GluedCurve (c.fibre b).data) :
    (γ : c.Γ) • (c.fibreHomeomorph b z : c.X) =
      c.fibreHomeomorph b ((c.stabilizerToAut b γ).toIso.gluedCurveHomeomorph z) := by
  rw [stabilizerToAut_def]
  exact c.smul_fibreHomeomorph_of_mem_stabilizer' b γ z

/-- `stabilizerToAut b γ` is the only automorphism of the curve over `b` that acts on the fibre
over `b` as `γ` does. -/
theorem stabilizerToAut_eq_iff (b : c.B) (γ : MulAction.stabilizer c.Γ b)
    (e : AuxiliaryAut 𝓘(ℂ) ∞ (c.fibre b).marking) :
    c.stabilizerToAut b γ = e ↔
      ∀ z, (γ : c.Γ) • (c.fibreHomeomorph b z : c.X) =
        c.fibreHomeomorph b (e.toIso.gluedCurveHomeomorph z) := by
  refine ⟨?_, fun h ↦ c.aut_ext fun z ↦ ?_⟩
  · rintro rfl
    exact c.smul_fibreHomeomorph_of_mem_stabilizer b γ
  · rw [← h, c.smul_fibreHomeomorph_of_mem_stabilizer]

/-- **The stabilizer of a point of the base is the automorphism group of the curve over it**:
the homomorphism `stabilizerToAut b` is a bijection onto all of
`TauCeti.NodalGluing.AuxiliaryAut`, whose automorphisms may permute the auxiliary marks. -/
theorem bijective_stabilizerToAut (b : c.B) : Function.Bijective (c.stabilizerToAut b) :=
  c.bijective_fibreIso b

/-- **Every arrow between two curves of a chart is the action of an element of its group**: for
an arrow `f` from the curve over `b` to the curve over `b'`, some `δ : Γ` sends `b` to `b'` and
acts on the fibre over `b` as `f` does. -/
theorem exists_smul_fibreHomeomorph_eq {b b' : c.B} (f : c.fibre b ⟶ c.fibre b') :
    ∃ δ : c.Γ, δ • b = b' ∧ ∀ z, δ • (c.fibreHomeomorph b z : c.X) =
      c.fibreHomeomorph b' (f.toIso.gluedCurveHomeomorph z) := by
  obtain ⟨γ, hγ⟩ := (c.isIsomorphic_fibre_iff b b').mp ⟨asIso f⟩
  obtain ⟨σ, hσ⟩ := (c.bijective_stabilizerToAut b).2
    (f ≫ inv (c.fibreIso γ b ≫ eqToHom (congrArg c.fibre hγ)) : c.fibre b ⟶ c.fibre b)
  have hf : f = (c.stabilizerToAut b σ : c.fibre b ⟶ c.fibre b) ≫ c.fibreIso γ b ≫
      eqToHom (congrArg c.fibre hγ) := by
    rw [hσ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine ⟨γ * σ, by rw [mul_smul, MulAction.mem_stabilizer_iff.mp σ.property, hγ], fun z ↦ ?_⟩
  rw [mul_smul, c.smul_fibreHomeomorph_of_mem_stabilizer, c.smul_fibreHomeomorph, hf]
  subst hγ
  simp [AuxiliaryMarkedCurve.comp_def, Iso.gluedCurveHomeomorph_trans]

/-- The isomorphism `stabilizerToAut b` from the stabilizer of `b` onto the automorphism group of
the curve over `b`. -/
def stabilizerEquiv (b : c.B) :
    MulAction.stabilizer c.Γ b ≃* AuxiliaryAut 𝓘(ℂ) ∞ (c.fibre b).marking :=
  MulEquiv.ofBijective _ (c.bijective_stabilizerToAut b)

@[simp]
theorem stabilizerEquiv_apply (b : c.B) (γ : MulAction.stabilizer c.Γ b) :
    c.stabilizerEquiv b γ = c.stabilizerToAut b γ :=
  (rfl)

/-- The stabilizer of a point of the base has as many elements as the curve over it has
automorphisms. -/
theorem card_stabilizer (b : c.B) :
    Nat.card (MulAction.stabilizer c.Γ b) = Nat.card (AuxiliaryAut 𝓘(ℂ) ∞ (c.fibre b).marking) :=
  Nat.card_congr (c.stabilizerEquiv b).toEquiv

/-- The curve over a point of the base of a chart has finitely many automorphisms: they form the
stabilizer of the point in the finite group of the chart. -/
instance finite_auxiliaryAut_fibre (b : c.B) :
    Finite (AuxiliaryAut 𝓘(ℂ) ∞ (c.fibre b).marking) :=
  Finite.of_equiv _ (c.stabilizerEquiv b).toEquiv

/-- A marked curve isomorphic to the curve over a point of the base of a chart has finitely many
automorphisms. -/
theorem finite_auxiliaryAut_of_auxiliaryIso {ι Flag : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ℂ (X i)] {d : FlagPairData ι Flag X}
    {m : Marking d (Fin n ⊕ Fin r)} {b : c.B} (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) :
    Finite (AuxiliaryAut 𝓘(ℂ) ∞ m) :=
  Finite.of_equiv _ φ.autCongr.symm.toEquiv

/-- The value of a mark at `b` lies over `b`. -/
@[simp]
theorem proj_incl_markSection (k : Fin n ⊕ Fin r) (b : c.B) :
    c.family.proj (c.family.incl (c.markSection k b)) = b := by
  rw [c.incl_markSection, NodalCurveFamily.proj_coe_fibre]

/-- The marks of the fibres of a chart, as a set of points of its total space: the union of the
images of the sections `markSection`. -/
def markSet : Set c.X :=
  ⋃ k, Set.range (c.family.incl ∘ c.markSection k)

theorem markSet_def : c.markSet = ⋃ k, Set.range (c.family.incl ∘ c.markSection k) :=
  (rfl)

@[simp]
theorem mem_markSet_iff {x : c.X} :
    x ∈ c.markSet ↔ ∃ k b, c.family.incl (c.markSection k b) = x := by
  simp [markSet_def]

/-- The value of a mark at a point of the base lies in `markSet`. -/
theorem incl_markSection_mem_markSet (k : Fin n ⊕ Fin r) (b : c.B) :
    c.family.incl (c.markSection k b) ∈ c.markSet :=
  c.mem_markSet_iff.mpr ⟨k, b, rfl⟩

section NormalizationLift

open scoped Topology

/-- **The lift of the normalization of a fibre to the smooth locus**: a map from the
normalization of `c.fibre b` to the smooth locus of the chart which, off the flag points, is the
quotient map onto the glued curve followed by `c.fibreHomeomorph b`, real differentiable, with a
complex linear differential (`CurveChart.exists_normalizationLift`). Its values at the flag
points are not specified. -/
def normalizationLift (b : c.B) : (Σ i, (c.fibre b).X i) → c.Y :=
  (c.exists_normalizationLift b).choose

/-- Off the flag points, `CurveChart.normalizationLift` has the properties that
`CurveChart.exists_normalizationLift` asks for. -/
theorem normalizationLift_spec (b : c.B) {z : Σ i, (c.fibre b).X i}
    (hz : z ∉ flagPointSet (c.fibre b).data) :
    c.family.incl (c.normalizationLift b z) = c.fibreHomeomorph b (Quotient.mk _ z) ∧
      MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
        (c.normalizationLift b) z ∧
      ∃ hv : ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
          (c.normalizationLift b) z v ∈ c.family.verticalSpace (c.normalizationLift b z),
        TauCeti.IsComplexLinear (DistribSMul.toLinearMap ℝ ℂ Complex.I)
          (c.family.verticalStructure (c.normalizationLift b z)).toLinearMap
          (LinearMap.codRestrict _
            (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
              (c.normalizationLift b) z : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] _) hv) :=
  (c.exists_normalizationLift b).choose_spec z hz

/-- Off the flag points, the lift of the normalization lands in the fibre over `b`. -/
theorem proj_incl_normalizationLift (b : c.B) {z : Σ i, (c.fibre b).X i}
    (hz : z ∉ flagPointSet (c.fibre b).data) :
    c.family.proj (c.family.incl (c.normalizationLift b z)) = b := by
  rw [(c.normalizationLift_spec b hz).1, NodalCurveFamily.proj_coe_fibre]

/-- **The differential of the lift of the normalization is vertical** off the flag points: the
lift stays in one fibre near such a point, so its differential takes values in the tangent
spaces of the fibres. -/
theorem mfderiv_normalizationLift_mem_verticalSpace (b : c.B) {z : Σ i, (c.fibre b).X i}
    (hz : z ∉ flagPointSet (c.fibre b).data) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) (c.normalizationLift b) z v ∈
      c.family.verticalSpace (c.normalizationLift b z) := by
  have hev : (c.family.proj ∘ c.family.incl) ∘ c.normalizationLift b =ᶠ[𝓝 z] fun _ ↦ b :=
    Filter.eventually_of_mem
      ((flagPointSet_finite (d := (c.fibre b).data)).isClosed.isOpen_compl.mem_nhds hz)
      fun _ hz' ↦ c.proj_incl_normalizationLift b hz'
  have hcomp := mfderiv_comp z
    (c.family.isSubmersion_proj_comp_incl.contMDiff.mdifferentiableAt (by simp))
    (c.normalizationLift_spec b hz).2.1
  rw [hev.mfderiv_eq, mfderiv_const] at hcomp
  rw [NodalCurveFamily.mem_verticalSpace_iff]
  exact (congrArg (fun L ↦ L v) hcomp).symm

/-- **The vertical differential of the lift of the normalization** at a point `z` of the
normalization of `c.fibre b`: off the flag points, the differential of
`CurveChart.normalizationLift`, with values in the vertical tangent space; zero at the flag
points. Off the flag points it is complex linear (`CurveChart.isComplexLinear_verticalDeriv`). -/
def verticalDeriv (b : c.B) (z : Σ i, (c.fibre b).X i) :
    TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] c.family.verticalSpace (c.normalizationLift b z) :=
  haveI := Classical.dec
  if hz : z ∈ flagPointSet (c.fibre b).data then 0 else
    LinearMap.codRestrict _
      (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) (c.normalizationLift b) z :
        TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] _)
      (c.mfderiv_normalizationLift_mem_verticalSpace b hz)

/-- Off the flag points, the vertical differential of the lift of the normalization is complex
linear, from the complex structure of the normalization to the complex structure
`NodalCurveFamily.verticalStructure` of the vertical tangent space. -/
theorem isComplexLinear_verticalDeriv (b : c.B) {z : Σ i, (c.fibre b).X i}
    (hz : z ∉ flagPointSet (c.fibre b).data) :
    TauCeti.IsComplexLinear (DistribSMul.toLinearMap ℝ ℂ Complex.I)
      (c.family.verticalStructure (c.normalizationLift b z)).toLinearMap
      (c.verticalDeriv b z) := by
  simp only [verticalDeriv, hz, ↓reduceDIte]
  exact (c.normalizationLift_spec b hz).2.2.2

/-- Off the flag points, the vertical differential is the differential of the lift. -/
theorem coe_verticalDeriv_apply (b : c.B) {z : Σ i, (c.fibre b).X i}
    (hz : z ∉ flagPointSet (c.fibre b).data) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    (c.verticalDeriv b z v :
        TangentSpace (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) (c.normalizationLift b z)) =
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) (c.normalizationLift b) z v := by
  simp only [verticalDeriv, hz, ↓reduceDIte, LinearMap.codRestrict_apply,
    ContinuousLinearMap.coe_coe]

/-- **The vertical differential after a map into the normalization**: for a map `f` into the
normalization of the curve over `b`, differentiable at `z` and sending `z` off the flag points,
the vertical differential at `f z` applied to the differential of `f` at `z`, read in the tangent
space of the smooth locus, is the differential at `z` of the lift after `f`. -/
theorem coe_verticalDeriv_mfderiv_apply (b : c.B) {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → Σ i, (c.fibre b).X i} {z : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f z) (hz : f z ∉ flagPointSet (c.fibre b).data)
    (v : TangentSpace I z) :
    (c.verticalDeriv b (f z) (mfderiv I 𝓘(ℝ, ℂ) f z v) :
        TangentSpace (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) (c.normalizationLift b (f z))) =
      mfderiv I (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
        (c.normalizationLift b ∘ f) z v := by
  rw [c.coe_verticalDeriv_apply b hz]
  exact (mfderiv_comp_apply z (c.normalizationLift_spec b hz).2.1 hf v).symm

/-- At the flag points, the vertical differential is zero. -/
theorem verticalDeriv_of_mem (b : c.B) {z : Σ i, (c.fibre b).X i}
    (hz : z ∈ flagPointSet (c.fibre b).data) : c.verticalDeriv b z = 0 := by
  simp only [verticalDeriv, hz, ↓reduceDIte]

/-- **The lift of the normalization commutes with the action of the group of the chart**: if
`f` lifts the action of `γ` to the smooth locus, then off the flag points of `c.fibre b` the lift
over `γ • b`, after the isomorphism of normalizations underlying `c.fibreIso γ b`, is the lift
over `b` followed by `f`. -/
theorem normalizationLift_fibreIso (γ : c.Γ) (b : c.B) {f : c.Y → c.Y}
    (hf : ∀ y, c.family.incl (f y) = γ • c.family.incl y) {z : Σ i, (c.fibre b).X i}
    (hz : z ∉ flagPointSet (c.fibre b).data) :
    c.normalizationLift (γ • b) ((c.fibreIso γ b).toIso z) = f (c.normalizationLift b z) := by
  have hz' : (c.fibreIso γ b).toIso z ∉ flagPointSet (c.fibre (γ • b)).data :=
    (Iso.apply_mem_flagPointSet_iff _ z).not.mpr hz
  apply c.family.isOpenEmbedding_incl.injective
  rw [(c.normalizationLift_spec (γ • b) hz').1, hf, (c.normalizationLift_spec b hz).1,
    c.smul_fibreHomeomorph, Iso.gluedCurveHomeomorph_mk]

/-- **The vertical differential of the lift of the normalization commutes with the action of the
group of the chart**: let `f` lift the action of `γ` to the smooth locus, `ψ` be the isomorphism
of normalizations underlying `c.fibreIso γ b`, and `z` a point off the flag points of
`c.fibre b`. Then the vertical differential over `γ • b` at `ψ z`, applied to the image of `v`
under the differential of `ψ` at `z`, is the differential of `f` applied to the vertical
differential over `b` at `z` of `v`. Both sides are read in the tangent space of the smooth locus
at `f (c.normalizationLift b z)`, which is `c.normalizationLift (γ • b) (ψ z)`
(`CurveChart.normalizationLift_fibreIso`). The map `f` is smooth by
`CurveChart.contMDiff_of_incl_eq_smul`. -/
theorem coe_verticalDeriv_fibreIso (γ : c.Γ) (b : c.B) {f : c.Y → c.Y}
    (hf : ∀ y, c.family.incl (f y) = γ • c.family.incl y) {z : Σ i, (c.fibre b).X i}
    (hz : z ∉ flagPointSet (c.fibre b).data) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    (c.verticalDeriv (γ • b) ((c.fibreIso γ b).toIso z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (c.fibreIso γ b).toIso z v) :
        TangentSpace (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
          (c.normalizationLift (γ • b) ((c.fibreIso γ b).toIso z))) =
      mfderiv (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
        (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) f (c.normalizationLift b z)
        (c.verticalDeriv b z v) := by
  set ψ := (c.fibreIso γ b).toIso
  have hz' : ψ z ∉ flagPointSet (c.fibre (γ • b)).data :=
    (Iso.apply_mem_flagPointSet_iff _ z).not.mpr hz
  have hev : c.normalizationLift (γ • b) ∘ ψ =ᶠ[𝓝 z] f ∘ c.normalizationLift b :=
    Filter.eventually_of_mem
      ((flagPointSet_finite (d := (c.fibre b).data)).isClosed.isOpen_compl.mem_nhds hz)
      fun _ hz'' ↦ c.normalizationLift_fibreIso γ b hf hz''
  have h := hev.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
  rw [mfderiv_comp z (c.normalizationLift_spec (γ • b) hz').2.1 (ψ.mdifferentiableAt_real z),
    mfderiv_comp z ((c.contMDiff_of_incl_eq_smul γ hf).mdifferentiableAt (by simp))
      (c.normalizationLift_spec b hz).2.1] at h
  rw [c.coe_verticalDeriv_apply _ hz', c.coe_verticalDeriv_apply _ hz]
  exact congrArg (fun L ↦ L v) h

end NormalizationLift

end CurveChart

end CurveChart

section Topology

/-- **The topology on the stable domain curves**: the final topology of the classifying maps
`SymplecticGeometry.CurveChart.classify` of all charts, the finest topology for which each of them
is continuous ([Pardon2016], §9.1). -/
instance curveModuli.instTopologicalSpace (g n r : ℕ) : TopologicalSpace (curveModuli g n r) :=
  ⨆ c : CurveChart g n r, TopologicalSpace.coinduced c.classify c.topologicalSpaceB

namespace curveModuli

variable {g n r : ℕ}

theorem topologicalSpace_def :
    curveModuli.instTopologicalSpace g n r =
      ⨆ c : CurveChart g n r, TopologicalSpace.coinduced c.classify c.topologicalSpaceB :=
  (rfl)

/-- **A set of stable curves is open exactly when its preimage in the base of every chart is
open.** -/
theorem isOpen_iff {U : Set (curveModuli g n r)} :
    IsOpen U ↔ ∀ c : CurveChart g n r, IsOpen (c.classify ⁻¹' U) := by
  rw [topologicalSpace_def, isOpen_iSup_iff]
  exact forall_congr' fun _ ↦ isOpen_coinduced

/-- **A map out of the stable curves is continuous exactly when its composite with the
classifying map of every chart is continuous.** -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : curveModuli g n r → Z} :
    Continuous f ↔ ∀ c : CurveChart g n r, Continuous (f ∘ c.classify) := by
  rw [topologicalSpace_def, continuous_iSup_dom]
  exact forall_congr' fun _ ↦ continuous_coinduced_dom

end curveModuli

namespace CurveChart

variable {g n r : ℕ} (c : CurveChart g n r)

/-- **The classifying map of a chart is continuous.** -/
@[fun_prop]
theorem continuous_classify : Continuous c.classify :=
  curveModuli.continuous_iff.mp continuous_id c

/-- The map from the quotient of the base of a chart by its group to the stable curves induced by
`classify`, which is constant on orbits. -/
def classifyQuotient : MulAction.orbitRel.Quotient c.Γ c.B → curveModuli g n r :=
  Quotient.lift c.classify fun _ _ ⟨γ, h⟩ ↦ h ▸ c.classify_smul γ _

@[simp]
theorem classifyQuotient_mk (b : c.B) : c.classifyQuotient (Quotient.mk'' b) = c.classify b :=
  (rfl)

/-- The classifying map of a chart factors through the quotient of the base by its group. -/
theorem classifyQuotient_comp_mk :
    c.classifyQuotient ∘ Quotient.mk'' = c.classify :=
  (rfl)

/-- The map induced on the quotient of the base by the group of the chart is injective. -/
theorem injective_classifyQuotient : Function.Injective c.classifyQuotient := by
  refine Quotient.ind₂ (s₁ := MulAction.orbitRel c.Γ c.B) (s₂ := MulAction.orbitRel c.Γ c.B)
    fun b b' h ↦ Quotient.sound' ?_
  simp only [classifyQuotient_mk, classify_eq_iff] at h
  obtain ⟨γ, hγ⟩ := h
  exact ⟨γ⁻¹, by simp [← hγ]⟩

/-- The map induced on the quotient of the base by the group of the chart is continuous. -/
theorem continuous_classifyQuotient : Continuous c.classifyQuotient :=
  c.continuous_classify.quotient_lift _

@[simp]
theorem range_classifyQuotient : Set.range c.classifyQuotient = Set.range c.classify :=
  Set.range_quot_lift _

end CurveChart

end Topology

end SymplecticGeometry

end
