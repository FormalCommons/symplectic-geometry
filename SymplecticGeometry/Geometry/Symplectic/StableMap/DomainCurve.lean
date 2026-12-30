/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.CategoryTheory.IsoClasses
public import SymplecticGeometry.Geometry.Symplectic.StableMap.PrestableDomain
public import SymplecticGeometry.Geometry.Symplectic.StableMap.NodalCurveFamily
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.FiniteAutomorphisms
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.CategoryTheory.EqToHom
public import TauCeti.Geometry.Symplectic.AlmostComplex
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.ExtraMarks
import TauCeti.AlgebraicGeometry.Curves.NodalGluing.StableRange
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.LinearAlgebra.Complex.LinearPart
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv
import SymplecticGeometry.Topology.Maps.Proper
import SymplecticGeometry.Topology.Constructions.ISupCoinduced

/-!
# Stable domain curves

The domain of a stable map of type `(g, n)` is a marked nodal curve in Tau Ceti's presentation by
flag pairs: finitely many compact connected Riemann surfaces, finitely many flag pairs glued to
nodes, and pairwise distinct marks, `n` of them ordered and `r` auxiliary, bundled as an object of
`TauCeti.NodalGluing.AuxiliaryMarkedCurve 𝓘(ℂ) ∞ (Fin n) (Fin r)`. This file defines the set of
stable such curves up to isomorphism, and the charts of stable curves.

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

Classically a curve is stable exactly when it has finitely many automorphisms fixing every mark,
and for prestable domains the two agree here as well
(`SymplecticGeometry.IsPrestableDomain.isStableDomainCurve_iff_finite_ordered`, from
`TauCeti.NodalGluing.AuxiliaryAut.finite_ordered_iff_isStable_dualGraph`). The analytic input is
Tau Ceti's `Diffeomorph.finite_fixingSubgroup_iff_eulerChar_lt`: the biholomorphisms of a compact
connected Riemann surface `X` fixing a finite set `s` pointwise form a finite group exactly when
`χ(X) < #s`. In genus `0` and `1` this rests on uniformization, and in higher genus on the
finiteness of the automorphism group of the surface (Hurwitz). Stability is still defined
combinatorially, as Deligne, Mumford and Knudsen do. So a stable domain curve has finitely many
automorphisms (`SymplecticGeometry.IsStableDomainCurve.finite_ordered`,
`SymplecticGeometry.IsStableDomainCurve.finite_auxiliaryAut`), with no appeal to the properties
of the Deligne–Mumford spaces assumed in
`SymplecticGeometry/Geometry/Symplectic/StableMap/DeligneMumford.lean`.

The charts of the Deligne–Mumford spaces are families of such curves over manifolds, built on
`SymplecticGeometry.NodalCurveFamily`, the families of nodal curves over a real manifold of
`SymplecticGeometry/Geometry/Symplectic/StableMap/NodalCurveFamily.lean`.

## Main definitions

* `SymplecticGeometry.IsStableDomainCurve g C`: the curve `C` is a stable domain curve of
  arithmetic genus `g`.
* `SymplecticGeometry.curveModuli g n r`: the stable curves of genus `g` with `n` ordered and `r`
  auxiliary marks, up to isomorphism: an abbreviation for
  `CategoryTheory.ObjectProperty.IsoClasses` of `IsStableDomainCurve g`, whose API it uses.
* `SymplecticGeometry.CurveChart g n r`: a chart of stable curves, a family of stable curves of
  type `(g, n + r)` over a manifold of dimension `6g - 6 + 2(n + r)` with a finite group action.
* `SymplecticGeometry.CurveChart.classify`: the map from the base of a chart to `curveModuli`.
* `SymplecticGeometry.CurveChart.pointOf`: for an arrow from a marked curve to the curve over a
  point of the base, the continuous map from the normalization of the source to the total space
  (`CurveChart.continuous_pointOf`).
* `SymplecticGeometry.CurveChart.stabilizerToAut`: the automorphism of a fibre induced by an
  element of a stabilizer, as a homomorphism of groups; `CurveChart.stabilizerEquiv` is the
  resulting isomorphism of the stabilizer with the automorphism group.
* `SymplecticGeometry.CurveChart.markSet`: the marks of the fibres of a chart, as a set of points
  of its total space, closed since that space is Hausdorff (`CurveChart.isClosed_markSet`).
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

* `SymplecticGeometry.IsStableDomainCurve.isPrestableDomain`: a stable domain curve of genus `g`
  is a prestable domain of genus `g`.
* `SymplecticGeometry.isStableDomainCurve_iff_isStable_dualGraph`: stability of a curve is the
  stability of its dual graph.
* `SymplecticGeometry.IsPrestableDomain.isStableDomainCurve_iff_finite_ordered`: for prestable
  domains, stability is the finiteness of the automorphisms fixing every mark.
* `SymplecticGeometry.IsPrestableDomain.exists_marking_point_inl_eq_and_isStableDomainCurve`:
  replacing its auxiliary marks by finitely many new ones, three on each component, makes a
  prestable domain a stable domain curve.
* `SymplecticGeometry.IsStableDomainCurve.finite_ordered`,
  `SymplecticGeometry.IsStableDomainCurve.finite_auxiliaryAut`: a stable domain curve has
  finitely many automorphisms fixing every mark, and finitely many that may permute its auxiliary
  marks.
* `SymplecticGeometry.IsStableDomainCurve.exists_reindex_eq_and_subsingleton_ordered`: a stable
  domain curve becomes, after finitely many auxiliary marks are added, a stable domain curve whose
  only automorphism fixing every mark is the identity
  (`TauCeti.NodalGluing.Marking.exists_reindex_inl_eq_and_eq_refl_of_forall_apply_eq`).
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

/-- **Stability after replacing the marking.** A prestable domain `C` of genus `g`, with its
marking replaced by a marking `m` of the same nodal curve by `n` ordered and `r` auxiliary labels,
is a stable domain curve of genus `g` as soon as every component `C.X i` satisfies
`2 gᵢ - 2 + nᵢ > 0`, with `nᵢ` the number of special points of `m` on it. -/
theorem IsPrestableDomain.isStableDomainCurve_replace_marking {N R : Type}
    {C : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ N R} (h : IsPrestableDomain g C)
    (m : Marking C.data (Fin n ⊕ Fin r))
    (hm : ∀ i, 0 < 2 * (surfaceGenus (C.X i) : ℤ) - 2 + (m.specialPoints i).ncard) :
    IsStableDomainCurve g { C with marking := m } :=
  isStableDomainCurve_iff.2 ⟨h.replace_marking m, hm⟩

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

/-- **Stability is the finiteness of the ordered automorphisms**: a prestable domain is a stable
domain curve exactly when it has finitely many automorphisms fixing every mark. This is
`TauCeti.NodalGluing.AuxiliaryAut.finite_ordered_iff_isStable_dualGraph`. -/
theorem IsPrestableDomain.isStableDomainCurve_iff_finite_ordered (h : IsPrestableDomain g C) :
    IsStableDomainCurve g C ↔ Finite (AuxiliaryAut.ordered 𝓘(ℂ) ∞ C.marking) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, -⟩ := isPrestableDomain_iff.mp h
  rw [isStableDomainCurve_iff_isStable_dualGraph,
    AuxiliaryAut.finite_ordered_iff_isStable_dualGraph (by simp), and_iff_right h]

/-- **A stable domain curve has finitely many automorphisms fixing every mark**
(`IsPrestableDomain.isStableDomainCurve_iff_finite_ordered`). -/
theorem IsStableDomainCurve.finite_ordered (h : IsStableDomainCurve g C) :
    Finite (AuxiliaryAut.ordered 𝓘(ℂ) ∞ C.marking) :=
  h.isPrestableDomain.isStableDomainCurve_iff_finite_ordered.mp h

/-- **A stable domain curve has finitely many automorphisms**, also counting those that permute
its auxiliary marks, since its dual graph is stable
(`TauCeti.NodalGluing.AuxiliaryAut.finite_iff_isStable_dualGraph`). -/
theorem IsStableDomainCurve.finite_auxiliaryAut (h : IsStableDomainCurve g C) :
    Finite (AuxiliaryAut 𝓘(ℂ) ∞ C.marking) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, -⟩ := isPrestableDomain_iff.mp h.isPrestableDomain
  exact (AuxiliaryAut.finite_iff_isStable_dualGraph (by simp)).mpr h.isStable_dualGraph

/-- **Adding marks kills the automorphisms of a stable domain curve.** Let `C` be a stable domain
curve of genus `g`; it has finitely many automorphisms fixing every mark
(`IsStableDomainCurve.finite_ordered`). Then for some `s` there is a marking `m'`
of the nodal curve of `C` by `n` ordered and `r + s` auxiliary labels that extends the marking of
`C`, in the sense that relabelling `m'` along the identity of `Fin n` and `Fin.castAddEmb s`
gives the marking of `C`, such that the curve marked by `m'` is a stable domain curve of genus
`g` whose only automorphism fixing every mark is the identity. -/
theorem IsStableDomainCurve.exists_reindex_eq_and_subsingleton_ordered
    (h : IsStableDomainCurve g C) :
    ∃ (s : ℕ) (m' : Marking C.data (Fin n ⊕ Fin (r + s))),
      m'.reindex (.sumMap (.refl _) (Fin.castAddEmb s)) = C.marking ∧
        IsStableDomainCurve g { C with marking := m' } ∧
          Subsingleton (AuxiliaryAut.ordered 𝓘(ℂ) ∞ m') := by
  obtain ⟨_, _, _, _, _, _, _, _, _, -⟩ := isPrestableDomain_iff.mp h.isPrestableDomain
  have (i : C.ι) : PerfectSpace (C.X i) := ChartedSpace.perfectSpace (H := ℂ)
  have := h.finite_ordered
  -- New marks that no automorphism fixing the old marks, other than the identity, fixes.
  let G : Set (Iso 𝓘(ℂ) ∞ C.data C.data) :=
    Set.range fun e : AuxiliaryAut.ordered 𝓘(ℂ) ∞ C.marking ↦
      (e : AuxiliaryAut 𝓘(ℂ) ∞ C.marking).toIso
  obtain ⟨s, m'', hm'', hsp, hG⟩ :=
    C.marking.exists_reindex_inl_eq_and_eq_refl_of_forall_apply_eq (Set.finite_range _ : G.Finite)
  -- Relabel `(Fin n ⊕ Fin r) ⊕ Fin s` as `Fin n ⊕ Fin (r + s)`.
  let σ : Fin n ⊕ Fin (r + s) ≃ (Fin n ⊕ Fin r) ⊕ Fin s :=
    ((Equiv.sumCongr (.refl _) finSumFinEquiv).symm.trans (Equiv.sumAssoc _ _ _).symm)
  have hσ (l) : m''.point (σ l) = (m''.reindex σ.toEmbedding).point l := by
    rw [Marking.point_reindex, Equiv.coe_toEmbedding]
  refine ⟨s, m''.reindex σ.toEmbedding, ?_,
    h.isPrestableDomain.isStableDomainCurve_replace_marking _ fun i ↦ ?_, ⟨fun e₁ e₂ ↦ ?_⟩⟩
  · rw [Marking.reindex_reindex, ← hm'', Marking.reindex_eq_iff]
    rintro (a | j) <;> simp [σ, Marking.point_reindex]
  · rw [Marking.specialPoints_reindex]
    have := Set.ncard_le_ncard (hsp i) (m''.finite_specialPoints i)
    have := h.two_mul_surfaceGenus_sub_two_add_ncard_pos i
    omega
  -- An automorphism fixing every new mark fixes the old ones, so it lies over an element of `G`
  -- fixing the new marks: the identity.
  suffices hone : ∀ e : AuxiliaryAut.ordered 𝓘(ℂ) ∞ (m''.reindex σ.toEmbedding), e = 1 by
    rw [hone e₁, hone e₂]
  rintro ⟨e, he⟩
  have hfix (l) : e (m''.point l) = m''.point l := by
    simpa only [← hσ, Equiv.apply_symm_apply] using
      (AuxiliaryAut.mem_ordered_iff_forall e).1 he (σ.symm l)
  have hold (l) : e.toIso (C.marking.point l) = C.marking.point l := by
    simpa only [← hm'', Marking.point_reindex, Function.Embedding.inl_apply,
      AuxiliaryIso.coe_toIso] using hfix (.inl l)
  let e₀ : AuxiliaryAut 𝓘(ℂ) ∞ C.marking :=
    ⟨e.toIso, .refl _, fun a ↦ hold (.inl a), fun j ↦ hold (.inr j)⟩
  have he₀ : e₀ ∈ AuxiliaryAut.ordered 𝓘(ℂ) ∞ C.marking := by
    simp [AuxiliaryAut.mem_ordered_iff, e₀, Equiv.Perm.one_def]
  have h₀ := hG _ ⟨⟨e₀, he₀⟩, rfl⟩ fun k ↦ hfix (.inr k)
  refine Subtype.ext (AuxiliaryIso.ext fun x ↦ ?_)
  simpa [e₀] using DFunLike.congr_fun h₀ x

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

/-- **Adding marks makes a prestable domain stable.** Let `C` be a prestable domain of genus `g`
with `n` ordered marks. For some `r` there is a marking `m` of the nodal curve of `C` by `n`
ordered and `r` auxiliary labels with the same ordered marks as `C`, such that the curve marked by
`m` is a stable domain curve of genus `g`. The auxiliary marks of `C`, if any, are forgotten.
Each component gets at least three special points
(`TauCeti.NodalGluing.Marking.exists_reindex_inl_eq_le_encard_specialPoints`), which makes it
stable whatever its genus. -/
theorem exists_marking_point_inl_eq_and_isStableDomainCurve {R : Type}
    {C : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) R} (h : IsPrestableDomain g C) :
    ∃ (r : ℕ) (m : Marking C.data (Fin n ⊕ Fin r)),
      (∀ a, m.point (.inl a) = C.marking.point (.inl a)) ∧
        IsStableDomainCurve g { C with marking := m } := by
  obtain ⟨_, _, _, _, _, _, _, _, _, -⟩ := isPrestableDomain_iff.mp h
  -- The components are infinite: they are nonempty and have no isolated point.
  have (i : C.ι) : Infinite (C.X i) :=
    have : PerfectSpace (C.X i) := ChartedSpace.perfectSpace (H := ℂ)
    Set.infinite_univ_iff.mp (infinite_of_mem_nhds (Classical.arbitrary _) Filter.univ_mem)
  obtain ⟨r, m, hm, hsp⟩ :=
    (C.marking.reindex .inl).exists_reindex_inl_eq_le_encard_specialPoints 3
  refine ⟨r, m, fun a ↦ ?_, h.isStableDomainCurve_replace_marking m fun i ↦ ?_⟩
  · simpa only [Marking.point_reindex, Function.Embedding.inl_apply] using
      congrArg (Marking.point · a) hm
  · have h3 := hsp i
    rw [← (m.finite_specialPoints i).cast_ncard_eq, Nat.cast_le] at h3
    omega

end IsPrestableDomain

end IsStableDomainCurve

/-- **The stable domain curves up to isomorphism.** The stable domain curves of arithmetic genus
`g` with `n` ordered and `r` auxiliary marks, modulo the isomorphisms of
`unorderedAuxiliaryIsomorphismGroupoid`, which fix the ordered marks and may permute the
auxiliary ones. As a set, this is `\bar M_{g,n+r} / S_r`, and `\bar M_{g,n}` for `r = 0`. -/
abbrev curveModuli (g n r : ℕ) : Type 1 :=
  ObjectProperty.IsoClasses (C := AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin r))
    (IsStableDomainCurve g)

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
  ObjectProperty.IsoClasses.lift
    (fun C hC ↦
      haveI := hC.isPrestableDomain.finite_ι
      ObjectProperty.IsoClasses.mk (C.stabilize (Fin 0))
        (hC.isPrestableDomain.isStableDomainCurve_stabilize hr))
    fun C C' hC hC' e ↦ by
      have := hC.isPrestableDomain.finite_ι
      have := hC'.isPrestableDomain.finite_ι
      obtain ⟨f⟩ := hC.isPrestableDomain.nonempty_stabilize_hom_stabilize (R' := Fin 0)
        hC'.isPrestableDomain (by simpa using hr) e
      exact ObjectProperty.IsoClasses.mk_eq_mk_of_hom _ _ f

/-- **The class of a curve after forgetting its auxiliary marks and stabilizing** is the class of
its stabilization. -/
theorem forgetStabilize_mk (hr : 2 < 2 * g + n)
    {C : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin r)} (hC : IsStableDomainCurve g C)
    [Finite C.ι] :
    forgetStabilize hr (ObjectProperty.IsoClasses.mk C hC) =
      ObjectProperty.IsoClasses.mk (C.stabilize (Fin 0))
        (hC.isPrestableDomain.isStableDomainCurve_stabilize hr) :=
  ObjectProperty.IsoClasses.lift_mk _ _ C hC

/-- **The class after forgetting the auxiliary marks and stabilizing, by any order of the
contractions**: if `D` is reached from the stable curve `C`, with its auxiliary marks forgotten,
by finitely many contraction steps, and admits no further step, then `forgetStabilize` sends the
class of `C` to the class of `D`. -/
theorem forgetStabilize_mk_eq_mk (hr : 2 < 2 * g + n)
    {C : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin r)} (hC : IsStableDomainCurve g C)
    {D : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin 0)} (hDs : IsStableDomainCurve g D)
    (hD : Relation.ReflTransGen AuxiliaryMarkedCurve.ContractionStep (C.forgetAuxiliary (Fin 0)) D)
    (hD' : ∀ D', ¬ AuxiliaryMarkedCurve.ContractionStep D D') :
    forgetStabilize hr (ObjectProperty.IsoClasses.mk C hC) =
      ObjectProperty.IsoClasses.mk D hDs := by
  have := hC.isPrestableDomain.finite_ι
  obtain ⟨f⟩ := hC.isPrestableDomain.nonempty_hom_stabilize (by simpa using hr) hD hD'
  rw [forgetStabilize_mk]
  exact (ObjectProperty.IsoClasses.mk_eq_mk_of_hom _ _ f).symm

end curveModuli

end Stabilization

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
  /-- There is an arrow between two fibres exactly when their points lie in one orbit. -/
  nonempty_hom_fibre_iff : ∀ b b', Nonempty (fibre b ⟶ fibre b') ↔ ∃ γ : Γ, γ • b = b'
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

/-- The image in the total space of a point `z` of the normalization of `fibre b` is a node of
the family exactly when `z` is a flag point. -/
@[simp]
theorem fibreHomeomorph_mk_mem_nodes_iff (b : c.B) (z : Σ i, (c.fibre b).X i) :
    (c.fibreHomeomorph b (Quotient.mk _ z) : c.X) ∈ c.family.nodes ↔
      z ∈ flagPointSet (c.fibre b).data := by
  rw [c.fibreHomeomorph_mem_nodes_iff, mk_mem_nodeSet_iff]

/-- The image in the total space of a point `z` of the normalization of `fibre b` lies in the
smooth locus of the family exactly when `z` is not a flag point. -/
@[simp]
theorem fibreHomeomorph_mk_mem_smoothLocus_iff (b : c.B) (z : Σ i, (c.fibre b).X i) :
    (c.fibreHomeomorph b (Quotient.mk _ z) : c.X) ∈ c.family.smoothLocus ↔
      z ∉ flagPointSet (c.fibre b).data := by
  rw [← c.fibreHomeomorph_mk_mem_nodes_iff, NodalCurveFamily.nodes_def, Set.notMem_compl_iff]

/-- **The nodes of a fibre are the nodes of the flags.** For `b₀ : c.B` and an enumeration
`e : Fin k ≃ (c.fibre b₀).Flag` of the flags of the curve over `b₀`, the map sending `j` to the
image under `c.fibreHomeomorph b₀` of the node of the flag `e j` is a bijection from `Fin k` onto
the nodes of the family in the fibre over `b₀`. -/
theorem bijOn_fibreHomeomorph_nodeOfFlag (b₀ : c.B) {k : ℕ} (e : Fin k ≃ (c.fibre b₀).Flag) :
    Set.BijOn (fun j ↦ (c.fibreHomeomorph b₀ (nodeOfFlag (c.fibre b₀).data (e j)) : c.X))
      Set.univ (c.family.nodes ∩ c.family.fibre b₀) := by
  refine ⟨fun j _ ↦ ⟨(c.fibreHomeomorph_mem_nodes_iff b₀ _).2 ?_, Subtype.property _⟩,
    fun i _ j _ h ↦ e.injective (nodeOfFlag_injective _
      ((c.fibreHomeomorph b₀).injective (Subtype.ext h))), ?_⟩
  · rw [nodeSet_eq_range_nodeOfFlag]
    exact ⟨e j, rfl⟩
  · rintro x ⟨hxn, hxb⟩
    obtain ⟨z, hz⟩ := (c.fibreHomeomorph b₀).surjective ⟨x, hxb⟩
    have hzn := (c.fibreHomeomorph_mem_nodes_iff b₀ z).1 (by rwa [hz])
    rw [nodeSet_eq_range_nodeOfFlag] at hzn
    obtain ⟨f, rfl⟩ := hzn
    exact ⟨e.symm f, Set.mem_univ _, by beta_reduce; rw [Equiv.apply_symm_apply, hz]⟩

section PointOf

variable {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, ChartedSpace ℂ (X i)] {d : FlagPairData ι Flag X} {m : Marking d (Fin n ⊕ Fin r)}
  {b : c.B}

/-- **The point of the total space given by an arrow to a fibre.** For an arrow `φ` from a marked
curve to the curve over `b`, the point of the total space at a point `w` of the normalization of
the source: the image of `φ w` in the fibre over `b`. -/
def pointOf (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) (w : Σ i, X i) : c.X :=
  c.fibreHomeomorph b (Quotient.mk _ (φ w))

theorem pointOf_def (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) (w : Σ i, X i) :
    c.pointOf φ w = c.fibreHomeomorph b (Quotient.mk _ (φ w)) :=
  (rfl)

/-- The point of the total space given by an arrow to the curve over `b` lies over `b`. -/
@[simp]
theorem proj_pointOf (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) (w : Σ i, X i) :
    c.family.proj (c.pointOf φ w) = b :=
  c.family.proj_coe_fibre _

/-- Every point of the fibre over `b` is the point given by an arrow `φ` to the curve over `b`
at some point of the normalization of the source: the converse of `proj_pointOf`. -/
theorem exists_pointOf_eq (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) {p : c.X}
    (hp : c.family.proj p = b) : ∃ w, c.pointOf φ w = p := by
  obtain ⟨w', hw'⟩ := Quotient.exists_rep
    ((c.fibreHomeomorph b).symm ⟨p, c.family.mem_fibre_iff.mpr hp⟩)
  obtain ⟨w, rfl⟩ := EquivLike.surjective φ.toIso w'
  refine ⟨w, ?_⟩
  rw [pointOf_def, ← AuxiliaryIso.coe_toIso, hw', Homeomorph.apply_symm_apply]

/-- Two points of the normalization of the source of an arrow `φ` to the curve over `b` give the
same point of the total space exactly when they have the same image in the glued curve. -/
theorem pointOf_eq_pointOf_iff (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking)
    {w w' : Σ i, X i} :
    c.pointOf φ w = c.pointOf φ w' ↔ (Quotient.mk _ w : GluedCurve d) = Quotient.mk _ w' := by
  rw [pointOf_def, pointOf_def, Subtype.val_inj, EquivLike.apply_eq_iff_eq, Quotient.eq,
    Quotient.eq, gluedRelSetoid_r, gluedRelSetoid_r, ← AuxiliaryIso.coe_toIso,
    Iso.gluedRel_apply_iff]

/-- The point of the total space given by an arrow to a fibre depends continuously on the point
of the normalization. -/
@[fun_prop]
theorem continuous_pointOf (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) :
    Continuous (c.pointOf φ) :=
  continuous_subtypeVal.comp ((c.fibreHomeomorph b).continuous.comp
    (continuous_quot_mk.comp φ.continuous))

/-- Preceding an arrow to a fibre by an arrow `ψ` moves its points of the total space along `ψ`. -/
@[simp]
theorem pointOf_trans {ι' Flag' : Type*} {X' : ι' → Type*} [∀ i, TopologicalSpace (X' i)]
    [∀ i, ChartedSpace ℂ (X' i)] {d' : FlagPairData ι' Flag' X'} {m' : Marking d' (Fin n ⊕ Fin r)}
    (ψ : AuxiliaryIso 𝓘(ℂ) ∞ m' m) (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking)
    (w : Σ i, X' i) : c.pointOf (ψ.trans φ) w = c.pointOf φ (ψ w) := by
  rw [pointOf_def, pointOf_def, AuxiliaryIso.trans_apply]

/-- The point of the total space given by an arrow `φ` to the curve over `b` at `w` is a node of
the family exactly when `w` is a flag point of the source of `φ`. -/
@[simp]
theorem pointOf_mem_nodes_iff (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) (w : Σ i, X i) :
    c.pointOf φ w ∈ c.family.nodes ↔ w ∈ flagPointSet d := by
  rw [pointOf_def, fibreHomeomorph_mk_mem_nodes_iff, AuxiliaryIso.apply_mem_flagPointSet_iff]

/-- The point of the total space given by an arrow `φ` to the curve over `b` at `w` lies in the
smooth locus of the family exactly when `w` is not a flag point of the source of `φ`. -/
@[simp]
theorem pointOf_mem_smoothLocus_iff (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking)
    (w : Σ i, X i) :
    c.pointOf φ w ∈ c.family.smoothLocus ↔ w ∉ flagPointSet d := by
  rw [pointOf_def, fibreHomeomorph_mk_mem_smoothLocus_iff, AuxiliaryIso.apply_mem_flagPointSet_iff]

/-- If `δ : Γ` acts on the fibre over `b` as an arrow `f` to the curve over `b'` does, then it
sends the point given by an arrow `φ` to the curve over `b` at `w` to the point given by `φ`
followed by `f` at `w`. -/
theorem smul_pointOf_of_smul_fibreHomeomorph {b' : c.B} {δ : c.Γ} {f : c.fibre b ⟶ c.fibre b'}
    (h : ∀ z, δ • (c.fibreHomeomorph b z : c.X) =
      c.fibreHomeomorph b' (f.toIso.gluedCurveHomeomorph z))
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) (w : Σ i, X i) :
    δ • c.pointOf φ w = c.pointOf (φ.trans f) w := by
  rw [pointOf_def, pointOf_def, h, Iso.gluedCurveHomeomorph_mk, AuxiliaryIso.trans_apply,
    AuxiliaryIso.coe_toIso]

/-- The action of `γ : Γ` sends the point given by an arrow `φ` to the curve over `b` at `w` to
the point given by `φ` followed by `c.fibreIso γ b`, an arrow to the curve over `γ • b`. -/
theorem smul_pointOf (γ : c.Γ) (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) (w : Σ i, X i) :
    γ • c.pointOf φ w = c.pointOf (φ.trans (c.fibreIso γ b)) w :=
  c.smul_pointOf_of_smul_fibreHomeomorph (c.smul_fibreHomeomorph γ b) φ w

/-- The point of the total space given by an arrow `φ` to the curve over `b` at the `l`-th ordered
mark of the source is the value at `b` of the section of the `l`-th ordered mark of the chart. -/
@[simp]
theorem pointOf_point_inl (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) (l : Fin n) :
    c.pointOf φ (m.point (.inl l)) = c.family.incl (c.markSection (.inl l) b) := by
  rw [pointOf_def, AuxiliaryIso.apply_inl, c.incl_markSection]

end PointOf

/-- The base of a chart is Hausdorff: it is the image of the Hausdorff total space under the
proper surjection `c.family.proj`. -/
instance t2SpaceB : T2Space c.B :=
  c.family.isProperMap_proj.t2Space c.family.surjective_proj

/-- The smooth locus of a chart is Hausdorff: it embeds, as an open set, in the Hausdorff total
space through `c.family.incl`. -/
instance t2SpaceY : T2Space c.Y :=
  c.family.isOpenEmbedding_incl.isEmbedding.t2Space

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

/-- The components of the normalization of a curve of a chart are connected: the curve is a
prestable domain (`CurveChart.isStableDomainCurve_fibre`). -/
instance connectedSpace_fibre (b : c.B) (i : (c.fibre b).ι) :
    ConnectedSpace ((c.fibre b).X i) :=
  (c.isStableDomainCurve_fibre b).isPrestableDomain.connectedSpace i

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
  ObjectProperty.IsoClasses.mk (c.fibre b) (c.isStableDomainCurve_fibre b)

theorem classify_def (b : c.B) :
    c.classify b = ObjectProperty.IsoClasses.mk (c.fibre b) (c.isStableDomainCurve_fibre b) :=
  (rfl)

/-- **Two points of the base have the same class exactly when they lie in one orbit** of the
group of the chart. -/
theorem classify_eq_iff {b b' : c.B} : c.classify b = c.classify b' ↔ ∃ γ : c.Γ, γ • b = b' :=
  (ObjectProperty.IsoClasses.mk_eq_mk_iff _ _).trans (c.nonempty_hom_fibre_iff b b')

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
theorem coe_fibreHomeomorph_eqToHom {b₁ b₂ : c.B} (h : b₁ = b₂)
    (z : GluedCurve (c.fibre b₁).data) :
    (c.fibreHomeomorph b₂ ((eqToHom (congrArg c.fibre h)).toIso.gluedCurveHomeomorph z) : c.X) =
      c.fibreHomeomorph b₁ z := by
  subst h
  simp [AuxiliaryMarkedCurve.id_def]

/-- Composing an arrow into `fibre b₁` with the transport along an equality `b₁ = b₂` does not
move the image in the total space of a point of the normalization. -/
theorem coe_fibreHomeomorph_comp_eqToHom
    {X : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin r)} {b₁ b₂ : c.B}
    (f : X ⟶ c.fibre b₁) (h : b₁ = b₂) (z : Σ i, X.X i) :
    (c.fibreHomeomorph b₂ (Quotient.mk _ ((f ≫ eqToHom (congrArg c.fibre h)).toIso z)) : c.X) =
      c.fibreHomeomorph b₁ (Quotient.mk _ (f.toIso z)) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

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

/-- An isomorphism of the nodal curve over `b` to the one over `b'`, forgetting the marks, is
determined by where it sends each point of the fibre over `b` in the total space. -/
theorem iso_ext {b b' : c.B} {e e' : Iso 𝓘(ℂ) ∞ (c.fibre b).data (c.fibre b').data}
    (h : ∀ z, (c.fibreHomeomorph b' (e.gluedCurveHomeomorph z) : c.X) =
      c.fibreHomeomorph b' (e'.gluedCurveHomeomorph z)) : e = e' :=
  Iso.gluedCurveHomeomorph_injective
    (c.isStableDomainCurve_fibre b).isPrestableDomain.dense_compl_flagPointSet <|
      Homeomorph.ext fun z ↦ (c.fibreHomeomorph b').injective (Subtype.ext (h z))

/-- An arrow from the curve over `b` to the curve over `b'` is determined by where it sends the
points of the fibre over `b` in the total space. -/
theorem hom_ext {b b' : c.B} {f f' : c.fibre b ⟶ c.fibre b'}
    (h : ∀ z, (c.fibreHomeomorph b' (f.toIso.gluedCurveHomeomorph z) : c.X) =
      c.fibreHomeomorph b' (f'.toIso.gluedCurveHomeomorph z)) : f = f' :=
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
    fun γ δ ↦ c.hom_ext fun z ↦ by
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
  refine ⟨?_, fun h ↦ c.hom_ext fun z ↦ ?_⟩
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
  obtain ⟨γ, hγ⟩ := (c.nonempty_hom_fibre_iff b b').mp ⟨f⟩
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

/-- The values of one mark of a chart form a closed subset of its total space: the section
`incl ∘ markSection k` has the continuous left inverse `proj`, so its image is closed since the
total space is Hausdorff. -/
theorem isClosed_range_incl_markSection (k : Fin n ⊕ Fin r) :
    IsClosed (Set.range (c.family.incl ∘ c.markSection k)) :=
  Function.LeftInverse.isClosed_range (c.proj_incl_markSection k) c.family.continuous_proj
    (c.family.isOpenEmbedding_incl.continuous.comp (c.contMDiff_markSection k).continuous)

/-- The marks of the fibres of a chart form a closed subset of its total space, a finite union of
the closed sets `CurveChart.isClosed_range_incl_markSection`. -/
theorem isClosed_markSet : IsClosed c.markSet := by
  rw [markSet_def]
  exact isClosed_iUnion_of_finite c.isClosed_range_incl_markSection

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

/-- Off the flag points, the lift of the normalization, followed by the inclusion of the smooth
locus, is the quotient map onto the glued curve followed by `c.fibreHomeomorph b`. -/
theorem incl_normalizationLift (b : c.B) {z : Σ i, (c.fibre b).X i}
    (hz : z ∉ flagPointSet (c.fibre b).data) :
    c.family.incl (c.normalizationLift b z) = c.fibreHomeomorph b (Quotient.mk _ z) :=
  (c.normalizationLift_spec b hz).1

/-- Off the points that an arrow `φ` to the curve over `b` sends to flag points, the lift of the
normalization at `φ w`, followed by the inclusion of the smooth locus, is the point of the total
space given by `φ` at `w`. -/
theorem incl_normalizationLift_eq_pointOf {ι Flag : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ℂ (X i)] {d : FlagPairData ι Flag X}
    {m : Marking d (Fin n ⊕ Fin r)} {b : c.B} (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking)
    {w : Σ i, X i} (hw : φ w ∉ flagPointSet (c.fibre b).data) :
    c.family.incl (c.normalizationLift b (φ w)) = c.pointOf φ w :=
  (c.incl_normalizationLift b hw).trans (c.pointOf_def φ w).symm

/-- **The lift of the normalization is real differentiable off the flag points.** -/
theorem mdifferentiableAt_normalizationLift (b : c.B) {z : Σ i, (c.fibre b).X i}
    (hz : z ∉ flagPointSet (c.fibre b).data) :
    MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
      (c.normalizationLift b) z :=
  (c.normalizationLift_spec b hz).2.1

/-- **The lift of the normalization is continuous off the flag points**, since it is
differentiable there. -/
theorem continuousOn_normalizationLift (b : c.B) :
    ContinuousOn (c.normalizationLift b) (flagPointSet (c.fibre b).data)ᶜ :=
  fun _ hz ↦ (c.mdifferentiableAt_normalizationLift b hz).continuousAt.continuousWithinAt

/-- Off the flag points, the lift of the normalization lands in the fibre over `b`. -/
theorem proj_incl_normalizationLift (b : c.B) {z : Σ i, (c.fibre b).X i}
    (hz : z ∉ flagPointSet (c.fibre b).data) :
    c.family.proj (c.family.incl (c.normalizationLift b z)) = b := by
  rw [c.incl_normalizationLift b hz, NodalCurveFamily.proj_coe_fibre]

/-- **The differential of the lift of the normalization is vertical** off the flag points: the
lift stays in one fibre near such a point, so its differential takes values in the tangent
spaces of the fibres. -/
theorem mfderiv_normalizationLift_mem_verticalSpace (b : c.B) {z : Σ i, (c.fibre b).X i}
    (hz : z ∉ flagPointSet (c.fibre b).data) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) (c.normalizationLift b) z v ∈
      c.family.verticalSpace (c.normalizationLift b z) :=
  (c.normalizationLift_spec b hz).2.2.fst v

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
  exact (mfderiv_comp_apply z (c.mdifferentiableAt_normalizationLift b hz) hf v).symm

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
  rw [c.incl_normalizationLift (γ • b) hz', hf, c.incl_normalizationLift b hz,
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
      ((complFlagPointSet (c.fibre b).data).isOpen.mem_nhds hz)
      fun _ hz'' ↦ c.normalizationLift_fibreIso γ b hf hz''
  have h := hev.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
  rw [mfderiv_comp z (c.mdifferentiableAt_normalizationLift (γ • b) hz')
      (ψ.mdifferentiableAt_real z),
    mfderiv_comp z ((c.contMDiff_of_incl_eq_smul γ hf).mdifferentiableAt (by simp))
      (c.mdifferentiableAt_normalizationLift b hz)] at h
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
    IsOpen U ↔ ∀ c : CurveChart g n r, IsOpen (c.classify ⁻¹' U) :=
  isOpen_iff_of_eq_iSup_coinduced topologicalSpace_def

/-- **A map out of the stable curves is continuous exactly when its composite with the
classifying map of every chart is continuous.** -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : curveModuli g n r → Z} :
    Continuous f ↔ ∀ c : CurveChart g n r, Continuous (f ∘ c.classify) :=
  continuous_iff_of_eq_iSup_coinduced topologicalSpace_def

end curveModuli

namespace CurveChart

variable {g n r : ℕ} (c : CurveChart g n r)

/-- **The classifying map of a chart is continuous.** -/
@[fun_prop]
theorem continuous_classify : Continuous c.classify :=
  continuous_of_eq_iSup_coinduced curveModuli.topologicalSpace_def c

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

/-- The map induced on the orbits of the base is bijective iff `classify` is surjective. -/
theorem bijective_classifyQuotient_iff :
    Function.Bijective c.classifyQuotient ↔ Function.Surjective c.classify := by
  rw [Function.Bijective, and_iff_right c.injective_classifyQuotient, ← Set.range_eq_univ,
    range_classifyQuotient, Set.range_eq_univ]

end CurveChart

end Topology

end SymplecticGeometry

end
