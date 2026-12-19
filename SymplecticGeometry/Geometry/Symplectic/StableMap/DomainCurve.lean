/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import SymplecticGeometry.Geometry.Symplectic.StableMap.PrestableDomain
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.FiniteAutomorphisms

/-!
# Stable domain curves

The domain of a stable map of type `(g, n)` is a marked nodal curve in Tau Ceti's presentation by
flag pairs: finitely many compact connected Riemann surfaces, finitely many flag pairs glued to
nodes, and pairwise distinct marks, `n` of them ordered and `r` auxiliary, bundled as an object of
`TauCeti.NodalGluing.AuxiliaryMarkedCurve 𝓘(ℂ) ∞ (Fin n) (Fin r)`. This file defines the set of
stable such curves up to isomorphism.

A curve is *stable of genus `g`* (`SymplecticGeometry.IsStableDomainCurve g C`) when it is a
prestable domain of genus `g` (`SymplecticGeometry.IsPrestableDomain g C`: finitely many
components and flag pairs, Hausdorff, compact and connected complex manifolds as components, a
connected glued curve, and arithmetic genus `g` of the dual graph with the component genera
`TauCeti.surfaceGenus`) and the group of automorphisms fixing every mark
(`TauCeti.NodalGluing.AuxiliaryAut.ordered`) is finite. The conditions follow the pattern of the
existential in Tau Ceti's `TauCeti.effectiveClasses`, with the map dropped and with the finiteness
of the map's isotropy group (`TauCeti.NodalGluing.AuxiliaryAut.isotropy`) replaced by the
finiteness of the curve's own ordered automorphisms. So the domain of a stable map in
`effectiveClasses` need not be a stable curve: an unmarked sphere under a nonconstant map is not.

The set `SymplecticGeometry.curveModuli g n r` is the quotient of the stable curves by
isomorphism in the groupoid `unorderedAuxiliaryIsomorphismGroupoid`, whose arrows may permute
the auxiliary marks. So it is the set of points of `\bar M_{g,n+r} / S_r`, and of
`\bar M_{g,n}` when `r = 0`.

Stability is stated by the finiteness of the ordered automorphisms. For curves whose
components are all biholomorphic to the Riemann sphere, this is the stability of the dual graph
in the sense of `TauCeti.DualGraph.IsStable`
(`TauCeti.NodalGluing.AuxiliaryAut.finite_ordered_iff_isStable_dualGraph`, in
`SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.FiniteAutomorphisms`).

## Main definitions

* `SymplecticGeometry.IsStableDomainCurve g C`: the curve `C` is a stable domain curve of
  arithmetic genus `g`.
* `SymplecticGeometry.curveModuli g n r`: the stable curves of genus `g` with `n` ordered and `r`
  auxiliary marks, up to isomorphism.
* `SymplecticGeometry.curveModuli.mk`: the class of a stable curve.

## Main results

* `SymplecticGeometry.curveModuli.mk_eq_mk_iff`: two stable curves have the same class exactly
  when they are isomorphic in the groupoid.
* `SymplecticGeometry.curveModuli.mk_eq_mk_of_hom`: an arrow of the groupoid does not change the
  class.
* `SymplecticGeometry.curveModuli.ind`: induction on the classes.
* `SymplecticGeometry.IsStableDomainCurve.isPrestableDomain`: a stable domain curve of genus `g`
  is a prestable domain of genus `g`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], §9.1 and Definition 9.2.1.
* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], §3.
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.NodalGluing
open scoped Manifold ContDiff

namespace SymplecticGeometry

/-- **A stable domain curve of arithmetic genus `g`.** The marked nodal curve `C` is a prestable
domain of genus `g` (`SymplecticGeometry.IsPrestableDomain`: finitely many components and flag
pairs, Hausdorff, compact and connected complex manifolds as components, a connected glued curve,
and arithmetic genus `g`), and it has finitely many automorphisms fixing every mark. This follows
the existential of Tau Ceti's `TauCeti.effectiveClasses`, with the map dropped and the finiteness
of its isotropy group replaced by that of the curve's own ordered automorphisms; the domain of a
stable map need not be a stable curve. -/
def IsStableDomainCurve {n r : ℕ} (g : ℕ)
    (C : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin r)) : Prop :=
  IsPrestableDomain g C ∧ Finite (AuxiliaryAut.ordered 𝓘(ℂ) ∞ C.marking)

section IsStableDomainCurve

variable {g n r : ℕ} {C : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin r)}

/-- A curve is a stable domain curve of genus `g` exactly when it is a prestable domain of genus
`g` with finitely many automorphisms fixing every mark. -/
theorem isStableDomainCurve_iff : IsStableDomainCurve g C ↔
    IsPrestableDomain g C ∧ Finite (AuxiliaryAut.ordered 𝓘(ℂ) ∞ C.marking) :=
  Iff.rfl

/-- **Building a stable domain curve** from instances on its components and its glued curve. -/
theorem IsStableDomainCurve.mk [Fintype C.ι] [DecidableEq C.ι] [Fintype C.Flag]
    [DecidableEq C.Flag] [∀ i, T2Space (C.X i)] [∀ i, IsManifold 𝓘(ℂ) ∞ (C.X i)]
    [∀ i, CompactSpace (C.X i)] [∀ i, ConnectedSpace (C.X i)]
    [ConnectedSpace (GluedCurve C.data)]
    (hg : (dualGraph (fun i ↦ surfaceGenus (C.X i)) C.marking).arithmeticGenus = g)
    (hfin : Finite (AuxiliaryAut.ordered 𝓘(ℂ) ∞ C.marking)) : IsStableDomainCurve g C :=
  isStableDomainCurve_iff.mpr ⟨.mk hg, hfin⟩

/-- A stable domain curve of genus `g` is a prestable domain of genus `g`. -/
theorem IsStableDomainCurve.isPrestableDomain (h : IsStableDomainCurve g C) :
    IsPrestableDomain g C :=
  (isStableDomainCurve_iff.mp h).1

/-- A stable domain curve has finitely many automorphisms fixing every mark. -/
theorem IsStableDomainCurve.finite_ordered (h : IsStableDomainCurve g C) :
    Finite (AuxiliaryAut.ordered 𝓘(ℂ) ∞ C.marking) :=
  (isStableDomainCurve_iff.mp h).2

/-- A stable domain curve has finitely many automorphisms, the auxiliary marks being finitely
many (`TauCeti.NodalGluing.AuxiliaryIso.finite`). -/
theorem IsStableDomainCurve.finite_auxiliaryAut (h : IsStableDomainCurve g C) :
    Finite (AuxiliaryAut 𝓘(ℂ) ∞ C.marking) :=
  have := h.finite_ordered
  inferInstance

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

end SymplecticGeometry

end
