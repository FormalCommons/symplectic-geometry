/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.DualGraph
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
import TauCeti.Geometry.Manifold.ChartedSpace

/-!
# Prestable domain curves

The domain of a stable map, and a stable domain curve, is a marked nodal curve in Tau Ceti's
presentation by flag pairs, an object of `TauCeti.NodalGluing.AuxiliaryMarkedCurve 𝓘(ℂ) ∞ N R`.
Both ask the same conditions of the curve, apart from a finiteness condition on automorphisms:
this file states them once, as the predicate `SymplecticGeometry.IsPrestableDomain g C`.

The curve `C` is a *prestable domain of genus `g`* when it has finitely many components and flag
pairs, its components are Hausdorff, compact and connected complex manifolds, its glued curve is
connected, and its dual graph, with the component genera `TauCeti.surfaceGenus`, has arithmetic
genus `g`. These are the conditions on the curve in the existential of Tau Ceti's
`TauCeti.effectiveClasses`. The finiteness and decidability instances are part of the
existential; `SymplecticGeometry.IsPrestableDomain.arithmeticGenus_eq` computes the genus with any
other choice of them.

The predicate is used by `SymplecticGeometry.IsStableDomainCurve`, which adds the finiteness of the
automorphisms fixing every mark, and is satisfied by the curve of every
`SymplecticGeometry.StableMap` (`SymplecticGeometry.StableMap.isPrestableDomain`).

## Main definitions

* `SymplecticGeometry.IsPrestableDomain g C`: the marked nodal curve `C` is a prestable domain of
  arithmetic genus `g`.

## Main results

* `SymplecticGeometry.IsPrestableDomain.mk`: building the predicate from instances.
* `SymplecticGeometry.IsPrestableDomain.arithmeticGenus_eq`: the arithmetic genus of a prestable
  domain of genus `g` is `g`, for any choice of the finiteness and decidability instances.
* `SymplecticGeometry.IsPrestableDomain.dense_compl_flagPointSet`: the points of the
  normalization that are not flag points are dense.
* `SymplecticGeometry.IsPrestableDomain.injective_gluedCurveHomeomorph`: an arrow out of a
  prestable domain is determined by the homeomorphism of glued curves that it induces.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], §9.1.
-/

public section

open TauCeti TauCeti.NodalGluing Filter Topology
open scoped Manifold ContDiff

namespace SymplecticGeometry

/-- **A prestable domain curve of arithmetic genus `g`.** The marked nodal curve `C` has finitely
many components and flag pairs; its components are Hausdorff, compact and connected complex
manifolds; its glued curve is connected; and its dual graph, with the component genera
`TauCeti.surfaceGenus`, has arithmetic genus `g`. These are the conditions on the curve in the
existential of Tau Ceti's `TauCeti.effectiveClasses`. -/
def IsPrestableDomain {N R : Type} (g : ℕ) (C : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ N R) :
    Prop :=
  ∃ (_ : Fintype C.ι) (_ : DecidableEq C.ι) (_ : Fintype C.Flag) (_ : DecidableEq C.Flag)
    (_ : ∀ i, T2Space (C.X i)) (_ : ∀ i, IsManifold 𝓘(ℂ) ∞ (C.X i))
    (_ : ∀ i, CompactSpace (C.X i)) (_ : ∀ i, ConnectedSpace (C.X i))
    (_ : ConnectedSpace (GluedCurve C.data)),
    (dualGraph (fun i ↦ surfaceGenus (C.X i)) C.marking).arithmeticGenus = g

section IsPrestableDomain

variable {N R : Type} {g : ℕ} {C : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ N R}

/-- A curve is a prestable domain of genus `g` exactly when, for some choice of the finiteness and
decidability instances, it satisfies the conditions of `IsPrestableDomain`. -/
theorem isPrestableDomain_iff : IsPrestableDomain g C ↔
    ∃ (_ : Fintype C.ι) (_ : DecidableEq C.ι) (_ : Fintype C.Flag) (_ : DecidableEq C.Flag)
      (_ : ∀ i, T2Space (C.X i)) (_ : ∀ i, IsManifold 𝓘(ℂ) ∞ (C.X i))
      (_ : ∀ i, CompactSpace (C.X i)) (_ : ∀ i, ConnectedSpace (C.X i))
      (_ : ConnectedSpace (GluedCurve C.data)),
      (dualGraph (fun i ↦ surfaceGenus (C.X i)) C.marking).arithmeticGenus = g :=
  Iff.rfl

namespace IsPrestableDomain

/-- **Building a prestable domain** from instances on its components and its glued curve. -/
theorem mk [Fintype C.ι] [DecidableEq C.ι] [Fintype C.Flag] [DecidableEq C.Flag]
    [∀ i, T2Space (C.X i)] [∀ i, IsManifold 𝓘(ℂ) ∞ (C.X i)] [∀ i, CompactSpace (C.X i)]
    [∀ i, ConnectedSpace (C.X i)] [ConnectedSpace (GluedCurve C.data)]
    (hg : (dualGraph (fun i ↦ surfaceGenus (C.X i)) C.marking).arithmeticGenus = g) :
    IsPrestableDomain g C :=
  ⟨_, _, _, _, inferInstance, inferInstance, inferInstance, inferInstance, _, hg⟩

/-- The components of a prestable domain are Hausdorff. -/
theorem t2Space (h : IsPrestableDomain g C) (i : C.ι) : T2Space (C.X i) := by
  obtain ⟨_, _, _, _, h, -⟩ := h
  exact h i

/-- The components of a prestable domain are complex manifolds. -/
theorem isManifold (h : IsPrestableDomain g C) (i : C.ι) : IsManifold 𝓘(ℂ) ∞ (C.X i) := by
  obtain ⟨_, _, _, _, _, h, -⟩ := h
  exact h i

/-- The components of a prestable domain are compact. -/
theorem compactSpace (h : IsPrestableDomain g C) (i : C.ι) : CompactSpace (C.X i) := by
  obtain ⟨_, _, _, _, _, _, h, -⟩ := h
  exact h i

/-- The components of a prestable domain are connected. -/
theorem connectedSpace (h : IsPrestableDomain g C) (i : C.ι) : ConnectedSpace (C.X i) := by
  obtain ⟨_, _, _, _, _, _, _, h, -⟩ := h
  exact h i

/-- The glued curve of a prestable domain is connected. -/
theorem connectedSpace_gluedCurve (h : IsPrestableDomain g C) :
    ConnectedSpace (GluedCurve C.data) := by
  obtain ⟨_, _, _, _, _, _, _, _, h, -⟩ := h
  exact h

/-- **A prestable domain of genus `g` has arithmetic genus `g`**, computed with any choice of the
finiteness and decidability instances on its components and flag pairs. -/
theorem arithmeticGenus_eq [Fintype C.ι] [DecidableEq C.ι] [Fintype C.Flag] [DecidableEq C.Flag]
    [∀ i, ConnectedSpace (C.X i)] [ConnectedSpace (GluedCurve C.data)]
    (h : IsPrestableDomain g C) :
    (dualGraph (fun i ↦ surfaceGenus (C.X i)) C.marking).arithmeticGenus = g := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hg⟩ := h
  convert hg

/-- In a prestable domain the points of the normalization that are not flag points are dense:
the flag points are finitely many, and no point of a Riemann surface is isolated. -/
theorem dense_compl_flagPointSet (h : IsPrestableDomain g C) : Dense (flagPointSet C.data)ᶜ := by
  obtain ⟨_, _, _, _, _, -⟩ := h
  have : ∀ x : Σ i, C.X i, (𝓝[≠] x).NeBot := by
    rintro ⟨i, y⟩
    have := (ChartedSpace.perfectSpace (H := ℂ) (X := C.X i)).not_isolated y
    refine (this.map (Sigma.mk i)).mono ?_
    rw [IsEmbedding.sigmaMk.isInducing.map_nhdsWithin_eq]
    exact nhdsWithin_mono _ (by simp)
  simpa [Set.compl_eq_univ_sdiff] using dense_univ.sdiff_finite (flagPointSet_finite C.data)

/-- **An arrow out of a prestable domain is determined by its action on the glued curve**: two
arrows from `C` to a curve `C'` with Hausdorff components, in the groupoid of curves with
unordered auxiliary marks, that induce the same homeomorphism of glued curves are equal. -/
theorem injective_gluedCurveHomeomorph (h : IsPrestableDomain g C)
    {C' : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ N R} [∀ i, T2Space (C'.X i)] :
    Function.Injective fun e : AuxiliaryIso 𝓘(ℂ) ∞ C.marking C'.marking ↦
      e.toIso.gluedCurveHomeomorph :=
  (Iso.gluedCurveHomeomorph_injective h.dense_compl_flagPointSet).comp
    AuxiliaryIso.toIso_injective

end IsPrestableDomain

end IsPrestableDomain

end SymplecticGeometry

end
