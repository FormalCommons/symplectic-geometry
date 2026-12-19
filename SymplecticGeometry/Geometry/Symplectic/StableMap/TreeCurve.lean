/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.DomainCurve
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree
import SymplecticGeometry.AlgebraicTopology.Singular.SurfaceGenus

/-!
# Stable trees of spheres as stable domain curves

A tree of spheres (`SymplecticGeometry.StableCurve.TreeCurve`) whose labels are split into
ordered and auxiliary ones is a marked nodal curve in Tau Ceti's presentation, with the Riemann
sphere as every component. This file names that conversion and shows that a stable tree of
spheres is a stable domain curve of genus `0` in the sense of
`SymplecticGeometry.IsStableDomainCurve`.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.toAuxiliaryMarkedCurve`: a tree of spheres with
  labels in `N ⊕ R`, as a curve with ordered marks `N` and auxiliary marks `R`.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.IsStable.isStableDomainCurve`: a stable tree of
  spheres, with its labels split into ordered and auxiliary ones, is a stable curve of genus `0`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], §9.1.
-/

public section

noncomputable section

open TauCeti TauCeti.NodalGluing
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace SymplecticGeometry

namespace StableCurve.TreeCurve

/-- A tree of spheres whose labels are split into `N` and `R`, as a marked nodal curve with the
Riemann sphere as every component, the labels in `N` as ordered marks and those in `R` as
auxiliary marks. It is reducible, so that the instances of `OnePoint ℂ` and of the tree apply to
its components and nodes. -/
abbrev toAuxiliaryMarkedCurve {N R : Type*} (C : TreeCurve (N ⊕ R)) :
    AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ N R :=
  ⟨C.V, C.Flag, fun _ ↦ OnePoint ℂ, C.data, C.marking⟩

/-- **A stable tree of spheres is a stable curve of genus `0`.** A stable tree of spheres whose
labels are split into `n` ordered and `r` auxiliary ones, seen as a marked nodal curve with these
labels, is a stable domain curve of arithmetic genus `0`. -/
theorem IsStable.isStableDomainCurve {n r : ℕ} {C : TreeCurve (Fin n ⊕ Fin r)}
    (hC : C.IsStable) : IsStableDomainCurve 0 C.toAuxiliaryMarkedCurve := by
  have hP : IsPrestableDomain 0 C.toAuxiliaryMarkedCurve :=
    .mk (by simpa only [surfaceGenus_onePoint_complex] using C.arithmeticGenus_dualGraph)
  rw [hP.isStableDomainCurve_iff_finite_ordered (fun _ ↦ Diffeomorph.refl _ _ _),
    AuxiliaryAut.finite_ordered_iff_forall_two_lt_encard (by simp)
      (fun _ ↦ Diffeomorph.refl _ _ _)]
  exact C.isStable_iff_forall_two_lt_encard.1 hC

end StableCurve.TreeCurve

end SymplecticGeometry

end

end
