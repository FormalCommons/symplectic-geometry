/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.DomainCurve
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree
import SymplecticGeometry.AlgebraicTopology.Singular.SurfaceGenus
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Matching
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import TauCeti.Analysis.Complex.RiemannSurface.Genus

/-!
# Stable trees of spheres as stable domain curves

A tree of spheres (`SymplecticGeometry.StableCurve.TreeCurve`) whose labels are split into
ordered and auxiliary ones is a marked nodal curve in Tau Ceti's presentation, with the Riemann
sphere as every component. This file names that conversion and shows that a tree of spheres is a
stable domain curve of genus `0` in the sense of `SymplecticGeometry.IsStableDomainCurve` exactly
when it is a stable tree. Both notions are the stability of the dual graph, so the proof compares
the two dual graphs and needs no automorphisms.

Conversely, every stable domain curve of genus `0` is isomorphic, by an isomorphism fixing every
mark, to the curve of a stable tree of spheres
(`SymplecticGeometry.StableCurve.TreeCurve.exists_treeCurve_iso_of_isStableDomainCurve`). Its
Serre graph is a tree and its components have genus `0`, since the arithmetic genus is the sum of
the genera of the components and the first Betti number of the dual graph
(`SymplecticGeometry.IsPrestableDomain.isTree_serreGraph`,
`SymplecticGeometry.IsPrestableDomain.surfaceGenus_eq_zero`). Each component is then
biholomorphic to the Riemann sphere by Tau Ceti's
`TauCeti.RiemannSurface.surfaceGenus_eq_zero_iff_nonempty_diffeomorph_onePoint`, and the tree is
the curve carried along these biholomorphisms
(`TauCeti.NodalGluing.FlagPairData.mapComponents`, `TauCeti.NodalGluing.Iso.toMapComponents`).

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.toAuxiliaryMarkedCurve`: a tree of spheres with
  labels in `N ⊕ R`, as a curve with ordered marks `N` and auxiliary marks `R`.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.isStableDomainCurve_toAuxiliaryMarkedCurve_iff`: a
  tree of spheres, with its labels split into ordered and auxiliary ones, is a stable curve of
  genus `0` exactly when it is a stable tree.
* `SymplecticGeometry.StableCurve.TreeCurve.IsStable.isStableDomainCurve`: a stable tree of
  spheres, with its labels split into ordered and auxiliary ones, is a stable curve of genus `0`.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_treeCurve_iso_of_isStableDomainCurve`: a
  stable curve of genus `0` is isomorphic, fixing every mark, to the curve of a stable tree.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], §9.1.
* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], Remark 3.9, for the genus of a nodal curve.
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

/-- **A tree of spheres is a stable domain curve exactly when it is a stable tree.** A tree of
spheres whose labels are split into `n` ordered and `r` auxiliary ones, seen as a marked nodal
curve with these labels, is a stable domain curve of arithmetic genus `0` exactly when it is
stable as a tree: both say that its dual graph, every component having genus `0`, is stable. -/
theorem isStableDomainCurve_toAuxiliaryMarkedCurve_iff {n r : ℕ}
    {C : TreeCurve (Fin n ⊕ Fin r)} :
    IsStableDomainCurve 0 C.toAuxiliaryMarkedCurve ↔ C.IsStable :=
  ⟨fun h ↦ C.isStable_def.mpr
      (by simpa only [surfaceGenus_onePoint_complex] using h.isStable_dualGraph),
    fun hC ↦ .mk (by simpa only [surfaceGenus_onePoint_complex] using C.arithmeticGenus_dualGraph)
      (by simpa only [surfaceGenus_onePoint_complex] using C.isStable_def.mp hC)⟩

/-- **A stable tree of spheres is a stable curve of genus `0`.** A stable tree of spheres whose
labels are split into `n` ordered and `r` auxiliary ones, seen as a marked nodal curve with these
labels, is a stable domain curve of arithmetic genus `0`. -/
theorem IsStable.isStableDomainCurve {n r : ℕ} {C : TreeCurve (Fin n ⊕ Fin r)}
    (hC : C.IsStable) : IsStableDomainCurve 0 C.toAuxiliaryMarkedCurve :=
  isStableDomainCurve_toAuxiliaryMarkedCurve_iff.mpr hC

/-- **A stable curve of genus `0` is a stable tree of spheres.** Every stable domain curve of
arithmetic genus `0` with `n` ordered and `r` auxiliary marks is isomorphic, by an isomorphism
that fixes every mark, to the curve `T.toAuxiliaryMarkedCurve` of a stable tree of spheres `T`.
This is the converse of
`SymplecticGeometry.StableCurve.TreeCurve.IsStable.isStableDomainCurve`. -/
theorem exists_treeCurve_iso_of_isStableDomainCurve {n r : ℕ}
    {C : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin r)} (hC : IsStableDomainCurve 0 C) :
    ∃ T : TreeCurve (Fin n ⊕ Fin r), T.IsStable ∧
      ∃ e : C ⟶ T.toAuxiliaryMarkedCurve, e.perm = 1 := by
  have hP := hC.isPrestableDomain
  obtain ⟨_, _, _, _, _, _, _, _, _, -⟩ := isPrestableDomain_iff.mp hP
  have e i : C.X i ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ :=
    (RiemannSurface.surfaceGenus_eq_zero_iff_nonempty_diffeomorph_onePoint.mp
      (hP.surfaceGenus_eq_zero i)).some
  let f := Iso.toMapComponents (d := C.data) e
  let T : TreeCurve (Fin n ⊕ Fin r) :=
    { V := C.ι
      Flag := C.Flag
      data := C.data.mapComponents fun i ↦ (e i).toEquiv
      marking := C.marking.map f
      isTree := (FlagPairData.serreGraph_mapComponents _ _).symm ▸ hP.isTree_serreGraph }
  refine ⟨T, ?_, ⟨f, 1, fun a ↦ by simp [T], fun j ↦ by simp [T]⟩, rfl⟩
  -- The instance of `TreeCurve` is not found through the `let`.
  have : ConnectedSpace (GluedCurve T.data) :=
    connectedSpace_gluedCurve_of_connected T.isTree.connected
  -- The stability of the dual graph is carried along `f`, every genus being `0` on both sides.
  exact T.isStable_def.mpr <| ((f.toDualGraphIso (m := C.marking) (m' := T.marking)
    (g' := fun _ ↦ 0) (fun i ↦ (hP.surfaceGenus_eq_zero i).symm)
    fun l ↦ (C.marking.point_map f l).symm).isStable_iff).mp hC.isStable_dualGraph

end StableCurve.TreeCurve

end SymplecticGeometry

end

end
