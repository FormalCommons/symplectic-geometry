/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Genus
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.AbelJacobi
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.LatticeQuotient
import SymplecticGeometry.AlgebraicTopology.Singular.SurfaceGenus
import TauCeti.Geometry.Manifold.Complex.FundamentalClass

/-!
# Riemann surfaces of genus at most one

The genus `TauCeti.surfaceGenus` of a one-dimensional complex torus `ℂ / L` is one, and a compact
connected Riemann surface has genus at most one exactly when it is biholomorphic to the Riemann
sphere or to such a torus. The file has the name of Tau Ceti's file on the genus of Riemann
surfaces, so that the two can merge.

## Main results

* `Submodule.surfaceGenus_orbitRelQuotient`: the torus `ℂ / L` of a lattice `L` has genus one. Its
  topological genus is one (Tau Ceti's `Submodule.genus_orbitRelQuotient`), and on a Riemann
  surface the topological genus is `TauCeti.surfaceGenus`
  (`TauCeti.HomologicalOrientation.genus_eq_surfaceGenus`).
* `TauCeti.RiemannSurface.surfaceGenus_eq_one_iff_exists_zlattice_nonempty_diffeomorph`: a compact
  connected Riemann surface has genus one exactly when it is biholomorphic to a torus `ℂ / L`. One
  direction is Tau Ceti's uniformization in genus one,
  `TauCeti.RiemannSurface.exists_zlattice_nonempty_diffeomorph_of_genus_eq_one`.
* `TauCeti.RiemannSurface.surfaceGenus_le_one_iff`: a compact connected Riemann surface has genus at
  most one exactly when it is biholomorphic to the Riemann sphere or to a torus `ℂ / L`, from the
  above and Tau Ceti's
  `TauCeti.RiemannSurface.surfaceGenus_eq_zero_iff_nonempty_diffeomorph_onePoint`.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981.
-/

public section

open scoped Manifold ContDiff

open TauCeti

namespace Submodule

variable (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]

/-- **A complex torus has genus one**: for a lattice `L` in `ℂ`, the torus `ℂ / L` has
`TauCeti.surfaceGenus` one. -/
@[simp]
theorem surfaceGenus_orbitRelQuotient : surfaceGenus (AddAction.orbitRel.Quotient L ℂ) = 1 := by
  rw [← (complexHomologicalOrientation _).genus_eq_surfaceGenus Complex.finrank_real_complex,
    genus_orbitRelQuotient]

end Submodule

namespace TauCeti.RiemannSurface

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-- **Uniformization in genus one.** A compact connected Hausdorff Riemann surface has genus
`TauCeti.surfaceGenus X = 1` exactly when it is biholomorphic to a torus `ℂ / L` for a lattice
`L` in `ℂ`. -/
theorem surfaceGenus_eq_one_iff_exists_zlattice_nonempty_diffeomorph :
    surfaceGenus X = 1 ↔ ∃ (L : Submodule ℤ ℂ) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      Nonempty (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ AddAction.orbitRel.Quotient L ℂ) := by
  refine ⟨fun h ↦ exists_zlattice_nonempty_diffeomorph_of_genus_eq_one ?_, ?_⟩
  · rw [← analyticGenus_eq_genus, analyticGenus_eq_surfaceGenus, h]
  · rintro ⟨L, _, _, ⟨e⟩⟩
    rw [e.toHomeomorph.toHomotopyEquiv.surfaceGenus_eq, L.surfaceGenus_orbitRelQuotient]

/-- **Uniformization in genus at most one.** A compact connected Hausdorff Riemann surface has
genus `TauCeti.surfaceGenus X ≤ 1` exactly when it is biholomorphic to the Riemann sphere or to a
torus `ℂ / L` for a lattice `L` in `ℂ`. -/
theorem surfaceGenus_le_one_iff :
    surfaceGenus X ≤ 1 ↔ Nonempty (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) ∨
      ∃ (L : Submodule ℤ ℂ) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
        Nonempty (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ AddAction.orbitRel.Quotient L ℂ) := by
  rw [Nat.le_one_iff_eq_zero_or_eq_one, surfaceGenus_eq_zero_iff_nonempty_diffeomorph_onePoint,
    surfaceGenus_eq_one_iff_exists_zlattice_nonempty_diffeomorph]

end TauCeti.RiemannSurface

end
