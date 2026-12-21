/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.Basic
import TauCeti.Analysis.Complex.RiemannSurface.ComplexTorus
import TauCeti.Analysis.Complex.RiemannSurface.Differential.AbelJacobi
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
import TauCeti.Analysis.Complex.RiemannSurface.Genus
import TauCeti.Geometry.Manifold.Instances.OnePoint.Automorphism

/-!
# Genus and automorphisms fixing finitely many points of a Riemann surface

Let `X` be a compact connected Hausdorff Riemann surface and `s` a finite set of points of `X`.
If only finitely many biholomorphisms of `X` fix every point of `s`, then
`2 g - 2 + #s > 0`, for the genus `g = TauCeti.surfaceGenus X`: this is the stability condition
of Deligne–Mumford and Knudsen for one component of a marked nodal curve.

The inequality can only fail in genus `0` and `1`. In genus `0` the surface is the Riemann sphere
(`TauCeti.RiemannSurface.surfaceGenus_eq_zero_iff_nonempty_diffeomorph_onePoint`), whose
biholomorphisms fixing `s` form a finite group only when `s` has at least three points
(`Diffeomorph.finite_fixingSubgroup_iff_two_lt_encard`). In genus `1` the surface is a complex
torus (`TauCeti.RiemannSurface.exists_zlattice_nonempty_diffeomorph_of_genus_eq_one`), whose
biholomorphisms fixing `s` form a finite group only when `s` is nonempty
(`Diffeomorph.finite_fixingSubgroup_iff_nonempty`).

## Main results

* `Diffeomorph.two_mul_surfaceGenus_sub_two_add_ncard_pos_of_finite_fixingSubgroup`: if finitely
  many biholomorphisms fix a finite set `s`, then `0 < 2 g - 2 + #s`.

## References

* Joel W. Robbin and Dietmar A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006), 611–699, §3, for the stability of marked nodal curves.
-/

public section

open TauCeti
open scoped Manifold ContDiff

namespace Diffeomorph

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-- **Stability of a component with finitely many automorphisms.** On a compact connected
Hausdorff Riemann surface `X` of genus `g = TauCeti.surfaceGenus X`, if a finite set `s` is fixed
pointwise by only finitely many biholomorphisms of `X`, then `0 < 2 g - 2 + #s`. -/
theorem two_mul_surfaceGenus_sub_two_add_ncard_pos_of_finite_fixingSubgroup {s : Set X}
    (hs : s.Finite) [Finite (fixingSubgroup (I := 𝓘(ℂ)) (n := ∞) s)] :
    0 < 2 * (surfaceGenus X : ℤ) - 2 + s.ncard := by
  rcases Nat.lt_or_ge (surfaceGenus X) 2 with hg | hg
  · interval_cases h : surfaceGenus X
    · -- A sphere: at least three points.
      obtain ⟨e⟩ := RiemannSurface.surfaceGenus_eq_zero_iff_nonempty_diffeomorph_onePoint.mp h
      have h3 := (e.finite_fixingSubgroup_iff_two_lt_encard (by simp)).mp ‹_›
      rw [← hs.cast_ncard_eq] at h3
      have : 2 < s.ncard := by exact_mod_cast h3
      omega
    · -- A torus: at least one point.
      obtain ⟨L, _, _, ⟨e⟩⟩ :=
        RiemannSurface.exists_zlattice_nonempty_diffeomorph_of_genus_eq_one (X := X) (by
          rw [← RiemannSurface.analyticGenus_eq_genus, RiemannSurface.analyticGenus_eq_surfaceGenus,
            h])
      have : 0 < s.ncard := (Set.ncard_pos hs).mpr
        ((e.finite_fixingSubgroup_iff_nonempty (by simp)).mp ‹_›)
      omega
  · omega

end Diffeomorph

end
