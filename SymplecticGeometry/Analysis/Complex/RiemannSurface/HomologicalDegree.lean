/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.FundamentalClass
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Topology.Perfect

/-!
# The homological degree of an injective holomorphic map

An injective holomorphic map `f : X → Y` from a nonempty compact connected Riemann surface to a
connected one has degree `1` for the canonical homological orientations of the complex structures
(`TauCeti.RiemannSurface.degree_complexHomologicalOrientation_eq_one_of_injective`).

The proof reads the homological degree as the analytic degree
(`TauCeti.RiemannSurface.FiniteHolomorphicMap.degree_complexHomologicalOrientation`), which is `1`
for an injective map (`TauCeti.RiemannSurface.degree_eq_one_iff_injective`). It follows the
second half of Tau Ceti's `MDifferentiable.degree_reindex_complexManifoldOrientation_eq_one_iff`,
which proves the same for the mapping degree of the canonical orientations as manifolds.

## Main results

* `TauCeti.RiemannSurface.degree_complexHomologicalOrientation_eq_one_of_injective`: an injective
  holomorphic map from a compact connected Riemann surface to a connected one has homological
  degree `1`.

## References

* [O. Forster, *Lectures on Riemann Surfaces*][Forster1981], §4 (the degree of a holomorphic map).
-/

public section

open Function
open scoped Manifold

namespace TauCeti.RiemannSurface

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] [T2Space X] [T2Space Y]
  [CompactSpace X] [PreconnectedSpace X] [PreconnectedSpace Y]

/-- **An injective holomorphic map has homological degree one.** For a nonempty compact connected
Riemann surface `X`, a connected Riemann surface `Y`, and an injective holomorphic map
`f : X → Y`, the degree of `f` for the canonical homological orientations of the complex
structures is `1`. -/
theorem degree_complexHomologicalOrientation_eq_one_of_injective [Nonempty X] {f : C(X, Y)}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hinj : Injective f) :
    (complexHomologicalOrientation X).degree (complexHomologicalOrientation Y)
      Complex.finrank_real_complex f = 1 := by
  have := ChartedSpace.perfectSpace (H := ℂ) (X := X)
  have := PerfectSpace.nontrivial X
  obtain ⟨x, x', hxx'⟩ := exists_pair_ne X
  let F := FiniteHolomorphicMap.ofMDifferentiable hf ⟨x, x', hinj.ne hxx'⟩
  have hF : (⟨F, F.holomorphic.continuous⟩ : C(X, Y)) = f :=
    ContinuousMap.ext fun _ ↦ by simp [F]
  rw [← hF, FiniteHolomorphicMap.degree_complexHomologicalOrientation,
    (degree_eq_one_iff_injective F).2 (by simpa [F] using hinj), Nat.cast_one]

end TauCeti.RiemannSurface
