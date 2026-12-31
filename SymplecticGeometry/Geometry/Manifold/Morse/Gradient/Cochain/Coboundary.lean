/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Trajectory
import Mathlib.Algebra.BigOperators.Finprod
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Index

/-!
# The rigid trajectories of a negative gradient flow

Let `M` be a compact boundaryless manifold modelled on a finite-dimensional real space `E`, `g` a
smooth Riemannian metric on `M`, `f` a `C²` function, and `φ = SymplecticGeometry.negGradientFlow
g hf` the flow of `-∇f`. The coefficients of the Morse coboundary count the trajectories of `φ`
from a critical point `p` to a critical point `q` with `ind p = ind q + 1`. Each such trajectory
crosses every level strictly between `f q` and `f p` exactly once
(`SymplecticGeometry.existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet`), so the
trajectories are represented by their points on one level. This file takes the middle level.

## Main definitions

* `SymplecticGeometry.negGradientTrajectorySlice g hf p q`: the points of `Wᵘ(p) ∩ Wˢ(q)` on the
  level `{f = (f p + f q) / 2}`, one on each trajectory from `p` to `q`.

## Main results

* `SymplecticGeometry.bijOn_negGradientFlow_levelCrossingTime_negGradientTrajectorySlice`: for a
  level `c` with `f q < c < f p`, following the flow to the level `c` is a bijection
  from the slice onto `Wᵘ(p) ∩ Wˢ(q) ∩ {f = c}`: every such level sees the same trajectories.
  So a sum over the slice of a function that is constant along orbits is the same sum over any
  such level (`SymplecticGeometry.finsum_mem_negGradientTrajectorySlice_eq_of_level`).
* `SymplecticGeometry.IsMorseSmaleGradient.finite_negGradientTrajectorySlice`: for a Morse
  function with Morse–Smale negative gradient and `ind p = ind q + 1`, the middle-level slice is
  finite. It is the case of the middle level of
  `SymplecticGeometry.IsMorseSmaleGradient.finite_unstableSet_inter_stableSet_inter_level`
  (`SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Index`), as Tau Ceti's
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.finite_morseTrajectorySlice`
  (`TauCeti/Geometry/Manifold/Morse/Boundary/Basic.lean`) is for an adapted Morse–Smale
  pseudo-gradient. This file's slice is the analogue of
  `TauCeti.IsAdaptedPseudoGradient.morseTrajectorySlice` there.

## References

* [A. Banyaga and D. Hurtubise, *Lectures on Morse Homology*][BanyagaHurtubise2004], Chapter 6
  (the spaces of gradient flow lines between two critical points, represented on a level).
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.1.
-/

public section

open Bundle Set TauCeti
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {p q z : M} {c : ℝ}

/-- **The middle-level slice of trajectories.** The points of `Wᵘ(p) ∩ Wˢ(q)`, for the negative
gradient flow of `f`, on the level `{f = (f p + f q) / 2}`. For `p ≠ q` each trajectory from `p`
to `q` meets this level exactly once, so the slice has one point on each trajectory. This is the
analogue for the negative gradient of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.morseTrajectorySlice`. -/
noncomputable def negGradientTrajectorySlice (p q : M) : Set M :=
  (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
    {z | f z = (f p + f q) / 2}

theorem negGradientTrajectorySlice_def (p q : M) :
    negGradientTrajectorySlice g hf p q =
      (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
        {z | f z = (f p + f q) / 2} :=
  (rfl)

@[simp]
theorem mem_negGradientTrajectorySlice :
    z ∈ negGradientTrajectorySlice g hf p q ↔
      z ∈ (negGradientFlow g hf).unstableSet p ∧ z ∈ (negGradientFlow g hf).stableSet q ∧
        f z = (f p + f q) / 2 := by
  simp only [negGradientTrajectorySlice_def, mem_inter_iff, mem_ofPred_eq, and_assoc]

/-- The points of the middle-level slice lie on trajectories from `p` to `q`. -/
theorem negGradientTrajectorySlice_subset (p q : M) :
    negGradientTrajectorySlice g hf p q ⊆
      (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q := by
  rw [negGradientTrajectorySlice_def]
  exact inter_subset_left

/-- **The level of the slice does not matter.** For `p ≠ q` and a value `c` with
`f q < c < f p`, sending a point of the middle-level slice from `p` to `q` to the point of its
orbit under the negative gradient flow on the level `{f = c}` is a bijection onto
`Wᵘ(p) ∩ Wˢ(q) ∩ {f = c}`. -/
theorem bijOn_negGradientFlow_levelCrossingTime_negGradientTrajectorySlice (hpq : p ≠ q)
    (hc : f q < c ∧ c < f p) :
    BijOn (fun x ↦ negGradientFlow g hf (Flow.levelCrossingTime (negGradientFlow g hf) f c x) x)
      (negGradientTrajectorySlice g hf p q)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
        {x | f x = c}) := by
  rw [negGradientTrajectorySlice_def]
  exact bijOn_negGradientFlow_levelCrossingTime g hf hpq
    ⟨by linarith [hc.1, hc.2], by linarith [hc.1, hc.2]⟩ hc

/-- **Sums over the trajectories do not depend on the level.** For `p ≠ q`, a value `c` with
`f q < c < f p`, and a function `F` that is constant along the orbits of the points of the
middle-level slice, the sum of `F` over the middle-level slice from `p` to `q` is its sum over
`Wᵘ(p) ∩ Wˢ(q) ∩ {f = c}`. -/
theorem finsum_mem_negGradientTrajectorySlice_eq_of_level {N : Type*} [AddCommMonoid N]
    (F : M → N) (hpq : p ≠ q) (hc : f q < c ∧ c < f p)
    (hF : ∀ z ∈ negGradientTrajectorySlice g hf p q, ∀ t, F (negGradientFlow g hf t z) = F z) :
    ∑ᶠ z ∈ negGradientTrajectorySlice g hf p q, F z =
      ∑ᶠ z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
        {x | f x = c}, F z :=
  finsum_mem_eq_of_bijOn _ (bijOn_negGradientFlow_levelCrossingTime_negGradientTrajectorySlice
    g hf hpq hc) fun z hz ↦ (hF z hz _).symm

namespace IsMorseSmaleGradient

variable {g}

/-- **Finitely many rigid trajectories.** Let `f` be a Morse function whose negative gradient for
`g` is Morse–Smale, and `p`, `q` points of `M` with `ind p = ind q + 1`. Then the middle-level
slice of trajectories from `p` to `q` is finite: only finitely many trajectories run from `p`
to `q`. -/
theorem finite_negGradientTrajectorySlice (h : IsMorseSmaleGradient g f)
    (hmorse : IsMorse 𝓘(ℝ, E) f)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) :
    (negGradientTrajectorySlice g hf p q).Finite := by
  rw [negGradientTrajectorySlice_def]
  exact h.finite_unstableSet_inter_stableSet_inter_level hf hmorse hind _

end IsMorseSmaleGradient

end SymplecticGeometry

end
