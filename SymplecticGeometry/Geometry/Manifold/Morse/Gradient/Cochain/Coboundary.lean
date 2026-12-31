/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Trajectory
import Mathlib.Algebra.BigOperators.Finprod
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Compact
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Index
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality
import TauCeti.Geometry.Manifold.Morse.CriticalPoints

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
  level `c` strictly between `f q` and `f p`, following the flow to the level `c` is a bijection
  from the slice onto `Wᵘ(p) ∩ Wˢ(q) ∩ {f = c}`: every such level sees the same trajectories.
  So a sum over the slice of a function that is constant along orbits is the same sum over any
  such level (`SymplecticGeometry.finsum_mem_negGradientTrajectorySlice_eq_of_level`).
* `SymplecticGeometry.IsMorseSmaleGradient.finite_unstableSet_inter_stableSet_inter_level` and
  `SymplecticGeometry.IsMorseSmaleGradient.finite_negGradientTrajectorySlice`: for a Morse
  function with Morse–Smale negative gradient and `ind p = ind q + 1`, every level slice of
  `Wᵘ(p) ∩ Wˢ(q)`, in particular the middle one, is finite.

The finiteness is proved on a level `c` that is not a critical value. There the slice is closed:
it is read off the records of broken trajectories on the one level `c`, which form a closed set
(`SymplecticGeometry.isClosed_brokenTrajectoryRecords_negGradientFlow`), and which in consecutive
index are records of unbroken trajectories
(`IsMorseSmaleGradient.brokenTrajectoryRecords_negGradientFlow_eq_trajectoryRecords`). It is
also discrete, a submanifold of dimension zero
(`SymplecticGeometry.IsMorseSmaleGradient.isDiscrete_unstableSet_inter_stableSet_level`). So it
is finite, and following the flow between levels
(`SymplecticGeometry.bijOn_negGradientFlow_levelCrossingTime`) carries this to every level
between `f q` and `f p`. Tau Ceti proves the same finiteness for an adapted Morse–Smale
pseudo-gradient in `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.finite_morseTrajectorySlice`
(`TauCeti/Geometry/Manifold/Morse/Boundary/Basic.lean`), and this file's slice is the analogue
of `TauCeti.IsAdaptedPseudoGradient.morseTrajectorySlice` there.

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

/-- **The level of the slice does not matter.** For `p ≠ q` and a value `c` strictly between
`f q` and `f p`, sending a point of the middle-level slice from `p` to `q` to the point of its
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

/-- **Sums over the trajectories do not depend on the level.** For `p ≠ q`, a value `c` strictly
between `f q` and `f p`, and a function `F` that is constant along the orbits of the points of the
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

/-- In consecutive index, a level slice on a level that is not a critical value is closed: it is
the set of records of broken trajectories on that one level. -/
private theorem isClosed_unstableSet_inter_stableSet_inter_level_of_forall_ne
    (h : IsMorseSmaleGradient g f) (hmorse : IsMorse 𝓘(ℝ, E) f) (hpq : p ≠ q)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f p ≤ manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
    (hcrit : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, c ≠ f y) :
    IsClosed ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      {x | f x = c}) := by
  have hset : (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      {x | f x = c} = (fun x (_ : Unit) ↦ x) ⁻¹'
        (negGradientFlow g hf).brokenTrajectoryRecords f p q fun _ ↦ c := by
    rw [h.brokenTrajectoryRecords_negGradientFlow_eq_trajectoryRecords hf hmorse hpq hind]
    ext x
    simp only [mem_preimage, Flow.mem_trajectoryRecords, mem_inter_iff, mem_ofPred_eq,
      forall_const]
    constructor
    · rintro ⟨hx, hxc⟩
      exact ⟨x, hx, hxc, 0, Flow.map_zero_apply _ x⟩
    · rintro ⟨y, hy, hxc, t, rfl⟩
      exact ⟨(negGradientFlow g hf).isInvariant_unstableSet_inter_stableSet p q t
        ⟨hy.1, hy.2⟩, hxc⟩
  rw [hset]
  exact (isClosed_brokenTrajectoryRecords_negGradientFlow g hf hmorse.finite_criticalPoints
    fun _ ↦ hcrit).preimage (continuous_pi fun _ ↦ continuous_id)

/-- **Finiteness of the index-one trajectories on a level.** Let `f` be a Morse function whose
negative gradient for `g` is Morse–Smale, and `p`, `q` points of `M` with `ind p = ind q + 1`.
Then for every value `c` the level slice `Wᵘ(p) ∩ Wˢ(q) ∩ {f = c}` is finite. It is empty unless
`c` lies strictly between `f q` and `f p`. -/
theorem finite_unstableSet_inter_stableSet_inter_level (h : IsMorseSmaleGradient g f)
    (hmorse : IsMorse 𝓘(ℝ, E) f)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) (c : ℝ) :
    ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      {x | f x = c}).Finite := by
  have hpq : p ≠ q := by rintro rfl; omega
  by_cases hc : f q < c ∧ c < f p
  swap
  · -- Outside `(f q, f p)` the slice is empty.
    refine finite_empty.subset fun y hy ↦ hc ?_
    exact hy.2 ▸ mem_Ioo_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hpq hy.1
  rcases eq_empty_or_nonempty ((negGradientFlow g hf).unstableSet p ∩
    (negGradientFlow g hf).stableSet q ∩ {x | f x = c}) with he | ⟨z, hz⟩
  · rw [he]
    exact finite_empty
  -- The ends of a trajectory are critical points, hence nondegenerate.
  have hp := hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
    ((forall_negGradientFlow_eq_self_iff g hf).1 (Flow.fixed_of_mem_unstableSet hz.1.1))
  have hq := hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
    ((forall_negGradientFlow_eq_self_iff g hf).1 (Flow.fixed_of_mem_stableSet hz.1.2))
  -- Choose a level `c'` between `f q` and `f p` that is not a critical value.
  obtain ⟨c', hc', hc'crit⟩ := (Ioo_infinite (hc.1.trans hc.2)).exists_notMem_finite
    (hmorse.finite_criticalPoints.image f)
  have hfin : ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      {x | f x = c'}).Finite :=
    (isClosed_unstableSet_inter_stableSet_inter_level_of_forall_ne hf h hmorse hpq hind.le
      fun y hy hy' ↦ hc'crit ⟨y, hy, hy'.symm⟩).isCompact.finite
      (h.isDiscrete_unstableSet_inter_stableSet_level hf hp hq hind c')
  -- Following the flow to the level `c'` is a bijection from the slice at `c`.
  exact (bijOn_negGradientFlow_levelCrossingTime g hf hpq hc hc').finite_iff_finite.2 hfin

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
