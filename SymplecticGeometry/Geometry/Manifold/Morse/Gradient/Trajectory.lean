/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.GradientMorseSmale
public import TauCeti.Dynamics.Flow.ConnectingOrbit
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality
import TauCeti.Dynamics.Flow.LevelCrossing
import TauCeti.Geometry.Manifold.PullbackGroupoid

/-!
# Trajectories of a negative gradient flow between two points and the levels they cross

Let `M` be a compact boundaryless manifold modelled on a finite-dimensional real space, `g` a
smooth Riemannian metric on `M`, `f` a `C²` function and
`φ = SymplecticGeometry.negGradientFlow g hf` the flow of `-∇f`. Along an orbit of `φ` the
derivative of `f` is `-‖∇f‖²`, so `f` strictly decreases along every orbit that is not a rest
point (`SymplecticGeometry.strictAnti_negGradientFlow`, by Tau Ceti's
`IsMIntegralCurve.strictAnti_comp_neg_mgradient`). An orbit from a point `a` to a point
`b ≠ a` is not a rest point, so for `z ∈ Wᵘ(a) ∩ Wˢ(b)`:

* `t ↦ f (φ t z)` is strictly antitone
  (`SymplecticGeometry.strictAnti_negGradientFlow_of_mem_unstableSet_inter_stableSet`), and
  `f b < f z < f a`
  (`SymplecticGeometry.mem_Ioo_of_mem_unstableSet_inter_stableSet_negGradientFlow`);
* the orbit of `z` meets each level `{f = c}` with `f b < c < f a` exactly once
  (`SymplecticGeometry.existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet`);
* the action map `(t, z) ↦ (φ t z, z)` on `Wᵘ(a) ∩ Wˢ(b)`, with its subspace topology, is proper
  (`SymplecticGeometry.isProperMap_negGradientFlow_restrict_pair`);
* the space of unparametrized trajectories from `a` to `b`, the quotient of `Wᵘ(a) ∩ Wˢ(b)` by
  `Flow.connectingOrbitSetoid`, is homeomorphic to the level slice `Wᵘ(a) ∩ Wˢ(b) ∩ {f = c}` for
  each such `c`, a point of the slice going to its orbit class
  (`SymplecticGeometry.exists_negGradientFlow_orbitQuotient_homeomorph_levelSlice`).

The points `a` and `b` need not be critical points of `f`, and nothing is assumed of the critical
points: no nondegeneracy, no adaptedness of `g`, no transversality.

When the negative gradient is Morse–Smale (`SymplecticGeometry.IsMorseSmaleGradient`) and `a`,
`b` are nondegenerate critical points, the slices of
`SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality` give more, in the namespace
`SymplecticGeometry.IsMorseSmaleGradient`:

* if some trajectory runs from `a` to `b`, the space of unparametrized trajectories is a smooth
  manifold of dimension `ind a - ind b - 1`, with the charts of a level slice carried over by the
  homeomorphism above (`exists_isManifold_orbitQuotient`);
* if `ind a ≤ ind b`, that space is empty (`isEmpty_orbitQuotient`).

The first two items are the generic `Flow.strictAnti_apply_flow_of_mem_unstableSet_inter_stableSet`
and `Flow.mem_Ioo_of_mem_unstableSet_inter_stableSet`, the last two Tau Ceti's
`Flow.isProperMap_restrict_pair` and `Flow.orbitQuotientHomeomorphLevelSlice`
(`TauCeti/Dynamics/Flow/LevelCrossing.lean`). The proofs follow those of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.strictAnti_flow_of_mem_unstableSet_inter_stableSet`,
`TauCeti.IsAdaptedPseudoGradient.mem_Ioo_of_mem_unstableSet_inter_stableSet` and
`TauCeti.IsAdaptedPseudoGradient.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet`
(`TauCeti/Geometry/Manifold/Morse/Stable/LevelSlice.lean`), and of
`TauCeti.IsAdaptedPseudoGradient.isProperMap_restrict_pair` and
`TauCeti.IsAdaptedPseudoGradient.exists_orbitQuotient_homeomorph_levelSlice`
(`TauCeti/Geometry/Manifold/Morse/Stable/TrajectorySpace.lean`), for the negative gradient of an
arbitrary metric in place of an adapted pseudo-gradient. So does the proof of
`exists_isManifold_orbitQuotient`, which follows Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_isManifold_orbitQuotient` in the same file.

## References

* [A. Banyaga and D. Hurtubise, *Lectures on Morse Homology*][BanyagaHurtubise2004], Chapter 6
  (the spaces of gradient flow lines between two critical points, represented on a level).
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.1.
-/

public section

open Bundle Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ} {a b z : M} {c : ℝ}

/-- **`f` strictly decreases along a trajectory between two distinct points.** For a point `z`
whose orbit under the negative gradient flow `φ` of `f` runs from `a` to `b ≠ a`, the function
`t ↦ f (φ t z)` is strictly antitone. -/
theorem strictAnti_negGradientFlow_of_mem_unstableSet_inter_stableSet
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hab : a ≠ b)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b) :
    StrictAnti fun t ↦ f (negGradientFlow g hf t z) :=
  Flow.strictAnti_apply_flow_of_mem_unstableSet_inter_stableSet
    (fun _ ↦ strictAnti_negGradientFlow g hf) hab hz

/-- **A trajectory between two distinct points lies strictly between their values.** A point `z`
whose orbit under the negative gradient flow of `f` runs from `a` to `b ≠ a` satisfies
`f b < f z < f a`. -/
theorem mem_Ioo_of_mem_unstableSet_inter_stableSet_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hab : a ≠ b)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b) :
    f z ∈ Ioo (f b) (f a) :=
  Flow.mem_Ioo_of_mem_unstableSet_inter_stableSet (fun _ ↦ strictAnti_negGradientFlow g hf)
    hf.continuous.continuousAt hf.continuous.continuousAt hab hz

/-- **A trajectory between two distinct points crosses each intermediate level once.** The orbit
of a point `z` that runs from `a` to `b ≠ a` under the negative gradient flow of `f` meets the
level `{f = c}`, for each `c` with `f b < c < f a`, at exactly one time. -/
theorem existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hab : a ≠ b)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b)
    (hc : f b < c ∧ c < f a) :
    ∃! t : ℝ, f (negGradientFlow g hf t z) = c :=
  Flow.existsUnique_apply_flow_eq_of_mem_unstableSet_inter_stableSet
    (hf.continuous.comp ((negGradientFlow g hf).continuous continuous_id continuous_const))
    hf.continuous.continuousAt hf.continuous.continuousAt
    (strictAnti_negGradientFlow_of_mem_unstableSet_inter_stableSet g hf hab hz) hz hc

/-- **Time translation on trajectories is a proper action.** For distinct points `a` and `b`, the
action map `(t, z) ↦ (φ t z, z)` of the negative gradient flow `φ` of `f` on `Wᵘ(a) ∩ Wˢ(b)`,
with its subspace topology, is proper. -/
theorem isProperMap_negGradientFlow_restrict_pair (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hab : a ≠ b) :
    IsProperMap fun tz : ℝ × ↥((negGradientFlow g hf).unstableSet a ∩
        (negGradientFlow g hf).stableSet b) ↦
      (((negGradientFlow g hf).restrict
        ((negGradientFlow g hf).isInvariant_unstableSet_inter_stableSet a b)) tz.1 tz.2, tz.2) := by
  -- Every trajectory from `a` to `b` meets the level halfway between `f b` and `f a`.
  have hex (z) (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩
      (negGradientFlow g hf).stableSet b) :
      ∃ t, f (negGradientFlow g hf t z) = (f a + f b) / 2 := by
    have h := mem_Ioo_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hab hz
    exact (existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet g hf hab hz
      ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩).exists
  exact Flow.isProperMap_restrict_pair
    ((negGradientFlow g hf).isInvariant_unstableSet_inter_stableSet a b)
    hf.continuous.continuousOn
    (fun _ hz ↦ strictAnti_negGradientFlow_of_mem_unstableSet_inter_stableSet g hf hab hz) hex

/-- **Unparametrized trajectories are a level slice.** For distinct points `a` and `b` and a value
`c` with `f b < c < f a`, the space of unparametrized trajectories from `a` to `b` of the negative
gradient flow of `f` is homeomorphic to the level slice `Wᵘ(a) ∩ Wˢ(b) ∩ {f = c}`, by a
homeomorphism whose inverse sends a point of the slice to its orbit class. -/
theorem exists_negGradientFlow_orbitQuotient_homeomorph_levelSlice
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hab : a ≠ b) (hc : f b < c ∧ c < f a) :
    ∃ e : Quotient (Flow.connectingOrbitSetoid (negGradientFlow g hf) a b) ≃ₜ
        ↥((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩
          {x | f x = c}),
      ∀ y, e.symm y = Quotient.mk _ ⟨y.val, y.property.1⟩ :=
  ⟨_, Flow.orbitQuotientHomeomorphLevelSlice_symm_apply
    ((negGradientFlow g hf).isInvariant_unstableSet_inter_stableSet a b)
    hf.continuous.continuousOn
    (fun _ hz ↦ strictAnti_negGradientFlow_of_mem_unstableSet_inter_stableSet g hf hab hz)
    fun _ hz ↦ (existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet g hf hab hz
      hc).exists⟩

namespace IsMorseSmaleGradient

/-- **No unparametrized trajectory runs up in index.** Let the negative gradient of `f` for `g` be
Morse–Smale, and `a ≠ b` nondegenerate critical points of `f` with `ind a ≤ ind b`. Then the
space of unparametrized trajectories from `a` to `b` is empty. -/
theorem isEmpty_orbitQuotient (h : IsMorseSmaleGradient g f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a)
    (hb : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f b) (hab : a ≠ b)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f a ≤ manifoldMorseIndex 𝓘(ℝ, E) f b) :
    IsEmpty (Quotient (Flow.connectingOrbitSetoid (negGradientFlow g hf) a b)) :=
  ⟨fun γ ↦ Quotient.inductionOn γ fun z ↦
    (h.manifoldMorseIndex_lt hf ha hb hab z.property).not_ge hind⟩

/-- **The space of unparametrized trajectories is a smooth manifold.** Let the negative gradient
of `f` for `g` be Morse–Smale, and `a ≠ b` nondegenerate critical points of `f` joined by some
trajectory. Then the space of unparametrized trajectories from `a` to `b` carries the structure of
a smooth manifold modelled on a subspace `L` of `E` of dimension `ind a - ind b - 1`. The
statement records only that such a structure exists; the one built is that of the level slice at
`c = (f a + f b) / 2`
(`IsMorseSmaleGradient.exists_isSmoothEmbedding_unstableSet_inter_stableSet_level`),
carried over by the homeomorphism
`SymplecticGeometry.exists_negGradientFlow_orbitQuotient_homeomorph_levelSlice`. -/
theorem exists_isManifold_orbitQuotient (h : IsMorseSmaleGradient g f)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a)
    (hb : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f b) (hab : a ≠ b)
    (hne : ((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b).Nonempty) :
    ∃ L : Submodule ℝ E,
      Module.finrank ℝ L + manifoldMorseIndex 𝓘(ℝ, E) f b + 1 =
        manifoldMorseIndex 𝓘(ℝ, E) f a ∧
      ∃ C : ChartedSpace L (Quotient (Flow.connectingOrbitSetoid (negGradientFlow g hf) a b)),
        letI := C
        IsManifold 𝓘(ℝ, L) ∞
          (Quotient (Flow.connectingOrbitSetoid (negGradientFlow g hf) a b)) := by
  obtain ⟨z, hz⟩ := hne
  have hfz := mem_Ioo_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hab hz
  -- The orbit of `z` crosses the level halfway between `f b` and `f a`, so its slice is nonempty.
  have hc : f b < (f a + f b) / 2 ∧ (f a + f b) / 2 < f a := by
    constructor <;> linarith [hfz.1, hfz.2]
  obtain ⟨t, ht⟩ :=
    (existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet g hf hab hz hc).exists
  have hzt : negGradientFlow g hf t z ∈
      (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b :=
    (negGradientFlow g hf).isInvariant_unstableSet_inter_stableSet a b t hz
  obtain ⟨L, hL, C, hC, -⟩ :=
    h.exists_isSmoothEmbedding_unstableSet_inter_stableSet_level hf ha hb hab ⟨_, hzt, ht⟩
  obtain ⟨e, -⟩ := exists_negGradientFlow_orbitQuotient_homeomorph_levelSlice g hf hab hc
  let := C
  exact ⟨L, hL, e.pullbackChartedSpace, e.pullback_isManifold _ _⟩

end IsMorseSmaleGradient

end SymplecticGeometry

end
