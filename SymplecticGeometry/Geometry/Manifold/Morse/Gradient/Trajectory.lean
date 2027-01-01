/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.MorseSmale
public import TauCeti.Dynamics.Flow.ConnectingOrbit
public import TauCeti.Dynamics.Flow.LevelCrossing
public import TauCeti.Geometry.Manifold.PullbackGroupoid
import SymplecticGeometry.Geometry.Manifold.Flow.LevelCrossing
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.IsManifold.Basic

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
* a point of `Wᵘ(a)` with `f a ≤ f z`, or of `Wˢ(a)` with `f z ≤ f a`, is `a`
  (`SymplecticGeometry.eq_of_mem_unstableSet_of_le_negGradientFlow`,
  `SymplecticGeometry.eq_of_mem_stableSet_of_le_negGradientFlow`), so a point of `Wᵘ(a)`, or
  of `Wˢ(a)`, other than `a` lies strictly below `a`, or above it
  (`SymplecticGeometry.lt_of_mem_unstableSet_of_ne_negGradientFlow`,
  `SymplecticGeometry.lt_of_mem_stableSet_of_ne_negGradientFlow`);
* the orbit of `z` meets each level `{f = c}` with `f b < c < f a` exactly once
  (`SymplecticGeometry.existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet`);
* the action map `(t, z) ↦ (φ t z, z)` on `Wᵘ(a) ∩ Wˢ(b)`, with its subspace topology, is proper
  (`SymplecticGeometry.isProperMap_negGradientFlow_restrict_pair`);
* the space of unparametrized trajectories from `a` to `b`, the quotient of `Wᵘ(a) ∩ Wˢ(b)` by
  `Flow.connectingOrbitSetoid`, is homeomorphic to the level slice `Wᵘ(a) ∩ Wˢ(b) ∩ {f = c}` for
  each such `c`, a point of the slice going to its orbit class
  (`SymplecticGeometry.exists_negGradientFlow_orbitQuotient_homeomorph_levelSlice`);
* for two such values `c` and `c'`, following orbits from the level `{f = c}` to `{f = c'}` is a
  bijection between the two level slices
  (`SymplecticGeometry.bijOn_negGradientFlow_levelCrossingTime`, by Tau Ceti's
  `Flow.bijOn_flow_levelCrossingTime`).

Near a point `z` of `Wᵘ(a) ∩ Wˢ(b)`, orbits meet a level `{f = c'}` with `f b < c' < f a` at most
once, the orbit of `z` meets it, and `df (-∇f) < 0` where it does
(`SymplecticGeometry.eventually_subsingleton_and_exists_and_mvfderiv_lt_zero_negGradientFlow`):
what the general results on the crossing time ask of the level. For `f` of class `C^(n+1)`,
`1 ≤ n`, these results show that the flow also moves the slices smoothly:

* following orbits to the level `{f = c'}` is a `C^n` map of `M` near each point of
  `Wᵘ(a) ∩ Wˢ(b)` (`SymplecticGeometry.contMDiffAt_negGradientFlow_levelCrossingTime`), by the
  implicit function theorem for the crossing time
  (`TauCeti.contMDiffAt_flow_levelCrossingTime`, in
  `SymplecticGeometry.Geometry.Manifold.Flow.LevelCrossing`), since `df (-∇f) < 0` off the
  critical points;
* the derivative at a point of `Wᵘ(a) ∩ Wˢ(b)` of that map has kernel the line through the
  velocity `-∇f` (`SymplecticGeometry.ker_mfderiv_negGradientFlow_levelCrossingTime`, by
  `TauCeti.ker_mfderiv_flow_levelCrossingTime`); that derivative is `u ↦ dτ u • (-∇f) + Dφ_T u`,
  with `τ` the crossing time and `T` its value
  (`SymplecticGeometry.mfderiv_negGradientFlow_levelCrossingTime_apply`, by
  `TauCeti.mfderiv_flow_levelCrossingTime_apply`), and `dτ (-∇f) = -1`
  (`SymplecticGeometry.mvfderiv_levelCrossingTime_negGradientFlow_apply_neg_mgradient`, by
  `TauCeti.mvfderiv_levelCrossingTime_apply_self`); in closed form,
  `dτ u = -df_x (Dφ_T u) / df_x (-∇f x)` at `x = φ T z`
  (`SymplecticGeometry.mvfderiv_levelCrossingTime_negGradientFlow_apply`, by
  `TauCeti.mvfderiv_levelCrossingTime_apply`), at the time `T`, which is the one time at which the
  orbit of `z` is on the level (`SymplecticGeometry.levelCrossingTime_negGradientFlow_eq`);
* so, for any `C^n` structures on two level slices for which the inclusions into `M` are smooth
  embeddings, Tau Ceti's `Flow.levelSliceHomeomorph` between them is a `C^n` diffeomorphism
  (`SymplecticGeometry.negGradientFlowLevelSliceDiffeomorph`), an instance of the library's
  `Flow.levelSliceDiffeomorph` (`SymplecticGeometry.Geometry.Manifold.Flow.LevelCrossing`);
* the structures that the space of unparametrized trajectories gets from the two slices agree:
  the identity is a diffeomorphism between them
  (`SymplecticGeometry.exists_diffeomorph_orbitQuotient_eq_id`).

The points `a` and `b` need not be critical points of `f`, and nothing is assumed of the critical
points: no nondegeneracy, no adaptedness of `g`, no transversality.

When the negative gradient is Morse–Smale (`SymplecticGeometry.IsMorseSmaleGradient`) and `a`,
`b` are nondegenerate critical points, the slices of
`SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality` give more, in the namespace
`SymplecticGeometry.IsMorseSmaleGradient`:

* if some trajectory runs from `a` to `b`, the space of unparametrized trajectories is a smooth
  manifold of dimension `ind a - ind b - 1`, with the charts of a level slice carried over by the
  homeomorphism above (`exists_isManifold_orbitQuotient`); by the previous paragraph, the level
  does not matter up to diffeomorphism;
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
The proof of `contMDiffAt_negGradientFlow_levelCrossingTime` follows that of the library's
`TauCeti.IsAdaptedPseudoGradient.contMDiffAt_levelPoint`
(`SymplecticGeometry.Geometry.Manifold.Morse.Stable.LevelSlice`), for the negative gradient of an
arbitrary metric in place of an adapted pseudo-gradient.

## Implementation notes

A level slice that is only a set, as in `bijOn_negGradientFlow_levelCrossingTime`, is written
`Wᵘ(a) ∩ Wˢ(b) ∩ f ⁻¹' {c}`. A level slice that is a type, carrying a topology or a charted space
structure, is written with `{x | f x = c}`, the form of Tau Ceti's
`Flow.orbitQuotientHomeomorphLevelSlice` and `Flow.levelSliceHomeomorph`, on which the library's
`Flow.levelSliceDiffeomorph` is built: the two forms are
equal only after unfolding the membership in `{c}`, so instance search does not identify the two
subtypes.

## References

* [A. Banyaga and D. Hurtubise, *Lectures on Morse Homology*][BanyagaHurtubise2004], Chapter 6
  (the spaces of gradient flow lines between two critical points, represented on a level).
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.1.
-/

public section

open Bundle Filter Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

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

/-- **A point of the unstable set of `a` at a level at least `f a` is `a`.** For the negative
gradient flow of `f`, a point `z` of `Wᵘ(a)` with `f a ≤ f z` is `a`. -/
theorem eq_of_mem_unstableSet_of_le_negGradientFlow (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a) (hle : f a ≤ f z) : z = a :=
  Flow.eq_of_mem_unstableSet_of_le (fun _ ↦ strictAnti_negGradientFlow g hf)
    hf.continuous.continuousAt hz hle

/-- **A point of the stable set of `a` at a level at most `f a` is `a`.** For the negative
gradient flow of `f`, a point `z` of `Wˢ(a)` with `f z ≤ f a` is `a`. -/
theorem eq_of_mem_stableSet_of_le_negGradientFlow (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hz : z ∈ (negGradientFlow g hf).stableSet a) (hle : f z ≤ f a) : z = a :=
  Flow.eq_of_mem_stableSet_of_le (fun _ ↦ strictAnti_negGradientFlow g hf)
    hf.continuous.continuousAt hz hle

/-- **A point of the unstable set of `a` other than `a` lies strictly below `a`.** For the
negative gradient flow of `f`, a point `z ≠ a` of `Wᵘ(a)` satisfies `f z < f a`. -/
theorem lt_of_mem_unstableSet_of_ne_negGradientFlow (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a) (hne : z ≠ a) : f z < f a :=
  Flow.lt_of_mem_unstableSet_of_ne (fun _ ↦ strictAnti_negGradientFlow g hf)
    hf.continuous.continuousAt hz hne

/-- **A point of the stable set of `a` other than `a` lies strictly above `a`.** For the
negative gradient flow of `f`, a point `z ≠ a` of `Wˢ(a)` satisfies `f a < f z`. -/
theorem lt_of_mem_stableSet_of_ne_negGradientFlow (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hz : z ∈ (negGradientFlow g hf).stableSet a) (hne : z ≠ a) : f a < f z :=
  Flow.lt_of_mem_stableSet_of_ne (fun _ ↦ strictAnti_negGradientFlow g hf)
    hf.continuous.continuousAt hz hne

/-- **A trajectory between two distinct points crosses each intermediate level once.** The orbit
of a point `z` that runs from `a` to `b` under the negative gradient flow of `f` meets the
level `{f = c}`, for each `c` with `f b < c < f a`, at exactly one time. Such
a `c` exists only if `a ≠ b`. -/
theorem existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b)
    (hc : f b < c ∧ c < f a) :
    ∃! t : ℝ, f (negGradientFlow g hf t z) = c :=
  have hab : a ≠ b := ne_of_apply_ne f (hc.1.trans hc.2).ne'
  Flow.existsUnique_apply_flow_eq_of_mem_unstableSet_inter_stableSet
    (hf.continuous.comp ((negGradientFlow g hf).continuous_eval_const _))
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
    exact (existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet g hf hz
      ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩).exists
  exact Flow.isProperMap_restrict_pair
    ((negGradientFlow g hf).isInvariant_unstableSet_inter_stableSet a b)
    hf.continuous.continuousOn
    (fun _ hz ↦ strictAnti_negGradientFlow_of_mem_unstableSet_inter_stableSet g hf hab hz) hex

/-- **Unparametrized trajectories are a level slice.** For points `a` and `b` and a value
`c` with `f b < c < f a`, the space of unparametrized trajectories from `a` to `b` of the negative
gradient flow of `f` is homeomorphic to the level slice `Wᵘ(a) ∩ Wˢ(b) ∩ {f = c}`, by a
homeomorphism whose inverse sends a point of the slice to its orbit class. -/
theorem exists_negGradientFlow_orbitQuotient_homeomorph_levelSlice
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hc : f b < c ∧ c < f a) :
    ∃ e : Quotient (Flow.connectingOrbitSetoid (negGradientFlow g hf) a b) ≃ₜ
        ↥((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩
          {x | f x = c}),
      ∀ y, e.symm y = Quotient.mk _ ⟨y.val, y.property.1⟩ :=
  have hab : a ≠ b := ne_of_apply_ne f (hc.1.trans hc.2).ne'
  ⟨_, Flow.orbitQuotientHomeomorphLevelSlice_symm_apply
    ((negGradientFlow g hf).isInvariant_unstableSet_inter_stableSet a b)
    hf.continuous.continuousOn
    (fun _ hz ↦ strictAnti_negGradientFlow_of_mem_unstableSet_inter_stableSet g hf hab hz)
    fun _ hz ↦ (existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet g hf hz
      hc).exists⟩

/-- **Following the flow is a bijection between level slices of trajectories.** For
two values `c`, `c'` strictly between `f b` and `f a`, sending a point of
`Wᵘ(a) ∩ Wˢ(b) ∩ f ⁻¹' {c}` to the point of its orbit under the negative gradient flow on the level
`{f = c'}` is a bijection onto `Wᵘ(a) ∩ Wˢ(b) ∩ f ⁻¹' {c'}`. -/
theorem bijOn_negGradientFlow_levelCrossingTime (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {c' : ℝ} (hc : f b < c ∧ c < f a) (hc' : f b < c' ∧ c' < f a) :
    BijOn (fun x ↦ negGradientFlow g hf (Flow.levelCrossingTime (negGradientFlow g hf) f c' x) x)
      ((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩
        f ⁻¹' {c})
      ((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩
        f ⁻¹' {c'}) :=
  have hab : a ≠ b := ne_of_apply_ne f (hc.1.trans hc.2).ne'
  Flow.bijOn_flow_levelCrossingTime
    ((negGradientFlow g hf).isInvariant_unstableSet_inter_stableSet a b)
    (fun _ hz ↦ strictAnti_negGradientFlow_of_mem_unstableSet_inter_stableSet g hf hab hz)
    (fun _ hz ↦ (existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet g hf hz
      hc).exists)
    (fun _ hz ↦ (existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet g hf hz
      hc').exists)

/-! ### Following the flow between two level slices -/

section LevelSlice

variable {F F' H H' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ F H}
  {J : ModelWithCorners ℝ F' H'} {n : ℕ∞} {c' : ℝ}

/-- **A trajectory crosses each level between its ends once and transversally.** Let `z` be a
point whose orbit under the negative gradient flow `φ` of `f` runs from `a` to `b`, and
`f b < c' < f a`. Then the orbit of each point near `z` meets the level `{f = c'}` at most once,
the orbit of `z` meets it, and `df_x (-∇f x) < 0` at the crossing point
`x = φ (Flow.levelCrossingTime φ f c' z) z`. These are the hypotheses on the level that the
general results on the crossing time, such as `TauCeti.contMDiffAt_flow_levelCrossingTime` and
`TauCeti.mvfderiv_levelCrossingTime_apply`, ask for at `z`. -/
theorem eventually_subsingleton_and_exists_and_mvfderiv_lt_zero_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b)
    (hc' : f b < c' ∧ c' < f a) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    (∀ᶠ y in 𝓝 z, {t | f (negGradientFlow g hf t y) = c'}.Subsingleton) ∧
      (∃ t, f (negGradientFlow g hf t z) = c') ∧
      mvfderiv 𝓘(ℝ, E) f
          (negGradientFlow g hf (Flow.levelCrossingTime (negGradientFlow g hf) f c' z) z)
          (-mgradient 𝓘(ℝ, E) f
            (negGradientFlow g hf (Flow.levelCrossingTime (negGradientFlow g hf) f c' z) z)) <
        0 :=
  have hab : a ≠ b := ne_of_apply_ne f (hc'.1.trans hc'.2).ne'
  -- `z` is not critical, and the crossing point lies on the same trajectory.
  ⟨eventually_subsingleton_negGradientFlow_eq g hf
      (notMem_criticalPoints_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hab hz) c',
    (existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet g hf hz hc').exists,
    mvfderiv_apply_neg_mgradient_lt_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf
      hab ((negGradientFlow g hf).isInvariant_unstableSet_inter_stableSet a b _ hz)⟩

/-- **Flowing to a level is smooth near a trajectory.** Let `f` be `C^(n+1)`, `1 ≤ n`, and `z` a
point whose orbit under the negative gradient flow `φ` of `f` runs from `a` to `b`. For
`f b < c' < f a`, the map `y ↦ φ (Flow.levelCrossingTime φ f c' y) y` of `M`, which follows each
orbit to the level `{f = c'}`, is `C^n` at `z`. -/
theorem contMDiffAt_negGradientFlow_levelCrossingTime (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hn : 1 ≤ n) (hfn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b)
    (hc' : f b < c' ∧ c' < f a) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) n
      (fun y ↦ negGradientFlow g hf (Flow.levelCrossingTime (negGradientFlow g hf) f c' y) y)
      z := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hcomplete := isCompleteVectorField_of_compactSpace (contMDiff_neg_mgradient_one hf)
  obtain ⟨huniq, hx, hgv⟩ :=
    eventually_subsingleton_and_exists_and_mvfderiv_lt_zero_negGradientFlow g hf hz hc'
  exact contMDiffAt_flow_levelCrossingTime hn (contMDiff_neg_mgradient hfn) hcomplete
    (flowOf_neg_mgradient_eq_negGradientFlow g hf)
    huniq hx ((hfn.of_le le_self_add) _) hgv.ne

/-- **The kernel of the derivative of the map to a level.** Let `z` be a point whose orbit under
the negative gradient flow `φ` of `f` runs from `a` to `b`, and `f b < c' < f a`. Then the
derivative at `z` of `y ↦ φ (Flow.levelCrossingTime φ f c' y) y` has kernel the line spanned by
the velocity `-∇f z`. -/
theorem ker_mfderiv_negGradientFlow_levelCrossingTime (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b)
    (hc' : f b < c' ∧ c' < f a) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
      (fun y ↦ negGradientFlow g hf (Flow.levelCrossingTime (negGradientFlow g hf) f c' y) y)
      z).ker = ℝ ∙ -mgradient 𝓘(ℝ, E) f z := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hcomplete := isCompleteVectorField_of_compactSpace (contMDiff_neg_mgradient_one hf)
  obtain ⟨huniq, hx, hgv⟩ :=
    eventually_subsingleton_and_exists_and_mvfderiv_lt_zero_negGradientFlow g hf hz hc'
  rw [← Pi.neg_apply]
  exact ker_mfderiv_flow_levelCrossingTime (contMDiff_neg_mgradient_one hf) hcomplete
    (flowOf_neg_mgradient_eq_negGradientFlow g hf)
    huniq hx ((hf.of_le one_le_two) _) hgv.ne

/-- **The derivative of the map to a level.** Let `z` be a point whose orbit under the negative
gradient flow `φ` of `f` runs from `a` to `b`, and `f b < c' < f a`; write
`τ = Flow.levelCrossingTime φ f c'` and `T = τ z`. Then the derivative at `z` of
`y ↦ φ (τ y) y` sends `u` to `dτ u • (-∇f) + Dφ_T u`, with `-∇f` taken at the crossing point
`φ T z`. -/
theorem mfderiv_negGradientFlow_levelCrossingTime_apply (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b)
    (hc' : f b < c' ∧ c' < f a) (u : TangentSpace 𝓘(ℝ, E) z) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
      (fun y ↦ negGradientFlow g hf (Flow.levelCrossingTime (negGradientFlow g hf) f c' y) y)
      z u =
      mvfderiv 𝓘(ℝ, E) (Flow.levelCrossingTime (negGradientFlow g hf) f c') z u •
          -mgradient 𝓘(ℝ, E) f
            (negGradientFlow g hf (Flow.levelCrossingTime (negGradientFlow g hf) f c' z) z) +
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
          (negGradientFlow g hf (Flow.levelCrossingTime (negGradientFlow g hf) f c' z)) z u := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hcomplete := isCompleteVectorField_of_compactSpace (contMDiff_neg_mgradient_one hf)
  obtain ⟨huniq, hx, hgv⟩ :=
    eventually_subsingleton_and_exists_and_mvfderiv_lt_zero_negGradientFlow g hf hz hc'
  rw [← Pi.neg_apply (f := mgradient 𝓘(ℝ, E) f)]
  exact mfderiv_flow_levelCrossingTime_apply (contMDiff_neg_mgradient_one hf) hcomplete
    (flowOf_neg_mgradient_eq_negGradientFlow g hf)
    huniq hx ((hf.of_le one_le_two) _) hgv.ne u

/-- **The time to a level decreases at unit rate along the flow.** Let `z` be a point whose orbit
under the negative gradient flow `φ` of `f` runs from `a` to `b`, and `f b < c' < f a`.
Then the derivative at `z` of the crossing time `Flow.levelCrossingTime φ f c'` in the direction
of the velocity `-∇f z` is `-1`. -/
theorem mvfderiv_levelCrossingTime_negGradientFlow_apply_neg_mgradient
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b)
    (hc' : f b < c' ∧ c' < f a) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    mvfderiv 𝓘(ℝ, E) (Flow.levelCrossingTime (negGradientFlow g hf) f c') z
      (-mgradient 𝓘(ℝ, E) f z) = -1 := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hcomplete := isCompleteVectorField_of_compactSpace (contMDiff_neg_mgradient_one hf)
  obtain ⟨huniq, hx, hgv⟩ :=
    eventually_subsingleton_and_exists_and_mvfderiv_lt_zero_negGradientFlow g hf hz hc'
  rw [← Pi.neg_apply (f := mgradient 𝓘(ℝ, E) f)]
  exact mvfderiv_levelCrossingTime_apply_self (contMDiff_neg_mgradient_one hf) hcomplete
    (flowOf_neg_mgradient_eq_negGradientFlow g hf)
    huniq hx ((hf.of_le one_le_two) _) hgv.ne

/-- **The derivative of the time to a level in closed form.** Let `z` be a point whose orbit
under the negative gradient flow `φ` of `f` runs from `a` to `b`, and `f b < c' < f a`;
write `τ = Flow.levelCrossingTime φ f c'`, `T = τ z` and `x = φ T z`. Then the derivative of `τ`
at `z` sends `u` to `-df_x (Dφ_T u) / df_x (-∇f x)`, where the denominator is negative
(`mvfderiv_apply_neg_mgradient_lt_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow`).
-/
theorem mvfderiv_levelCrossingTime_negGradientFlow_apply
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b)
    (hc' : f b < c' ∧ c' < f a) (u : TangentSpace 𝓘(ℝ, E) z) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    mvfderiv 𝓘(ℝ, E) (Flow.levelCrossingTime (negGradientFlow g hf) f c') z u =
      -mvfderiv 𝓘(ℝ, E) f
          (negGradientFlow g hf (Flow.levelCrossingTime (negGradientFlow g hf) f c' z) z)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
            (negGradientFlow g hf (Flow.levelCrossingTime (negGradientFlow g hf) f c' z)) z u) /
        mvfderiv 𝓘(ℝ, E) f
          (negGradientFlow g hf (Flow.levelCrossingTime (negGradientFlow g hf) f c' z) z)
          (-mgradient 𝓘(ℝ, E) f
            (negGradientFlow g hf (Flow.levelCrossingTime (negGradientFlow g hf) f c' z) z)) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hcomplete := isCompleteVectorField_of_compactSpace (contMDiff_neg_mgradient_one hf)
  obtain ⟨huniq, hx, hgv⟩ :=
    eventually_subsingleton_and_exists_and_mvfderiv_lt_zero_negGradientFlow g hf hz hc'
  rw [← Pi.neg_apply (f := mgradient 𝓘(ℝ, E) f)]
  exact mvfderiv_levelCrossingTime_apply (contMDiff_neg_mgradient_one hf) hcomplete
    (flowOf_neg_mgradient_eq_negGradientFlow g hf)
    huniq hx ((hf.of_le one_le_two) _) hgv.ne u

/-- **The time to a level is the time at which the orbit is on it.** Let `z` be a point whose
orbit under the negative gradient flow `φ` of `f` runs from `a` to `b ≠ a`, and let `φ_T z` lie
on the level `{f = c'}`. Then `Flow.levelCrossingTime φ f c' z = T`: since `f` strictly
decreases along the orbit, it meets the level at no other time. -/
theorem levelCrossingTime_negGradientFlow_eq
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hab : a ≠ b)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b)
    {T : ℝ} (hT : f (negGradientFlow g hf T z) = c') :
    Flow.levelCrossingTime (negGradientFlow g hf) f c' z = T :=
  ((Flow.eq_levelCrossingTime_iff
    (strictAnti_negGradientFlow_of_mem_unstableSet_inter_stableSet g hf hab hz) ⟨T, hT⟩).2
      hT).symm

/-- **The flow between two level slices is a diffeomorphism.** Let `f` be `C^(n+1)`, `1 ≤ n`,
and `c`, `c'` two values strictly between `f b` and `f a`. Give the level slices
`Wᵘ(a) ∩ Wˢ(b) ∩ {f = c}` and `Wᵘ(a) ∩ Wˢ(b) ∩ {f = c'}` of the negative gradient flow `φ` of
`f` any `C^n` manifold structures for which their inclusions into `M` are `C^n` smooth
embeddings, as `IsMorseSmaleGradient.exists_isSmoothEmbedding_unstableSet_inter_stableSet_level`
gives for a Morse–Smale gradient. Then following the flow,
`y ↦ φ (Flow.levelCrossingTime φ f c' y) y`, is a
`C^n` diffeomorphism from the first slice onto the second
(`SymplecticGeometry.coe_negGradientFlowLevelSliceDiffeomorph_apply`), whose underlying
homeomorphism is Tau Ceti's `Flow.levelSliceHomeomorph`
(`SymplecticGeometry.toHomeomorph_negGradientFlowLevelSliceDiffeomorph`). Its inverse is the same
construction from `c'` to `c` (`SymplecticGeometry.negGradientFlowLevelSliceDiffeomorph_symm`). -/
noncomputable def negGradientFlowLevelSliceDiffeomorph
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hn : 1 ≤ n) (hfn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f)
    (hc : f b < c ∧ c < f a) (hc' : f b < c' ∧ c' < f a)
    [ChartedSpace H ↥((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩
      {x | f x = c})]
    [ChartedSpace H' ↥((negGradientFlow g hf).unstableSet a ∩
      (negGradientFlow g hf).stableSet b ∩ {x | f x = c'})]
    (hι : Manifold.IsSmoothEmbedding I 𝓘(ℝ, E) n
      (Subtype.val : ↥((negGradientFlow g hf).unstableSet a ∩
        (negGradientFlow g hf).stableSet b ∩ {x | f x = c}) → M))
    (hι' : Manifold.IsSmoothEmbedding J 𝓘(ℝ, E) n
      (Subtype.val : ↥((negGradientFlow g hf).unstableSet a ∩
        (negGradientFlow g hf).stableSet b ∩ {x | f x = c'}) → M)) :
    ↥((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩
        {x | f x = c}) ≃ₘ^n⟮I, J⟯
      ↥((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩
        {x | f x = c'}) :=
  have hab : a ≠ b := ne_of_apply_ne f (hc.1.trans hc.2).ne'
  Flow.levelSliceDiffeomorph ((negGradientFlow g hf).isInvariant_unstableSet_inter_stableSet a b)
    hf.continuous.continuousOn
    (fun _ hz ↦ strictAnti_negGradientFlow_of_mem_unstableSet_inter_stableSet g hf hab hz)
    (fun _ hz ↦ (existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet g hf hz
      hc).exists)
    (fun _ hz ↦ (existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet g hf hz
      hc').exists) hι hι'
    (fun _ hy ↦ contMDiffAt_negGradientFlow_levelCrossingTime g hf hn hfn hy.1 hc')
    (fun _ hy ↦ contMDiffAt_negGradientFlow_levelCrossingTime g hf hn hfn hy.1 hc)

/-- The flow diffeomorphism between level slices sends a point of the slice at `c` to the point of
its orbit on the level `{f = c'}`. -/
@[simp]
theorem coe_negGradientFlowLevelSliceDiffeomorph_apply
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hn : 1 ≤ n) (hfn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f)
    (hc : f b < c ∧ c < f a) (hc' : f b < c' ∧ c' < f a)
    [ChartedSpace H ↥((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩
      {x | f x = c})]
    [ChartedSpace H' ↥((negGradientFlow g hf).unstableSet a ∩
      (negGradientFlow g hf).stableSet b ∩ {x | f x = c'})]
    (hι : Manifold.IsSmoothEmbedding I 𝓘(ℝ, E) n
      (Subtype.val : ↥((negGradientFlow g hf).unstableSet a ∩
        (negGradientFlow g hf).stableSet b ∩ {x | f x = c}) → M))
    (hι' : Manifold.IsSmoothEmbedding J 𝓘(ℝ, E) n
      (Subtype.val : ↥((negGradientFlow g hf).unstableSet a ∩
        (negGradientFlow g hf).stableSet b ∩ {x | f x = c'}) → M))
    (y : ↥((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩
      {x | f x = c})) :
    (negGradientFlowLevelSliceDiffeomorph g hf hn hfn hc hc' hι hι' y : M) =
      negGradientFlow g hf (Flow.levelCrossingTime (negGradientFlow g hf) f c' y) y := by
  rw [negGradientFlowLevelSliceDiffeomorph, Flow.coe_levelSliceDiffeomorph_apply]

/-- The homeomorphism underlying the flow diffeomorphism between level slices is Tau Ceti's
`Flow.levelSliceHomeomorph` for the negative gradient flow. -/
theorem toHomeomorph_negGradientFlowLevelSliceDiffeomorph
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hn : 1 ≤ n) (hfn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f)
    (hc : f b < c ∧ c < f a) (hc' : f b < c' ∧ c' < f a)
    [ChartedSpace H ↥((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩
      {x | f x = c})]
    [ChartedSpace H' ↥((negGradientFlow g hf).unstableSet a ∩
      (negGradientFlow g hf).stableSet b ∩ {x | f x = c'})]
    (hι : Manifold.IsSmoothEmbedding I 𝓘(ℝ, E) n
      (Subtype.val : ↥((negGradientFlow g hf).unstableSet a ∩
        (negGradientFlow g hf).stableSet b ∩ {x | f x = c}) → M))
    (hι' : Manifold.IsSmoothEmbedding J 𝓘(ℝ, E) n
      (Subtype.val : ↥((negGradientFlow g hf).unstableSet a ∩
        (negGradientFlow g hf).stableSet b ∩ {x | f x = c'}) → M)) :
    (negGradientFlowLevelSliceDiffeomorph g hf hn hfn hc hc' hι hι').toHomeomorph =
      Flow.levelSliceHomeomorph
        ((negGradientFlow g hf).isInvariant_unstableSet_inter_stableSet a b)
        hf.continuous.continuousOn
        (fun _ hz ↦ strictAnti_negGradientFlow_of_mem_unstableSet_inter_stableSet g hf
          (ne_of_apply_ne f (hc.1.trans hc.2).ne') hz)
        (fun _ hz ↦ (existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet g hf
          hz hc).exists)
        (fun _ hz ↦ (existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet g hf
          hz hc').exists) := by
  rw [negGradientFlowLevelSliceDiffeomorph, Flow.toHomeomorph_levelSliceDiffeomorph]

/-- The inverse of the flow diffeomorphism from the level slice at `c` to the one at `c'` is the
flow diffeomorphism from the slice at `c'` to the one at `c`. -/
theorem negGradientFlowLevelSliceDiffeomorph_symm
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hn : 1 ≤ n) (hfn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f)
    (hc : f b < c ∧ c < f a) (hc' : f b < c' ∧ c' < f a)
    [ChartedSpace H ↥((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩
      {x | f x = c})]
    [ChartedSpace H' ↥((negGradientFlow g hf).unstableSet a ∩
      (negGradientFlow g hf).stableSet b ∩ {x | f x = c'})]
    (hι : Manifold.IsSmoothEmbedding I 𝓘(ℝ, E) n
      (Subtype.val : ↥((negGradientFlow g hf).unstableSet a ∩
        (negGradientFlow g hf).stableSet b ∩ {x | f x = c}) → M))
    (hι' : Manifold.IsSmoothEmbedding J 𝓘(ℝ, E) n
      (Subtype.val : ↥((negGradientFlow g hf).unstableSet a ∩
        (negGradientFlow g hf).stableSet b ∩ {x | f x = c'}) → M)) :
    (negGradientFlowLevelSliceDiffeomorph g hf hn hfn hc hc' hι hι').symm =
      negGradientFlowLevelSliceDiffeomorph g hf hn hfn hc' hc hι' hι := by
  rw [negGradientFlowLevelSliceDiffeomorph, negGradientFlowLevelSliceDiffeomorph,
    Flow.levelSliceDiffeomorph_symm]

/-- The inverse of the flow diffeomorphism between level slices sends a point of the slice at
`c'` to the point of its orbit on the level `{f = c}`. -/
@[simp]
theorem coe_negGradientFlowLevelSliceDiffeomorph_symm_apply
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hn : 1 ≤ n) (hfn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f)
    (hc : f b < c ∧ c < f a) (hc' : f b < c' ∧ c' < f a)
    [ChartedSpace H ↥((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩
      {x | f x = c})]
    [ChartedSpace H' ↥((negGradientFlow g hf).unstableSet a ∩
      (negGradientFlow g hf).stableSet b ∩ {x | f x = c'})]
    (hι : Manifold.IsSmoothEmbedding I 𝓘(ℝ, E) n
      (Subtype.val : ↥((negGradientFlow g hf).unstableSet a ∩
        (negGradientFlow g hf).stableSet b ∩ {x | f x = c}) → M))
    (hι' : Manifold.IsSmoothEmbedding J 𝓘(ℝ, E) n
      (Subtype.val : ↥((negGradientFlow g hf).unstableSet a ∩
        (negGradientFlow g hf).stableSet b ∩ {x | f x = c'}) → M))
    (y : ↥((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩
      {x | f x = c'})) :
    ((negGradientFlowLevelSliceDiffeomorph g hf hn hfn hc hc' hι hι').symm y : M) =
      negGradientFlow g hf (Flow.levelCrossingTime (negGradientFlow g hf) f c y) y := by
  rw [negGradientFlowLevelSliceDiffeomorph_symm, coe_negGradientFlowLevelSliceDiffeomorph_apply]

/-- **The smooth structure on the trajectory space does not depend on the level.** Under the
hypotheses of `SymplecticGeometry.negGradientFlowLevelSliceDiffeomorph`, pull back the structures
of the level slices at `c` and at `c'` to the space of unparametrized trajectories from `a` to `b`
along the homeomorphisms `Flow.orbitQuotientHomeomorphLevelSlice`, which send an orbit class to
the point of the orbit on the level. Then the identity of the trajectory space is a `C^n`
diffeomorphism from the first structure to the second. -/
theorem exists_diffeomorph_orbitQuotient_eq_id
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hn : 1 ≤ n) (hfn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f)
    (hc : f b < c ∧ c < f a) (hc' : f b < c' ∧ c' < f a)
    [ChartedSpace H ↥((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩
      {x | f x = c})]
    [ChartedSpace H' ↥((negGradientFlow g hf).unstableSet a ∩
      (negGradientFlow g hf).stableSet b ∩ {x | f x = c'})]
    (hι : Manifold.IsSmoothEmbedding I 𝓘(ℝ, E) n
      (Subtype.val : ↥((negGradientFlow g hf).unstableSet a ∩
        (negGradientFlow g hf).stableSet b ∩ {x | f x = c}) → M))
    (hι' : Manifold.IsSmoothEmbedding J 𝓘(ℝ, E) n
      (Subtype.val : ↥((negGradientFlow g hf).unstableSet a ∩
        (negGradientFlow g hf).stableSet b ∩ {x | f x = c'}) → M)) :
    letI := (Flow.orbitQuotientHomeomorphLevelSlice
      ((negGradientFlow g hf).isInvariant_unstableSet_inter_stableSet a b)
      hf.continuous.continuousOn
      (fun _ hz ↦ strictAnti_negGradientFlow_of_mem_unstableSet_inter_stableSet g hf
        (ne_of_apply_ne f (hc.1.trans hc.2).ne') hz)
      (fun _ hz ↦ (existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet g hf hz
        hc).exists)).pullbackChartedSpace (H := H)
    letI := (Flow.orbitQuotientHomeomorphLevelSlice
      ((negGradientFlow g hf).isInvariant_unstableSet_inter_stableSet a b)
      hf.continuous.continuousOn
      (fun _ hz ↦ strictAnti_negGradientFlow_of_mem_unstableSet_inter_stableSet g hf
        (ne_of_apply_ne f (hc.1.trans hc.2).ne') hz)
      (fun _ hz ↦ (existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet g hf hz
        hc').exists)).pullbackChartedSpace (H := H')
    ∃ d : Quotient (Flow.connectingOrbitSetoid (negGradientFlow g hf) a b) ≃ₘ^n⟮I, J⟯
      Quotient (Flow.connectingOrbitSetoid (negGradientFlow g hf) a b), ⇑d = id := by
  set e := Flow.orbitQuotientHomeomorphLevelSlice
    ((negGradientFlow g hf).isInvariant_unstableSet_inter_stableSet a b)
    hf.continuous.continuousOn
    (fun _ hz ↦ strictAnti_negGradientFlow_of_mem_unstableSet_inter_stableSet g hf
      (ne_of_apply_ne f (hc.1.trans hc.2).ne') hz)
    (fun _ hz ↦ (existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet g hf hz
      hc).exists)
  set e' := Flow.orbitQuotientHomeomorphLevelSlice
    ((negGradientFlow g hf).isInvariant_unstableSet_inter_stableSet a b)
    hf.continuous.continuousOn
    (fun _ hz ↦ strictAnti_negGradientFlow_of_mem_unstableSet_inter_stableSet g hf
      (ne_of_apply_ne f (hc.1.trans hc.2).ne') hz)
    (fun _ hz ↦ (existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet g hf hz
      hc').exists)
  let := e.pullbackChartedSpace (H := H)
  let := e'.pullbackChartedSpace (H := H')
  refine ⟨(e.pullbackDiffeomorph I n).trans
    ((negGradientFlowLevelSliceDiffeomorph g hf hn hfn hc hc' hι hι').trans
      (e'.pullbackDiffeomorph J n).symm), funext fun q ↦ ?_⟩
  -- Write `q` as the class of a point `y` of the slice at `c`; the flow moves `y` along its orbit,
  -- so its image on the slice at `c'` has the same class.
  obtain ⟨y, rfl⟩ := e.symm.surjective q
  simp only [Diffeomorph.coe_trans, Function.comp_apply, Homeomorph.coe_pullbackDiffeomorph,
    Homeomorph.coe_pullbackDiffeomorph_symm, Homeomorph.apply_symm_apply, id_eq]
  simp only [e, e', Flow.orbitQuotientHomeomorphLevelSlice_symm_apply]
  refine Quotient.sound ((Flow.orbitRelOn_apply _ _).2 ⟨Flow.levelCrossingTime
    (negGradientFlow g hf) f c' y, ?_⟩)
  exact (coe_negGradientFlowLevelSliceDiffeomorph_apply g hf hn hfn hc hc' hι hι' y).symm

end LevelSlice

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
the value `f z` of a point `z` of such a trajectory
(`IsMorseSmaleGradient.exists_isSmoothEmbedding_unstableSet_inter_stableSet_level`),
carried over by the homeomorphism
`SymplecticGeometry.exists_negGradientFlow_orbitQuotient_homeomorph_levelSlice`. Another level
gives a diffeomorphic structure (`SymplecticGeometry.exists_diffeomorph_orbitQuotient_eq_id`). -/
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
  -- Slice at the level of `z` itself, which lies strictly between `f b` and `f a`.
  have hc := mem_Ioo_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hab hz
  obtain ⟨L, hL, C, hC, -⟩ :=
    h.exists_isSmoothEmbedding_unstableSet_inter_stableSet_level hf ha hb hab ⟨z, hz, rfl⟩
  obtain ⟨e, -⟩ := exists_negGradientFlow_orbitQuotient_homeomorph_levelSlice g hf hc
  let := C
  exact ⟨L, hL, e.pullbackChartedSpace, e.pullback_isManifold _ _⟩

end IsMorseSmaleGradient

end SymplecticGeometry

end
