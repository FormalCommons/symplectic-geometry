/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import SymplecticGeometry.Geometry.Manifold.Morse.GradientMorseSmale
public import TauCeti.Dynamics.Flow.ConnectingOrbit
public import TauCeti.Dynamics.Flow.LevelCrossing
public import TauCeti.Geometry.Manifold.PullbackGroupoid
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov.Basic
import SymplecticGeometry.Geometry.Manifold.Flow.LevelCrossing
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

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

For `f` of class `C^(n+1)`, `1 ≤ n`, the flow also moves the slices smoothly:

* following orbits to the level `{f = c'}` is a `C^n` map of `M` near each point of
  `Wᵘ(a) ∩ Wˢ(b)` (`SymplecticGeometry.contMDiffAt_negGradientFlow_levelCrossingTime`), by the
  implicit function theorem for the crossing time
  (`TauCeti.contMDiffAt_flow_levelCrossingTime`, in
  `SymplecticGeometry.Geometry.Manifold.Flow.LevelCrossing`), since `df (-∇f) < 0` off the
  critical points;
* so, for any `C^n` structures on two level slices for which the inclusions into `M` are smooth
  embeddings, Tau Ceti's `Flow.levelSliceHomeomorph` between them is a `C^n` diffeomorphism
  (`SymplecticGeometry.negGradientFlowLevelSliceDiffeomorph`): a map into an embedded slice is
  smooth when its composite with the inclusion is
  (`Manifold.IsSmoothEmbedding.contMDiff_iff_comp`);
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

/-! ### Following the flow between two level slices -/

section LevelSlice

variable {F F' H H' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ F H}
  {J : ModelWithCorners ℝ F' H'} {n : ℕ∞} {c' : ℝ}

/-- **Flowing to a level is smooth near a trajectory.** Let `f` be `C^(n+1)`, `1 ≤ n`, and `z` a
point whose orbit under the negative gradient flow `φ` of `f` runs from `a` to `b ≠ a`. For
`f b < c' < f a`, the map `y ↦ φ (Flow.levelCrossingTime φ f c' y) y` of `M`, which follows each
orbit to the level `{f = c'}`, is `C^n` at `z`. -/
theorem contMDiffAt_negGradientFlow_levelCrossingTime (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hn : 1 ≤ n) (hfn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f) (hab : a ≠ b)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b)
    (hc' : f b < c' ∧ c' < f a) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) n
      (fun y ↦ negGradientFlow g hf (Flow.levelCrossingTime (negGradientFlow g hf) f c' y) y)
      z := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hle : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, E) n E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) hle
  have : IsManifold 𝓘(ℝ, E) n M := IsManifold.of_le (n := ∞) hle
  have : IsManifold 𝓘(ℝ, E) (n + 1) M :=
    IsManifold.of_le (n := ∞) (by exact_mod_cast (le_top : n + 1 ≤ ⊤))
  have hcomplete := isCompleteVectorField_of_compactSpace (g.contMDiff_neg_mgradient hf)
  have hΦ : flowOf (-mgradient 𝓘(ℝ, E) f) = ⇑(negGradientFlow g hf) := by
    funext t y
    rw [flowOf_apply, negGradientFlow_apply]
  -- Points of `Wᵘ(a) ∩ Wˢ(b)` are not critical, so `df (-∇f) < 0` there.
  have hgv {y : M} (hy : y ∈ (negGradientFlow g hf).unstableSet a ∩
      (negGradientFlow g hf).stableSet b) :
      mvfderiv 𝓘(ℝ, E) f y ((-mgradient 𝓘(ℝ, E) f) y) ≠ 0 :=
    (mvfderiv_apply_neg_mgradient_lt_zero_iff.2 (mvfderiv_eq_zero_iff.not.2
      (mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hab hy))).ne
  -- Near `z` there is no critical point, and `f` strictly decreases along the orbits of the
  -- other points, so each of their orbits meets the level at most once.
  have hzc : z ∉ criticalPoints 𝓘(ℝ, E) f := fun h ↦
    mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hab hz
      (mvfderiv_eq_zero_iff.1 (mem_criticalPoints.1 h))
  have huniq : ∀ᶠ y in 𝓝 z, {t | f (negGradientFlow g hf t y) = c'}.Subsingleton := by
    filter_upwards [(isClosed_criticalPoints (hf.of_le one_le_two)).isOpen_compl.mem_nhds hzc]
      with y hy
    have hanti := strictAnti_negGradientFlow g hf
      (not_forall.1 (mt (forall_negGradientFlow_eq_self_iff g hf).1 hy))
    exact fun s hs t ht ↦ hanti.injective (hs.trans ht.symm)
  exact contMDiffAt_flow_levelCrossingTime hn (contMDiff_neg_mgradient hfn) hcomplete hΦ huniq
    (existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet g hf hab hz hc').exists
    ((hfn.of_le le_self_add) _)
    (hgv ((negGradientFlow g hf).isInvariant_unstableSet_inter_stableSet a b _ hz))

/-- Following the negative gradient flow from the level slice at `c` to the one at `c'` is `C^n`
for any `C^n` structures on the two slices for which their inclusions into `M` are smooth
embeddings. -/
private theorem contMDiff_levelSliceHomeomorph
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hn : 1 ≤ n) (hfn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f)
    (hab : a ≠ b) (hc : f b < c ∧ c < f a) (hc' : f b < c' ∧ c' < f a)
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
    ContMDiff I J n (Flow.levelSliceHomeomorph
      ((negGradientFlow g hf).isInvariant_unstableSet_inter_stableSet a b)
      hf.continuous.continuousOn
      (fun _ hz ↦ strictAnti_negGradientFlow_of_mem_unstableSet_inter_stableSet g hf hab hz)
      (fun _ hz ↦ (existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet g hf hab hz
        hc).exists)
      (fun _ hz ↦ (existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet g hf hab hz
        hc').exists)) := by
  rw [hι'.contMDiff_iff_comp]
  intro y
  refine ((contMDiffAt_negGradientFlow_levelCrossingTime g hf hn hfn hab y.property.1 hc').comp y
    (hι.contMDiff y)).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
  exact Flow.coe_levelSliceHomeomorph _ _ _ _ _ x

/-- **The flow between two level slices is a diffeomorphism.** Let `f` be `C^(n+1)`, `1 ≤ n`,
`a ≠ b`, and `c`, `c'` two values strictly between `f b` and `f a`. Give the level slices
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
    (hab : a ≠ b) (hc : f b < c ∧ c < f a) (hc' : f b < c' ∧ c' < f a)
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
        {x | f x = c'}) where
  toEquiv := (Flow.levelSliceHomeomorph
    ((negGradientFlow g hf).isInvariant_unstableSet_inter_stableSet a b)
    hf.continuous.continuousOn
    (fun _ hz ↦ strictAnti_negGradientFlow_of_mem_unstableSet_inter_stableSet g hf hab hz)
    (fun _ hz ↦ (existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet g hf hab hz
      hc).exists)
    (fun _ hz ↦ (existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet g hf hab hz
      hc').exists)).toEquiv
  contMDiff_toFun := contMDiff_levelSliceHomeomorph g hf hn hfn hab hc hc' hι hι'
  contMDiff_invFun := by
    rw [Homeomorph.coe_symm_toEquiv, Flow.levelSliceHomeomorph_symm]
    exact contMDiff_levelSliceHomeomorph g hf hn hfn hab hc' hc hι' hι

/-- The flow diffeomorphism between level slices sends a point of the slice at `c` to the point of
its orbit on the level `{f = c'}`. -/
@[simp]
theorem coe_negGradientFlowLevelSliceDiffeomorph_apply
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hn : 1 ≤ n) (hfn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f)
    (hab : a ≠ b) (hc : f b < c ∧ c < f a) (hc' : f b < c' ∧ c' < f a)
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
    (negGradientFlowLevelSliceDiffeomorph g hf hn hfn hab hc hc' hι hι' y : M) =
      negGradientFlow g hf (Flow.levelCrossingTime (negGradientFlow g hf) f c' y) y :=
  Flow.coe_levelSliceHomeomorph _ _ _ _ _ y

/-- The homeomorphism underlying the flow diffeomorphism between level slices is Tau Ceti's
`Flow.levelSliceHomeomorph` for the negative gradient flow. -/
theorem toHomeomorph_negGradientFlowLevelSliceDiffeomorph
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hn : 1 ≤ n) (hfn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f)
    (hab : a ≠ b) (hc : f b < c ∧ c < f a) (hc' : f b < c' ∧ c' < f a)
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
    (negGradientFlowLevelSliceDiffeomorph g hf hn hfn hab hc hc' hι hι').toHomeomorph =
      Flow.levelSliceHomeomorph
        ((negGradientFlow g hf).isInvariant_unstableSet_inter_stableSet a b)
        hf.continuous.continuousOn
        (fun _ hz ↦ strictAnti_negGradientFlow_of_mem_unstableSet_inter_stableSet g hf hab hz)
        (fun _ hz ↦ (existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet g hf hab
          hz hc).exists)
        (fun _ hz ↦ (existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet g hf hab
          hz hc').exists) :=
  Homeomorph.ext fun y ↦ Subtype.ext <|
    (coe_negGradientFlowLevelSliceDiffeomorph_apply g hf hn hfn hab hc hc' hι hι' y).trans
      (Flow.coe_levelSliceHomeomorph _ _ _ _ _ y).symm

/-- The inverse of the flow diffeomorphism from the level slice at `c` to the one at `c'` is the
flow diffeomorphism from the slice at `c'` to the one at `c`. -/
theorem negGradientFlowLevelSliceDiffeomorph_symm
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hn : 1 ≤ n) (hfn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f)
    (hab : a ≠ b) (hc : f b < c ∧ c < f a) (hc' : f b < c' ∧ c' < f a)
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
    (negGradientFlowLevelSliceDiffeomorph g hf hn hfn hab hc hc' hι hι').symm =
      negGradientFlowLevelSliceDiffeomorph g hf hn hfn hab hc' hc hι' hι :=
  Diffeomorph.ext fun y ↦ by
    rw [← Diffeomorph.coe_toHomeomorph, Diffeomorph.symm_toHomeomorph,
      toHomeomorph_negGradientFlowLevelSliceDiffeomorph, Flow.levelSliceHomeomorph_symm,
      ← toHomeomorph_negGradientFlowLevelSliceDiffeomorph g hf hn hfn hab hc' hc hι' hι,
      Diffeomorph.coe_toHomeomorph]

/-- The inverse of the flow diffeomorphism between level slices sends a point of the slice at
`c'` to the point of its orbit on the level `{f = c}`. -/
@[simp]
theorem coe_negGradientFlowLevelSliceDiffeomorph_symm_apply
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hn : 1 ≤ n) (hfn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f)
    (hab : a ≠ b) (hc : f b < c ∧ c < f a) (hc' : f b < c' ∧ c' < f a)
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
    ((negGradientFlowLevelSliceDiffeomorph g hf hn hfn hab hc hc' hι hι').symm y : M) =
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
    (hab : a ≠ b) (hc : f b < c ∧ c < f a) (hc' : f b < c' ∧ c' < f a)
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
      (fun _ hz ↦ strictAnti_negGradientFlow_of_mem_unstableSet_inter_stableSet g hf hab hz)
      (fun _ hz ↦ (existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet g hf hab hz
        hc).exists)).pullbackChartedSpace (H := H)
    letI := (Flow.orbitQuotientHomeomorphLevelSlice
      ((negGradientFlow g hf).isInvariant_unstableSet_inter_stableSet a b)
      hf.continuous.continuousOn
      (fun _ hz ↦ strictAnti_negGradientFlow_of_mem_unstableSet_inter_stableSet g hf hab hz)
      (fun _ hz ↦ (existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet g hf hab hz
        hc').exists)).pullbackChartedSpace (H := H')
    ∃ d : Quotient (Flow.connectingOrbitSetoid (negGradientFlow g hf) a b) ≃ₘ^n⟮I, J⟯
      Quotient (Flow.connectingOrbitSetoid (negGradientFlow g hf) a b), ⇑d = id := by
  set e := Flow.orbitQuotientHomeomorphLevelSlice
    ((negGradientFlow g hf).isInvariant_unstableSet_inter_stableSet a b)
    hf.continuous.continuousOn
    (fun _ hz ↦ strictAnti_negGradientFlow_of_mem_unstableSet_inter_stableSet g hf hab hz)
    (fun _ hz ↦ (existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet g hf hab hz
      hc).exists)
  set e' := Flow.orbitQuotientHomeomorphLevelSlice
    ((negGradientFlow g hf).isInvariant_unstableSet_inter_stableSet a b)
    hf.continuous.continuousOn
    (fun _ hz ↦ strictAnti_negGradientFlow_of_mem_unstableSet_inter_stableSet g hf hab hz)
    (fun _ hz ↦ (existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet g hf hab hz
      hc').exists)
  let := e.pullbackChartedSpace (H := H)
  let := e'.pullbackChartedSpace (H := H')
  refine ⟨(e.pullbackDiffeomorph I n).trans
    ((negGradientFlowLevelSliceDiffeomorph g hf hn hfn hab hc hc' hι hι').trans
      (e'.pullbackDiffeomorph J n).symm), funext fun q ↦ ?_⟩
  -- Write `q` as the class of a point `y` of the slice at `c`; the flow moves `y` along its orbit,
  -- so its image on the slice at `c'` has the same class.
  obtain ⟨y, rfl⟩ := e.symm.surjective q
  simp only [Diffeomorph.coe_trans, Function.comp_apply, Homeomorph.coe_pullbackDiffeomorph,
    Homeomorph.coe_pullbackDiffeomorph_symm, Homeomorph.apply_symm_apply, id_eq]
  simp only [e, e', Flow.orbitQuotientHomeomorphLevelSlice_symm_apply]
  refine Quotient.sound ((Flow.orbitRelOn_apply _ _).2 ⟨Flow.levelCrossingTime
    (negGradientFlow g hf) f c' y, ?_⟩)
  exact (coe_negGradientFlowLevelSliceDiffeomorph_apply g hf hn hfn hab hc hc' hι hι' y).symm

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
  obtain ⟨e, -⟩ := exists_negGradientFlow_orbitQuotient_homeomorph_levelSlice g hf hab hc
  let := C
  exact ⟨L, hL, e.pullbackChartedSpace, e.pullback_isManifold _ _⟩

end IsMorseSmaleGradient

end SymplecticGeometry

end
