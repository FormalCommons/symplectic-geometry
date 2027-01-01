/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Trajectory
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Cochain.Basic
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Cochain.TrajectorySign
import Mathlib.Algebra.BigOperators.Finprod
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Index

/-!
# The rigid trajectories of a negative gradient flow and the Morse coboundary

Let `M` be a compact boundaryless manifold modelled on a finite-dimensional real space `E`, `g` a
smooth Riemannian metric on `M`, `f` a `C²` function, and `φ = SymplecticGeometry.negGradientFlow
g hf` the flow of `-∇f`. The coefficients of the Morse coboundary count the trajectories of `φ`
from a critical point `p` to a critical point `q` with `ind p = ind q + 1`. Each such trajectory
crosses every level strictly between `f q` and `f p` exactly once
(`SymplecticGeometry.existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet`), so the
trajectories are represented by their points on one level. This file takes the middle level.

The Morse coboundary `SymplecticGeometry.morseCoboundary g hf R` of the cochains on the
orientation lines of the critical points (`SymplecticGeometry.morseCochains`) sends a cochain `c`
to the family whose value at `p` sums, over the critical points `q` and the points `z` of the
middle-level slice from `p` to `q`, the maps `SymplecticGeometry.trajectoryLineMap g hf p q z` of
Mescher's signs applied to `c q`. It raises the degree by one, and so restricts to the graded
coboundary `SymplecticGeometry.morseCoboundaryAt g hf R k`. The unary operation
`SymplecticGeometry.morseUnaryAt g hf R k` is the graded coboundary times
`(-1) ^ (n + 1 + n * k)`, `n` being the dimension of `M`. In orientations chosen at the critical
points, the coboundary is the integral matrix `SymplecticGeometry.morseCoboundaryEntry` of the
sums of Mescher's signs of the rigid trajectories
(`SymplecticGeometry.morseCoboundary_apply_apply`,
`SymplecticGeometry.morseCochainsAtEquiv_morseCoboundaryAt`).

## Main definitions

* `SymplecticGeometry.negGradientTrajectorySlice g hf p q`: the points of `Wᵘ(p) ∩ Wˢ(q)` on the
  level `{f = (f p + f q) / 2}`, one on each trajectory from `p` to `q`.
* `SymplecticGeometry.morseCoboundary`: the coboundary of the Morse cochains.
* `SymplecticGeometry.morseCoboundaryAt`: the coboundary from degree `k` to degree `k + 1`.
* `SymplecticGeometry.morseUnaryAt`: the unary operation from degree `k` to degree `k + 1`.
* `SymplecticGeometry.morseCoboundaryEntry hm o p q`: the entry of the coboundary from `q` to `p`
  in the orientations `o`, the sum of Mescher's signs of the rigid trajectories.

## Main results

* `SymplecticGeometry.bijOn_negGradientFlow_levelCrossingTime_negGradientTrajectorySlice`: for a
  level `c` with `f q < c < f p`, following the flow to the level `c` is a bijection
  from the slice onto `Wᵘ(p) ∩ Wˢ(q) ∩ f ⁻¹' {c}`: every such level sees the same trajectories.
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
  `TauCeti.IsAdaptedPseudoGradient.morseTrajectorySlice` there, and agrees with it when `-∇f` is
  adapted (`TauCeti.IsAdaptedPseudoGradient.morseTrajectorySlice_eq_negGradientTrajectorySlice`).
* `SymplecticGeometry.morseCoboundary_apply`: for a Morse function with Morse–Smale negative
  gradient, the coboundary as a finite sum over the critical points `q` with
  `ind q + 1 = ind p` and the rigid trajectories from `p` to `q`.
* `SymplecticGeometry.morseCoboundary_mem_morseCochainsAt`: the coboundary raises the degree by
  one.
* `SymplecticGeometry.morseUnaryAt_eq_neg_morseCoboundaryAt`: in even dimension the unary
  operation is the opposite of the graded coboundary in every degree.
* `SymplecticGeometry.morseCoboundary_apply_apply` and
  `SymplecticGeometry.morseCochainsAtEquiv_morseCoboundaryAt`: the matrix of the coboundary, and of
  the graded coboundary, in chosen orientations.

## Implementation notes

The coboundary is defined as Tau Ceti's boundary on orientation lines
`TauCeti.IsAdaptedPseudoGradient.orientationLineBoundary`
(`TauCeti/Geometry/Manifold/Morse/Boundary/OrientationLine/Basic.lean`) is, as a `finsum` of
linear maps, so that it is linear without any finiteness hypothesis, but in the direction of a
coboundary and with a sum over the trajectories, which Tau Ceti counts inside its trajectory map.
`SymplecticGeometry.morseCoboundary_apply` and
`SymplecticGeometry.morseCochainsAtEquiv_morseCoboundaryAt` are proved as
`TauCeti.IsAdaptedPseudoGradient.orientationLineBoundary_apply` and
`TauCeti.IsAdaptedPseudoGradient.orientationLineEquiv_orientationLineBoundary` are. The graded
coboundary is the analogue of `TauCeti.IsAdaptedPseudoGradient.orientationLineBoundaryAt`
(`TauCeti/Geometry/Manifold/Morse/Boundary/OrientationLine/Complex.lean`).

## References

* [A. Banyaga and D. Hurtubise, *Lectures on Morse Homology*][BanyagaHurtubise2004], Chapter 6
  (the spaces of gradient flow lines between two critical points, represented on a level).
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.1.
* [S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures on Morse cochain
  complexes*, arXiv:1611.07916][Mescher2016], Appendix A.1 (the coboundary with Mescher's signs).
-/

public section

open Bundle Set TauCeti TauCeti.Manifold Module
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
    f ⁻¹' {(f p + f q) / 2}

theorem negGradientTrajectorySlice_def (p q : M) :
    negGradientTrajectorySlice g hf p q =
      (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
        f ⁻¹' {(f p + f q) / 2} :=
  (rfl)

@[simp]
theorem mem_negGradientTrajectorySlice :
    z ∈ negGradientTrajectorySlice g hf p q ↔
      z ∈ (negGradientFlow g hf).unstableSet p ∧ z ∈ (negGradientFlow g hf).stableSet q ∧
        f z = (f p + f q) / 2 := by
  simp only [negGradientTrajectorySlice_def, mem_inter_iff, mem_preimage, mem_singleton_iff,
    and_assoc]

variable {g} in
/-- For any proof `hX` that `-∇f` is an adapted pseudo-gradient, Tau Ceti's slice of
trajectories `hX.morseTrajectorySlice p q` is the middle-level slice of the negative gradient flow
from `p` to `q`. -/
theorem _root_.TauCeti.IsAdaptedPseudoGradient.morseTrajectorySlice_eq_negGradientTrajectorySlice :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ (hX : IsAdaptedPseudoGradient f (fun y ↦ -mgradient 𝓘(ℝ, E) f y)) (p q : M),
      hX.morseTrajectorySlice p q = negGradientTrajectorySlice g hf p q := by
  intro hX p q
  ext z
  rw [IsAdaptedPseudoGradient.mem_morseTrajectorySlice, mem_negGradientTrajectorySlice,
    hX.flow_eq_negGradientFlow hf]

/-- The points of the middle-level slice lie on trajectories from `p` to `q`. -/
theorem negGradientTrajectorySlice_subset (p q : M) :
    negGradientTrajectorySlice g hf p q ⊆
      (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q := by
  rw [negGradientTrajectorySlice_def]
  exact inter_subset_left

/-- **The level of the slice does not matter.** For a value `c` with
`f q < c < f p`, sending a point of the middle-level slice from `p` to `q` to the point of its
orbit under the negative gradient flow on the level `{f = c}` is a bijection onto
`Wᵘ(p) ∩ Wˢ(q) ∩ f ⁻¹' {c}`. -/
theorem bijOn_negGradientFlow_levelCrossingTime_negGradientTrajectorySlice
    (hc : f q < c ∧ c < f p) :
    BijOn (fun x ↦ negGradientFlow g hf (Flow.levelCrossingTime (negGradientFlow g hf) f c x) x)
      (negGradientTrajectorySlice g hf p q)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
        f ⁻¹' {c}) := by
  rw [negGradientTrajectorySlice_def]
  exact bijOn_negGradientFlow_levelCrossingTime g hf
    ⟨by linarith [hc.1, hc.2], by linarith [hc.1, hc.2]⟩ hc

/-- **Sums over the trajectories do not depend on the level.** For a value `c` with
`f q < c < f p`, and a function `F` that is constant along the orbits of the points of the
middle-level slice, the sum of `F` over the middle-level slice from `p` to `q` is its sum over
`Wᵘ(p) ∩ Wˢ(q) ∩ f ⁻¹' {c}`. -/
theorem finsum_mem_negGradientTrajectorySlice_eq_of_level {N : Type*} [AddCommMonoid N]
    (F : M → N) (hc : f q < c ∧ c < f p)
    (hF : ∀ z ∈ negGradientTrajectorySlice g hf p q, ∀ t, F (negGradientFlow g hf t z) = F z) :
    ∑ᶠ z ∈ negGradientTrajectorySlice g hf p q, F z =
      ∑ᶠ z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
        f ⁻¹' {c}, F z :=
  finsum_mem_eq_of_bijOn _ (bijOn_negGradientFlow_levelCrossingTime_negGradientTrajectorySlice
    g hf hc) fun z hz ↦ (hF z hz _).symm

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

section Coboundary

variable (R : Type*) [Ring R]

/-- **The Morse coboundary.** The linear map of the Morse cochains whose value at a critical point
`p` is, for a cochain `c`, the sum over the critical points `q` and the points `z` of the
middle-level slice of trajectories from `p` to `q` of the trajectory map
`trajectoryLineMap g hf p q z` applied to `c q`. Only the critical points with
`ind q + 1 = ind p` contribute, since the trajectory map vanishes for the others. The sums are
taken of linear maps, so that no finiteness is needed for linearity; when `f` is Morse and its
negative gradient is Morse–Smale they are finite sums (`morseCoboundary_apply`). -/
noncomputable def morseCoboundary : morseCochains g hf R →ₗ[R] morseCochains g hf R :=
  LinearMap.pi fun p : criticalPoints 𝓘(ℝ, E) f ↦ ∑ᶠ q : criticalPoints 𝓘(ℝ, E) f,
    (∑ᶠ z ∈ negGradientTrajectorySlice g hf p q, trajectoryLineMap g hf p q z) ∘ₗ
      LinearMap.proj q

theorem morseCoboundary_def :
    morseCoboundary g hf R = LinearMap.pi fun p : criticalPoints 𝓘(ℝ, E) f ↦
      ∑ᶠ q : criticalPoints 𝓘(ℝ, E) f,
      (∑ᶠ z ∈ negGradientTrajectorySlice g hf p q, trajectoryLineMap g hf p q z) ∘ₗ
        LinearMap.proj q :=
  (rfl)

variable {g hf R}

/-- The sum over the middle-level slice of the trajectory maps from `q` to `p` vanishes unless
`ind p = ind q + 1`, since each of them does. -/
theorem finsum_mem_trajectoryLineMap_of_ne {p q : M}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p ≠ manifoldMorseIndex 𝓘(ℝ, E) f q + 1) :
    ∑ᶠ z ∈ negGradientTrajectorySlice g hf p q, trajectoryLineMap (R := R) g hf p q z = 0 := by
  simp [trajectoryLineMap_of_not hf fun h ↦ hpq h.2.2.1]

/-- **The Morse coboundary as a finite sum.** For a Morse function `f` whose negative gradient is
Morse–Smale, the value at `p` of the coboundary of `c` is the sum, over the critical points `q`
with `ind q + 1 = ind p` and the finitely many points `z` of the middle-level slice of
trajectories from `p` to `q`, of `trajectoryLineMap g hf p q z (c q)`. -/
theorem morseCoboundary_apply (h : IsMorseSmaleGradient g f) (hm : IsMorse 𝓘(ℝ, E) f)
    (c : morseCochains g hf R) (p : criticalPoints 𝓘(ℝ, E) f) :
    morseCoboundary g hf R c p =
      ∑ᶠ q ∈ {q : criticalPoints 𝓘(ℝ, E) f |
          manifoldMorseIndex 𝓘(ℝ, E) f q + 1 = manifoldMorseIndex 𝓘(ℝ, E) f p},
        ∑ᶠ z ∈ negGradientTrajectorySlice g hf p q, trajectoryLineMap g hf p q z (c q) := by
  have := hm.finite_criticalPoints.to_subtype
  let : Fintype (criticalPoints 𝓘(ℝ, E) f) := Fintype.ofFinite _
  rw [morseCoboundary_def, LinearMap.pi_apply, finsum_eq_sum_of_fintype, LinearMap.sum_apply,
    ← finsum_eq_sum_of_fintype, finsum_mem_def]
  refine finsum_congr fun q ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.proj_apply]
  by_cases hq : manifoldMorseIndex 𝓘(ℝ, E) f q + 1 = manifoldMorseIndex 𝓘(ℝ, E) f p
  · rw [Set.indicator_of_mem hq, finsum_mem_eq_finite_toFinset_sum _
        (h.finite_negGradientTrajectorySlice hf hm (p := p) (q := q) hq.symm),
      finsum_mem_eq_finite_toFinset_sum _
        (h.finite_negGradientTrajectorySlice hf hm (p := p) (q := q) hq.symm),
      LinearMap.sum_apply]
  · rw [Set.indicator_of_notMem hq, finsum_mem_trajectoryLineMap_of_ne fun h ↦ hq h.symm,
      LinearMap.zero_apply]

/-- **The coboundary raises the degree by one**: it sends the cochains of degree `k` to those of
degree `k + 1`. -/
theorem morseCoboundary_mem_morseCochainsAt {k : ℕ} {c : morseCochains g hf R}
    (hc : c ∈ morseCochainsAt g hf R k) :
    morseCoboundary g hf R c ∈ morseCochainsAt g hf R (k + 1) := by
  refine mem_morseCochainsAt.2 fun p hp ↦ ?_
  rw [morseCoboundary_def, LinearMap.pi_apply]
  refine finsum_induction (fun F : morseCochains g hf R →ₗ[R] _ ↦ F c = 0) (LinearMap.zero_apply c)
    (fun F G hF hG ↦ by rw [LinearMap.add_apply, hF, hG, add_zero]) fun q ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.proj_apply]
  by_cases hq : manifoldMorseIndex 𝓘(ℝ, E) f q = k
  · rw [finsum_mem_trajectoryLineMap_of_ne (by rwa [hq]), LinearMap.zero_apply]
  · rw [mem_morseCochainsAt.1 hc q hq, map_zero]

variable (g hf R) in
/-- **The graded Morse coboundary**: the coboundary, from the cochains of degree `k` to those of
degree `k + 1`. -/
noncomputable def morseCoboundaryAt (k : ℕ) :
    morseCochainsAt g hf R k →ₗ[R] morseCochainsAt g hf R (k + 1) :=
  (morseCoboundary g hf R).restrict fun _ ↦ morseCoboundary_mem_morseCochainsAt

@[simp]
theorem coe_morseCoboundaryAt_apply {k : ℕ} (c : morseCochainsAt g hf R k) :
    (morseCoboundaryAt g hf R k c : morseCochains g hf R) = morseCoboundary g hf R c :=
  LinearMap.coe_restrict_apply _ _

variable (g hf R) in
/-- **The unary operation** on the Morse cochains of degree `k`: the graded coboundary times the
sign `(-1) ^ (n + 1 + n * k)`, where `n` is the dimension of `M`. -/
noncomputable def morseUnaryAt (k : ℕ) :
    morseCochainsAt g hf R k →ₗ[R] morseCochainsAt g hf R (k + 1) :=
  ((-1 : ℤ) ^ (finrank ℝ E + 1 + finrank ℝ E * k)) • morseCoboundaryAt g hf R k

variable (g hf R) in
theorem morseUnaryAt_def (k : ℕ) :
    morseUnaryAt g hf R k =
      ((-1 : ℤ) ^ (finrank ℝ E + 1 + finrank ℝ E * k)) • morseCoboundaryAt g hf R k :=
  (rfl)

/-- The unary operation sends a cochain `c` of degree `k` to its graded coboundary times
`(-1) ^ (n + 1 + n * k)`, where `n` is the dimension of `M`. -/
theorem morseUnaryAt_apply {k : ℕ} (c : morseCochainsAt g hf R k) :
    morseUnaryAt g hf R k c =
      ((-1 : ℤ) ^ (finrank ℝ E + 1 + finrank ℝ E * k)) • morseCoboundaryAt g hf R k c := by
  rw [morseUnaryAt_def, LinearMap.smul_apply]

variable (g hf R) in
/-- In even dimension the unary operation is the opposite of the graded coboundary in every
degree. -/
theorem morseUnaryAt_eq_neg_morseCoboundaryAt (hn : Even (finrank ℝ E)) (k : ℕ) :
    morseUnaryAt g hf R k = -morseCoboundaryAt g hf R k := by
  rw [morseUnaryAt_def, ((hn.add_one).add_even (hn.mul_right k)).neg_one_pow, neg_one_zsmul]

variable (hm : IsMorse 𝓘(ℝ, E) f)
  (o : (p : criticalPoints 𝓘(ℝ, E) f) →
    Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))

/-- **The entries of the Morse coboundary.** For orientations `o` of the unstable tangent spaces
at the critical points, the entry from `q` to `p` is the sum of Mescher's signs `mescherSign`, for
`o p` and `o q`, of the points of the middle-level slice of trajectories from `p` to `q` when
`ind p = ind q + 1`, and `0` otherwise. -/
noncomputable def morseCoboundaryEntry (p q : criticalPoints 𝓘(ℝ, E) f) : ℤ :=
  if hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 then
    ∑ᶠ z : negGradientTrajectorySlice g hf p q,
      mescherSign g hf (hm.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints p.property)
        (hm.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints q.property) (o p) (o q) hpq
        (negGradientTrajectorySlice_subset g hf _ _ z.property)
  else 0

variable {hm o} in
/-- For `ind p = ind q + 1`, the entry of the coboundary from `q` to `p` is the sum of Mescher's
signs of the points of the middle-level slice of trajectories from `p` to `q`. -/
theorem morseCoboundaryEntry_of_eq {p q : criticalPoints 𝓘(ℝ, E) f}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) :
    morseCoboundaryEntry hm o p q =
      ∑ᶠ z : negGradientTrajectorySlice g hf p q,
        mescherSign g hf
          (hm.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints p.property)
          (hm.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints q.property) (o p) (o q)
          hpq (negGradientTrajectorySlice_subset g hf _ _ z.property) :=
  dite_eq_left hpq

variable {hm o} in
/-- The entry of the coboundary from `q` to `p` vanishes unless `ind p = ind q + 1`. -/
theorem morseCoboundaryEntry_of_ne {p q : criticalPoints 𝓘(ℝ, E) f}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p ≠ manifoldMorseIndex 𝓘(ℝ, E) f q + 1) :
    morseCoboundaryEntry hm o p q = 0 :=
  dite_eq_right hpq

/-- **The matrix of the coboundary.** Let `f` be a Morse function whose negative gradient is
Morse–Smale, and `o` a choice of orientations of the unstable tangent spaces. Then the value of
the coboundary of a cochain `c` at a critical point `p`, evaluated at `o p`, is the sum over the
critical points `q` of the entry `morseCoboundaryEntry hm o p q` times the value of `c q` at
`o q`. -/
theorem morseCoboundary_apply_apply (h : IsMorseSmaleGradient g f) (c : morseCochains g hf R)
    (p : criticalPoints 𝓘(ℝ, E) f) :
    (morseCoboundary g hf R c p : _ → R) (o p) =
      ∑ᶠ q, morseCoboundaryEntry hm o p q • (c q : _ → R) (o q) := by
  classical
  have := hm.finite_criticalPoints.to_subtype
  let : Fintype (criticalPoints 𝓘(ℝ, E) f) := Fintype.ofFinite _
  rw [morseCoboundary_def, LinearMap.pi_apply, finsum_eq_sum_of_fintype, LinearMap.sum_apply,
    Submodule.coe_sum, Finset.sum_apply, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.proj_apply]
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1
  · have hS := h.finite_negGradientTrajectorySlice hf hm hpq
    have := hS.to_subtype
    let : Fintype (negGradientTrajectorySlice g hf p q) := Fintype.ofFinite _
    rw [morseCoboundaryEntry_of_eq hpq, finsum_mem_eq_finite_toFinset_sum _ hS,
      LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply,
      Finset.sum_subtype (p := (· ∈ negGradientTrajectorySlice g hf p q)) _
        fun z ↦ hS.mem_toFinset, finsum_eq_sum_of_fintype, Finset.sum_smul]
    exact Finset.sum_congr rfl fun z _ ↦ trajectoryLineMap_apply hf _ _ _ _ _ _ _
  · rw [morseCoboundaryEntry_of_ne hpq, finsum_mem_trajectoryLineMap_of_ne hpq, zero_smul,
      LinearMap.zero_apply, ZeroMemClass.coe_zero, Pi.zero_apply]

/-- **The matrix of the graded coboundary.** Let `f` be a Morse function whose negative gradient
is Morse–Smale, and `o` a choice of orientations of the unstable tangent spaces. Then, evaluated
at `o`, the coboundary of a cochain `c` of degree `k` takes at a critical point `p` of index
`k + 1` the value `∑ q, n(p, q) • c q (o q)`, the sum over the critical points `q` of index `k`,
where `n(p, q) = morseCoboundaryEntry hm o p q` is the sum of Mescher's signs of the points of the
middle-level slice of trajectories from `p` to `q`. So `n(p, q)` is the entry of the matrix of the
coboundary in the bases that `o` gives. -/
theorem morseCochainsAtEquiv_morseCoboundaryAt (h : IsMorseSmaleGradient g f) {k : ℕ}
    (c : morseCochainsAt g hf R k)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = k + 1}) :
    morseCochainsAtEquiv R hm o (k + 1) (morseCoboundaryAt g hf R k c) p =
      ∑ᶠ q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = k},
        morseCoboundaryEntry hm o p.val q.val • morseCochainsAtEquiv R hm o k c q := by
  classical
  have := hm.finite_criticalPoints.to_subtype
  let : Fintype (criticalPoints 𝓘(ℝ, E) f) := Fintype.ofFinite _
  rw [morseCochainsAtEquiv_apply, coe_morseCoboundaryAt_apply,
    morseCoboundary_apply_apply hm o h, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Finset.sum_filter_of_ne (p := fun q : criticalPoints 𝓘(ℝ, E) f ↦
      manifoldMorseIndex 𝓘(ℝ, E) f q = k) fun q _ hq ↦ by_contra fun hqk ↦ hq (by
        rw [morseCoboundaryEntry_of_ne (by have := p.property; omega), zero_smul]),
    Finset.sum_subtype (p := fun q : criticalPoints 𝓘(ℝ, E) f ↦
      manifoldMorseIndex 𝓘(ℝ, E) f q = k) _ fun q ↦ by simp]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [morseCochainsAtEquiv_apply]

end Coboundary

end SymplecticGeometry

end
