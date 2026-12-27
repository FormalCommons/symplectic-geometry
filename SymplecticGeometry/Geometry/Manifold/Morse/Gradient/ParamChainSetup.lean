/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainEnds
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Setup
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.MorseSmale
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Index

/-!
# The boxes along a broken trajectory

A broken trajectory `γ` of the negative gradient flow of a Morse function `f`, from `x` to `y`,
is given by its critical points `c : Fin (k + 2) → M`, with `c 0 = x`, `c (Fin.last _) = y` and
consecutive ones distinct, and by points `z : Fin (k + 1) → M` with `z s` in
`W^u(c s) ∩ W^s(c (s + 1))`, as in `Flow.brokenTrajectoryRecords`, whose own count of pieces is
`k + 1`; so `γ` breaks at the `k` critical points `c 1, …, c k`. Put a box at every critical point
of `γ` but a start that is a maximum and an end that is a minimum: with `bs = true` exactly when
`x` is not a maximum and `be = true` exactly when `y` is not a minimum, there are `n + 1` boxes,
`n + 1 = bs.toNat + k + be.toNat`, and box `j` sits at `c (j + 1 - bs.toNat)`.

This file chooses these boxes and everything else that
`SymplecticGeometry.BoxChainData.exists_homeomorph_brokenEndChains` and the level charts built on
its homeomorphism take as hypotheses.

## Main definitions

* `SymplecticGeometry.BoxChainData.IsBrokenTrajectorySetup`: the setting
  `SymplecticGeometry.BoxChainData.IsBrokenEndChainsSetup` together with radii `R j > D.r j` on
  which the boxes still read the flow's invariant sets on their factors and lie in the targets of
  their charts, the equal-time estimates at every radius up to `D.r j`, the nondegeneracy of the
  critical points of the boxes and the distinctness of consecutive ones.

## Main results

* `SymplecticGeometry.BoxChainData.exists_isBrokenTrajectorySetup`: for a Morse function whose
  negative gradient is Morse–Smale and a broken trajectory as above, such data exist, with box `j`
  at `c (j + 1 - bs.toNat)`.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

universe u

open Bundle Filter Metric Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} (D : BoxChainData g hf)
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}

variable (Γ) in
/-- **The boxes along a broken trajectory.** The data `D` of `n + 1` boxes, with the radii `ρ`,
`ρ'`, the points `x j`, the discs `Γ`, the stable vector `y₀`, the subspace `H₀`, the start `xs`
and the end `ye`, satisfy the hypotheses `BoxChainData.IsBrokenEndChainsSetup` of the chart of the
chains of the ends, which this structure extends, and besides, for radii `R`:
* for each box `j ≤ n`, `D.r j < R j`, the box of radius `R j` lies in the target of the chart of
  box `j`, which reads on it the stable and the unstable set of `D.c (j + 1)` on their factors,
  and conversely reads the two factors into these sets;
* for each box `j ≤ n` and each radius `r ∈ (0, D.r j]`, the box of radius `r` has, for every
  factor `θ > 0`, the equal-time estimate with factor `θ` from some time on;
* each `D.c (j + 1)` with `j ≤ n` is a nondegenerate critical point, and
  `D.c (j + 1) ≠ D.c (j + 2)` for `j < n`. -/
structure IsBrokenTrajectorySetup (bs be : Bool) (n : ℕ) (ρ ρ' : ℕ → ℝ) (x : ℕ → M)
    (y₀ : (D.B 0).stable) (xs : M) (H₀ : Submodule ℝ (D.B 0).stable) (ye : M) (R : ℕ → ℝ) :
    Prop extends D.IsBrokenEndChainsSetup Γ bs be n ρ ρ' x y₀ xs H₀ ye where
  r_lt : ∀ j ≤ n, D.r j < R j
  mapsTo_target : ∀ j ≤ n, MapsTo (D.B j).addL
    (closedBall (0 : (D.B j).stable) (R j) ×ˢ closedBall (0 : (D.B j).unstable) (R j))
    (D.B j).q.target
  stableSetOnFactor : ∀ j ≤ n, (D.B j).StableSetOnFactor (R j)
  unstableSetOnFactor : ∀ j ≤ n, (D.B j).UnstableSetOnFactor (R j)
  stableFactorInStableSet : ∀ j ≤ n, (D.B j).StableFactorInStableSet (R j)
  unstableFactorInUnstableSet : ∀ j ≤ n, (D.B j).UnstableFactorInUnstableSet (R j)
  hasEqualTimeEstimate : ∀ j ≤ n, ∀ r ∈ Ioc 0 (D.r j), ∀ θ : ℝ≥0, 0 < θ →
    ∃ T₁ : ℝ, (D.B j).HasEqualTimeEstimate r θ T₁
  nondegenerate : ∀ j ≤ n, IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c (j + 1))
  c_ne : ∀ j < n, D.c (j + 1) ≠ D.c (j + 1 + 1)

end BoxChainData

namespace IsMorseSmaleGradient

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f}

/-- **The critical points of a broken trajectory that get a box are saddles.** Let `f` be a Morse
function whose negative gradient is Morse–Smale, and `c 0, …, c (k + 1)` a chain of points,
consecutive ones distinct, joined by trajectories `z s` from `c s` to `c (s + 1)`. Then each
`c i` is a nondegenerate critical point, and its index is neither `0` nor `finrank ℝ E` as soon
as it is not the start or the start is not a maximum, and it is not the end or the end is not a
minimum. -/
theorem manifoldMorseIndex_pos_and_lt_of_chain (h : IsMorseSmaleGradient g f)
    (hmorse : IsMorse 𝓘(ℝ, E) f) {k : ℕ} {c : Fin (k + 2) → M} {z : Fin (k + 1) → M}
    (hcc : ∀ j : Fin (k + 1), c j.castSucc ≠ c j.succ)
    (hz : ∀ j : Fin (k + 1), z j ∈ (negGradientFlow g hf).unstableSet (c j.castSucc) ∩
      (negGradientFlow g hf).stableSet (c j.succ)) (i : Fin (k + 2))
    (hi₀ : i = 0 → manifoldMorseIndex 𝓘(ℝ, E) f (c 0) < Module.finrank ℝ E)
    (hil : i = Fin.last _ → 0 < manifoldMorseIndex 𝓘(ℝ, E) f (c (Fin.last _))) :
    IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (c i) ∧
      0 < manifoldMorseIndex 𝓘(ℝ, E) f (c i) ∧
      manifoldMorseIndex 𝓘(ℝ, E) f (c i) < Module.finrank ℝ E := by
  have hanti := h.strictAnti_manifoldMorseIndex_of_chain hf hmorse hcc hz
  refine ⟨?_, ?_, ?_⟩
  · -- Every point of the chain is the end or the start of one of its trajectories.
    refine hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints ?_
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact mem_criticalPoints_of_mem_unstableSet_negGradientFlow g hf (hz j).1
    · simpa using mem_criticalPoints_of_mem_stableSet_negGradientFlow g hf (hz (Fin.last k)).2
  · by_cases hil' : i = Fin.last _
    · exact hil' ▸ hil hil'
    · exact (Nat.zero_le _).trans_lt (hanti (Fin.lt_last_iff_ne_last.2 hil'))
  · by_cases hi₀' : i = 0
    · exact hi₀' ▸ hi₀ hi₀'
    · exact (hanti (Fin.pos_iff_ne_zero.2 hi₀')).trans_le manifoldMorseIndex_le_finrank

end IsMorseSmaleGradient

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- **The boxes along a broken trajectory exist.** Let `f` be a Morse function whose negative
gradient for `g` is Morse–Smale, and let the Riemannian structure be that of `g`. Let a broken
trajectory from `x` to `y` be given by critical points `c : Fin (k + 2) → M`, consecutive ones
distinct, and points `z s ∈ W^u(c s) ∩ W^s(c (s + 1))`, so that it breaks at `k` critical points.
Let `bs` say whether `x` is not a maximum and `be` whether `y` is not a minimum, and
`n + 1 = bs.toNat + k + be.toNat`.

Then there are data `D` of `n + 1` boxes, discs `Γ`, radii `ρ`, `ρ'` and `R`, points `xp j`, a
stable vector `y₀` of box `0` and a subspace `H₀` of its stable space such that
`D.IsBrokenTrajectorySetup Γ bs be n ρ ρ' xp y₀ x H₀ y R`, and box `j ≤ n` sits at the critical
point `c (j + 1 - bs.toNat)`. -/
theorem exists_isBrokenTrajectorySetup (hMS : IsMorseSmaleGradient g f)
    (hmorse : IsMorse 𝓘(ℝ, E) f)
    (hg : ‹RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    {k : ℕ} {c : Fin (k + 2) → M} {z : Fin (k + 1) → M} {x y : M} (hc₀ : c 0 = x)
    (hcl : c (Fin.last _) = y) (hcc : ∀ j : Fin (k + 1), c j.castSucc ≠ c j.succ)
    (hz : ∀ j : Fin (k + 1), z j ∈ (negGradientFlow g hf).unstableSet (c j.castSucc) ∩
      (negGradientFlow g hf).stableSet (c j.succ))
    (bs be : Bool) (hbs : bs = true ↔ manifoldMorseIndex 𝓘(ℝ, E) f x < Module.finrank ℝ E)
    (hbe : be = true ↔ 0 < manifoldMorseIndex 𝓘(ℝ, E) f y)
    {n : ℕ} (hk : n + 1 = bs.toNat + k + be.toNat) :
    ∃ (D : BoxChainData g hf)
      (Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable)
      (ρ ρ' : ℕ → ℝ) (xp : ℕ → M) (y₀ : (D.B 0).stable) (H₀ : Submodule ℝ (D.B 0).stable)
      (R : ℕ → ℝ),
      D.IsBrokenTrajectorySetup Γ bs be n ρ ρ' xp y₀ x H₀ y R ∧
      ∀ j (hj : j ≤ n), D.c (j + 1) = c ⟨j + 1 - bs.toNat, by
        have := Bool.toNat_le bs; have := Bool.toNat_le be; omega⟩ := by
  sorry

end BoxChainData

end SymplecticGeometry

end
