/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainEnds
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.BoundaryData
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Setup
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.MorseSmale
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Index
import SymplecticGeometry.Geometry.Manifold.Morse.Linearization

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
consecutive ones distinct, joined by trajectories `z s` from `c s` to `c (s + 1)`. Let `c i`
be a point of the chain that is the start only if the index of the start is less than
`finrank ℝ E`, and the end only if the index of the end is positive. Then `c i` is a
nondegenerate critical point whose index is neither `0` nor `finrank ℝ E`. -/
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

namespace NegGradientBoxChart

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {c : M} (B : NegGradientBoxChart g hf c)

/-- **Short nonzero stable vectors.** At a nondegenerate critical point `c` of index less than
`finrank ℝ E`, the stable space of a box chart is not `0`, so it has nonzero vectors of every
positive norm bound `δ`. -/
theorem exists_ne_zero_norm_lt (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f c < Module.finrank ℝ E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : B.stable, y ≠ 0 ∧ ‖y‖ < δ := by
  obtain ⟨K, α, hα, hs, hu⟩ := B.exists_dichotomy
  have : Nontrivial B.stable := Submodule.nontrivial_iff_ne_bot.2
    (hc.ne_bot_of_eq_map_range_of_neg_mgradient g B.coe_A B.isIdempotentElem_P B.commute_A_P hα
      hs hu hind B.stable_def)
  obtain ⟨v, hv⟩ := exists_ne (0 : B.stable)
  have : 0 < ‖v‖ := norm_pos_iff.2 hv
  refine ⟨(δ / (2 * ‖v‖)) • v, smul_ne_zero (div_ne_zero hδ.ne' (by positivity)) hv, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp
  linarith

/-- **A trajectory into `c` enters the box on its stable factor.** Let the chart of the box chart
`B` at `c` read the points of the stable set of `c` in the closed ball of radius `R₀ > 0` in the
range of `P`, and let `z` lie on a trajectory from `x ≠ c` to `c`. Then for every `δ > 0` there is
a nonzero stable vector `y₀` with `‖y₀‖ < δ` whose point `B.read (y₀, 0)` lies on that trajectory,
hence in the unstable set of `x`, and the stable coordinate along its orbit has nonzero velocity
at time `0`. -/
theorem exists_ne_zero_read_mem_unstableSet {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS : ∀ w ∈ closedBall (0 : E) R₀,
      B.q.symm w ∈ Flow.stableSet (negGradientFlow g hf) c → w ∈ range B.P)
    {x z : M} (hz : z ∈ (negGradientFlow g hf).unstableSet x ∩ (negGradientFlow g hf).stableSet c)
    (hxc : x ≠ c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y₀ : B.stable, y₀ ≠ 0 ∧ ‖y₀‖ < δ ∧
      B.read (y₀, 0) ∈ (negGradientFlow g hf).unstableSet x ∧
      deriv (fun t ↦ B.readStable (negGradientFlow g hf t (B.read (y₀, 0)))) 0 ≠ 0 := by
  obtain ⟨t, hsrc, hq, -, hst, hread⟩ :=
    (B.eventually_negGradientFlow_mem_box_of_tendsto hR₀ hS (Flow.mem_stableSet.1 hz.2) hδ).exists
  have hxU : negGradientFlow g hf t z ∈ (negGradientFlow g hf).unstableSet x :=
    (Flow.apply_mem_unstableSet_iff _ t).2 hz.1
  -- The point is not `c`, which is fixed and so on no unstable set but its own.
  have hne : negGradientFlow g hf t z ≠ c := fun h ↦
    hxc (Flow.eq_of_mem_unstableSet (Flow.fixed_of_mem_stableSet hz.2) (h ▸ hxU)).symm
  have hd := B.deriv_comp_readStable_negGradientFlow_ne_zero_of_mem_stableSet hS hsrc
    (hq.trans_le (min_le_right _ _)) ((Flow.apply_mem_stableSet_iff _ t).2 hz.2) hne
  rw [← hread] at hd hxU
  refine ⟨_, fun h ↦ hne ?_, hst, hxU, hd⟩
  rw [← hread, h, Prod.mk_zero_zero, B.read_zero]

end NegGradientBoxChart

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
  classical
  subst hg
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hbs₁ := Bool.toNat_le bs
  have hbe₁ := Bool.toNat_le be
  -- The critical point of box `j - 1`, for every `j`: `c (j - bs.toNat)`, stopped at the last
  -- box.
  let idx : ℕ → Fin (k + 2) := fun i ↦
    ⟨min (i - bs.toNat) (k + be.toNat), (min_le_right _ _).trans_lt (by omega)⟩
  -- The segment that follows box `j`.
  let sg : ℕ → Fin (k + 1) := fun j ↦ ⟨min (j + 1 - bs.toNat) k, by omega⟩
  have hidx : ∀ j < n, idx (j + 1) = (sg j).castSucc ∧ idx (j + 1 + 1) = (sg j).succ :=
    fun j hj ↦ ⟨Fin.ext (by simp only [idx, sg, Fin.val_castSucc]; omega),
      Fin.ext (by simp only [idx, sg, Fin.val_succ]; omega)⟩
  have hsad : ∀ j, IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (c (idx (j + 1))) ∧
      0 < manifoldMorseIndex 𝓘(ℝ, E) f (c (idx (j + 1))) ∧
      manifoldMorseIndex 𝓘(ℝ, E) f (c (idx (j + 1))) < Module.finrank ℝ E := fun j ↦
    hMS.manifoldMorseIndex_pos_and_lt_of_chain hmorse hcc hz _
      (fun h ↦ by
        rw [hc₀]
        refine hbs.1 ?_
        have := congrArg Fin.val h
        simp only [idx, Fin.val_zero] at this
        cases bs <;> simp_all)
      (fun h ↦ by
        rw [hcl]
        refine hbe.1 ?_
        have := congrArg Fin.val h
        simp only [idx, Fin.val_last] at this
        cases be <;> simp_all; omega)
  -- Step 1: the box charts and the data of each box.
  have hbox : ∀ j : ℕ, ∃ (B : NegGradientBoxChart g hf (c (idx (j + 1)))) (R₀ : ℝ),
      0 < R₀ ∧ B.ReadsInvariantSets B R₀ R₀ := fun j ↦
    exists_negGradientBoxChart_readsInvariantSets g hf (hMS.contMDiff.of_le (by norm_num))
      (hsad j).1
  choose B R₀ hR₀ hB using hbox
  have hset := fun j ↦ (B j).exists_boxSetup (hsad j).1 (hsad j).2.1 (hsad j).2.2 (hR₀ j) (hB j)
  choose Φ r₀ hr₀ hsetup hest₀ hest using hset
  -- Steps 2 and 5: the data `D`, with `D.r j = r₀ j / 2`, `D.ρ₀ = D.r`, and every field that the
  -- induction replaces or does not read set to `0`.
  let D : BoxChainData g hf :=
    { c := fun i ↦ c (idx i), B := B, Φ := Φ, r := fun j ↦ r₀ j / 2, ρ₀ := fun j ↦ r₀ j / 2,
      ρ₀' := 0, γ := fun _ _ ↦ 0, η := fun _ _ ↦ 0, T := 0 }
  let Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable :=
    fun j ↦ match j with
      | 0 => D.baseDisc
      | _ + 1 => fun _ _ _ _ _ ↦ 0
  have hr : ∀ j, D.r j ∈ Ioc 0 (r₀ j) := fun j ↦
    ⟨half_pos (hr₀ j), half_le_self (hr₀ j).le⟩
  have hsr : ∀ j, (B j).IsBoxSetup (R₀ j) (Φ j) (D.r j) := fun j ↦ hsetup j _ (hr j)
  have hsR : ∀ j, (B j).IsBoxSetup (R₀ j) (Φ j) (r₀ j) := fun j ↦ hsetup j _ ⟨hr₀ j, le_rfl⟩
  have htarget : ∀ j, ∀ r ∈ Ioc 0 (r₀ j), MapsTo (B j).addL
      (closedBall (0 : (B j).stable) r ×ˢ closedBall (0 : (B j).unstable) r) (B j).q.target :=
    fun j r hr' ↦ ((hsetup j r hr').mapsTo_closedBall).mono_right (hB j).closedBall_ρ_subset
  have hcrit : ∀ j, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (D.c (j + 1)) = 0 := fun j ↦
    mem_criticalPoints_iff_mfderiv_eq_zero.1 (hsad j).1.mem_criticalPoints
  have hcne : ∀ j < n, D.c (j + 1) ≠ D.c (j + 1 + 1) := fun j hj ↦ by
    simp only [D, (hidx j hj).1, (hidx j hj).2]
    exact hcc (sg j)
  have hstep : ∀ j < n, D.IsBrokenChainStep j (R₀ j) (R₀ (j + 1)) := fun j hj ↦
    { closedBall_ρ_subset := (hB j).closedBall_ρ_subset
      mem_unstableSet_iff := (hB j).mem_unstableSet_iff
      closedBall_ρ'_subset := (hB (j + 1)).closedBall_ρ'_subset
      mem_stableSet_iff := (hB (j + 1)).mem_stableSet_iff
      mfderiv_eq_zero := hcrit j
      mfderiv_eq_zero' := hcrit (j + 1)
      nondegenerate' := (hsad (j + 1)).1
      index_pos' := (hsad (j + 1)).2.1
      index_lt' := (hsad (j + 1)).2.2
      ρ'_pos := hR₀ (j + 1)
      c_ne := hcne j hj
      r_pos := (hr (j + 1)).1
      mapsTo_target := htarget (j + 1) _ (hr (j + 1))
      read_mem_stableSet := (hsr (j + 1)).stableFactorInStableSet
      read_mem_unstableSet := (hsr (j + 1)).unstableFactorInUnstableSet
      isBoxFlow := by
        filter_upwards [Ioc_mem_nhdsGT (hr₀ (j + 1))] with δ hδ
        exact (hsetup (j + 1) δ hδ).isBoxFlow
      estimates := hest (j + 1) }
  -- Step 3: the points between the boxes.
  let xp : ℕ → M := fun j ↦ z (sg j)
  -- Step 4: the stable vector `y₀` and the slice `H₀` at the start.
  obtain ⟨y₀, H₀, hy₀, hy₀r, hmax, hslice⟩ : ∃ (y₀ : (D.B 0).stable)
      (H₀ : Submodule ℝ (D.B 0).stable), y₀ ≠ 0 ∧ ‖y₀‖ < D.r 0 ∧
      (bs = false → IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f x ∧
        manifoldMorseIndex 𝓘(ℝ, E) f x = Module.finrank ℝ E ∧
        (D.B 0).addL (y₀, 0) ∈ (D.B 0).q.target ∧
        (D.B 0).read (y₀, 0) ∈ (negGradientFlow g hf).unstableSet x) ∧
      (bs = false →
        deriv (fun t ↦ (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0 ≠
          0 ∧
        IsCompl (ℝ ∙ deriv (fun t ↦
          (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0) H₀) := by
    by_cases hb : bs = false
    · -- At a maximum, a point of the first orbit read in box `0` on its stable factor.
      have h1 : D.c 1 = c (0 : Fin (k + 1)).succ := by
        simp only [D]
        congr 1
        exact Fin.ext (by simp only [idx, Fin.succ_zero_eq_one, Fin.val_one]; simp_all; omega)
      have hz₀ := hz 0
      have hc1 := hcc 0
      rw [Fin.castSucc_zero, hc₀, ← h1] at hz₀ hc1
      obtain ⟨y₀, hy₀, hst, hU, hd⟩ := (D.B 0).exists_ne_zero_read_mem_unstableSet (hR₀ 0)
        (fun w hw ↦ ((hB 0).mem_stableSet_iff w hw).1) hz₀ hc1 (hr 0).1
      obtain ⟨H₀, hH₀⟩ := Submodule.exists_isCompl
        (ℝ ∙ deriv (fun s ↦ (D.B 0).readStable (negGradientFlow g hf s ((D.B 0).read (y₀, 0)))) 0)
      refine ⟨y₀, H₀, hy₀, hst, fun _ ↦ ⟨?_, ?_, ?_, hU⟩, fun _ ↦ ⟨hd, hH₀⟩⟩
      · exact hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
          (mem_criticalPoints_of_mem_unstableSet_negGradientFlow g hf hz₀.1)
      · exact le_antisymm manifoldMorseIndex_le_finrank
          (not_lt.1 fun h ↦ absurd (hbs.2 h) (by simp [hb]))
      · exact htarget 0 _ (hr 0) ⟨mem_closedBall_zero_iff.2 hst.le,
          mem_closedBall_zero_iff.2 (by simpa using (hr 0).1.le)⟩
    · -- Otherwise any short nonzero stable vector.
      obtain ⟨y₀, hy₀, hst⟩ := (B 0).exists_ne_zero_norm_lt (hsad 0).1 (hsad 0).2.2 (hr 0).1
      exact ⟨y₀, ⊥, hy₀, hst, fun h ↦ absurd h hb, fun h ↦ absurd h hb⟩
  -- Step 6: the end at a minimum.
  have hmin : be = false → IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f y ∧
      manifoldMorseIndex 𝓘(ℝ, E) f y = 0 ∧
      xp n ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (n + 1)) ∧
      Tendsto (fun t ↦ negGradientFlow g hf t (xp n)) atTop (𝓝 y) ∧ 0 < R₀ n ∧
      (∀ w ∈ closedBall (0 : E) (R₀ n),
        (D.B n).q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (n + 1)) →
          (D.B n).P w = 0) ∧ D.c (n + 1) ≠ y := by
    intro hbe₀
    -- Box `n` sits at `c k`, and the segment after it is the last one, from `c k` to `y`.
    have hsn : sg n = Fin.last k := Fin.ext (by simp only [sg, Fin.val_last]; simp_all)
    have hcn : D.c (n + 1) = c (Fin.last k).castSucc := by
      simp only [D]
      congr 1
      exact Fin.ext (by simp only [idx, Fin.val_castSucc, Fin.val_last]; simp_all)
    have hzl := hz (Fin.last k)
    rw [Fin.succ_last, hcl] at hzl
    refine ⟨hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
        (mem_criticalPoints_of_mem_stableSet_negGradientFlow g hf hzl.2),
      Nat.eq_zero_of_not_pos fun h ↦ absurd (hbe.2 h) (by simp [hbe₀]), ?_, ?_, hR₀ n,
      fun w hw ↦ ((hB n).mem_unstableSet_iff w hw).1, ?_⟩
    · simp only [xp, hsn, hcn]
      exact hzl.1
    · simp only [xp, hsn]
      exact Flow.mem_stableSet.1 hzl.2
    · have := hcc (Fin.last k)
      rwa [Fin.succ_last, hcl, ← hcn] at this
  refine ⟨D, Γ, R₀, fun j ↦ R₀ (j + 1), xp, y₀, H₀, r₀,
    { mfderiv_eq_zero_zero := hcrit 0
      ρ_pos := fun j _ ↦ hR₀ j
      step := hstep
      readsFlow := D.readsFlow_def.2 fun j ↦ (hsr j).readsFlowOn
      mapsTo_target_zero := htarget 0 _ (hr 0)
      read_mem_stableSet_zero := (hsr 0).stableFactorInStableSet
      read_mem_unstableSet_zero := (hsr 0).unstableFactorInUnstableSet
      isBoxFlow_zero := (hsr 0).isBoxFlow
      estimates_zero := by
        obtain ⟨σ, κ, θ, ε, L, hκ, hθ, h₁, h₂, hall⟩ := hest₀ 0
        exact ⟨σ, κ, θ, ε, L, (hall _ (hr 0)).1, (hall _ (hr 0)).2, hκ, hθ, h₁, h₂⟩
      x_mem_unstableSet := fun j hj ↦ by
        simp only [D, xp, (hidx j hj).1]
        exact (hz (sg j)).1
      tendsto_x := fun j hj ↦ by
        have := Flow.mem_stableSet.1 (hz (sg j)).2
        rwa [← (hidx j hj).2] at this
      Γ_zero := rfl
      mapsTo_ρ := fun j _ ↦ (hsr j).mapsTo_closedBall
      mapsTo_ρ' := fun j _ ↦ (hsr (j + 1)).mapsTo_closedBall
      mapsTo_ρ_last := fun _ ↦ (hsr n).mapsTo_closedBall
      stableSetOnFactor_zero := (hsr 0).stableSetOnFactor
      unstableSetOnFactor_last := fun _ ↦ (hsr n).unstableSetOnFactor
      ρ₀_pos := (hr 0).1
      ρ₀_le := le_rfl
      y₀_ne_zero := hy₀
      norm_y₀_lt := hy₀r
      maximum_start := hmax
      slice_start := hslice
      minimum_end := hmin
      r_lt := fun j _ ↦ half_lt_self (hr₀ j)
      mapsTo_target := fun j _ ↦ htarget j _ ⟨hr₀ j, le_rfl⟩
      stableSetOnFactor := fun j _ ↦ (hsR j).stableSetOnFactor
      unstableSetOnFactor := fun j _ ↦ (hsR j).unstableSetOnFactor
      stableFactorInStableSet := fun j _ ↦ (hsR j).stableFactorInStableSet
      unstableFactorInUnstableSet := fun j _ ↦ (hsR j).unstableFactorInUnstableSet
      hasEqualTimeEstimate := fun j _ r hr' ↦
        (hsetup j r ⟨hr'.1, hr'.2.trans (hr j).2⟩).exists_hasEqualTimeEstimate
      nondegenerate := fun j _ ↦ (hsad j).1
      c_ne := hcne }, fun j hj ↦ ?_⟩
  simp only [D, idx]
  congr 1
  exact Fin.ext (by simp only; omega)

end BoxChainData

end SymplecticGeometry

end
