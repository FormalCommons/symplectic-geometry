/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.BrokenChart
import SymplecticGeometry.Dynamics.Flow.LevelCrossing
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.Chart
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.CornerCoords
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelCoords
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.Sections

/-!
# The chart of the ends at a broken trajectory: the data at the breaks

A `SymplecticGeometry.BrokenTrajectoryChart` `C` at a broken trajectory with critical points
`c : Fin (k + 2) → M` and points `z : Fin (k + 1) → M` bundles the data of the chart lemmas
`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart.exists_injOn_jointLevelCoords` and
`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart.exists_isCompact_injOn_levelCoords_zero`
that do not depend on the chart levels. This file supplies those of their further hypotheses that
concern the point of the cube of the broken chain and the breaks `j < n` between consecutive
boxes, in the form in which the two lemmas take them:

* the point `C.q₀ = (0, C.ι C.y₀, C.v₀)` of the cube, at which the chart `C.e` takes the broken
  chain (`SymplecticGeometry.BrokenTrajectoryChart.e_q₀`): its box parameters are `0`, its exit
  points from the boxes `j < n` are the exit points `C.w j` of the tower, and its points on the
  levels `lv` are those of the broken chain;
* the section data at each break: the entrance slice of box `j + 1` is the zero level of a form
  `ℓ j ∘ pr j ∘ readStable`, which is `C¹` with nonzero derivative along the flow at the entrance
  point of box `j + 1` (`BoxChainData.IsGluingTower.exists_sections`, chosen for every `j`);
* for chart levels `b s` strictly between `f (c (s + 1))` and `f (c s)`, the times `t j` at which
  the orbit of `C.w j` crosses the level of its segment `j + 1 - bs.toNat`
  (`Flow.levelCrossingTime`): the exit point `C.w j` runs from `D.c (j + 1)` to `D.c (j + 2)`
  (`BoxChainData.IsGluingTower.IsBrokenChain.w_mem_unstableSet_inter_stableSet`), the critical
  points of that segment;
* the points of `C.e C.q₀` on the chart levels are the points there of the broken trajectory
  recorded through the points `z` (`Flow.brokenRecordThrough`), by
  `BoxChainData.IsBrokenEndChainsChart.`
  `brokenTrajectoryLevelPoint_chainLevelPoints_eq_chainLevelPoints`
  and the field `chainLevelPoints_eq` of `C`.

It also states, at the data of `C`, what the closed embedding of the cube by the records of the
chains (`BoxChainData.IsGluingTower.isClosedEmbedding_chainLevelPoints_and_range_mem_nhdsWithin`)
gives near the record of the broken chain: the box parameters as corner coordinates there
(`BoxChainData.IsBrokenEndChainsChart.exists_cornerCoords`), compact neighbourhoods of it made of
records of chains over compact neighbourhoods of `C.q₀`, and records of chains that tend to it.

## Main definitions

* `SymplecticGeometry.BrokenTrajectoryChart.q₀`: the point of the cube of the broken chain.

## Main results

* `SymplecticGeometry.BrokenTrajectoryChart.exists_sections`: the section data at the breaks.
* `SymplecticGeometry.BrokenTrajectoryChart.forall_segment_mem_Ioo`: the chart levels lie
  between the values of `f` at the critical points of their segments, read at the boxes, both
  at the breaks and at the ends.
* `SymplecticGeometry.BrokenTrajectoryChart.exists_eq_apply_negGradientFlow_w`: the
  crossing times of the chart levels on the orbits of the exit points.
* `SymplecticGeometry.BrokenTrajectoryChart.brokenTrajectoryLevelPoint_eq_chainLevelPoints_e_q₀`:
  the points of the broken chain on the chart levels are those of the recorded broken trajectory.
* `SymplecticGeometry.BrokenTrajectoryChart.brokenTrajectoryLevelPoint_chainLevelPoints_e`: the
  points of the record of a chain on the chart levels are the points of the chain there.
* `SymplecticGeometry.BrokenTrajectoryChart.`
  `isClosedEmbedding_chainLevelPoints_and_range_mem_nhdsWithin`:
  the records of the chains `C.e q` form a closed embedding of the cube onto a neighbourhood of
  the record of the broken chain.
* `SymplecticGeometry.BrokenTrajectoryChart.exists_cornerCoords`: the box parameters, read on the
  records of the chains, as corner coordinates near the record of the broken chain.
* `SymplecticGeometry.BrokenTrajectoryChart.exists_isCompact_image_chainLevelPoints_mem_nhdsWithin`,
  `SymplecticGeometry.BrokenTrajectoryChart.exists_tendsto_chainLevelPoints`: compact
  neighbourhoods of that record made of records of chains, and records of chains that tend to it.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

universe u

open Bundle Filter Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {bs be : Bool} {n k : ℕ}
  {hk : n + 1 = bs.toNat + k + be.toNat} {I : Type*} {lv : I → ℝ} {x y : M}
  {c : Fin (k + 2) → M} {z : Fin (k + 1) → M}

open BoxChainData (Chains)

namespace BrokenTrajectoryChart

variable (C : BrokenTrajectoryChart g hf bs be hk lv x y c z)

/-- **The point of the cube of the broken chain**: the point `(0, C.ι C.y₀, C.v₀)` of the cube
`[0, a] ^ k × (S × K)` of the chart `C.e`, with box parameters `0`. -/
def q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 C.a) ×ˢ (C.S ×ˢ C.K) : Set _) :=
  ⟨(0, C.ι C.y₀, C.v₀), fun _ _ ↦ ⟨le_rfl, C.a_pos.le⟩, C.isBrokenChainRecord.s_mem, C.v₀_mem_K⟩

/-- The point `C.q₀`, by definition. -/
theorem q₀_def : (C.q₀ : (Fin k → ℝ) × C.Y × (C.D.B n).unstable) = (0, C.ι C.y₀, C.v₀) := (rfl)

/-- The box parameters of the point `C.q₀` of the cube vanish. -/
@[simp]
theorem fst_q₀ : (C.q₀ : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).1 = 0 := by
  rw [q₀_def]

/-- The point `C.q₀` of the cube is the pair of the box parameters `0` and its second component. -/
theorem coe_q₀_eq_mk_zero_snd : (C.q₀ : (Fin k → ℝ) × C.Y × (C.D.B n).unstable) =
    (0, (C.q₀ : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).2) :=
  Prod.ext C.fst_q₀ rfl

/-- The chart `C.e` takes the broken chain `C.P (0, C.ι C.y₀, C.v₀)` at the point `C.q₀`. -/
theorem e_q₀ : (C.e C.q₀ : Chains M (n + 1)) = C.P (0, C.ι C.y₀, C.v₀) := by
  rw [C.isBrokenEndChainsChart.isPadEndsChart.coe_apply_of_fst_eq_zero C.fst_q₀, q₀_def]

/-- The exit point of the chain `C.e C.q₀` from each box `j < n` is the exit point `C.w j` of the
tower. -/
theorem snd_e_q₀ : ∀ j (hj : j < n), ((C.e C.q₀ : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2 = C.w j :=
  fun j hj ↦ C.e_q₀ ▸ C.isBrokenChainRecord.exit_eq ⟨j, hj⟩

/-- The points of the chain `C.e C.q₀` on the levels `lv` are those of the broken chain. -/
theorem chainLevelPoints_e_q₀ :
    C.D.chainLevelPoints (C.e C.q₀ : Chains M (n + 1)) lv (f (cond be (C.D.c (n + 1)) y))
        (f (cond bs (C.D.c 1) x)) =
      C.D.chainLevelPoints (C.P (0, C.ι C.y₀, C.v₀)) lv (f (cond be (C.D.c (n + 1)) y))
        (f (cond bs (C.D.c 1) x)) := by
  rw [C.e_q₀]

/-- **The section data at the breaks.** For every break `j < n` of a `BrokenTrajectoryChart`,
the entrance slice `{y | pr j ((D.B (j + 1)).readStable y) ∈ H j}` of box `j + 1` is the zero
level of the function `ℓ j ∘ pr j ∘ (D.B (j + 1)).readStable`; this function vanishes at the
entrance point `negGradientFlow g hf (T (j + 1)) (w j)` of box `j + 1`, is `C¹` there, and has
nonzero derivative along the orbit of that point at time `0`; and the entrance point into box
`j + 1` of every value of the tower's chart `P` on its cube lies in the slice. The data at the
indices `j ≥ n` are arbitrary. -/
theorem exists_sections :
    ∃ (W : ℕ → Type u) (_ : ∀ j, NormedAddCommGroup (W j)) (_ : ∀ j, NormedSpace ℝ (W j))
      (pr : ∀ j, (C.D.B (j + 1)).stable → W j) (H : ∀ j, Submodule ℝ (W j))
      (ℓ : ∀ j, W j →L[ℝ] ℝ),
      (∀ j < n, ∀ y, ℓ j (pr j ((C.D.B (j + 1)).readStable y)) = 0 ↔
        pr j ((C.D.B (j + 1)).readStable y) ∈ H j) ∧
      (∀ j < n, ℓ j (pr j ((C.D.B (j + 1)).readStable
        (negGradientFlow g hf (C.T (j + 1)) (C.w j)))) = 0) ∧
      (∀ j < n, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1
        (fun y ↦ ℓ j (pr j ((C.D.B (j + 1)).readStable y)))
        (negGradientFlow g hf (C.T (j + 1)) (C.w j))) ∧
      (∀ j < n, deriv (fun s ↦ ℓ j (pr j ((C.D.B (j + 1)).readStable
        (negGradientFlow g hf s (negGradientFlow g hf (C.T (j + 1)) (C.w j)))))) 0 ≠ 0) ∧
      ∀ j (hj : j < n), ∀ q ∈ paramCube (Icc 0 C.b) C.S (C.r n),
        pr j ((C.D.B (j + 1)).readStable ((C.P q).2.2 ⟨j + 1, by omega⟩).1) ∈ H j := by
  -- Choose the data of `BoxChainData.IsGluingTower.exists_sections` at each break, and any data
  -- at the other indices.
  have key : ∀ j, ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
      (pr : (C.D.B (j + 1)).stable → W) (H : Submodule ℝ W) (ℓ : W →L[ℝ] ℝ), ∀ hj : j < n,
      (∀ y, ℓ (pr ((C.D.B (j + 1)).readStable y)) = 0 ↔
        pr ((C.D.B (j + 1)).readStable y) ∈ H) ∧
      ℓ (pr ((C.D.B (j + 1)).readStable (negGradientFlow g hf (C.T (j + 1)) (C.w j)))) = 0 ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (fun y ↦ ℓ (pr ((C.D.B (j + 1)).readStable y)))
        (negGradientFlow g hf (C.T (j + 1)) (C.w j)) ∧
      deriv (fun s ↦ ℓ (pr ((C.D.B (j + 1)).readStable
        (negGradientFlow g hf s (negGradientFlow g hf (C.T (j + 1)) (C.w j)))))) 0 ≠ 0 ∧
      ∀ q ∈ paramCube (Icc 0 C.b) C.S (C.r n),
        pr ((C.D.B (j + 1)).readStable ((C.P q).2.2 ⟨j + 1, by omega⟩).1) ∈ H := by
    intro j
    by_cases hj : j < n
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, W, _, _, _,
        pr, H, ℓ, hℓH, hℓ0, hℓ, hv, -, -, -, hPk, -⟩ := C.isGluingTower.exists_sections hj
      exact ⟨W, _, _, pr, H, ℓ, fun _ ↦ ⟨hℓH, hℓ0, hℓ, hv, hPk⟩⟩
    · exact ⟨E, _, _, 0, ⊥, 0, fun h ↦ absurd h hj⟩
  choose W iN iS pr H ℓ hspec using key
  exact ⟨W, iN, iS, pr, H, ℓ, fun j hj ↦ (hspec j hj).1, fun j hj ↦ (hspec j hj).2.1,
    fun j hj ↦ (hspec j hj).2.2.1, fun j hj ↦ (hspec j hj).2.2.2.1,
    fun j hj ↦ (hspec j hj).2.2.2.2⟩

/-- **The chart levels lie between the critical points of their segments, read at the boxes.**
Let `c 0 = x` and `c (Fin.last (k + 1)) = y`, and let the chart levels `b s` lie strictly between
`f (c (s + 1))` and `f (c s)`. Then the level `b s` of the segment `s = j + 1 - bs.toNat` of a
break `j < n` lies strictly between `f (D.c (j + 2))` and `f (D.c (j + 1))`; when `bs = false`,
the level `b 0` lies strictly between `f (D.c 1)` and `f x`; and when `be = false`, the level
`b (Fin.last k)` lies strictly between `f y` and `f (D.c (n + 1))`. -/
theorem forall_segment_mem_Ioo (hc₀ : c 0 = x) (hcl : c (Fin.last (k + 1)) = y)
    {b : Fin (k + 1) → ℝ} (hb : ∀ s, b s ∈ Ioo (f (c s.succ)) (f (c s.castSucc))) :
    (∀ j < n, ∀ s : Fin (k + 1), (s : ℕ) = j + 1 - bs.toNat →
        b s ∈ Ioo (f (C.D.c (j + 1 + 1))) (f (C.D.c (j + 1)))) ∧
      (bs = false → b 0 ∈ Ioo (f (C.D.c 1)) (f x)) ∧
      (be = false → b (Fin.last k) ∈ Ioo (f y) (f (C.D.c (n + 1)))) :=
  BoxChainData.forall_segment_of_forall_castSucc_succ hk (hc₀.trans C.cond_start.symm)
    (hcl.trans C.cond_end.symm) (fun j ↦ (C.c_eq j).symm)
    (Q := fun s p q ↦ b s ∈ Ioo (f q) (f p)) hb

/-- **The crossing times of the chart levels at the breaks.** Let `c 0 = x` and
`c (Fin.last (k + 1)) = y`, and let the chart levels `b s` lie strictly between `f (c (s + 1))`
and `f (c s)`. Then for every break `j < n` of a `BrokenTrajectoryChart`, the orbit of the exit
point `C.w j` crosses the level `b s` of its segment `s = j + 1 - bs.toNat` at some time `t j`. -/
theorem exists_eq_apply_negGradientFlow_w (hc₀ : c 0 = x) (hcl : c (Fin.last (k + 1)) = y)
    {b : Fin (k + 1) → ℝ} (hb : ∀ s, b s ∈ Ioo (f (c s.succ)) (f (c s.castSucc))) :
    ∃ t : ℕ → ℝ, ∀ j < n, ∀ s : Fin (k + 1), (s : ℕ) = j + 1 - bs.toNat →
      b s = f (negGradientFlow g hf (t j) (C.w j)) := by
  have hseg := (C.forall_segment_mem_Ioo hc₀ hcl hb).1
  -- The segment of the break `j`, defined for every `j`; for `j < n` it is `j + 1 - bs.toNat`.
  let sg : ℕ → Fin (k + 1) := fun j ↦ ⟨min (j + 1 - bs.toNat) k, by omega⟩
  refine ⟨fun j ↦ (negGradientFlow g hf).levelCrossingTime f (b (sg j)) (C.w j),
    fun j hj s hs ↦ ?_⟩
  obtain rfl : sg j = s := Fin.ext (by have := be.toNat_le; simp only [sg]; omega)
  exact (hf.continuous.apply_flow_levelCrossingTime_of_mem_unstableSet_inter_stableSet
    (C.isBrokenChainRecord.toIsBrokenChain.w_mem_unstableSet_inter_stableSet hj)
    (hseg j hj _ hs)).symm

/-- **The points of the records of the chains on the chart levels.** Let `b : Fin (k + 1) → ℝ` be
chart levels strictly between the levels of the ends of the chains, none of them a critical value
of `f`. Then for every point `q` of the cube, the point on the level `b s` of the record on the
levels `lv` of the chain `C.e q` is the point of that chain on the level `b s`, read as the level
`inr s` of the levels `Sum.elim lv b`. -/
theorem brokenTrajectoryLevelPoint_chainLevelPoints_e {b : Fin (k + 1) → ℝ}
    (hbI : ∀ s, b s ∈ Ioo (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x)))
    (hbc : ∀ s, ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ b s)
    (q : ((univ.pi fun _ : Fin k ↦ Icc 0 C.a) ×ˢ (C.S ×ˢ C.K) : Set _)) (s : Fin (k + 1)) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f (cond bs (C.D.c 1) x)
        (cond be (C.D.c (n + 1)) y)
        ((lv ⁻¹' Ioo (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x))).domRestrict lv)
        (C.D.chainLevelPoints (C.e q : Chains M (n + 1)) lv (f (cond be (C.D.c (n + 1)) y))
          (f (cond bs (C.D.c 1) x))) (b s) =
      C.D.chainLevelPoints (C.e q : Chains M (n + 1)) (Sum.elim lv b)
        (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x)) ⟨.inr s, hbI s⟩ := by
  have hrec := C.isBrokenChainRecord
  rw [BoxChainData.chainLevelPoints_sumElim_inr]
  exact C.isBrokenEndChainsChart.brokenTrajectoryLevelPoint_chainLevelPoints_eq_chainLevelPoints
    C.isGluingTower C.readsFlow hrec.c_mem_criticalPoints
    (Flow.mem_brokenTrajectorySpace.1 hrec.mem_brokenTrajectorySpace).1 hrec.dense hrec.lv_ne q
    (hbI s) (hbc s)

/-- **The points of the broken chain on the chart levels.** Let `c 0 = x` and
`c (Fin.last (k + 1)) = y`, and let `b : Fin (k + 1) → ℝ` be chart levels strictly between the
levels of the ends, none of them a critical value of `f`. Then the point of the chain `C.e C.q₀`
on the level `b s`, read as the level `inr s` of the levels `Sum.elim lv b`, is the point on the
level `b s` of the broken trajectory through the points `z` (`Flow.brokenRecordThrough`). -/
theorem brokenTrajectoryLevelPoint_eq_chainLevelPoints_e_q₀ (hc₀ : c 0 = x)
    (hcl : c (Fin.last (k + 1)) = y) {b : Fin (k + 1) → ℝ}
    (hbI : ∀ s, b s ∈ Ioo (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x)))
    (hbc : ∀ s, ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ b s) (s : Fin (k + 1)) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f (c 0) (c (Fin.last (k + 1)))
        ((lv ⁻¹' Ioo (f (c (Fin.last (k + 1)))) (f (c 0))).domRestrict lv)
        (Flow.brokenRecordThrough (negGradientFlow g hf) f lv c z) (b s) =
      C.D.chainLevelPoints (C.e C.q₀ : Chains M (n + 1)) (Sum.elim lv b)
        (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x)) ⟨.inr s, hbI s⟩ := by
  subst hc₀ hcl
  rw [← C.brokenTrajectoryLevelPoint_chainLevelPoints_e hbI hbc C.q₀ s, C.e_q₀, C.cond_start,
    C.cond_end, C.chainLevelPoints_eq]

/-- **The records of the chains of a broken trajectory chart.** For a `BrokenTrajectoryChart` `C`
of a negative gradient with isolated critical points, the map sending a point `q` of the cube to
the record on the levels `lv` of the chain `C.e q` is a closed embedding into the records, with
values in the space of broken trajectories between the ends of the chains, and its range is a
neighbourhood there of the record of the broken chain of `C`. This is
`BoxChainData.IsGluingTower.isClosedEmbedding_chainLevelPoints_and_range_mem_nhdsWithin` at the
data of `C`. -/
theorem isClosedEmbedding_chainLevelPoints_and_range_mem_nhdsWithin
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q) :
    IsClosedEmbedding (fun q ↦ C.D.chainLevelPoints (C.e q : Chains M (n + 1)) lv
        (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x))) ∧
      range (fun q ↦ C.D.chainLevelPoints (C.e q : Chains M (n + 1)) lv
          (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x))) ⊆
        (negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (C.D.c 1) x)
          (cond be (C.D.c (n + 1)) y) ∧
      range (fun q ↦ C.D.chainLevelPoints (C.e q : Chains M (n + 1)) lv
          (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x))) ∈
        𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (C.D.c 1) x)
          (cond be (C.D.c (n + 1)) y)]
          C.D.chainLevelPoints (C.P (0, C.ι C.y₀, C.v₀)) lv (f (cond be (C.D.c (n + 1)) y))
            (f (cond bs (C.D.c 1) x)) :=
  BoxChainData.IsGluingTower.isClosedEmbedding_chainLevelPoints_and_range_mem_nhdsWithin
    C.isBrokenEndChainsChart C.e.continuous C.e.surjective C.a_pos C.isCompact_S C.isCompact_K
    C.uniq C.apply_c_one_lt C.lt_apply_c_last C.isBrokenChainRecord hisol C.fst_entrance_eq
    C.Γ_zero C.y₀_mem C.S₀_eq C.S₀_subset C.slice_start C.S₀_mem_nhdsWithin C.readsFlow C.ρ₀_pos
    C.ρ₀_le C.nondegenerate C.stableSetOnFactor C.unstableSetOnFactor C.v₀_eq C.K_eq C.exists_K_eq

/-- **The corner coordinates at a broken trajectory chart.** For a `BrokenTrajectoryChart` `C`
of a negative gradient with isolated critical points, let `L q` be the record on the levels `lv`
of the chain `C.e q`, for `q` in the cube, and `u₀` that of the broken chain of `C`. Then there
are a neighbourhood `N₀` of `u₀` within the space of broken trajectories between the ends of the
chains, contained in that space, and functions `τ j`, `j : Fin k`, on records such that
`τ j (L q)` is the coordinate `j` of the corner factor of `q`, each `τ j` is continuous on `N₀`
with values in `[0, C.a]` there and vanishes at `u₀`, and on `N₀` the function `τ j` vanishes
exactly at the broken trajectories whose point on the level of `C.D.c (bs.toNat + j + 1)` is that
critical point. This is `BoxChainData.IsBrokenEndChainsChart.exists_cornerCoords` at the data of
`C`. -/
theorem exists_cornerCoords
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q) :
    ∃ N₀ ∈ 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (C.D.c 1) x)
        (cond be (C.D.c (n + 1)) y)]
        C.D.chainLevelPoints (C.P (0, C.ι C.y₀, C.v₀)) lv (f (cond be (C.D.c (n + 1)) y))
          (f (cond bs (C.D.c 1) x)),
      N₀ ⊆ (negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (C.D.c 1) x)
        (cond be (C.D.c (n + 1)) y) ∧
      ∃ τ : Fin k → (lv ⁻¹' Ioo (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x)) → M) →
          ℝ,
        (∀ q j, τ j (C.D.chainLevelPoints (C.e q : Chains M (n + 1)) lv
          (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x))) =
            (q : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).1 j) ∧
        (∀ j, ContinuousOn (τ j) N₀) ∧ (∀ j, ∀ u ∈ N₀, τ j u ∈ Icc 0 C.a) ∧
        (∀ j, τ j (C.D.chainLevelPoints (C.P (0, C.ι C.y₀, C.v₀)) lv
          (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x))) = 0) ∧
        ∀ j : Fin k, ∀ u ∈ N₀, (τ j u = 0 ↔
          (negGradientFlow g hf).brokenTrajectoryLevelPoint f (cond bs (C.D.c 1) x)
            (cond be (C.D.c (n + 1)) y)
            ((lv ⁻¹' Ioo (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x))).domRestrict
              lv)
            u (f (C.D.c (bs.toNat + j + 1))) = C.D.c (bs.toNat + j + 1)) :=
  C.isBrokenEndChainsChart.exists_cornerCoords C.isGluingTower C.e.continuous C.e.surjective
    C.a_pos C.isCompact_S C.isCompact_K C.uniq C.apply_c_one_lt C.lt_apply_c_last
    C.isBrokenChainRecord hisol C.fst_entrance_eq C.Γ_zero C.y₀_mem C.S₀_eq C.S₀_subset
    C.slice_start C.S₀_mem_nhdsWithin C.readsFlow C.ρ₀_pos C.ρ₀_le C.nondegenerate
    C.stableSetOnFactor C.unstableSetOnFactor C.v₀_eq C.K_eq C.exists_K_eq

/-- For `0 < a'` and a neighbourhood `W` of the second component of `C.q₀` within `C.S ×ˢ C.K`,
the points of the cube in `[0, a'] ^ k ×ˢ W` form a neighbourhood of `C.q₀` in the cube. -/
theorem preimage_pi_Icc_prod_mem_nhds_q₀ {a' : ℝ} (ha' : 0 < a')
    {W : Set (C.Y × (C.D.B n).unstable)}
    (hW : W ∈ 𝓝[C.S ×ˢ C.K] (C.q₀ : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).2) :
    ((↑) : ((univ.pi fun _ : Fin k ↦ Icc 0 C.a) ×ˢ (C.S ×ˢ C.K) : Set _) → _) ⁻¹'
      ((univ.pi fun _ : Fin k ↦ Icc 0 a') ×ˢ W) ∈ 𝓝 C.q₀ := by
  refine preimage_coe_mem_nhds_subtype.2 ?_
  have h1 : (univ.pi fun _ : Fin k ↦ Icc 0 a') ∈ 𝓝[univ.pi fun _ ↦ Icc 0 C.a]
      (C.q₀ : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).1 := by
    rw [C.fst_q₀]
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (set_pi_mem_nhds finite_univ fun _ _ ↦ Iic_mem_nhds ha')] with t h₁ h₂
    exact fun i _ ↦ ⟨(h₁ i (mem_univ i)).1, h₂ i (mem_univ i)⟩
  -- The point of the cube as a pair, to split the neighbourhood filter within the product.
  rw [← Prod.mk.eta (p := (C.q₀ : (Fin k → ℝ) × C.Y × (C.D.B n).unstable)), nhdsWithin_prod_eq]
  exact prod_mem_prod h1 hW

/-- **Compact neighbourhoods of records of chains.** Under the hypotheses of
`BrokenTrajectoryChart.isClosedEmbedding_chainLevelPoints_and_range_mem_nhdsWithin`, let `U` be a
neighbourhood of `C.q₀` in the cube and `N₀` a neighbourhood of the record `u₀` of the broken chain
of `C` within the space of broken trajectories. Then there is a compact neighbourhood `B ⊆ U` of
`C.q₀` such that the records of the chains `C.e q`, `q ∈ B`, lie in `N₀` and form a compact
neighbourhood of `u₀` within that space. -/
theorem exists_isCompact_image_chainLevelPoints_mem_nhdsWithin
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    {U : Set ((univ.pi fun _ : Fin k ↦ Icc 0 C.a) ×ˢ (C.S ×ˢ C.K) : Set _)} (hU : U ∈ 𝓝 C.q₀)
    {N₀ : Set (lv ⁻¹' Ioo (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x)) → M)}
    (hN₀ : N₀ ∈ 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (C.D.c 1) x)
      (cond be (C.D.c (n + 1)) y)]
        C.D.chainLevelPoints (C.P (0, C.ι C.y₀, C.v₀)) lv (f (cond be (C.D.c (n + 1)) y))
          (f (cond bs (C.D.c 1) x))) :
    ∃ B ⊆ U, B ∈ 𝓝 C.q₀ ∧ IsCompact B ∧
      (fun q ↦ C.D.chainLevelPoints (C.e q : Chains M (n + 1)) lv
        (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x))) '' B ⊆ N₀ ∧
      IsCompact ((fun q ↦ C.D.chainLevelPoints (C.e q : Chains M (n + 1)) lv
        (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x))) '' B) ∧
      (fun q ↦ C.D.chainLevelPoints (C.e q : Chains M (n + 1)) lv
          (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x))) '' B ∈
        𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (C.D.c 1) x)
          (cond be (C.D.c (n + 1)) y)]
          C.D.chainLevelPoints (C.P (0, C.ι C.y₀, C.v₀)) lv (f (cond be (C.D.c (n + 1)) y))
            (f (cond bs (C.D.c 1) x)) := by
  obtain ⟨hemb, hsub, hrange⟩ := C.isClosedEmbedding_chainLevelPoints_and_range_mem_nhdsWithin hisol
  rw [← C.chainLevelPoints_e_q₀] at hN₀ hrange ⊢
  have hLN₀ := (tendsto_nhdsWithin_iff.2 ⟨hemb.continuous.tendsto C.q₀,
    Eventually.of_forall fun q ↦ hsub ⟨q, rfl⟩⟩) hN₀
  have : CompactSpace ((univ.pi fun _ : Fin k ↦ Icc 0 C.a) ×ˢ (C.S ×ˢ C.K) : Set _) :=
    isCompact_iff_compactSpace.1
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (C.isCompact_S.prod C.isCompact_K))
  have : T2Space ((univ.pi fun _ : Fin k ↦ Icc 0 C.a) ×ˢ (C.S ×ˢ C.K) : Set _) :=
    hemb.isEmbedding.t2Space
  obtain ⟨B, hBq, hBsub, hBc⟩ := local_compact_nhds (inter_mem hU hLN₀)
  exact ⟨B, fun q hq ↦ (hBsub hq).1, hBq, hBc, image_subset_iff.2 fun q hq ↦ (hBsub hq).2,
    hBc.image hemb.continuous,
    nhdsWithin_le_of_mem hrange (hemb.isInducing.image_mem_nhdsWithin hBq)⟩

/-- **Records of chains tending to the broken chain.** Under the hypotheses of
`BrokenTrajectoryChart.isClosedEmbedding_chainLevelPoints_and_range_mem_nhdsWithin`, let `ψ` take
values near `C.q₀`, eventually in the cube, along a filter `l`. Then there are broken trajectories
`Λ p` between the ends of the chains that tend to the record `u₀` of the broken chain of `C` along
`l` and are eventually the records of the chains `C.e (ψ p)`. -/
theorem exists_tendsto_chainLevelPoints
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    {X : Type*} {l : Filter X} {ψ : X → (Fin k → ℝ) × C.Y × (C.D.B n).unstable}
    (hψ : Tendsto ψ l (𝓝 (C.q₀ : (Fin k → ℝ) × C.Y × (C.D.B n).unstable)))
    (hψc : ∀ᶠ p in l, ψ p ∈ (univ.pi fun _ : Fin k ↦ Icc 0 C.a) ×ˢ (C.S ×ˢ C.K)) :
    ∃ Λ : X → (lv ⁻¹' Ioo (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x)) → M),
      (∀ p, Λ p ∈ (negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (C.D.c 1) x)
        (cond be (C.D.c (n + 1)) y)) ∧
      Tendsto Λ l (𝓝 (C.D.chainLevelPoints (C.P (0, C.ι C.y₀, C.v₀)) lv
        (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x)))) ∧
      ∀ᶠ p in l, ∃ hp : ψ p ∈ (univ.pi fun _ : Fin k ↦ Icc 0 C.a) ×ˢ (C.S ×ˢ C.K),
        Λ p = C.D.chainLevelPoints (C.e ⟨ψ p, hp⟩ : Chains M (n + 1)) lv
          (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x)) := by
  classical
  obtain ⟨hemb, hsub, -⟩ := C.isClosedEmbedding_chainLevelPoints_and_range_mem_nhdsWithin hisol
  -- The records of the chains, extended by the record of the broken chain off the cube.
  set G : (Fin k → ℝ) × C.Y × (C.D.B n).unstable →
      (lv ⁻¹' Ioo (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x)) → M) :=
    fun q ↦ if hq : q ∈ (univ.pi fun _ : Fin k ↦ Icc 0 C.a) ×ˢ (C.S ×ˢ C.K) then
      C.D.chainLevelPoints (C.e ⟨q, hq⟩ : Chains M (n + 1)) lv (f (cond be (C.D.c (n + 1)) y))
        (f (cond bs (C.D.c 1) x))
      else C.D.chainLevelPoints (C.e C.q₀ : Chains M (n + 1)) lv (f (cond be (C.D.c (n + 1)) y))
        (f (cond bs (C.D.c 1) x))
  have hGL : ∀ q : ((univ.pi fun _ : Fin k ↦ Icc 0 C.a) ×ˢ (C.S ×ˢ C.K) : Set _),
      G q = C.D.chainLevelPoints (C.e q : Chains M (n + 1)) lv (f (cond be (C.D.c (n + 1)) y))
        (f (cond bs (C.D.c 1) x)) :=
    fun q ↦ dite_eq_left_of_eq_true (eq_true q.property)
  have hGmem : ∀ q, G q ∈ (negGradientFlow g hf).brokenTrajectorySpace f lv
      (cond bs (C.D.c 1) x) (cond be (C.D.c (n + 1)) y) := fun q ↦ by
    by_cases hq : q ∈ (univ.pi fun _ : Fin k ↦ Icc 0 C.a) ×ˢ (C.S ×ˢ C.K)
    · exact hGL ⟨q, hq⟩ ▸ hsub ⟨_, rfl⟩
    · have hGq : G q = _ := dite_eq_right_of_eq_false (eq_false hq)
      rw [hGq]
      exact hsub ⟨_, rfl⟩
  have hGc : ContinuousOn G ((univ.pi fun _ : Fin k ↦ Icc 0 C.a) ×ˢ (C.S ×ˢ C.K)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert hemb.continuous using 1
    exact funext hGL
  refine ⟨G ∘ ψ, fun p ↦ hGmem _, ?_, hψc.mono fun p hp ↦ ⟨hp, hGL ⟨_, hp⟩⟩⟩
  have h := (hGc _ C.q₀.property).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hψ, hψc⟩)
  rwa [hGL, C.chainLevelPoints_e_q₀] at h

end BrokenTrajectoryChart

end SymplecticGeometry

end
