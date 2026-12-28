/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.BrokenChart
import SymplecticGeometry.Dynamics.Flow.LevelCrossing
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
  (`SymplecticGeometry.BrokenTrajectoryChart.w_mem_unstableSet_inter_stableSet`), the critical
  points of that segment;
* the points of `C.e C.q₀` on the chart levels are the points there of the broken trajectory
  recorded through the points `z` (`Flow.brokenRecordThrough`), by
  `BoxChainData.IsBrokenEndChainsChart.`
  `brokenTrajectoryLevelPoint_chainLevelPoints_eq_chainLevelPoints`
  and the field `chainLevelPoints_eq` of `C`.

## Main definitions

* `SymplecticGeometry.BrokenTrajectoryChart.q₀`: the point of the cube of the broken chain.

## Main results

* `SymplecticGeometry.BrokenTrajectoryChart.exists_sections`: the section data at the breaks.
* `SymplecticGeometry.BrokenTrajectoryChart.exists_eq_apply_negGradientFlow_w`: the
  crossing times of the chart levels on the orbits of the exit points.
* `SymplecticGeometry.BrokenTrajectoryChart.brokenTrajectoryLevelPoint_eq_chainLevelPoints_e_q₀`:
  the points of the broken chain on the chart levels are those of the recorded broken trajectory.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

universe u

open Bundle Set TauCeti TauCeti.Manifold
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

/-- The exit vector `C.v₀` of the broken chain lies in the set `C.K` of exit vectors of the chart:
`K = {0}` and `v₀ = 0` if `be`, and `K` is a slice through `v₀` cut to a closed ball otherwise. -/
theorem v₀_mem_K : C.v₀ ∈ C.K := by
  cases be with
  | true => rw [C.K_eq rfl, C.v₀_eq rfl]; exact mem_singleton 0
  | false =>
    obtain ⟨-, H, -, -, -, -, -, ε, hε, hK⟩ := C.exists_K_eq rfl
    rw [hK]
    exact ⟨by simp, Metric.mem_closedBall_self hε.le⟩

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

/-- The chart `C.e` takes the broken chain `C.P (0, C.ι C.y₀, C.v₀)` at the point `C.q₀`. -/
theorem e_q₀ : (C.e C.q₀ : Chains M (n + 1)) = C.P (0, C.ι C.y₀, C.v₀) := by
  rw [(BoxChainData.isPadEndsChart_def.1 C.isBrokenEndChainsChart.isPadEndsChart _).1]
  simp only [q₀_def, Fin.padEnds_zero]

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

/-- The exit point `C.w j` of the tower from box `j < n` runs from the critical point `D.c (j + 1)`
of box `j` to the critical point `D.c (j + 2)` of box `j + 1`: it lies on the orbit of the point
`C.xp j` of the broken trajectory between them. -/
theorem w_mem_unstableSet_inter_stableSet {j : ℕ} (hj : j < n) :
    C.w j ∈ (negGradientFlow g hf).unstableSet (C.D.c (j + 1)) ∩
      (negGradientFlow g hf).stableSet (C.D.c (j + 1 + 1)) := by
  obtain ⟨t, hw⟩ := C.isGluingTower.exists_eq_negGradientFlow hj
  have hx := C.isBrokenChainRecord.toIsBrokenChain.x_mem_unstableSet_inter_stableSet hj
  rw [hw]
  exact ⟨(Flow.apply_mem_unstableSet_iff _ t).2 hx.1, (Flow.apply_mem_stableSet_iff _ t).2 hx.2⟩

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

/-- **The crossing times of the chart levels at the breaks.** Let `c 0 = x` and
`c (Fin.last (k + 1)) = y`, and let the chart levels `b s` lie strictly between `f (c (s + 1))`
and `f (c s)`. Then for every break `j < n` of a `BrokenTrajectoryChart`, the orbit of the exit
point `C.w j` crosses the level `b s` of its segment `s = j + 1 - bs.toNat` at some time `t j`. -/
theorem exists_eq_apply_negGradientFlow_w (hc₀ : c 0 = x) (hcl : c (Fin.last (k + 1)) = y)
    {b : Fin (k + 1) → ℝ} (hb : ∀ s, b s ∈ Ioo (f (c s.succ)) (f (c s.castSucc))) :
    ∃ t : ℕ → ℝ, ∀ j < n, ∀ s : Fin (k + 1), (s : ℕ) = j + 1 - bs.toNat →
      b s = f (negGradientFlow g hf (t j) (C.w j)) := by
  have hseg := (BoxChainData.forall_segment_of_forall_castSucc_succ hk
    (hc₀.trans C.cond_start.symm) (hcl.trans C.cond_end.symm) (fun j ↦ (C.c_eq j).symm)
    (Q := fun s p q ↦ b s ∈ Ioo (f q) (f p)) hb).1
  -- The segment of the break `j`, defined for every `j`; for `j < n` it is `j + 1 - bs.toNat`.
  let sg : ℕ → Fin (k + 1) := fun j ↦ ⟨min (j + 1 - bs.toNat) k, by omega⟩
  refine ⟨fun j ↦ (negGradientFlow g hf).levelCrossingTime f (b (sg j)) (C.w j),
    fun j hj s hs ↦ ?_⟩
  obtain rfl : sg j = s := Fin.ext (by have := be.toNat_le; simp only [sg]; omega)
  exact (Flow.apply_flow_levelCrossingTime_of_mem_unstableSet_inter_stableSet
    (hf.continuous.comp ((negGradientFlow g hf).continuous_eval_const _))
    hf.continuous.continuousAt hf.continuous.continuousAt (C.w_mem_unstableSet_inter_stableSet hj)
    (hseg j hj _ hs)).symm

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
  have hb := C.isBrokenChainRecord
  have hne : cond bs (C.D.c 1) (c 0) ≠ cond be (C.D.c (n + 1)) (c (Fin.last (k + 1))) :=
    fun h ↦ ((hbI 0).1.trans (hbI 0).2).ne' (congrArg f h)
  have h := C.isBrokenEndChainsChart.brokenTrajectoryLevelPoint_chainLevelPoints_eq_chainLevelPoints
    C.isGluingTower C.readsFlow hb.c_mem_criticalPoints hne hb.dense hb.lv_ne C.q₀ (hbI s) (hbc s)
  rw [BoxChainData.chainLevelPoints_sumElim_inr, ← h, C.e_q₀, C.cond_start, C.cond_end,
    C.chainLevelPoints_eq]

end BrokenTrajectoryChart

end SymplecticGeometry

end
