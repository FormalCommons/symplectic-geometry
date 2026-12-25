/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainLevelPoints

/-!
# The gluing through several boxes: the stages of a tower

A chart of the induction through `n + 1` boxes along a broken trajectory
(`SymplecticGeometry.BoxChainData.IsGluingTower`) is reached from the chart at box `0` by steps
through the boxes `1, …, n`. Since `IsGluingTower` is an inductive proposition, the charts through
fewer boxes that these steps start from cannot be read off a proof of it; this file recovers them.

The step through box `k + 1` changes the entrance radius, the radius, the transition time and the
discs only at box `k + 1`, and the exit point of the induction only at box `k`. So the stage
through `l + 1` boxes, `l ≤ n`, has the same fields at the boxes `j ≤ l`, and the same exit points
at the boxes `j < l`, as the whole tower.

The chain of the tower broken along its trajectory
(`SymplecticGeometry.BoxChainData.IsGluingTower.IsBrokenChain`) restricts to a broken chain of
each stage. At a step, the slice coordinate of the broken chain is the slice coordinate of its
entrance point into the new box, which is `φ (T (k + 1)) (w k)`, `φ` the negative gradient flow;
it vanishes there, and at the slice coordinate `0` the chains of the step continue the broken
chain of the chart before it (the field `broken` of `SymplecticGeometry.BoxChainData.IsSuccChart`).

## Main results

* `SymplecticGeometry.BoxChainData.IsGluingTower.exists_stage`: for every `l ≤ n`, a chart of the
  induction through `l + 1` boxes, with the same points `x`, base set `S₀` and data `D`, whose
  fields `ρ₀`, `r`, `T` and discs `Γ` agree with those of the tower at the boxes `j ≤ l` and whose
  exit points agree with those of the tower at the boxes `j < l`, whose bound on the box
  parameters is at least that of the tower, and in which the first `l + 1` pieces and the first
  point of the broken chain of the tower form a broken chain.
* `SymplecticGeometry.BoxChainData.IsGluingTower.IsBrokenChain.exists_entrance_succ_eq_read`: the
  broken chain enters each box after the first at a point read on the stable factor of that box,
  since the slice coordinate of the step vanishes there.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

universe u

open Bundle Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {D : BoxChainData g hf} {n : ℕ}
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}
  {x : ℕ → M} {S₀ : Set (D.B 0).stable} {w : ℕ → M} {ρ₀ r T : ℕ → ℝ} {a : ℝ} {Y : Type u}
  [TopologicalSpace Y] {S : Set Y} {G : Set (Chains M (n + 1))}
  {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)} {X : Type u}
  [TopologicalSpace X] {A : Set X} {m : (Fin (n + 1) → ℝ) × Y → X} {μ : Chains M (n + 1) → X}
  {γ : X → (D.B n).unstable → (D.B n).stable} {h : X → ℝ → (D.B n).unstable → (D.B n).stable}
  {T₀ : ℝ}

namespace IsGluingTower

/-- **A tower restricts to each of its stages, with its broken chain.** Let `ht` be a chart of the
induction through `n + 1` boxes along the points `x j` (`BoxChainData.IsGluingTower`), with exit
points `w j`, fields `ρ₀`, `r`, `T` and discs `Γ`. For every `l ≤ n` there is a chart of the
induction through `l + 1` boxes, for the same points `x`, base set `S₀` and data `D`, such that
* its fields `ρ₀`, `r`, `T` and its discs `Γ` are those of `ht` at every box `j ≤ l`, and its exit
  points `w j` are those of `ht` at every box `j < l`;
* the bound `a` on the box parameters of `ht` is at most that of the stage;
* whenever `P (0, s, v₀)` is the chain of `ht` broken along the trajectory
  (`BoxChainData.IsGluingTower.IsBrokenChain`), for a stable vector `y₀` of box `0`, there are a
  parameter `s'` and an exit vector `v'` of box `l` such that the value of the stage's chart at
  `(0, s', v')` is the chain of the stage broken along the trajectory, for the same `y₀`, and has
  the first point and the first `l + 1` pieces of `P (0, s, v₀)`. -/
theorem exists_stage (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a S G P A m μ γ h T₀) {l : ℕ}
    (hl : l ≤ n) :
    ∃ (w' : ℕ → M) (ρ₀' r' T' : ℕ → ℝ)
      (Γ' : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable)
      (a' : ℝ) (Y' : Type u) (_ : TopologicalSpace Y') (S' : Set Y')
      (G' : Set (Chains M (l + 1)))
      (P' : (Fin (l + 1) → ℝ) × Y' × (D.B l).unstable → Chains M (l + 1)) (X' : Type u)
      (_ : TopologicalSpace X') (A' : Set X') (m' : (Fin (l + 1) → ℝ) × Y' → X')
      (μ' : Chains M (l + 1) → X') (γ' : X' → (D.B l).unstable → (D.B l).stable)
      (h' : X' → ℝ → (D.B l).unstable → (D.B l).stable) (T₀' : ℝ)
      (ht' : D.IsGluingTower x S₀ w' ρ₀' r' T' Γ' l a' S' G' P' A' m' μ' γ' h' T₀'),
      (∀ j ≤ l, ρ₀' j = ρ₀ j ∧ r' j = r j ∧ T' j = T j ∧ Γ' j = Γ j) ∧
      (∀ j < l, w' j = w j) ∧ a ≤ a' ∧
      ∀ (y₀ : (D.B 0).stable) (s : Y) (v₀ : (D.B n).unstable), ht.IsBrokenChain y₀ s v₀ →
        ∃ (s' : Y') (v' : (D.B l).unstable), ht'.IsBrokenChain y₀ s' v' ∧
          (P' (0, s', v')).1 = (P (0, s, v₀)).1 ∧
          ∀ j : Fin (l + 1),
            (P' (0, s', v')).2.2 j = (P (0, s, v₀)).2.2 (Fin.castLE (by omega) j) := by
  induction ht generalizing l with
  | zero hgc hcov =>
    obtain rfl := Nat.le_zero.1 hl
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .zero hgc hcov,
      fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun _ _ ↦ rfl, le_rfl,
      fun _ s v₀ hb ↦ ⟨s, v₀, hb, rfl, fun _ ↦ by rw [Fin.castLE_refl]⟩⟩
  | @succ w ρ₀ r T Γ k a Y _ S G P X _ A m μ γ h T₀ W _ _ _ z pr H ρ₂ r₂ T₂ δ₁' τ₁ a' T₁ ε' G'
      Γ₂ h₁ P' ν N hprev hz hzx hs hρ₂ hρ₂r hr' ha' ha'a hε' hδ₁' hπ hπ0 hK hw hbox hread hNP'
      hN ih =>
    rcases Nat.of_le_succ hl with hl | rfl
    swap
    · exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        .succ hprev hz hzx hs hρ₂ hρ₂r hr' ha' ha'a hε' hδ₁' hπ hπ0 hK hw hbox hread hNP' hN,
        fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun _ _ ↦ rfl, le_rfl,
        fun _ s v₀ hb ↦ ⟨s, v₀, hb, rfl, fun _ ↦ by rw [Fin.castLE_refl]⟩⟩
    obtain ⟨w', ρ₀', r', T', Γ', a'', Y', _, S', G'', P'', X', _, A', m', μ', γ', h', T₀', ht',
      hfield, hw', ha'', hbroken⟩ := ih hl
    refine ⟨w', ρ₀', r', T', Γ', a'', Y', _, S', G'', P'', X', _, A', m', μ', γ', h', T₀', ht',
      fun j hj ↦ ?_, fun j hj ↦ ?_, ha'a.trans ha'', ?_⟩
    · have hjk : j ≠ k + 1 := by omega
      rw [Function.update_of_ne hjk, Function.update_of_ne hjk, Function.update_of_ne hjk,
        Function.update_of_ne hjk]
      exact hfield j hj
    · rw [Function.update_of_ne (by omega)]
      exact hw' j hj
    rintro y₀ ⟨y, t⟩ v₀ hb
    have h0 : (0 : Fin (k + 1 + 1) → ℝ) ∈ univ.pi fun _ ↦ Icc 0 a' :=
      fun _ _ ↦ ⟨le_rfl, ha'.le⟩
    -- The slice coordinate of the broken chain is that of its entrance point into box `k + 1`,
    -- which is `φ T₂ (w k)` and has slice coordinate `0`.
    have hmem := congrArg (fun p ↦ p.2.2)
      (hs.hasChainExitGraphs.apply_eq 0 h0 (y, t) hb.s_mem v₀ (by
        rw [r_updateBox_self]
        simpa only [Function.update_self] using hb.v₀_mem_closedBall))
    have hent := hb.followsFlow.entrance_succ (Fin.last k)
    rw [hb.exit_eq (Fin.last k), Fin.succ_last] at hent
    simp only [Fin.val_last, Function.update_self] at hent hmem
    rw [hent, hπ0] at hmem
    subst hmem
    have hv₀ : v₀ ∈ closedBall (0 : (D.B (k + 1)).unstable) r₂ := by
      simpa only [Function.update_self] using hb.v₀_mem_closedBall
    obtain ⟨h1, h2⟩ := hs.broken y hb.s_mem.1 v₀ hv₀
    have hb' : hprev.IsBrokenChain y₀ y z :=
      { s_mem := hb.s_mem.1
        v₀_mem_closedBall := mem_closedBall_zero_iff.2 hz.le
        exists_fst_eq := by
          obtain ⟨t, ht⟩ := hb.exists_fst_eq
          exact ⟨t, h1.symm.trans ht⟩
        exit_eq := fun j ↦ by
          have := hb.exit_eq j.castSucc
          rw [Fin.val_castSucc, Function.update_of_ne j.isLt.ne] at this
          rw [← h2]
          simpa only [Fin.init] using this
        exit_last_eq := by
          have := hb.exit_eq (Fin.last k)
          rw [Fin.val_last, Function.update_self] at this
          rw [← h2, (D.B k).read_zero_left]
          simpa only [Fin.init] using this
        read_mem_stableSet := hb.read_mem_stableSet
        x_mem_unstableSet := fun j hj ↦ hb.x_mem_unstableSet j (by omega)
        tendsto_x := fun j hj ↦ hb.tendsto_x j (by omega)
        c_ne := fun j hj ↦ hb.c_ne j (by omega)
        read_mem_unstableSet := by
          obtain ⟨t, ht⟩ := hzx
          rw [(D.B k).read_zero_left, ht]
          exact Flow.isInvariant_unstableSet _ _ _ (hb.x_mem_unstableSet k (by omega)) }
    obtain ⟨s', v', hb'', hfst, hpieces⟩ := hbroken y₀ y z hb'
    refine ⟨s', v', hb'', hfst.trans h1.symm, fun j ↦ ?_⟩
    rw [hpieces j, ← h2]
    simp only [Fin.init, Fin.castSucc_castLE]

/-- **The broken chain enters each box after the first on its stable factor.** Let `P (0, s, v₀)`
be the chain broken along the trajectory of a gluing tower through `n + 1` boxes
(`BoxChainData.IsGluingTower.IsBrokenChain`). For every box `k + 1 ≤ n`, its entrance point into
box `k + 1` is the point that box `k + 1` reads as `(y₁, 0)`, for some `y₁` in the closed ball of
radius `r (k + 1)` of the stable factor. Compare
`BoxChainData.IsGluingTower.IsBrokenChain.exists_exit_eq_read` for the exit points. -/
theorem IsBrokenChain.exists_entrance_succ_eq_read
    {ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a S G P A m μ γ h T₀} {y₀ : (D.B 0).stable} {s : Y}
    {v₀ : (D.B n).unstable} (hb : ht.IsBrokenChain y₀ s v₀) {k : ℕ} (hk : k + 1 ≤ n) :
    ∃ y₁ : (D.B (k + 1)).stable, ‖y₁‖ ≤ r (k + 1) ∧
      ((P (0, s, v₀)).2.2 ⟨k + 1, by omega⟩).1 = (D.B (k + 1)).read (y₁, 0) := by
  obtain ⟨w₂, ρ₀₂, r₂, T₂, Γ₂, a₂, Y₂, _, S₂, G₂, P₂, X₂, _, A₂, m₂, μ₂, γ₂, h₂, T₀₂, ht₂, hfield,
    hw, -, hbroken⟩ := ht.exists_stage hk
  cases ht₂ with
  | @succ w₁ ρ₀₁ r₁ T₁ Γ₁ _ a₁ Y₁ _ S₁ G₁ P₁ X₁ _ A₁ m₁ μ₁ γ₁ h₁ T₀₁ W _ _ _ z pr H ρ₂ r' T' δ₁'
      τ₁ a' T₁' ε' G' Γ' h₁' P' ν N₁ hprev hz hzx hs hρ₂ hρ₂r hr' ha' ha'a hε' hδ₁' hπ hπ0 hK hw'
      hbox hread hNP' hN₁ =>
    obtain ⟨-, hr'e, hT'e, hΓe⟩ := hfield (k + 1) le_rfl
    simp only [Function.update_self] at hr'e hT'e hΓe
    have hwk : (D.B k).q.symm ((D.B k).unstableEquivKer z) = w k := by
      simpa only [Function.update_self] using hw k k.lt_succ_self
    have hok : ((P (0, s, v₀)).2.2 ⟨k, by omega⟩).2 = w k := hb.exit_eq ⟨k, by omega⟩
    -- The broken chain through its first `k + 1` boxes is a value of the stage before the step.
    obtain ⟨s₂, v₂, hb₂, hfst₂, hpieces₂⟩ := hbroken y₀ s v₀ hb
    obtain ⟨v₃, hv₃, hfst₃, hinit₃⟩ := hs.exists_init_eq (0, s₂, v₂)
      ⟨fun _ _ ↦ ⟨le_rfl, ha'.le⟩, hb₂.s_mem,
        by simpa only [Function.update_self] using hb₂.v₀_mem_closedBall⟩
    have hdom₃ : ((0 : Fin (k + 1) → ℝ), s₂.1, v₃) ∈ (univ.pi fun _ ↦ Icc 0 a₁) ×ˢ
        (S₁ ×ˢ closedBall (0 : (D.B k).unstable) (r₁ k)) :=
      ⟨fun _ _ ↦ ⟨le_rfl, hprev.isGluingChart.isParamChart.pos.le⟩, hb₂.s_mem.1, hv₃⟩
    have hinit : (((P (0, s, v₀)).1, fun i : Fin (k + 1) ↦
          (P (0, s, v₀)).2.1 (Fin.castLE (by omega) i),
        fun i : Fin (k + 1) ↦ (P (0, s, v₀)).2.2 (Fin.castLE (by omega) i)) : Chains M (k + 1)) =
        P₁ (0, s₂.1, v₃) := by
      refine Prod.ext (hfst₂.symm.trans hfst₃) (Prod.ext ?_ ?_)
      · rw [hprev.isGluingChart.isParamChart.snd_fst _ hdom₃,
          ht.isGluingChart.isParamChart.snd_fst _ hb.zero_mem_domain]
        rfl
      · funext i
        exact (hpieces₂ i.castSucc).symm.trans (congrFun hinit₃ i)
    -- The entrance point is read from the disc of box `k + 1` at `0`.
    obtain ⟨y₂, -, hP0⟩ := BoxChainData.exists_apply_eq_of_mem_paramChains _
      (ht.isGluingChart.isParamChart.mem_paramChains _ hb.zero_mem_domain)
      (j := ⟨k + 1, by omega⟩)
      (by rw [ht.isGluingChart.isParamChart.snd_fst _ hb.zero_mem_domain]; exact le_rfl)
    refine ⟨_, ?_, congrArg Prod.fst hP0⟩
    have hΓ0 := congrFun (congrFun (congrFun (congrFun (congrFun hΓe.symm
      (P (0, s, v₀)).1) (fun i : Fin (k + 1) ↦ (P (0, s, v₀)).2.1 (Fin.castLE (by omega) i)))
      (fun i : Fin (k + 1) ↦ (P (0, s, v₀)).2.2 (Fin.castLE (by omega) i)))
      ((P (0, s, v₀)).2.1 ⟨k + 1, by omega⟩)) 0
    have hend : chainEnd (P (0, s, v₀)).1
        (fun i : Fin (k + 1) ↦ (P (0, s, v₀)).2.2 (Fin.castLE (by omega) i)) = w k := by
      rw [chainEnd_succ]
      exact hok
    have hτ0 : (P (0, s, v₀)).2.1 (Fin.castLE (by omega) (Fin.last k)) = 0 := by
      rw [ht.isGluingChart.isParamChart.snd_fst _ hb.zero_mem_domain]
      rfl
    have hm := hprev.isGluingChart.hasChainExitGraphs.apply_eq 0 hdom₃.1 s₂.1 hb₂.s_mem.1 v₃ hv₃
    dsimp only [Fin.val_mk]
    rw [hΓ0, succDisc_apply, hinit, hm, T_updateBox_self, hend, hτ0, ← hwk, hπ0]
    have h := hs.mapsTo_closedBall (0, m₁ (0, s₂.1), 0)
      ⟨⟨le_rfl, ha'.le.trans hs.le_τ₁⟩,
        hprev.isGluingChart.hasChainExitGraphs.mapsTo ⟨hdom₃.1, hb₂.s_mem.1⟩,
        mem_closedBall_self hδ₁'.le⟩ (mem_closedBall_self hρ₂.le)
    rw [← hr'e]
    exact mem_closedBall_zero_iff.1 h

end IsGluingTower

end BoxChainData

end SymplecticGeometry

end
