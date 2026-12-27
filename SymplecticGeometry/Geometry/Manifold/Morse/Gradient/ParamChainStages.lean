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

Away from the broken chain, every value of a step on its cube continues a value of the chart before
it, whose box parameters are the first ones of the step's (the field `exists_init_eq` of
`SymplecticGeometry.BoxChainData.IsSuccChart`). Since the cube of a step is no larger than that of
the chart before it, these box parameters lie in the cube of that chart, and by induction every
value of the tower on its cube continues a value of each stage on the stage's cube.

## Main results

* `SymplecticGeometry.BoxChainData.IsGluingTower.exists_stage`: for every `l ≤ n`, a chart of the
  induction through `l + 1` boxes, with the same points `x`, base set `S₀` and data `D`, whose
  fields `ρ₀`, `r`, `T` and discs `Γ` agree with those of the tower at the boxes `j ≤ l` and whose
  exit points agree with those of the tower at the boxes `j < l`, whose bound on the box
  parameters is at least that of the tower, in which the first `l + 1` pieces and the first
  point of the broken chain of the tower form a broken chain, and whose chart on its cube has the
  first `l + 1` pieces and the first point of every value of the tower's chart on its cube.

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
  the first point and the first `l + 1` pieces of `P (0, s, v₀)`;
* every value `P q` of the chart of `ht` on its cube `[0, a] ^ (n + 1) × (S × closedBall 0 (r n))`
  has the first point and the first `l + 1` pieces of a value `P' q'` of the stage's chart on the
  stage's cube `[0, a'] ^ (l + 1) × (S' × closedBall 0 (r' l))`. -/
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
      (∀ (y₀ : (D.B 0).stable) (s : Y) (v₀ : (D.B n).unstable), ht.IsBrokenChain y₀ s v₀ →
        ∃ (s' : Y') (v' : (D.B l).unstable), ht'.IsBrokenChain y₀ s' v' ∧
          (P' (0, s', v')).1 = (P (0, s, v₀)).1 ∧
          (P' (0, s', v')).2.2 = ((P (0, s, v₀)).take (l + 1) (by omega)).2.2) ∧
      ∀ q ∈ (paramCube (Icc 0 a) S (r n) : Set (_ × _ × (D.B n).unstable)),
        ∃ q' ∈ (paramCube (Icc 0 a') S' (r' l) : Set (_ × _ × (D.B l).unstable)),
          (P' q').1 = (P q).1 ∧ (P' q').2.2 = ((P q).take (l + 1) (by omega)).2.2 := by
  induction ht generalizing l with
  | zero hgc hcov =>
    obtain rfl := Nat.le_zero.1 hl
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .zero hgc hcov,
      fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun _ _ ↦ rfl, le_rfl,
      fun _ s v₀ hb ↦ ⟨s, v₀, hb, rfl, by rw [Chains.take_eq_self]⟩,
      fun q hq ↦ ⟨q, hq, rfl, by rw [Chains.take_eq_self]⟩⟩
  | @succ w ρ₀ r T Γ k a Y _ S G P X _ A m μ γ h T₀ W _ _ _ z pr H ρ₂ r₂ T₂ δ₁' τ₁ a' T₁ ε' G'
      Γ₂ h₁ P' ν N hprev hz hzx hs hρ₂ hρ₂r hr' ha' ha'a hε' hδ₁' hπ hπ0 hK hw hbox hread hNP'
      hN ih =>
    rcases Nat.of_le_succ hl with hl | rfl
    swap
    · exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        .succ hprev hz hzx hs hρ₂ hρ₂r hr' ha' ha'a hε' hδ₁' hπ hπ0 hK hw hbox hread hNP' hN,
        fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun _ _ ↦ rfl, le_rfl,
        fun _ s v₀ hb ↦ ⟨s, v₀, hb, rfl, by rw [Chains.take_eq_self]⟩,
        fun q hq ↦ ⟨q, hq, rfl, by rw [Chains.take_eq_self]⟩⟩
    obtain ⟨w', ρ₀', r', T', Γ', a'', Y', _, S', G'', P'', X', _, A', m', μ', γ', h', T₀', ht',
      hfield, hw', ha'', hbroken, hcube⟩ := ih hl
    refine ⟨w', ρ₀', r', T', Γ', a'', Y', _, S', G'', P'', X', _, A', m', μ', γ', h', T₀', ht',
      fun j hj ↦ ?_, fun j hj ↦ ?_, ha'a.trans ha'', ?_, ?_⟩
    · have hjk : j ≠ k + 1 := by omega
      rw [Function.update_of_ne hjk, Function.update_of_ne hjk, Function.update_of_ne hjk,
        Function.update_of_ne hjk]
      exact hfield j hj
    · rw [Function.update_of_ne (by omega)]
      exact hw' j hj
    swap
    · -- A value of the step on its cube continues a value of the chart before the step whose box
      -- parameters are the first ones of the step's, in the larger cube since `a' ≤ a`.
      intro q hq
      simp only [Function.update_self] at hq
      obtain ⟨v, hv, hfst, hinit⟩ :=
        hs.exists_mem_paramCube_init_eq ha'a (prod_subset_preimage_fst _ _) q hq
      obtain ⟨q', hq', hfst', hpieces'⟩ := hcube (Fin.init q.1, q.2.1.1, v) hv
      refine ⟨q', hq', hfst'.trans hfst.symm, ?_⟩
      rw [hpieces', Chains.take_snd_snd, Chains.take_snd_snd, ← hinit, Fin.take_init]
    rintro y₀ ⟨y, t⟩ v₀ hb
    have h0 : (0 : Fin (k + 1 + 1) → ℝ) ∈ univ.pi fun _ ↦ Icc 0 a' :=
      fun _ _ ↦ ⟨le_rfl, ha'.le⟩
    -- The slice coordinate of the broken chain is that of its entrance point into box `k + 1`,
    -- which is `φ T₂ (w k)` and has slice coordinate `0`.
    have hmem := hs.pr_readStable_snd_last_eq (0, (y, t), v₀) (mk_mem_paramCube.2
      ⟨h0, hb.s_mem, by simpa only [Function.update_self] using hb.v₀_mem_closedBall⟩)
    have hent := hb.entrance_succ_eq (Fin.last k)
    rw [Fin.succ_last] at hent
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
    refine ⟨s', v', hb'', hfst.trans h1.symm, ?_⟩
    rw [hpieces, Chains.take_snd_snd, Chains.take_snd_snd, ← h2, Fin.take_init]

end IsGluingTower

end BoxChainData

end SymplecticGeometry

end
