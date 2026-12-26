/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainEnds
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainLevelPoints

/-!
# The gluing through several boxes: the entrance discs of a tower at the centre

Let `P` be a chart of the induction through the first `k + 1` boxes
(`SymplecticGeometry.BoxChainData.IsGluingTower`). Along a chain `c` with box parameters, the
piece of box `j` lies on the entrance disc `γ' = Γ j c.1 τ' p'` that the discs `Γ` give for the
chain `(c.1, τ', p')` through the first `j` boxes; when the box parameter of box `j` vanishes, the
piece enters box `j` at the point that box `j` reads as `(γ' 0, 0)`
(`SymplecticGeometry.BoxChainData.exists_apply_eq_of_mem_paramChains`). This file shows that
`‖γ' 0‖ ≤ r j` at every box of the tower, so that this point lies where box `j` reads points and
its unstable reading vanishes.

At a box `j + 1` added by a step, the disc is `BoxChainData.succDisc` of the step, which on a
chain `c` is the disc that the step gives at the member `μ' c` of `c`, `μ'` the member map of the
new chart; the step bounds these discs over its set of members
(`SymplecticGeometry.BoxChainData.IsSuccChart.mapsTo_closedBall`). The member map of the step
sends `c` to a triple whose middle entry is the member of the chain through the first `j + 1`
boxes, so the bound at the earlier boxes passes through the steps by induction on the tower.

At box `0` the tower does not determine the disc `Γ 0`. For `Γ 0 = D.baseDisc`, the disc on a
chain is constant, equal to the stable reading of its entrance point into box `0`, which lies in
the base set `S₀` of the tower; so the bound holds at box `0` when `S₀` lies in the closed ball
of radius `D.r 0`.

## Main results

* `SymplecticGeometry.BoxChainData.IsGluingTower.norm_disc_zero_le_of_mem_paramChains`: on a
  chain of a tower whose member lies in the set of members, the entrance disc of every box
  `j ≥ 1` sends `0` into the closed ball of radius `r j`.
* `SymplecticGeometry.BoxChainData.IsGluingTower.norm_disc_zero_le`: the same on the values of
  the chart on its cube, for every box `j ≤ k`, box `0` included when `Γ 0 = D.baseDisc` and the
  base set lies in the closed ball of radius `D.r 0`.
* `SymplecticGeometry.BoxChainData.IsGluingTower.readUnstable_snd_snd_fst_eq_zero` and
  `BoxChainData.IsGluingTower.readUnstable_snd_snd_fst_eq_zero_of_isBrokenEndChainsChart`:
  under the same hypotheses, at a box `j` with box parameter `0`, the entrance point of box `j`
  of a value of the chart on its cube, or of a chain of a chart of the chains of the ends, has
  unstable reading `0` in box `j`.
* `SymplecticGeometry.BoxChainData.IsGluingTower.IsBrokenChain.exists_entrance_succ_eq_read`:
  the chain of a tower broken along its trajectory, whose box parameters all vanish, enters
  every box `j ≥ 1` at the point that box `j` reads as `(y₁, 0)` with `‖y₁‖ ≤ r j`; no
  hypothesis at box `0` is needed.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

universe u

open Bundle Metric Set TauCeti
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {D : BoxChainData g hf}
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}

namespace IsGluingTower

variable {x : ℕ → M} {S₀ : Set (D.B 0).stable} {w : ℕ → M} {ρ₀ r T : ℕ → ℝ} {k : ℕ} {a : ℝ}
  {Y : Type u} [TopologicalSpace Y] {S : Set Y} {G : Set (Chains M (k + 1))}
  {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {X : Type u}
  [TopologicalSpace X] {A : Set X} {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
  {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
  {T₀ : ℝ}

/-- **The entrance discs of a tower at the centre, after box `0`.** Let `P` be a chart of the
induction through the first `k + 1` boxes (`BoxChainData.IsGluingTower`), with member map `μ` and
set of members `A`. For every chain `c` through the first `k + 1` boxes, for the data with the
fields `ρ₀`, `r`, `T` and the discs `Γ` of the tower and with box parameters in `[0, a]`, whose
member `μ c` lies in `A`, and every box `1 ≤ j ≤ k`, the entrance disc that `Γ j` gives for the
chain through the first `j` boxes of `c` sends `0` into the closed ball of radius `r j`. -/
theorem norm_disc_zero_le_of_mem_paramChains
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀) :
    ∀ c ∈ ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).paramChains Γ (Icc 0 a)
        (k + 1), μ c ∈ A → ∀ (j : ℕ) (hj : j < k + 1), 0 < j →
      ‖Γ j c.1 (Fin.take j hj.le c.2.1) (Fin.take j hj.le c.2.2) (c.2.1 ⟨j, hj⟩) 0‖ ≤ r j := by
  induction ht with
  | zero => intro _ _ _ j hj hj0; omega
  | @succ _ ρ₀ r T Γ k a Y _ S _ P X _ A m μ _ h _ W _ _ _ z pr H ρ₂ r' T' δ₁' τ₁ a' T₁ ε' G' Γ'
      h₁ P' ν _ _ _ _ hs hρ₂ _ _ _ ha'a _ _ _ _ _ _ _ _ _ _ ih =>
    intro c hc hμ j hj hj0
    obtain ⟨hτA, hA, hδ⟩ := hμ
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjk | rfl
    · -- A box of the chart before the step: the first `k + 1` pieces form a chain of that chart,
      -- whose member is the middle entry of the member of `c`.
      have hinit : c.init ∈ ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).paramChains
          Γ (Icc 0 a) (k + 1) :=
        pieceChains_mono _ (Icc_subset_Icc_right ha'a) _
          (init_mem_paramChains_of_mem_paramChains_updateBox _ hc)
      have hb := ih c.init hinit hA j hjk hj0
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      simpa only [Chains.init_fst, Chains.init_snd_fst, Chains.init_snd_snd, Fin.take_init,
        Fin.init, Fin.castSucc_mk] using hb
    · -- The new box: the disc of the step at the member of `c`.
      have hentr := (mem_pieceChains_succ _).1 hc
      have hlast : (⟨k + 1, hj⟩ : Fin (k + 2)) = Fin.last (k + 1) := rfl
      rw [Function.update_self, Function.update_self, Fin.take_eq_init, Fin.take_eq_init, hlast,
        succDisc_apply, T_updateBox_self]
      have hT' : negGradientFlow g hf T' (chainEnd c.1 (Fin.init c.2.2)) =
          (c.2.2 (Fin.last (k + 1))).1 := by
        rw [hentr.2.2.2]
        -- The transition time of box `k + 1` of the new data is `T'`.
        simp only [Function.update_self]
      rw [hT', ← Chains.init_def]
      exact mem_closedBall_zero_iff.1 (hs.mapsTo_closedBall _ ⟨hτA, hA, hδ⟩
        (mem_closedBall_self hρ₂.le))

/-- **The entrance discs of a tower at the centre.** Let `P` be a chart of the induction through
the first `k + 1` boxes (`BoxChainData.IsGluingTower`) over a base set `S₀` in the closed ball of
radius `D.r 0`, with the entrance disc `Γ 0 = D.baseDisc` at box `0`. For every point `q` of the
cube `[0, a] ^ (k + 1) × S × closedBall 0 (r k)` and every box `j ≤ k`, the entrance disc that
`Γ j` gives for the chain through the first `j` boxes of `P q` sends `0` into the closed ball of
radius `r j`.

The two hypotheses are used only at box `0`, where the tower does not determine `Γ 0`: with
`Γ 0 = D.baseDisc` the disc on `P q` is the stable reading of the entrance point into box `0`,
which lies in `S₀`. -/
theorem norm_disc_zero_le (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀)
    (hΓ : Γ 0 = D.baseDisc) (hS₀ : S₀ ⊆ closedBall 0 (D.r 0)) :
    ∀ q ∈ (paramCube (Icc 0 a) S (r k) : Set (_ × _ × (D.B k).unstable)),
      ∀ (j : ℕ) (hj : j < k + 1),
        ‖Γ j (P q).1 (Fin.take j hj.le (P q).2.1) (Fin.take j hj.le (P q).2.2)
          ((P q).2.1 ⟨j, hj⟩) 0‖ ≤ r j := by
  rintro ⟨τ, y, v⟩ hq j hj
  have hc := ht.isGluingChart.isParamChart.mem_paramChains _ hq
  obtain rfl | hj0 := Nat.eq_zero_or_pos j
  · have hΓ' : Γ 0 = ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).baseDisc :=
      hΓ.trans (D.baseDisc_eq_of_T_eq ht.T_zero).symm
    rw [hΓ', BoxChainData.baseDisc_eq_readStable_of_followsFlow _
      (BoxChainData.followsFlow_of_mem_pieceChains _ hc), ht.r_zero]
    exact mem_closedBall_zero_iff.1 (hS₀ (ht.readStable_mem_of_mem _ hq))
  · obtain ⟨hτ, hy, hv⟩ := mk_mem_paramCube.1 hq
    have hE := ht.isGluingChart.hasChainExitGraphs
    refine ht.norm_disc_zero_le_of_mem_paramChains _ hc ?_ j hj hj0
    rw [hE.apply_eq τ hτ y hy v hv]
    exact hE.mapsTo ⟨hτ, hy⟩

/-- **A broken piece of a chain of a tower enters on the stable factor.** Let `P` be a chart of
the induction through the first `k + 1` boxes (`BoxChainData.IsGluingTower`) over a base set `S₀`
in the closed ball of radius `D.r 0`, with the entrance disc `Γ 0 = D.baseDisc` at box `0`. For
every point `q` of the cube `[0, a] ^ (k + 1) × S × closedBall 0 (r k)` and every box `j ≤ k`
whose box parameter `q.1 j` vanishes, the entrance point of box `j` of the chain `P q` has
unstable reading `0` in box `j`. -/
theorem readUnstable_snd_snd_fst_eq_zero
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀) (hΓ : Γ 0 = D.baseDisc)
    (hS₀ : S₀ ⊆ closedBall 0 (D.r 0)) {q : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable}
    (hq : q ∈ paramCube (Icc 0 a) S (r k)) {j : Fin (k + 1)} (hj : q.1 j = 0) :
    (D.B j).readUnstable ((P q).2.2 j).1 = 0 := by
  have hc := ht.isGluingChart.isParamChart.mem_paramChains q hq
  have hτ : (P q).2.1 j ≤ 0 := by rw [ht.isGluingChart.isParamChart.snd_fst q hq, hj]
  obtain ⟨_, -, hP⟩ := BoxChainData.exists_apply_eq_of_mem_paramChains _ hc hτ
  have hb := ht.norm_disc_zero_le hΓ hS₀ q hq j j.isLt
  rw [Fin.eta] at hb
  rw [hP]
  exact (D.B j).readUnstable_read
    ((D.B j).addL_zero_right_mem_target (ht.mapsTo_addL (Nat.le_of_lt_succ j.isLt)) hb)

/-- **A broken piece of a chain of the ends enters on the stable factor.** Let `P` be a chart of
the induction through the first `k + 1` boxes (`BoxChainData.IsGluingTower`) over a base set `S₀`
in the closed ball of radius `D.r 0`, with the entrance disc `Γ 0 = D.baseDisc` at box `0`, and
let `e` be a chart of the chains of the ends (`BoxChainData.IsBrokenEndChainsChart`) for the data
of the tower. At every box `j ≤ k` whose box parameter in the chain `e q` vanishes, the entrance
point of box `j` of `e q` has unstable reading `0` in box `j`. -/
theorem readUnstable_snd_snd_fst_eq_zero_of_isBrokenEndChainsChart
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀) (hΓ : Γ 0 = D.baseDisc)
    (hS₀ : S₀ ⊆ closedBall 0 (D.r 0)) {bs be : Bool} {l : ℕ}
    {hk : k + 1 = bs.toNat + l + be.toNat} {a' : ℝ} {K : Set (D.B k).unstable} {xs ye : M}
    {e : ((univ.pi fun _ : Fin l ↦ Icc 0 a') ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a' K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a xs ye e)
    (q : ((univ.pi fun _ : Fin l ↦ Icc 0 a') ×ˢ (S ×ˢ K) : Set _)) {j : Fin (k + 1)}
    (hj : (e q : Chains M (k + 1)).2.1 j = 0) :
    (D.B j).readUnstable ((e q : Chains M (k + 1)).2.2 j).1 = 0 := by
  obtain ⟨hP, hpar, -⟩ := isPadEndsChart_def.1 he.isPadEndsChart q
  rw [hP]
  refine ht.readUnstable_snd_snd_fst_eq_zero hΓ hS₀
    (IsPadEndsChart.mem_cube (D := { D with ρ₀ := ρ₀, r := r, T := T }) he.le_size
      he.subset_closedBall he.isPadEndsChart q) ?_
  rw [← hpar]
  exact hj

/-- **The broken chain enters each box after the first on its stable factor.** Let `P (0, s, v₀)`
be the chain broken along the trajectory of a gluing tower through `k + 1` boxes
(`BoxChainData.IsGluingTower.IsBrokenChain`). For every box `j + 1 ≤ k`, its entrance point into
box `j + 1` is the point that box `j + 1` reads as `(y₁, 0)`, for some `y₁` in the closed ball of
radius `r (j + 1)` of the stable factor. Compare
`BoxChainData.IsGluingTower.IsBrokenChain.exists_exit_eq_read` for the exit points. -/
theorem IsBrokenChain.exists_entrance_succ_eq_read
    {ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀} {y₀ : (D.B 0).stable} {s : Y}
    {v₀ : (D.B k).unstable} (hb : ht.IsBrokenChain y₀ s v₀) {j : ℕ} (hj : j + 1 ≤ k) :
    ∃ y₁ : (D.B (j + 1)).stable, ‖y₁‖ ≤ r (j + 1) ∧
      ((P (0, s, v₀)).2.2 ⟨j + 1, by omega⟩).1 = (D.B (j + 1)).read (y₁, 0) := by
  have hq := hb.zero_mem_domain
  have hc := ht.isGluingChart.isParamChart.mem_paramChains _ hq
  -- The box parameters of the broken chain vanish, so it enters box `j + 1` at the point read
  -- from the disc of that box at `0`.
  obtain ⟨_, -, hP0⟩ := BoxChainData.exists_apply_eq_of_mem_paramChains _ hc
    (j := ⟨j + 1, by omega⟩) (by rw [ht.isGluingChart.isParamChart.snd_fst _ hq]; exact le_rfl)
  refine ⟨_, ?_, congrArg Prod.fst hP0⟩
  obtain ⟨hτ, hy, hv⟩ := mk_mem_paramCube.1 hq
  have hE := ht.isGluingChart.hasChainExitGraphs
  refine ht.norm_disc_zero_le_of_mem_paramChains _ hc ?_ (j + 1) (by omega) j.succ_pos
  rw [hE.apply_eq _ hτ _ hy _ hv]
  exact hE.mapsTo ⟨hτ, hy⟩

end IsGluingTower

end BoxChainData

end SymplecticGeometry

end
