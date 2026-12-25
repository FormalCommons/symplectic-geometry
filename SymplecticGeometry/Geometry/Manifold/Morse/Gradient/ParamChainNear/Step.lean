/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainAlong
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainInduction
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainMove.Succ.Uniform
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.Piece
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainStages

/-!
# The gluing through several boxes: one more box near a broken chain

Let `P` be the chart through `n + 1` boxes of the induction along a broken trajectory
(`SymplecticGeometry.BoxChainData.IsGluingTower`), `P (0, s, v₀)` the chain broken along that
trajectory, and `u₀` the broken trajectory that it records. This file proves the step of the
induction over the boxes that builds, near `u₀`, chains running along the orbits of a broken
trajectory `u` (`SymplecticGeometry.BoxChainData.RunsAlongBrokenTrajectory`): a chain through the
first `k + 1` boxes, close to the broken chain and along the orbits of `u`, is moved along its
orbits by small times and continued through box `k + 1`, with a small box parameter, to a chain
through `k + 2` boxes that still runs along the orbits of `u`. The base case is
`IsGluingTower.eventually_exists_chain_boxZero_runsAlongBrokenTrajectory`.

The proof takes the stage through `k + 2` boxes of the tower
(`BoxChainData.IsGluingTower.exists_stage`), moves the chain onto a value of the chart before
the step (`BoxChainData.IsGluingTower.exists_eq_negGradientFlow_of_mem_paramChains`), reads its
entrance point into box `k + 1` on the disc of the step
(`BoxChainData.IsSuccChart.exists_succDisc_eq`),
and appends the piece of box `k + 1` along `u`
(`BoxChainData.IsGluingTower.exists_nhds_eventually_exists_mem_boxPieces`).

## Main results

* `IsGluingTower.eventually_exists_snoc_runsAlongBrokenTrajectory`: near `u₀`, a chain through
  `k + 1` boxes along the orbits of `u` continues through box `k + 1`.
* `IsGluingTower.IsBrokenChain.exists_entrance_succ_eq_read`: the broken chain enters each box
  after the first at a point read on the stable factor of that box.
* `IsGluingTower.eventually_brokenTrajectoryLevelPoint_entrance_succ_mem_orbit`: near `u₀`, the
  exit of one box and the entrance into the next lie on one orbit of `u`.

The case where box `k + 1` is the last box and `q` is its critical point `D.c (k + 2)` is left
out: there the broken chain may leave the box at `q` itself, and the piece of
`IsGluingTower.exists_nhds_eventually_exists_mem_boxPieces` does not apply.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {D : BoxChainData g hf} {n : ℕ}

open Filter Metric Topology

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}
  {x : ℕ → M} {S₀ : Set (D.B 0).stable} {w : ℕ → M} {ρ₀ r T : ℕ → ℝ} {a₀ : ℝ} {Y : Type _}
  [TopologicalSpace Y] {S : Set Y} {G : Set (Chains M (n + 1))}
  {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)} {X : Type _}
  [TopologicalSpace X] {A : Set X} {m : (Fin (n + 1) → ℝ) × Y → X} {μ : Chains M (n + 1) → X}
  {γ : X → (D.B n).unstable → (D.B n).stable} {h : X → ℝ → (D.B n).unstable → (D.B n).stable}
  {T₀ : ℝ} {ι : Type*} {lv : ι → ℝ}
  {ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀} {y₀ : (D.B 0).stable} {s : Y}
  {v₀ : (D.B n).unstable} {p q : M}

/-- **Near the broken chain, the exit of one box and the entrance into the next stay on one
orbit.** Let the critical points of `f` be isolated, and let `P (0, s, v₀)` be the chain broken
along the trajectory of a gluing tower, whose points on the levels `lv` record a broken trajectory
`u₀` from `p` to `q` (`BoxChainData.IsGluingTower.IsBrokenChainRecord`). For each box `j < n`,
every broken trajectory `u` from `p` to `q` near `u₀` has its point on the level of the entrance
point of `P (0, s, v₀)` into box `j + 1` on the orbit of its point on the level of the exit point
of `P (0, s, v₀)` from box `j`. -/
theorem IsGluingTower.eventually_brokenTrajectoryLevelPoint_entrance_succ_mem_orbit
    (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q)
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (j : Fin n) :
    ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
        D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f ((P (0, s, v₀)).2.2 j.succ).1) ∈
        (negGradientFlow g hf).orbit ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f ((P (0, s, v₀)).2.2 j.castSucc).2)) := by
  have hτ := hb.followsFlow.entrance_succ j
  have hoI : f ((P (0, s, v₀)).2.2 j.castSucc).2 ∈ Icc (f q) (f p) :=
    ⟨hb.le_exit_castSucc j, (hb.exit_castSucc_mem_Ioo j).2.le.trans (hb.c_le j.castSucc)⟩
  have heI : f ((P (0, s, v₀)).2.2 j.succ).1 ∈ Icc (f q) (f p) :=
    ⟨hb.le_entrance j.succ, (hb.entrance_succ_mem_Ioo j).2.le.trans (hb.c_le j.castSucc)⟩
  rcases lt_trichotomy (f ((P (0, s, v₀)).2.2 j.succ).1) (f ((P (0, s, v₀)).2.2 j.castSucc).2)
    with hlt | heq | hgt
  · rw [hτ] at hlt ⊢
    exact IsGluingTower.eventually_brokenTrajectoryLevelPoint_flow_mem_orbit hb hisol
      (Or.inr (Or.inl ⟨j, j.isLt, hb.exit_castSucc_mem_orbit j⟩)) hoI hlt
  · rw [heq]
    exact Eventually.of_forall fun _ ↦ Flow.mem_orbit_self _ _
  · have ho : negGradientFlow g hf
        (-({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).T ((j : ℕ) + 1))
        ((P (0, s, v₀)).2.2 j.succ).1 = ((P (0, s, v₀)).2.2 j.castSucc).2 := by
      rw [hτ, Flow.map_neg_apply_map]
    have h := IsGluingTower.eventually_brokenTrajectoryLevelPoint_flow_mem_orbit hb hisol
      (Or.inr (Or.inl ⟨j, j.isLt, hb.entrance_succ_mem_orbit j⟩)) heI (by rwa [ho])
    rw [ho] at h
    filter_upwards [h] with u hu
    rw [← Flow.orbit_eq_iff] at hu
    rw [hu]
    exact Flow.mem_orbit_self _ _

/-- **The broken chain enters each box after the first on its stable factor.** Let `P (0, s, v₀)`
be the chain broken along the trajectory of a gluing tower through `n + 1` boxes
(`BoxChainData.IsGluingTower.IsBrokenChain`). For every box `k + 1 ≤ n`, its entrance point into
box `k + 1` is the point that box `k + 1` reads as `(y₁, 0)`, for some `y₁` in the closed ball of
radius `r (k + 1)` of the stable factor. Compare
`BoxChainData.IsGluingTower.IsBrokenChain.exists_exit_eq_read` for the exit points. -/
theorem IsGluingTower.IsBrokenChain.exists_entrance_succ_eq_read
    (hb : ht.IsBrokenChain y₀ s v₀) {k : ℕ} (hk : k + 1 ≤ n) :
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
    -- `Γ` is indexed by `↑⟨k + 1, _⟩`, which is `k + 1` by definition.
    erw [hΓ0, succDisc_apply, hinit, hm, T_updateBox_self, hend, hτ0, ← hwk, hπ0]
    have h := hs.mapsTo_closedBall (0, m₁ (0, s₂.1), 0)
      ⟨⟨le_rfl, ha'.le.trans hs.le_τ₁⟩,
        hprev.isGluingChart.hasChainExitGraphs.mapsTo ⟨hdom₃.1, hb₂.s_mem.1⟩,
        mem_closedBall_self hδ₁'.le⟩ (mem_closedBall_self hρ₂.le)
    rw [← hr'e]
    exact mem_closedBall_zero_iff.1 h

omit [CompactSpace M] [T2Space M] in
/-- Points near `x`, moved along a flow by small times, stay in a neighbourhood `U` of `x` and are
carried by the time-`T` map into a neighbourhood `W` of the image of `x`. -/
private theorem exists_flow_mem_of_mem_nhds (φ : Flow ℝ M) {x : M} {T : ℝ} {U W : Set M}
    (hU : U ∈ 𝓝 x) (hW : W ∈ 𝓝 (φ T x)) :
    ∃ ε > (0 : ℝ), ∃ V ∈ 𝓝 x, ∀ t, |t| < ε → ∀ y ∈ V, φ t y ∈ U ∧ φ T (φ t y) ∈ W := by
  have hmem : (fun ty : ℝ × M ↦ φ ty.1 ty.2) ⁻¹' (U ∩ φ T ⁻¹' W) ∈ 𝓝 ((0 : ℝ), x) := by
    refine (φ.continuous continuous_fst continuous_snd).continuousAt.preimage_mem_nhds ?_
    rw [Flow.map_zero_apply]
    exact inter_mem hU ((φ.continuous_toFun _).continuousAt.preimage_mem_nhds hW)
  obtain ⟨U₀, hU₀, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hmem
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU₀
  exact ⟨ε, hε, V, hV, fun t ht y hy ↦
    hUV (mk_mem_prod (hball (by simpa [Real.dist_eq] using ht)) hy)⟩

omit [CompactSpace M] [T2Space M] in
/-- Moving a chain along a flow by times of absolute value `< 1` multiplies each box parameter by
at most `exp 2`. -/
private theorem flowMove_snd_fst_le {k : ℕ} (φ : Flow ℝ M) {c : Chains M k} {t : ℕ → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (ht : ∀ j, |t j| < 1) (hc : ∀ j, c.2.1 j < δ * Real.exp (-2)) (j : Fin k) :
    (c.flowMove φ t).2.1 j ≤ δ := by
  have ht1 : t j - t ((j : ℕ) + 1) ≤ 2 := by
    have h1 := (abs_lt.1 (ht j)).2
    have h2 := (abs_lt.1 (ht ((j : ℕ) + 1))).1
    linarith
  rw [Chains.flowMove_snd_fst]
  calc c.2.1 j * Real.exp (t j - t ((j : ℕ) + 1)) ≤ δ * Real.exp (-2) * Real.exp 2 :=
        mul_le_mul (hc j).le (Real.exp_le_exp.2 ht1) (Real.exp_pos _).le (by positivity)
    _ = δ := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- The broken chain leaves box `k + 1` strictly below the level of its critical point and not
below `q`, unless box `k + 1` is the last box and `q` is its critical point. -/
private theorem exit_succ_mem_Ico (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q) {k : ℕ}
    (hk : k + 1 ≤ n) (hnq : k + 1 < n ∨ q ≠ D.c (n + 1)) :
    f q ≤ f ((P (0, s, v₀)).2.2 ⟨k + 1, by omega⟩).2 ∧
      f ((P (0, s, v₀)).2.2 ⟨k + 1, by omega⟩).2 < f (D.c (k + 1 + 1)) := by
  rcases hk.lt_or_eq with hkn | rfl
  · exact ⟨hb.le_exit_castSucc ⟨k + 1, hkn⟩, (hb.exit_castSucc_mem_Ioo ⟨k + 1, hkn⟩).2⟩
  · have h := hb.exit_last_mem_Ioo (hnq.resolve_left (lt_irrefl _))
    exact ⟨h.1.le, h.2⟩

/-- **Near the broken chain, a chain along a broken trajectory continues through one more box.**
Let the critical points of `f` be isolated, let `P (0, s, v₀)` be the chain broken along the
trajectory of a gluing tower `ht` through `n + 1` boxes, whose points on the levels `lv` record a
broken trajectory `u₀` from `p` to `q` (`BoxChainData.IsGluingTower.IsBrokenChainRecord`), and let
`D'` be the data `D` with the fields `ρ₀`, `r`, `T` of the tower. Let `k + 1 ≤ n`, and let
`k + 1 < n` or `q ≠ D.c (n + 1)`, so that the broken chain does not end at the critical point of
its last box `k + 1`. Let `D.Φ` read the flow in the boxes (`BoxChainData.ReadsFlow`), let
`D.c (k + 2)` be a nondegenerate critical point, and let the points of the box `k + 1` of
radius `r (k + 1)` whose reading lies in the stable, resp. unstable, set of `D.c (k + 2)` lie on
the stable, resp. unstable, factor. Write `b` for the first point and the first `l` pieces of
`P (0, s, v₀)`.

Then for every `δ > 0`, every neighbourhood `N` of the entrance point and `V` of the exit point
of `P (0, s, v₀)` for box `k + 1`, there are `δ' > 0` and neighbourhoods `U j` of the entrance
points and `V' j` of the exit points of `P (0, s, v₀)` for its boxes `j ≤ k` such that the
following holds for every broken trajectory `u` from `p` to `q` near `u₀`. Let `c` be a chain of
`D'.paramChains Γ (Icc 0 a₀) (k + 1)` with box parameters `< δ'`, whose entrance and exit points
for each box `j` lie in `U j` and `V' j`, whose entrance point into box `0` is read in `S₀`, and
which runs along the orbits of `u` against `b` for `l = k + 1`. Then there are times `t` and a
chain `c'` of `D'.paramChains Γ (Icc 0 a₀) (k + 2)` whose first `k + 1` pieces are those of
`c.flowMove φ t` (`BoxChainData.Chains.flowMove`, `φ` the negative gradient flow), whose box
parameter for box `k + 1` is `< δ`, whose entrance and exit points for box `k + 1` lie in `N` and
`V`, and which runs along the orbits of `u` against `b` for `l = k + 2`. -/
theorem IsGluingTower.eventually_exists_snoc_runsAlongBrokenTrajectory
    (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q)
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hΦ : D.ReadsFlow) {k : ℕ} (hk : k + 1 ≤ n) (hnq : k + 1 < n ∨ q ≠ D.c (n + 1))
    (hnd : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c (k + 1 + 1)))
    (hSB : ∀ y ∈ closedBall (0 : (D.B (k + 1)).stable) (r (k + 1)) ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) (r (k + 1)),
      (D.B (k + 1)).read y ∈ (negGradientFlow g hf).stableSet (D.c (k + 1 + 1)) → y.2 = 0)
    (hUB : ∀ y ∈ closedBall (0 : (D.B (k + 1)).stable) (r (k + 1)) ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) (r (k + 1)),
      (D.B (k + 1)).read y ∈ (negGradientFlow g hf).unstableSet (D.c (k + 1 + 1)) → y.1 = 0)
    {δ : ℝ} (hδ : 0 < δ) {N : Set M}
    (hN : N ∈ 𝓝 ((P (0, s, v₀)).2.2 ⟨k + 1, by omega⟩).1) {V : Set M}
    (hV : V ∈ 𝓝 ((P (0, s, v₀)).2.2 ⟨k + 1, by omega⟩).2) :
    ∃ δ' > (0 : ℝ), ∃ U V' : ℕ → Set M,
      (∀ j : Fin (k + 1), U j ∈ 𝓝 ((P (0, s, v₀)).2.2 (Fin.castLE (by omega) j)).1) ∧
      (∀ j : Fin (k + 1), V' j ∈ 𝓝 ((P (0, s, v₀)).2.2 (Fin.castLE (by omega) j)).2) ∧
      ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
          D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
        ∀ c ∈ ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).paramChains Γ
            (Icc 0 a₀) (k + 1),
          (∀ j, c.2.1 j < δ') → (∀ j : Fin (k + 1), (c.2.2 j).1 ∈ U j) →
          (∀ j : Fin (k + 1), (c.2.2 j).2 ∈ V' j) → (D.B 0).readStable (c.2.2 0).1 ∈ S₀ →
          D.RunsAlongBrokenTrajectory
            (((P (0, s, v₀)).1, fun j ↦ (P (0, s, v₀)).2.1 (Fin.castLE (by omega) j),
              fun j ↦ (P (0, s, v₀)).2.2 (Fin.castLE (by omega) j)) : Chains M (k + 1))
            lv p q u c →
          ∃ (t : ℕ → ℝ) (c' : Chains M (k + 2)),
            c' ∈ ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).paramChains Γ
              (Icc 0 a₀) (k + 2) ∧
            c'.init = c.flowMove (negGradientFlow g hf) t ∧
            c'.2.1 (Fin.last (k + 1)) < δ ∧ (c'.2.2 (Fin.last (k + 1))).1 ∈ N ∧
            (c'.2.2 (Fin.last (k + 1))).2 ∈ V ∧
            D.RunsAlongBrokenTrajectory
              (((P (0, s, v₀)).1, fun j ↦ (P (0, s, v₀)).2.1 (Fin.castLE (by omega) j),
                fun j ↦ (P (0, s, v₀)).2.2 (Fin.castLE (by omega) j)) : Chains M (k + 2))
              lv p q u c' := by
  obtain ⟨w₂, ρ₀₂, r₂, T₂, Γ₂, a₂, Y₂, _, S₂, G₂, P₂, X₂, _, A₂, m₂, μ₂, γ₂, h₂, T₀₂, ht₂, hfield,
    hw, ha, hbroken⟩ := ht.exists_stage hk
  cases ht₂ with
  | @succ w₁ ρ₀₁ r₁ T₁ Γ₁ _ a₁ Y₁ _ S₁ G₁ P₁ X₁ _ A₁ m₁ μ₁ γ₁ h₁ T₀₁ W _ _ _ z pr H ρ₂ r' T' δ₁'
      τ₁ a' T₁' ε' G' Γ' h₁' P' ν N₁ hprev hz hzx hs hρ₂ hρ₂r hr' ha' ha'a hε' hδ₁' hπ hπ0 hK hw'
      hbox hread hNP' hN₁ =>
    -- The fields of the stage before the step agree with those of the tower at the boxes `j ≤ k`,
    -- and the step gives them at box `k + 1`.
    have hfield₁ : ∀ j ≤ k, ρ₀₁ j = ρ₀ j ∧ r₁ j = r j ∧ T₁ j = T j ∧ Γ₁ j = Γ j := by
      intro j hj
      have hjk : j ≠ k + 1 := by omega
      obtain ⟨h1, h2, h3, h4⟩ := hfield j (by omega)
      rw [Function.update_of_ne hjk] at h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    obtain ⟨hρ₂e, hr'e, hT'e, hΓe⟩ := hfield (k + 1) le_rfl
    simp only [Function.update_self] at hρ₂e hr'e hT'e hΓe
    have hwk : (D.B k).q.symm ((D.B k).unstableEquivKer z) = w k := by
      simpa only [Function.update_self] using hw k k.lt_succ_self
    -- The broken chain leaves box `k` at `w k` and enters box `k + 1` at `φ (T (k + 1)) (w k)`.
    have hok : ((P (0, s, v₀)).2.2 ⟨k, by omega⟩).2 = w k := hb.exit_eq ⟨k, by omega⟩
    have hek : ((P (0, s, v₀)).2.2 ⟨k + 1, by omega⟩).1 =
        negGradientFlow g hf (T (k + 1)) (w k) := by
      have h := hb.followsFlow.entrance_succ ⟨k, by omega⟩
      rw [hb.exit_eq ⟨k, by omega⟩] at h
      exact h
    have ha₀ : 0 < a₀ := ht.isGluingChart.isParamChart.pos
    have hr : 0 < r (k + 1) := hr'e ▸ hρ₂.trans hρ₂r
    have hfe := hb.entrance_succ_mem_Ioo ⟨k, by omega⟩
    have hoq := exit_succ_mem_Ico hb hk hnq
    -- The broken chain enters box `k + 1` at a point read as `(y₁, 0)` and leaves it at a point
    -- read as `(0, v₁)`.
    obtain ⟨y₁, hy₁, he₁⟩ := hb.exists_entrance_succ_eq_read hk
    obtain ⟨v₁, hv₁, ho₁⟩ := hb.exists_exit_eq_read ⟨k + 1, by omega⟩
    obtain ⟨Ne, hNe, hpiece⟩ := ht.exists_nhds_eventually_exists_mem_boxPieces hb hisol hΦ
      ⟨k + 1, by omega⟩ hr (ht.r_le (k + 1)) (ht.isBoxFlow hk) (ht.mapsTo_addL hk) hnd hSB hUB
      (hfe.2.le.trans (hb.c_le ⟨k, by omega⟩)) hoq.1 ⟨hoq.2, hfe.1⟩ hy₁ he₁
      (hb.entrance_mem_stableSet ⟨k + 1, by omega⟩) (mem_closedBall_zero_iff.1 hv₁) ho₁
      (hb.exit_mem_unstableSet ⟨k + 1, by omega⟩) (ρ₀ (k + 1)) (T (k + 1)) (lt_min hδ ha₀) hV
    -- Near `w k`, the last exit point of a value `P₁ (τ, y, v)` of the stage before the step
    -- has `v` close to `z`.
    have hzr : z ∈ closedBall (0 : (D.B k).unstable) (r₁ k) := mem_closedBall_zero_iff.2 hz.le
    obtain ⟨Uv, hUv, hUvz⟩ :=
      hprev.isGluingChart.hasChainExitGraphs.exists_mem_nhds_norm_sub_lt_of_le_exp
        (hprev.mapsTo_addL le_rfl) hzr hε'
    rw [(D.B k).read_zero_left, hwk] at hUv
    -- Points near `w k`, moved along their orbits by small times, stay in `Uv` and are carried by
    -- the transition into `N ∩ Ne`.
    obtain ⟨ε₁, hε₁, V₁, hV₁, hV₁N⟩ := exists_flow_mem_of_mem_nhds (negGradientFlow g hf) hUv
      (hek ▸ inter_mem hN hNe : N ∩ Ne ∈ 𝓝 (negGradientFlow g hf (T (k + 1)) (w k)))
    have hw₁ : ∀ j < k, w₁ j = w j := fun j hj ↦ by
      simpa only [Function.update_of_ne (Nat.ne_of_lt hj)] using hw j (by omega)
    -- The chains of the stage before the step near its broken chain are moved onto its values.
    obtain ⟨δ₀, hδ₀, N₀, hN₀, V₀, hV₀, hmove⟩ :=
      exists_eq_negGradientFlow_of_mem_paramChains hΦ hprev (lt_min hε₁ one_pos)
    have : 0 < a₂ := ha'
    refine ⟨min δ₀ (min (min a₀ a₂) (Real.exp (-T₀₁)) * Real.exp (-2)), by positivity,
      fun j ↦ if j = 0 then univ else N₀ j, fun j ↦ if j = k then V₁ else V₀ j, fun j ↦ ?_,
      fun j ↦ ?_, ?_⟩
    · -- The neighbourhoods of the entrance points.
      dsimp only
      split_ifs with hj
      · exact univ_mem
      obtain ⟨_ | i, hji⟩ := j
      · exact absurd rfl hj
      have hi : i < k := by omega
      have h := hN₀ i hi
      rw [(hfield₁ (i + 1) (by omega)).2.2.1, hw₁ i hi] at h
      convert h using 2
      have he := hb.followsFlow.entrance_succ ⟨i, by omega⟩
      rw [hb.exit_eq ⟨i, by omega⟩] at he
      exact he
    · -- The neighbourhoods of the exit points.
      dsimp only
      split_ifs with hj
      · rw [show (Fin.castLE (by omega) j : Fin (n + 1)) = ⟨k, by omega⟩ from
          Fin.ext (by simpa using hj), hok]
        exact hV₁
      · have hi : (j : ℕ) < k := by omega
        have h := hV₀ j hi
        rw [hw₁ j hi] at h
        convert h using 2
        exact hb.exit_eq ⟨j, by omega⟩
    filter_upwards [hpiece,
      IsGluingTower.eventually_brokenTrajectoryLevelPoint_entrance_succ_mem_orbit hb hisol
        ⟨k, by omega⟩,
    IsGluingTower.eventually_brokenTrajectoryTransitTime_entrance_exit_eq_top_iff hb hisol
      ⟨k + 1, by omega⟩ (hfe.2.le.trans (hb.c_le ⟨k, by omega⟩)) hoq.1 ⟨hoq.2, hfe.1⟩]
    with u hpu horb hiff
    intro c hc hcδ hcU hcV hc0 hcu
    -- `c` is a chain of the stage before the step.
    have hc₁ : c ∈ ({ D with ρ₀ := ρ₀₁, r := r₁, T := T₁ } : BoxChainData g hf).paramChains Γ₁
        (Icc 0 a₁) (k + 1) := by
      rw [paramChains_congr D fun j hj ↦ hfield₁ j (by omega)]
      exact pieceChains_mono _ (Icc_subset_Icc le_rfl (ha.trans ha'a)) _ hc
    obtain ⟨t, ht0, htk, htε, hτ', y, hy, v, hv, hPv⟩ := hmove c hc₁
      (fun j ↦ (hcδ j).trans_le (min_le_left _ _))
      (fun j hj ↦ by simpa only [Nat.pos_iff_ne_zero.1 hj, ite_false] using hcU j)
      (fun j hj ↦ by simpa only [Nat.ne_of_lt hj, ite_false] using hcV j) hc0
    -- The moved box parameters stay below `min (min a₀ a₂) (exp (-T₀₁))`.
    have hτsmall : ∀ j, (c.flowMove (negGradientFlow g hf) t).2.1 j ≤
        min (min a₀ a₂) (Real.exp (-T₀₁)) :=
      flowMove_snd_fst_le _ (by positivity) (fun j ↦ (htε j).trans_le (min_le_right _ _))
        fun j ↦ (hcδ j).trans_le (min_le_right _ _)
    -- The exit vector `v` is close to `z`.
    have hexit : ((c.flowMove (negGradientFlow g hf) t).2.2 (Fin.last k)).2 ∈ Uv ∧
        negGradientFlow g hf (T (k + 1))
          ((c.flowMove (negGradientFlow g hf) t).2.2 (Fin.last k)).2 ∈ N ∩ Ne := by
      rw [Chains.flowMove_snd_snd]
      exact hV₁N _ ((htε _).trans_le (min_le_left _ _)) _
        (by simpa only [Fin.val_last, ite_true] using hcV (Fin.last k))
    have hvz : ‖v - z‖ < ε' := hUvz _ hτ' ((hτsmall _).trans (min_le_right _ _)) y hy v hv
      (by rw [hPv]; exact hexit.1)
    -- The entrance point of the moved chain into box `k + 1`, read on the disc of the step.
    obtain ⟨s', u', hs'Q, hentr, hu'box, hpr, hdisc⟩ := hs.exists_succDisc_eq
      hprev.isGluingChart.isParamChart hprev.isGluingChart.hasChainExitGraphs hρ₂r.le hread hτ'
      ⟨(hτ' _ (mem_univ _)).1, (hτsmall _).trans ((min_le_left _ _).trans (min_le_right _ _))⟩
      hy (mem_closedBall_iff_norm.2 hvz.le) hPv
    rw [hr'e, hρ₂e] at hu'box
    rw [hT'e, chainEnd_succ] at hentr
    have hsucc : ((⟨k, by omega⟩ : Fin n).succ : Fin (n + 1)) = ⟨k + 1, by omega⟩ := rfl
    have hcast : ((⟨k, by omega⟩ : Fin n).castSucc : Fin (n + 1)) = ⟨k, by omega⟩ := rfl
    rw [hsucc, hcast] at horb
    have hlast : (Fin.castLE (by omega) (Fin.last k) : Fin (n + 1)) = ⟨k, by omega⟩ := rfl
    -- The exit point of `c` from box `k` lies on the orbit of the point of `u` on the level of the
    -- exit point of the broken chain from box `k`, and so does the entrance point of `c'`.
    have hoI : f ((P (0, s, v₀)).2.2 ⟨k, by omega⟩).2 ∈ Icc (f q) (f p) :=
      ⟨hb.le_exit_castSucc ⟨k, by omega⟩,
        (hb.exit_castSucc_mem_Ioo ⟨k, by omega⟩).2.le.trans (hb.c_le ⟨k, by omega⟩)⟩
    have hco := hcu.exit_mem_orbit (Fin.last k) (by simpa only [hlast] using hoI)
    simp only [hlast] at hco
    have hzo : (D.B (k + 1)).read (Γ' ((Chains.flowMove (negGradientFlow g hf) t c).2.1
          (Fin.last k)) (m₁ ((Chains.flowMove (negGradientFlow g hf) t c).2.1, y)) s' u', u') ∈
        (negGradientFlow g hf).orbit ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u
          (f ((P (0, s, v₀)).2.2 ⟨k + 1, by omega⟩).1)) := by
      rw [← hentr, (Flow.orbit_eq_iff _).2 horb]
      rw [Chains.flowMove_snd_snd]
      exact Flow.mem_orbit_of_mem_orbit _ _ (Flow.mem_orbit_of_mem_orbit _ _ hco)
    obtain ⟨b, yb, hb0, hbδ, hbT, hybV, hybo, hb0S, hpc⟩ := hpu _
      ⟨mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hu'box.1).le,
        mem_closedBall_zero_iff.2 ((mem_closedBall_zero_iff.1 hu'box.2).trans
          (hρ₂e ▸ hr'e ▸ hρ₂r.le))⟩
      (mem_closedBall_zero_iff.1 hu'box.2) (hentr ▸ hexit.2.2) hzo _ rfl
    -- The moved chain is a chain of the tower through `k + 1` boxes.
    have hmoved : c.flowMove (negGradientFlow g hf) t ∈
        ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).paramChains Γ (Icc 0 a₀)
          (k + 1) := by
      have h := hprev.isGluingChart.isParamChart.mem_paramChains
        ((c.flowMove (negGradientFlow g hf) t).2.1, y, v) ⟨hτ', hy, hv⟩
      rw [hPv, paramChains_congr D fun j hj ↦ hfield₁ j (by omega)] at h
      refine (mem_pieceChains_iff _).2 fun j ↦ ⟨⟨(hτ' j (mem_univ _)).1, ?_⟩,
        ((mem_pieceChains_iff _).1 h j).2⟩
      exact (hτsmall j).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hΓb : Γ (k + 1) (c.flowMove (negGradientFlow g hf) t).1
        (c.flowMove (negGradientFlow g hf) t).2.1 (c.flowMove (negGradientFlow g hf) t).2.2 b =
        Γ' ((Chains.flowMove (negGradientFlow g hf) t c).2.1 (Fin.last k))
          (m₁ ((Chains.flowMove (negGradientFlow g hf) t c).2.1, y)) s' := by
      rw [← hΓe, hdisc]
    refine ⟨t, ((c.flowMove (negGradientFlow g hf) t).1,
      Fin.snoc (c.flowMove (negGradientFlow g hf) t).2.1 b,
      Fin.snoc (c.flowMove (negGradientFlow g hf) t).2.2 ((D.B (k + 1)).read
        (Γ' ((Chains.flowMove (negGradientFlow g hf) t c).2.1 (Fin.last k))
          (m₁ ((Chains.flowMove (negGradientFlow g hf) t c).2.1, y)) s' u', u'), yb)), ?_,
      Chains.init_snoc _ _ _ _ _, ?_, ?_, ?_, ?_⟩
    · refine (mem_pieceChains_snoc _).2 ⟨hmoved, ⟨hb0, (hbδ.trans_le (min_le_right _ _)).le⟩, ?_,
        by rw [chainEnd_succ]; exact hentr.symm⟩
      rw [hΓb]
      exact (boxPieces_congr D (by simp) (by simp) _ _ _).subset hpc
    · simpa only [Fin.snoc_last] using hbδ.trans_le (min_le_left _ _)
    · simpa only [Fin.snoc_last, ← hentr] using hexit.2.1
    · simpa only [Fin.snoc_last] using hybV
    · have hlast' : (Fin.castLE (by omega) (Fin.last (k + 1)) : Fin (n + 1)) = ⟨k + 1, by omega⟩ :=
        rfl
      refine RunsAlongBrokenTrajectory.of_init ?_ (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ _ hT ↦ ?_)
      · rw [Chains.init_snoc, Chains.init_mk]
        exact hcu.flowMove t
      · simpa only [Fin.snoc_last, hlast'] using hzo
      · simpa only [Fin.snoc_last, hlast'] using hybo
      · simp only [Fin.snoc_last, hlast'] at hT ⊢
        exact ⟨(hb0S (hbT.2 hT)).1, (hb0S (hbT.2 hT)).2, hiff.1 hT⟩

end BoxChainData

end SymplecticGeometry

end
