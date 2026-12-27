/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainDiscs
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.BoundaryData
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainRecords

/-!
# The gluing through several boxes: the equal-time boundary estimate, box by box

Let `P` be a chart of the induction through the first `k + 1` boxes
(`SymplecticGeometry.BoxChainData.IsGluingTower`) and `e` a chart of the chains of the ends
(`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart`) for the data of the tower. This file
compares, in one box `j`, the chains `e q` and `e q'` of two points with the same box
parameters: the unstable readings of their entrance points and the stable readings of their exit
points differ by at most `θ` times the differences of the other readings, once the box
parameters are small.

The box parameter of box `j` is read through `Fin.padEnds`, so that it is `0` at an end box that
the chart fixes. Where it vanishes, the piece of box `j` is a broken pair: its entrance point has
unstable reading `0`
(`BoxChainData.IsGluingTower.readUnstable_snd_snd_fst_eq_zero_of_isBrokenEndChainsChart`)
and its exit point has stable reading `0`, so both sides of the estimate are read from points of
the stable and unstable factors and the left side vanishes. Where it is a positive `s`, both
pieces are orbit segments of `D.Φ j` of the same time `-Real.log s` in the box of radius `r j`
of the tower. The maps `D.Φ j` read the negative gradient flow
(`SymplecticGeometry.BoxChainData.ReadsFlow`) in the boxes of the tower, so
`SymplecticGeometry.NegGradientBoxChart.norm_readUnstable_sub_add_norm_readStable_sub_le` carries
the equal-time boundary estimate of the box at the radius `r j` over to the two segments. That
estimate is a hypothesis of the theorem; when the `RiemannianBundle` instance is the one of `g`,
it is the conclusion of
`SymplecticGeometry.NegGradientBoxChart.exists_hasEqualTimeEstimate`
(`Box/BoundaryData.lean`) at the radius `r j`, when `r j` is small enough and the Morse index of
`D.c (j + 1)` is neither `0` nor `finrank ℝ E`.

## Main results

* `BoxChainData.IsGluingTower.readStable_snd_snd_snd_eq_zero_of_isBrokenEndChainsChart`:
  at a box with box parameter `0`, the exit point of a chain of a chart of the chains of the
  ends has stable reading `0`.
* `IsGluingTower.readUnstable_entrance_eq_zero_and_readStable_exit_eq_zero_of_notMem_Ico`:
  at a box whose parameter the chart fixes at `0`, every chain enters with unstable reading `0`
  and leaves with stable reading `0`.
* `BoxChainData.IsGluingTower.exists_norm_readUnstable_sub_add_norm_readStable_sub_le`:
  the equal-time boundary estimate, box by box, for the chains of a chart of the chains of the
  ends with the same box parameters.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
* [J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
-/

public section

universe u

open Bundle Filter Metric Set Topology TauCeti
open scoped ContDiff Manifold NNReal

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
  {T₀ : ℝ} {bs be : Bool} {l : ℕ} {hk : k + 1 = bs.toNat + l + be.toNat} {a' : ℝ}
  {K : Set (D.B k).unstable} {xs ye : M}
  {e : ((univ.pi fun _ : Fin l ↦ Icc 0 a') ×ˢ (S ×ˢ K) : Set _) →
    ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a' K}

/-- **A broken piece of a chain of the ends leaves on the unstable factor.** Let `P` be a chart of
the induction through the first `k + 1` boxes (`BoxChainData.IsGluingTower`), and let `e` be a
chart of the chains of the ends (`BoxChainData.IsBrokenEndChainsChart`) for the data of the
tower. At every box `j ≤ k` whose box parameter in the chain `e q` vanishes, the exit point of
box `j` of `e q` has stable reading `0` in box `j`. -/
theorem readStable_snd_snd_snd_eq_zero_of_isBrokenEndChainsChart
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀)
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a xs ye e)
    (q : ((univ.pi fun _ : Fin l ↦ Icc 0 a') ×ˢ (S ×ˢ K) : Set _)) {j : Fin (k + 1)}
    (hj : (e q : Chains M (k + 1)).2.1 j = 0) :
    (D.B j).readStable ((e q : Chains M (k + 1)).2.2 j).2 = 0 := by
  obtain ⟨y, hy, hpiece⟩ := BoxChainData.exists_apply_eq_of_mem_paramChains _
    (ht.mem_paramChains_of_isBrokenEndChainsChart he q) hj.le
  rw [hpiece]
  exact (D.B j).readStable_read ((D.B j).addL_zero_left_mem_target
    (ht.mapsTo_addL (Nat.le_of_lt_succ j.isLt)) (mem_closedBall_zero_iff.1 hy))

/-- **A box whose parameter the chart fixes carries broken pairs.** Let `P` be a chart of the
induction through the first `k + 1` boxes (`BoxChainData.IsGluingTower`) over a base set `S₀` in
the closed ball of radius `D.r 0`, with the entrance disc `Γ 0 = D.baseDisc` at box `0`, and let
`e` be a chart of the chains of the ends (`BoxChainData.IsBrokenEndChainsChart`) for the data of
the tower. At every box `j ≤ k` whose box parameter is fixed at `0` by `bs` and `be`
(`j ∉ [bs.toNat, bs.toNat + l)`), the entrance point of box `j` of every chain `e q` has unstable
reading `0` and its exit point has stable reading `0` in box `j`. -/
theorem readUnstable_entrance_eq_zero_and_readStable_exit_eq_zero_of_notMem_Ico
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀) (hΓ : Γ 0 = D.baseDisc)
    (hS₀ : S₀ ⊆ closedBall 0 (D.r 0))
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a xs ye e)
    {j : Fin (k + 1)} (hj : (j : ℕ) ∉ Ico bs.toNat (bs.toNat + l))
    (q : ((univ.pi fun _ : Fin l ↦ Icc 0 a') ×ˢ (S ×ˢ K) : Set _)) :
    (D.B j).readUnstable ((e q : Chains M (k + 1)).2.2 j).1 = 0 ∧
      (D.B j).readStable ((e q : Chains M (k + 1)).2.2 j).2 = 0 := by
  obtain ⟨-, hpar, -, -⟩ := isPadEndsChart_def.1 he.isPadEndsChart q
  have hq0 : (e q : Chains M (k + 1)).2.1 j = 0 := by
    rw [hpar]
    exact Fin.padEnds_apply_of_notMem_Ico _ hj
  exact ⟨ht.readUnstable_snd_snd_fst_eq_zero_of_isBrokenEndChainsChart hΓ hS₀ he q hq0,
    ht.readStable_snd_snd_snd_eq_zero_of_isBrokenEndChainsChart he q hq0⟩

/-- **The equal-time boundary estimate for the chains of the ends, box by box.** Let `P` be a
chart of the induction through the first `k + 1` boxes (`BoxChainData.IsGluingTower`) over a
base set `S₀` in the closed ball of radius `D.r 0`, with the entrance disc `Γ 0 = D.baseDisc` at
box `0`, whose maps `D.Φ i` read the negative gradient flow (`BoxChainData.ReadsFlow`). Let `e`
be a chart of the chains of the ends (`BoxChainData.IsBrokenEndChainsChart`) for the data of the
tower, on the cube `[0, a'] ^ l × (S × K)`, with `k + 1 = bs.toNat + l + be.toNat`; let
`w₀ ∈ Y × Eᵤ`, let `j ≤ k` be a box, write `r j` for its radius in the tower and
`(p, o)`, `(p', o')` for the entrance and exit points of box `j` of chains `e q` and `e q'`.

Let `θ > 0`, and suppose that, if the box parameter of box `j` is not fixed at `0` by `bs` and
`be` (`bs.toNat ≤ j < bs.toNat + l`), the box chart `D.B j` has the equal-time boundary estimate
on the box of radius `r j` with factor `θ` from some time `T₁` on
(`NegGradientBoxChart.HasEqualTimeEstimate`).

Then there are `a₁ > 0` and a neighbourhood `N` of `w₀` such that for all points `q = (τ, w)` and
`q' = (τ, w')` of the cube with the same box parameters `τ ∈ [0, a₁] ^ l` and with `w, w' ∈ N`,
in the box chart `D.B j`,
`‖readUnstable p - readUnstable p'‖ + ‖readStable o - readStable o'‖ ≤
  θ (‖readStable p - readStable p'‖ + ‖readUnstable o - readUnstable o'‖)`.

When the `RiemannianBundle` instance is the one of `g`, `⟨g.toRiemannianMetric⟩`, which norms
the factors of the box charts, the hypothesis on box `j` follows from
`SymplecticGeometry.NegGradientBoxChart.exists_hasEqualTimeEstimate`
for every radius `r j ∈ (0, δ₀]`, with `δ₀` depending only on the box chart, when the Morse index
of the critical point `D.c (j + 1)` of box `j` is neither `0` nor `finrank ℝ E`. The tower bounds
`r j` only by `D.r j` (`BoxChainData.IsGluingTower.r_le`) and says nothing of that Morse index,
so the estimate at the radius `r j` is asked of the construction of the tower, which may shrink
the radius of each box it adds. A box whose parameter is fixed at `0` needs no such hypothesis:
its pieces are broken pairs, and the left side vanishes. The hypotheses `Γ 0 = D.baseDisc` and
`S₀ ⊆ closedBall 0 (D.r 0)` are used only for broken pairs at box `0`, where the tower leaves the
entrance disc free
(`BoxChainData.IsGluingTower.readUnstable_snd_snd_fst_eq_zero_of_isBrokenEndChainsChart`). -/
theorem exists_norm_readUnstable_sub_add_norm_readStable_sub_le
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀) (hΓ : Γ 0 = D.baseDisc)
    (hS₀ : S₀ ⊆ closedBall 0 (D.r 0)) (hΦ : D.ReadsFlow)
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a xs ye e)
    (w₀ : Y × (D.B k).unstable) (j : Fin (k + 1)) {θ : ℝ} (hθ : 0 < θ)
    (hest : (j : ℕ) ∈ Ico bs.toNat (bs.toNat + l) →
      ∃ T₁ : ℝ, (D.B j).HasEqualTimeEstimate (r j) θ T₁) :
    ∃ a₁ > 0, ∃ N ∈ 𝓝 w₀, ∀ q q' : ((univ.pi fun _ : Fin l ↦ Icc 0 a') ×ˢ (S ×ˢ K) : Set _),
      q.val.1 = q'.val.1 → q.val.1 ∈ univ.pi (fun _ ↦ Icc 0 a₁) → q.val.2 ∈ N → q'.val.2 ∈ N →
        ‖(D.B j).readUnstable ((e q : Chains M (k + 1)).2.2 j).1 -
            (D.B j).readUnstable ((e q' : Chains M (k + 1)).2.2 j).1‖ +
          ‖(D.B j).readStable ((e q : Chains M (k + 1)).2.2 j).2 -
            (D.B j).readStable ((e q' : Chains M (k + 1)).2.2 j).2‖ ≤
        θ * (‖(D.B j).readStable ((e q : Chains M (k + 1)).2.2 j).1 -
            (D.B j).readStable ((e q' : Chains M (k + 1)).2.2 j).1‖ +
          ‖(D.B j).readUnstable ((e q : Chains M (k + 1)).2.2 j).2 -
            (D.B j).readUnstable ((e q' : Chains M (k + 1)).2.2 j).2‖) := by
  set D' : BoxChainData g hf := { D with ρ₀ := ρ₀, r := r, T := T }
  -- A vanishing parameter: both pieces are broken pairs, and the left side is `0`.
  have hbroken : ∀ q q' : ((univ.pi fun _ : Fin l ↦ Icc 0 a') ×ˢ (S ×ˢ K) : Set _),
      q.val.1 = q'.val.1 → Fin.padEnds (Nat.le.intro hk.symm) q.val.1 j = 0 →
        ‖(D.B j).readUnstable ((e q : Chains M (k + 1)).2.2 j).1 -
            (D.B j).readUnstable ((e q' : Chains M (k + 1)).2.2 j).1‖ +
          ‖(D.B j).readStable ((e q : Chains M (k + 1)).2.2 j).2 -
            (D.B j).readStable ((e q' : Chains M (k + 1)).2.2 j).2‖ ≤
        θ * (‖(D.B j).readStable ((e q : Chains M (k + 1)).2.2 j).1 -
            (D.B j).readStable ((e q' : Chains M (k + 1)).2.2 j).1‖ +
          ‖(D.B j).readUnstable ((e q : Chains M (k + 1)).2.2 j).2 -
            (D.B j).readUnstable ((e q' : Chains M (k + 1)).2.2 j).2‖) := by
    intro q q' hqq' h0
    obtain ⟨-, hpar, -, -⟩ := isPadEndsChart_def.1 he.isPadEndsChart q
    obtain ⟨-, hpar', -, -⟩ := isPadEndsChart_def.1 he.isPadEndsChart q'
    have hq0 : (e q : Chains M (k + 1)).2.1 j = 0 := by rw [hpar]; exact h0
    have hq0' : (e q' : Chains M (k + 1)).2.1 j = 0 := by rw [hpar', ← hqq']; exact h0
    rw [ht.readUnstable_snd_snd_fst_eq_zero_of_isBrokenEndChainsChart hΓ hS₀ he q hq0,
      ht.readUnstable_snd_snd_fst_eq_zero_of_isBrokenEndChainsChart hΓ hS₀ he q' hq0',
      ht.readStable_snd_snd_snd_eq_zero_of_isBrokenEndChainsChart he q hq0,
      ht.readStable_snd_snd_snd_eq_zero_of_isBrokenEndChainsChart he q' hq0']
    simp only [sub_self, norm_zero, add_zero]
    positivity
  by_cases hfree : (j : ℕ) ∈ Ico bs.toNat (bs.toNat + l)
  swap
  · -- A box whose parameter is fixed at `0`.
    exact ⟨1, one_pos, univ, univ_mem, fun q q' hqq' _ _ _ ↦
      hbroken q q' hqq' (Fin.padEnds_apply_of_notMem_Ico _ hfree)⟩
  obtain ⟨T₁, hT₁⟩ := hest hfree
  refine ⟨Real.exp (-max T₁ 0), Real.exp_pos _, univ, univ_mem, ?_⟩
  rintro q q' hqq' hτ - -
  obtain ⟨-, -, hpos, -⟩ := isPadEndsChart_def.1 he.isPadEndsChart q
  obtain ⟨-, -, hpos', -⟩ := isPadEndsChart_def.1 he.isPadEndsChart q'
  set s := Fin.padEnds (Nat.le.intro hk.symm) q.val.1 j with hs
  have hsa : s ∈ Icc 0 (Real.exp (-max T₁ 0)) := by
    rw [hs]
    exact Fin.padEnds_mem_univ_pi (s := Icc 0 (Real.exp (-max T₁ 0))) _
      ⟨le_rfl, (Real.exp_pos _).le⟩ hτ j (mem_univ j)
  rcases hsa.1.eq_or_lt with hs0 | hs0
  · exact hbroken q q' hqq' hs0.symm
  -- A positive parameter: two orbit segments of `D.Φ j` of the same time in the box.
  have htime : max T₁ 0 ≤ -Real.log s := by
    rw [le_neg, Real.log_le_iff_le_exp hs0]
    exact hsa.2
  have hs' : Fin.padEnds (Nat.le.intro hk.symm) q'.val.1 j = s := by rw [hs, hqq']
  obtain ⟨u, -, hseg, -, hpiece⟩ := D'.mem_segmentPieces.1 (hpos j hs0)
  obtain ⟨u', -, hseg', -, hpiece'⟩ := D'.mem_segmentPieces.1 (hpos' j (hs' ▸ hs0))
  rw [hs'] at hpiece' hseg'
  rw [hpiece, hpiece']
  exact (D.B j).norm_readUnstable_sub_add_norm_readStable_sub_le (D.Φ j)
    (ht.mapsTo_addL (Nat.le_of_lt_succ j.isLt))
    ((readsFlow_def _).1 (hΦ.of_le (ρ₀ := ρ₀) (T := T) ht.r_le) j)
    hT₁ ((le_max_left _ _).trans htime) ((le_max_right _ _).trans htime) hseg hseg'

end IsGluingTower

end BoxChainData

end SymplecticGeometry

end
