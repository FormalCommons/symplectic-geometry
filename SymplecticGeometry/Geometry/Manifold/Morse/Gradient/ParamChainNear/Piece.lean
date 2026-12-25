/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.Pos
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.Zero

/-!
# The gluing through several boxes: the piece of one box near the broken chain

Let `P` be the chart through `n + 1` boxes of the induction along a broken trajectory
(`SymplecticGeometry.BoxChainData.IsGluingTower`), `P (0, s, v₀)` the chain broken along that
trajectory, `u₀` the broken trajectory from `p` to `q` that its points on dense levels record,
and `e`, `o` the entrance and exit points of `P (0, s, v₀)` in box `j`.

This file puts together the two cases of the piece of box `j` along a broken trajectory `u` near
`u₀`, as `SymplecticGeometry.BoxChainData.paramChains` reads it with a box parameter `b`
(`SymplecticGeometry.BoxChainData.boxPieces`):
* when `u` passes the box in a finite time, the box flow gives a long segment from every point
  read near `e` on the orbit of `u` to a point near `o` on that orbit, and `b = exp (-t)` for its
  time `t` (`BoxChainData.IsGluingTower.exists_nhds_eventually_mem_segmentPieces`);
* when `u` stops at the critical point `D.c (j + 1)`, the piece is broken there and `b = 0`
  (`BoxChainData.IsGluingTower.eventually_exists_mem_boxPieces_zero`).

Which case holds is read off from the transit time of `u` between the levels of `e` and `o`
(`BoxChainData.IsGluingTower.eventually_brokenTrajectoryTransitTime_entrance_exit_eq_top_iff`).

## Main results

* `BoxChainData.IsGluingTower.exists_nhds_eventually_exists_mem_boxPieces`: near `u₀`, every
  point of box `j` read near `e` on the orbit of `u` starts a piece of box `j` with a small
  parameter, which is `0` exactly when `u` stops at the critical point, and whose exit point lies
  near `o` on the orbit of `u`.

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

/-- **Near the broken chain, a broken trajectory gives the piece of a box with a small
parameter.** Under the hypotheses of
`BoxChainData.IsGluingTower.eventually_brokenTrajectoryTransitTime_entrance_exit_eq_top_iff`, let
`e` and `o` be the entrance and exit points of `P (0, s, v₀)` for its box `j ≤ n`. Let `D.Φ j`
read the flow in box `j` (`BoxChainData.ReadsFlow`) and be a flow on the box of radius
`r₁`, `0 < r₁ ≤ D.r j` (`SymplecticGeometry.IsBoxFlow`), read by box `j` inside its chart, at
a nondegenerate critical point `D.c (j + 1)`; the tower gives these at its radius `r j`
(`BoxChainData.IsGluingTower.isBoxFlow`, `BoxChainData.IsGluingTower.mapsTo_addL`,
`BoxChainData.IsGluingTower.r_le`). Let the points of that box whose reading lies in the stable,
resp. unstable, set of `D.c (j + 1)` lie on the stable, resp. unstable, factor. Let `e` be read
from `(y₁, 0)` and `o` from `(0, v₁)`, with `‖y₁‖, ‖v₁‖ ≤ r₁`, and let `e` lie in the stable
and `o` in the unstable set of `D.c (j + 1)`.

Then for every `δ > 0` and every neighbourhood `V` of `o` there is a neighbourhood `N` of `e`
with the following property. Let `u` be a broken trajectory from `p` to `q` near the one recorded
by `P (0, s, v₀)`, `z` a point of the box of radius `r₁` with `‖z.2‖ ≤ ρ₁` that box `j`
reads in `N` on the orbit of the point of `u` on the level of `e`, and `γ'` a disc with
`γ' z.2 = z.1`. Then there are a parameter `b ∈ [0, δ)` and a point `y ∈ V` on the orbit of the
point of `u` on the level of `o` such that `((D.B j).read z, y)` is a piece of box `j` at
parameter `b` with any exit (`BoxChainData.boxPieces`) along `γ'`, for the data whose box `j` has
the radius `r₁` and the entrance radius `ρ₁` (`BoxChainData.updateBox`; the transition time `T₁`
is not read); `b = 0` exactly when the transit time of `u` from the level of `e` to the level of
`o` is `∞`, and then `(D.B j).read z` lies in the stable and `y` in the unstable set of
`D.c (j + 1)`. -/
theorem IsGluingTower.exists_nhds_eventually_exists_mem_boxPieces
    (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q)
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hΦ : D.ReadsFlow) (j : Fin (n + 1)) {r₁ : ℝ} (hr : 0 < r₁) (hr₁ : r₁ ≤ D.r j)
    (hΦj : IsBoxFlow (D.Φ j) r₁)
    (hread : MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) r₁ ×ˢ closedBall (0 : (D.B j).unstable) r₁)
      (D.B j).q.target)
    (hnd : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c (j + 1)))
    (hSB : ∀ y ∈ closedBall (0 : (D.B j).stable) r₁ ×ˢ
        closedBall (0 : (D.B j).unstable) r₁,
      (D.B j).read y ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)) → y.2 = 0)
    (hUB : ∀ y ∈ closedBall (0 : (D.B j).stable) r₁ ×ˢ
        closedBall (0 : (D.B j).unstable) r₁,
      (D.B j).read y ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)) → y.1 = 0)
    (he : f ((P (0, s, v₀)).2.2 j).1 ≤ f p) (ho : f q ≤ f ((P (0, s, v₀)).2.2 j).2)
    (hc : f (D.c (j + 1)) ∈ Ioo (f ((P (0, s, v₀)).2.2 j).2) (f ((P (0, s, v₀)).2.2 j).1))
    {y₁ : (D.B j).stable} (hy₁ : ‖y₁‖ ≤ r₁)
    (he₁ : ((P (0, s, v₀)).2.2 j).1 = (D.B j).read (y₁, 0))
    (hS : ((P (0, s, v₀)).2.2 j).1 ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)))
    {v₁ : (D.B j).unstable} (hv₁ : ‖v₁‖ ≤ r₁)
    (ho₁ : ((P (0, s, v₀)).2.2 j).2 = (D.B j).read (0, v₁))
    (hU : ((P (0, s, v₀)).2.2 j).2 ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)))
    (ρ₁ T₁ : ℝ) {δ : ℝ} (hδ : 0 < δ) {V : Set M} (hV : V ∈ 𝓝 ((P (0, s, v₀)).2.2 j).2) :
    ∃ N ∈ 𝓝 ((P (0, s, v₀)).2.2 j).1,
      ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
          D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
        ∀ z ∈ closedBall (0 : (D.B j).stable) r₁ ×ˢ
            closedBall (0 : (D.B j).unstable) r₁,
          ‖z.2‖ ≤ ρ₁ → (D.B j).read z ∈ N →
          (D.B j).read z ∈ (negGradientFlow g hf).orbit
              ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
                ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f ((P (0, s, v₀)).2.2 j).1)) →
          ∀ γ' : (D.B j).unstable → (D.B j).stable, γ' z.2 = z.1 →
            ∃ b y, 0 ≤ b ∧ b < δ ∧
              (b = 0 ↔ (negGradientFlow g hf).brokenTrajectoryTransitTime f p q
                ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f ((P (0, s, v₀)).2.2 j).1)
                (f ((P (0, s, v₀)).2.2 j).2) = ⊤) ∧
              y ∈ V ∧
              y ∈ (negGradientFlow g hf).orbit
                ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
                  ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f ((P (0, s, v₀)).2.2 j).2)) ∧
              (b = 0 → (D.B j).read z ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)) ∧
                y ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1))) ∧
              ((D.B j).read z, y) ∈ (D.updateBox j ρ₁ r₁ T₁).boxPieces j γ' univ b := by
  obtain ⟨N, hN, hpos⟩ := ht.exists_nhds_eventually_mem_segmentPieces hb hisol hΦ j hr hr₁
    hΦj hread hnd he ho hc hy₁ he₁ hS hv₁ ho₁ hU ρ₁ T₁ (1 - Real.log δ) hV
  refine ⟨N, hN, ?_⟩
  filter_upwards [hpos,
    IsGluingTower.eventually_exists_mem_boxPieces_zero hb hisol hΦ j hr hr₁ hΦj hread hSB hUB
      he ho hc hv₁ ho₁ ρ₁ T₁ hV,
    IsGluingTower.eventually_brokenTrajectoryTransitTime_entrance_exit_eq_top_iff
      hb hisol j he ho hc,
    IsGluingTower.eventually_brokenTrajectoryLevelPoint_entrance_mem_stableSet hb hisol j he ho
      hc.2] with u hpos hzero hiff hentr
  intro z hz hzρ hzN hzo γ' hγ'
  by_cases hT : (negGradientFlow g hf).brokenTrajectoryTransitTime f p q
      ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f ((P (0, s, v₀)).2.2 j).1)
      (f ((P (0, s, v₀)).2.2 j).2) = ⊤
  · -- `u` stops at the critical point: the piece is broken there, at parameter `0`.
    obtain ⟨y, hyV, hyo, hyU, hpc⟩ := hzero hT
    obtain ⟨t', ht'⟩ := (Flow.mem_orbit_iff _).1 hzo
    exact ⟨0, y, le_rfl, hδ, iff_of_true rfl hT, hyV, hyo,
      fun _ ↦ ⟨ht' ▸ (Flow.apply_mem_stableSet_iff _ t').2 (hentr (hiff.1 hT)), hyU⟩,
      hpc z hz hzo γ' hγ'⟩
  · -- `u` passes the box in a finite time: the piece is a segment of time `t`, at parameter
    -- `exp (-t)`.
    obtain ⟨t, ht₀, hyV, hyo, hpc⟩ := hpos hT z hz hzρ hzN hzo
    have hb0 : 0 < Real.exp (-t) := Real.exp_pos _
    refine ⟨Real.exp (-t), _, hb0.le, ?_, iff_of_false hb0.ne' hT, hyV, hyo,
      fun h ↦ absurd h hb0.ne', ?_⟩
    · calc Real.exp (-t) ≤ Real.exp (Real.log δ - 1) := Real.exp_le_exp.2 (by linarith)
        _ < Real.exp (Real.log δ) := Real.exp_lt_exp.2 (by linarith)
        _ = δ := Real.exp_log hδ
    · rw [boxPieces_of_pos _ hb0, Real.log_exp, neg_neg]
      exact hpc γ' hγ'

end BoxChainData

end SymplecticGeometry

end
