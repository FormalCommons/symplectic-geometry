/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.Basic
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainPassage

/-!
# The gluing through several boxes: a broken piece of one box near the broken chain

Let `P` be the chart through `n + 1` boxes of the induction along a broken trajectory
(`SymplecticGeometry.BoxChainData.IsGluingTower`), `P (0, s, v₀)` the chain broken along that
trajectory, and `u₀` the broken trajectory from `p` to `q` that its points on dense levels record.
This file builds, for a broken trajectory `u` near `u₀` that stops at the critical point
`D.c (j + 1)` of box `j` (its transit time between the levels of the entrance point `e` and the
exit point `o` of `P (0, s, v₀)` in box `j` is `∞`), the piece of box `j` at parameter `0` that
`SymplecticGeometry.BoxChainData.paramChains` reads along `u`
(`SymplecticGeometry.BoxChainData.boxPieces_of_nonpos`).

Both halves of such a piece come from the fact that `u` runs into `D.c (j + 1)` from the level
of `e` and out of it to the level of `o`
(`BoxChainData.IsGluingTower.eventually_brokenTrajectoryLevelPoint_entrance_mem_stableSet`,
`BoxChainData.IsGluingTower.eventually_brokenTrajectoryLevelPoint_exit_mem_unstableSet`):
* a point of the box that the chart reads on the orbit of the point of `u` on the level of `e`
  lies in the stable set of `D.c (j + 1)`, so it lies on the stable factor when the points of the
  box whose reading lies in that stable set lie on the stable factor;
* the point of `u` on the level of `o` tends to `o`, and lies in the unstable set of
  `D.c (j + 1)`, so it has on its orbit a point near `o` on the unstable factor
  (`BoxChainData.eventually_exists_read_zero_eq_negGradientFlow_mem`), when `o` itself lies on
  that factor.

## Main results

* `BoxChainData.IsGluingTower.eventually_exists_mem_boxPieces_zero`: near `u₀`, a broken
  trajectory through the critical point of box `j` gives a piece of box `j` at parameter `0`
  whose exit point lies in a given neighbourhood of `o`.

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

/-- **Near the broken chain, a broken trajectory through the critical point of a box gives a
piece of that box at parameter `0`.** Under the hypotheses of
`BoxChainData.IsGluingTower.eventually_brokenTrajectoryTransitTime_entrance_exit_eq_top_iff`, let
`e` and `o` be the entrance and exit points of `P (0, s, v₀)` for its box `j ≤ n`. Let `D.Φ j`
read the flow in box `j` (`BoxChainData.ReadsFlow`) and be a flow on the box of radius
`r₁`, `0 < r₁ ≤ D.r j` (`SymplecticGeometry.IsBoxFlow`), read by box `j` inside its chart; the
tower gives these at its radius `r j` (`BoxChainData.IsGluingTower.isBoxFlow`,
`BoxChainData.IsGluingTower.mapsTo_addL`, `BoxChainData.IsGluingTower.r_le`). Let the points
of that box whose reading lies in the stable, resp. unstable, set of `D.c (j + 1)` lie on the
stable, resp. unstable, factor. Let `o` be read from `(0, y₁)` with `‖y₁‖ ≤ r₁`, and let
`V` be a neighbourhood of `o`.

Then for every broken trajectory `u` from `p` to `q` near the one recorded by `P (0, s, v₀)`
whose transit time from the level of `e` to the level of `o` is `∞`, there is a point `y ∈ V`, on
the orbit of the point of `u` on the level of `o` and in the unstable set of `D.c (j + 1)`, such
that `((D.B j).read z, y)` is a piece of box `j` at parameter `0` with any exit
(`BoxChainData.boxPieces`), along every disc `γ'` with `γ' z.2 = z.1`, for every point `z` of the
box of radius `r₁` that box `j` reads on the orbit of the point of `u` on the level of `e`. The
piece is one for the data whose box `j` has the radius `r₁`, and any entrance radius `ρ₁` and
transition time `T₁` (`BoxChainData.updateBox`), which a piece at parameter `0` does not read. -/
theorem IsGluingTower.eventually_exists_mem_boxPieces_zero
    (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q)
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hΦ : D.ReadsFlow) (j : Fin (n + 1)) {r₁ : ℝ} (hr : 0 < r₁) (hr₁ : r₁ ≤ D.r j)
    (hΦj : IsBoxFlow (D.Φ j) r₁)
    (hread : MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) r₁ ×ˢ closedBall (0 : (D.B j).unstable) r₁)
      (D.B j).q.target)
    (hS : ∀ y ∈ closedBall (0 : (D.B j).stable) r₁ ×ˢ closedBall (0 : (D.B j).unstable) r₁,
      (D.B j).read y ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)) → y.2 = 0)
    (hU : ∀ y ∈ closedBall (0 : (D.B j).stable) r₁ ×ˢ closedBall (0 : (D.B j).unstable) r₁,
      (D.B j).read y ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)) → y.1 = 0)
    (he : f ((P (0, s, v₀)).2.2 j).1 ≤ f p) (ho : f q ≤ f ((P (0, s, v₀)).2.2 j).2)
    (hc : f (D.c (j + 1)) ∈ Ioo (f ((P (0, s, v₀)).2.2 j).2) (f ((P (0, s, v₀)).2.2 j).1))
    {y₁ : (D.B j).unstable} (hy₁ : ‖y₁‖ ≤ r₁)
    (ho₁ : ((P (0, s, v₀)).2.2 j).2 = (D.B j).read (0, y₁)) (ρ₁ T₁ : ℝ) {V : Set M}
    (hV : V ∈ 𝓝 ((P (0, s, v₀)).2.2 j).2) :
    ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
        D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
      (negGradientFlow g hf).brokenTrajectoryTransitTime f p q
          ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f ((P (0, s, v₀)).2.2 j).1)
          (f ((P (0, s, v₀)).2.2 j).2) = ⊤ →
        ∃ y ∈ V, y ∈ (negGradientFlow g hf).orbit
            ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f ((P (0, s, v₀)).2.2 j).2)) ∧
          y ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)) ∧
          ∀ z ∈ closedBall (0 : (D.B j).stable) r₁ ×ˢ closedBall (0 : (D.B j).unstable) r₁,
            (D.B j).read z ∈ (negGradientFlow g hf).orbit
                ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
                  ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f ((P (0, s, v₀)).2.2 j).1)) →
              ∀ γ' : (D.B j).unstable → (D.B j).stable, γ' z.2 = z.1 →
                ((D.B j).read z, y) ∈ (D.updateBox j ρ₁ r₁ T₁).boxPieces j γ' univ 0 := by
  have hfo : f ((P (0, s, v₀)).2.2 j).2 ∈ Icc (f q) (f p) :=
    ⟨ho, (hc.1.trans hc.2).le.trans he⟩
  -- The point of `u` on the level of `o` tends to `o`.
  have hlim := continuousOn_brokenTrajectoryLevelPoint_negGradientFlow_level g hf hisol hb.dense
    (f ((P (0, s, v₀)).2.2 j).2) _ hb.mem_brokenTrajectorySpace
  rw [ContinuousWithinAt,
    IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_exit_eq hb j hfo] at hlim
  have hexit := D.eventually_exists_read_zero_eq_negGradientFlow_mem hΦ hr hr₁ hΦj hread hU hy₁
    (ho₁ ▸ hV)
  rw [← ho₁] at hexit
  filter_upwards [IsGluingTower.eventually_brokenTrajectoryTransitTime_entrance_exit_eq_top_iff
      hb hisol j he ho hc,
    IsGluingTower.eventually_brokenTrajectoryLevelPoint_entrance_mem_stableSet hb hisol j he ho
      hc.2,
    IsGluingTower.eventually_brokenTrajectoryLevelPoint_exit_mem_unstableSet hb hisol j he ho
      hc.1,
    hlim.eventually hexit] with u hiff hentr hexit' hread₀ hTu
  have hcu := hiff.1 hTu
  obtain ⟨t, y, hy, hyt, hyV⟩ := hread₀ (hexit' hcu)
  refine ⟨(D.B j).read (0, y), hyV, (Flow.mem_orbit_iff _).2 ⟨t, hyt.symm⟩,
    hyt ▸ (Flow.apply_mem_unstableSet_iff _ t).2 (hexit' hcu), fun z hz hzo γ' hγ' ↦ ?_⟩
  -- A point read on the orbit of the point of `u` on the level of `e` lies on the stable factor.
  obtain ⟨t', ht'⟩ := (Flow.mem_orbit_iff _).1 hzo
  have hz2 : z.2 = 0 :=
    hS z hz (ht' ▸ (Flow.apply_mem_stableSet_iff _ t').2 (hentr hcu))
  rw [boxPieces_of_nonpos _ le_rfl, r_updateBox_self]
  refine ⟨y, hy, mem_univ _, Prod.ext ?_ rfl⟩
  rw [← hz2, hγ']

end BoxChainData

end SymplecticGeometry

end
