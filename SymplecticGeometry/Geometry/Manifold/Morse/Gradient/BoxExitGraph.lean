/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.CornerModel
import SymplecticGeometry.Analysis.Calculus.Morse.Gluing.ExitGraph

/-!
# The exit graphs of one box with free exit, as the next box needs them

`SymplecticGeometry.BoxChainData.exists_continuousOn_mem_boxPieces_univ` gives the pieces `F` of
box `j` with free exit, along a family of entrance discs `γ' p`, and the exit graphs `h p τ` that
their exit points are read from. The entrance discs of box `j + 1` are then built from these
exits by `SymplecticGeometry.exists_lipschitzOnWith_read_image_exits_comp_negGradientFlow`
(`CornerStep.lean`), which asks three things of the exit graphs: they are flat near `τ = 0`,
uniformly in `p`; they are jointly continuous; and each of their points is reached by the flow on
`M` from the entrance disc along an orbit that stays in the box and that `Φ j` reads.

This file shows that the exit graphs of
`SymplecticGeometry.BoxChainData.exists_continuousOn_mem_boxPieces_univ` have these three
properties when each `Φ j` reads the flow in its box (`SymplecticGeometry.BoxChainData.ReadsFlow`),
so that the exits of the chains of `SymplecticGeometry.BoxChainData.paramChains` are the points
that the next entrance discs are built from. The flatness comes from
`SymplecticGeometry.exists_graph_eq_exits`, whose map has the same graph over the ball, hence the
same values there.

## Main results

* `SymplecticGeometry.BoxChainData.exists_continuousOn_mem_boxPieces_univ_of_readsFlow`: the
  pieces of one box with free exit and their exit graphs, which satisfy the hypotheses
  `hsmall`, `hjoint` and `hexit` of
  `SymplecticGeometry.exists_lipschitzOnWith_read_image_exits_comp_negGradientFlow`.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Filter Metric Set Topology TauCeti
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} (D : BoxChainData g hf)
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- **The exit graphs of one box with free exit, ready for the next box.** Under the hypotheses
of `BoxChainData.exists_continuousOn_mem_boxPieces_univ`, and if each `Φ j` reads the flow in its
box (`BoxChainData.ReadsFlow`), there are `T ≥ 0` and maps `F` and `h` with the conclusions of
that theorem, with the continuity of `h` stated on `([0, e ^ (-T)] × A) × closedBall 0 (D.r j)`,
and moreover:

* for every `δ' > 0` and all `τ ≥ 0` near `0`, every `h p τ`, `p ∈ A`, is `δ'`-Lipschitz with sup
  norm at most `δ'` on the ball of radius `D.r j`;
* for `0 < τ ≤ e ^ (-T)`, `p ∈ A` and `‖v‖ ≤ D.r j`, there is `w` with `‖w‖ ≤ D.ρ₀ j` whose orbit
  under `D.Φ j` stays in the box of radius `D.r j` over `[0, -log τ]`, such that over this
  interval the flow from `(D.B j).read (γ' p w, w)` stays in the source of the chart of box `j`
  and is the reading of that orbit, and reaches `(D.B j).read (h p τ v, v)` at time `-log τ`.

These are the hypotheses `hsmall`, `hjoint` and `hexit` of
`SymplecticGeometry.exists_lipschitzOnWith_read_image_exits_comp_negGradientFlow` for `Q = A`,
`Φ = D.Φ j`, `δ = D.r j`, `ρ₀ = D.ρ₀ j`, `γ = γ'` and `T₀ = T`. -/
theorem exists_continuousOn_mem_boxPieces_univ_of_readsFlow (hΦr : D.ReadsFlow) {j : ℕ}
    (hread : MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j))
      (D.B j).q.target)
    (hΦ : IsBoxSemiflow (D.Φ j) (D.r j))
    (hΦc : ContinuousOn (fun q : ℝ × ((D.B j).stable × (D.B j).unstable) ↦ D.Φ j q.1 q.2)
      (Icc 0 1 ×ˢ (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ
        closedBall (0 : (D.B j).unstable) (D.r j))))
    {S : ℝ≥0} (hΦs : FlowBoxEstimates (D.Φ j) (D.r j) S)
    {k ε : ℝ≥0} {L : (D.B j).unstable ≃L[ℝ] (D.B j).unstable}
    (hΦ₁ : SlabBoxEstimates (D.Φ j 1) (D.r j) k ε L)
    {m : ℝ≥0} (hk : k < 1) (hm : 1 < m)
    (hmS : m + ε * (1 + S) ≤ ‖(L.symm : (D.B j).unstable →L[ℝ] (D.B j).unstable)‖₊⁻¹)
    (hS : k * S + ε ≤ m * S) (hρ₀ : 0 < D.ρ₀ j) (hρ₀r : D.ρ₀ j ≤ D.r j)
    {X : Type*} [TopologicalSpace X] {A : Set X} {γ' : X → (D.B j).unstable → (D.B j).stable}
    (hγ : ∀ p ∈ A, LipschitzOnWith S (γ' p) (closedBall 0 (D.ρ₀ j)))
    (hγr : ∀ p ∈ A, MapsTo (γ' p) (closedBall 0 (D.ρ₀ j)) (closedBall 0 (D.r j)))
    (hγc : ∀ w ∈ closedBall (0 : (D.B j).unstable) (D.ρ₀ j), ContinuousOn (fun p ↦ γ' p w) A) :
    ∃ T : ℝ, 0 ≤ T ∧ ∃ (F : ℝ × X × (D.B j).unstable → M × M)
      (h : X → ℝ → (D.B j).unstable → (D.B j).stable),
      ContinuousOn F (Icc 0 (Real.exp (-T)) ×ˢ A ×ˢ closedBall 0 (D.r j)) ∧
      (∀ τ ∈ Icc 0 (Real.exp (-T)), ∀ p ∈ A, ∀ v ∈ closedBall (0 : (D.B j).unstable) (D.r j),
        F (τ, p, v) ∈ D.boxPieces j (γ' p) univ τ ∧
          (F (τ, p, v)).2 = (D.B j).read (h p τ v, v)) ∧
      (∀ p, h p 0 = 0) ∧
      (∀ τ ∈ Ioc 0 (Real.exp (-T)), ∀ p ∈ A, ∀ q ∈ D.boxPieces j (γ' p) univ τ,
        ∃ v ∈ closedBall (0 : (D.B j).unstable) (D.r j), q = F (τ, p, v)) ∧
      (∀ τ ∈ Ioc 0 (Real.exp (-T)), ∀ p ∈ A,
        (fun v ↦ (h p τ v, v)) '' closedBall 0 (D.r j) =
          boxExits (D.Φ j) (D.r j) (D.ρ₀ j) (-Real.log τ) (γ' p)) ∧
      (∀ δ' : ℝ≥0, 0 < δ' → ∀ᶠ τ in 𝓝[≥] 0, ∀ p ∈ A,
        LipschitzOnWith δ' (h p τ) (closedBall 0 (D.r j)) ∧
          ∀ v ∈ closedBall (0 : (D.B j).unstable) (D.r j), ‖h p τ v‖ ≤ δ') ∧
      ContinuousOn (fun x : (ℝ × X) × (D.B j).unstable ↦ h x.1.2 x.1.1 x.2)
        ((Icc 0 (Real.exp (-T)) ×ˢ A) ×ˢ closedBall 0 (D.r j)) ∧
      ∀ p ∈ A, ∀ τ ∈ Ioc 0 (Real.exp (-T)), ∀ v ∈ closedBall (0 : (D.B j).unstable) (D.r j),
        ∃ w ∈ closedBall (0 : (D.B j).unstable) (D.ρ₀ j),
          (∀ u ∈ Icc 0 (-Real.log τ),
            D.Φ j u (γ' p w, w) ∈
                closedBall (0 : (D.B j).stable) (D.r j) ×ˢ
                  closedBall (0 : (D.B j).unstable) (D.r j) ∧
              negGradientFlow g hf u ((D.B j).read (γ' p w, w)) ∈ (D.B j).q.source ∧
              negGradientFlow g hf u ((D.B j).read (γ' p w, w)) =
                (D.B j).read (D.Φ j u (γ' p w, w))) ∧
          negGradientFlow g hf (-Real.log τ) ((D.B j).read (γ' p w, w)) =
            (D.B j).read (h p τ v, v) := by
  obtain ⟨T, hT, F, h, hFc, hhc, hF, hh0, hsurj, hgraph⟩ :=
    D.exists_continuousOn_mem_boxPieces_univ hread hΦ hΦc hΦs hΦ₁ hk hm hmS hS hρ₀ hρ₀r hγ hγr
      hγc
  obtain ⟨T₀, -, h₀, hgraph₀, hh₀0, hsmall₀, -⟩ :=
    exists_graph_eq_exits hΦ hΦc hΦs hΦ₁ hk hm hmS hS hρ₀ hρ₀r hγ hγr hγc
  refine ⟨T, hT, F, h, hFc, hF, hh0, hsurj, hgraph, fun δ' hδ' ↦ ?_, ?_, ?_⟩
  · -- Near `τ = 0`, `h p τ` and `h₀ p τ` agree on the ball: both vanish at `τ = 0`, and for
    -- `τ > 0` they have the same graph there.
    filter_upwards [hsmall₀ δ' hδ', Ico_mem_nhdsGE (Real.exp_pos (-max T T₀))] with τ hτ₀ hτ p hp
    have heq : EqOn (h p τ) (h₀ p τ) (closedBall 0 (D.r j)) := by
      rcases hτ.1.eq_or_lt with rfl | hτ0
      · intro v _
        rw [hh0, hh₀0]
      have hle : ∀ {T'}, T' ≤ max T T₀ → τ ∈ Ioc 0 (Real.exp (-T')) := fun hT' ↦
        ⟨hτ0, hτ.2.le.trans (Real.exp_le_exp.2 (neg_le_neg hT'))⟩
      intro v hv
      have hmem : (h p τ v, v) ∈ (fun v ↦ (h₀ p τ v, v)) '' closedBall 0 (D.r j) := by
        rw [hgraph₀ p hp τ (hle (le_max_right _ _)), ← hgraph τ (hle (le_max_left _ _)) p hp]
        exact mem_image_of_mem _ hv
      obtain ⟨v', -, hv'⟩ := hmem
      obtain ⟨h1, rfl⟩ := Prod.mk.inj hv'
      exact h1.symm
    obtain ⟨hlip, hsup⟩ := hτ₀ p hp
    refine ⟨fun x hx y hy ↦ ?_, fun v hv ↦ heq hv ▸ hsup v hv⟩
    rw [heq hx, heq hy]
    exact hlip hx hy
  · exact hhc.comp (f := fun x : (ℝ × X) × (D.B j).unstable ↦ (x.1.1, x.1.2, x.2))
      (by fun_prop) fun x hx ↦ ⟨hx.1.1, hx.1.2, hx.2⟩
  · -- The exit point of the piece `F (τ, p, v)` is read from `(h p τ v, v)`, and the flow on `M`
    -- follows the orbit of the piece in the box, which the chart reads.
    intro p hp τ hτ v hv
    obtain ⟨hpiece, hexit⟩ := hF τ (Ioc_subset_Icc_self hτ) p hp v hv
    rw [D.boxPieces_of_pos hτ.1, D.mem_segmentPieces] at hpiece
    obtain ⟨w, hw, hseg, -, hFq⟩ := hpiece
    have hflow : ∀ u ∈ Icc 0 (-Real.log τ), negGradientFlow g hf u ((D.B j).read (γ' p w, w)) =
        (D.B j).read (D.Φ j u (γ' p w, w)) := fun u hu ↦
      D.readsFlow_def.1 hΦr j u _ hu.1 fun u' hu' ↦ hseg u' ⟨hu'.1, hu'.2.trans hu.2⟩
    refine ⟨w, hw, fun u hu ↦ ⟨hseg u hu, ?_, hflow u hu⟩, ?_⟩
    · rw [hflow u hu, NegGradientBoxChart.read_def]
      exact (D.B j).q.map_target (hread (hseg u hu))
    · rw [hflow _ ⟨neg_nonneg.2 (Real.log_nonpos hτ.1.le (hτ.2.trans
        (Real.exp_le_one_iff.2 (neg_nonpos.2 hT)))), le_rfl⟩, ← hexit, hFq]

end BoxChainData

end SymplecticGeometry

end
