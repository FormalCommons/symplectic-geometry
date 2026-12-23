/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Basic
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainMove.Succ.Uniform
import SymplecticGeometry.Geometry.Manifold.Flow.TransverseSlice
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainStep

/-!
# The partner of a chain of the step's output

The step `BoxChainData.IsParamChart.exists_succ_of_brokenChain` (`ParamChainInduction.lean`)
parametrizes its chains by `P'` only over the slices `closedBall 0 δ₁' ∩ H`, cut to a complement
`H` of the direction of the flow. A chain of the step's output whose slice coordinate is not in
`H` still has a partner in the image of `P'`: moving the exit point of box `k` and the entrance
point of box `k + 1` along their common orbit by a small time brings the slice coordinate of the
entrance point into `H`. This file proves this, for all the chains near the broken chain at
once.

The file also replaces the first `k + 1` pieces of a chain of the step's output, when they are a
value of `P`, by another value of `P` near the broken chain with the same last exit point: the
result is again a chain of the step's output, whatever the parameter of box `k + 1`.

## Main results

* `BoxChainData.IsSuccChart.exists_eq_negGradientFlow_snoc_of_mem_nhds`: for every `ε > 0`
  there are `ε₀ > 0`, `a₀ > 0` and a neighbourhood `U` of a point `x₁` at which the slice
  coordinate of box `k + 1` is transverse to the flow (in the induction, the entrance point of
  the broken orbit into box `k + 1`) such that every chain of the step's output that continues
  `P (τ, y, v)` with `‖v - z‖ < ε₀`, whose last two box parameters are below `a₀` and whose
  entrance point into box `k + 1` lies in `U`, moved along the flow by some time `|t| < ε`, is a
  value `P' (τ'', (y, s), v')` with `s ∈ closedBall 0 δ₁' ∩ H`, and its first `k + 1` pieces are
  `P (τ'', y, v'')` with `‖v'' - v‖ < ε`.
* `BoxChainData.IsSuccChart.snoc_mem_paramChains_of_snd_last_eq`: a chain
  `(x₀, snoc τ b, snoc p q)` of the step's output whose first `k + 1` pieces are
  `P (τ, y, v)` stays a chain of the step's output when they are replaced by another value
  `P (τ'', y'', v'')` with the same last exit point, `τ'' ∈ [0, a'] ^ (k + 1)` and `v`, `v''`
  in the ball of radius `ε'` about `z`, whether `b > 0` or `b = 0`.
* `BoxChainData.mem_paramChains_of_snoc_mem_paramChains_updateBox`: the first `k + 1` pieces
  of a chain of the updated data are a chain of the data before the update.
* `BoxChainData.mem_boxPieces_of_read_eq`: a piece of a box along one disc is a piece along any
  other disc through its entrance point, when both discs lie in the box that the chart reads.

The time `t` is a hitting time of the slice `H`, small by
`Flow.eventually_exists_abs_lt_apply_flow_mem_of_isCompl` (`Flow/TransverseSlice.lean`), applied
to the slice coordinate `pr ∘ readStable` at `x₁`. The chain is moved by
`BoxChainData.IsSuccChart.exists_forall_snoc_negGradientFlow_mem_paramChains_of_abs_lt`
(`ParamChainMove/Succ/Uniform.lean`), whose time bound does not depend on the chain; then
`BoxChainData.IsSuccChart.exists_eq_of_continues` writes the moved chain as a value of `P'`,
with slice parameter the slice coordinate of its new entrance point, which is in `H`.

For the replacement of the first pieces, the entrance point `q.1` of box `k + 1` is the image
of the common last exit point under the transition. The cover of the step
(`BoxChainData.IsSuccChart.exists_exit_eq`) writes the new exit coordinate `v''` through a
member of the step, so `q.1` lies on the disc of box `k + 1` over `P (τ'', y'', v'')`, and the
old disc is a disc of the step by `BoxChainData.IsSuccChart.exists_succDisc_eq`. Both discs lie in
the box that the chart reads, which reads points injectively, so `q` is a piece of the new disc.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

universe u

open Bundle Filter Metric Set Topology TauCeti TauCeti.Manifold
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

/-- **The partner of a chain of the step's output, moved along the flow at one box.** Let `P`,
`h`, `m`, the step `Γ'`, `pr`, `a'`, `ν` through box `k + 1` for
`D' = D.updateBox (k + 1) ρ₂ r' T` and the discs
`Γ₁ = Function.update Γ (k + 1) (D'.succDisc μ Γ' pr)` satisfy the hypotheses of both
`BoxChainData.IsSuccChart.exists_forall_snoc_negGradientFlow_mem_paramChains_of_nonneg` and
`BoxChainData.IsSuccChart.exists_forall_snoc_negGradientFlow_mem_paramChains_of_nonpos`, with
the slice coordinate `pr` valued in a finite-dimensional space `W` and `a' > 0`. Let `H` be a
subspace of `W` and `x₁` a point at which `π = pr ∘ readStable` (`readStable` of box `k + 1`)
is `C¹`, with `π x₁ ∈ H`, and such that the line spanned by its derivative along `-∇f` is
complementary to `H`. Let `ε > 0`.

Then there are `ε₀ > 0`, `a₀ > 0` and a neighbourhood `U` of `x₁` with the following property.
Let `(x₀, snoc τ b, snoc p q)` be a chain of `D'.paramChains Γ₁ (Icc 0 a') (k + 2)` whose first
point and first `k + 1` pieces are those of `P (τ, y, v)`, with `τ ∈ [0, a] ^ (k + 1)`,
`τ k < a₀`, `b < a₀`, `y ∈ S`, `‖v - z‖ < ε₀`, and whose entrance point `q.1` into box `k + 1`
lies in `U`. Then there are a time `|t| < ε` and `v''` with `‖v'' - v‖ < ε` such that, writing
`τ''` for `τ` with the parameter of box `k` replaced by `τ k * Real.exp (-t)` and `p''` for `p`
with the exit point of box `k` moved by the flow for the time `t`:
* `P (τ'', y, v'')` has the first point `x₀` and the pieces `p''`;
* the chain obtained by moving also the entrance point of box `k + 1` by the flow for the time
  `t`, with parameter `b * Real.exp t` of box `k + 1`, is `P' (snoc τ'' (b * Real.exp t), (y, s),
  v')` for some `s ∈ closedBall 0 δ₁' ∩ H` and `‖v'‖ ≤ r'`. -/
theorem IsSuccChart.exists_eq_negGradientFlow_snoc_of_mem_nhds
    {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {k : ℕ} {ρ₂ r' T : ℝ} {z : (D.B k).unstable} {a : ℝ} {S : Set Y}
    {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} {pr : (D.B (k + 1)).stable → W} {S' : Set (Y × W)} {G' : Set (Chains M (k + 2))}
    {δ₁' τ₁ a' T₁ : ℝ} {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {h₁ : ℝ × X × W → ℝ → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {P' : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Chains M (k + 2)} {ε' : ℝ}
    {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}
    (hs : D.IsSuccChart Γ k ρ₂ r' T z S P A m μ h pr S' G' δ₁' τ₁ a' T₁ Γ' h₁ P' ε' ν)
    (hP : D.IsParamChart Γ k a S G P) (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hdet : D.IsDeterminedByLastEntrance k a S P)
    (hind : D.IsIndependentOfExitAtBrokenLast k a S P) (hρ₂0 : 0 ≤ ρ₂) (hρ₂ : ρ₂ < r')
    (ha'0 : 0 < a') (ha' : a' ≤ a)
    (hΦ : (D.updateBox (k + 1) ρ₂ r' T).ReadsFlow)
    (hΦk : IsBoxSemiflow (D.Φ k) (D.r k))
    (hΦkc : ContinuousOn (fun q : ℝ × ((D.B k).stable × (D.B k).unstable) ↦ D.Φ k q.1 q.2)
      (Icc 0 1 ×ˢ (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ
        closedBall (0 : (D.B k).unstable) (D.r k))))
    (hax : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : (D.B k).stable) (D.r k) ×ˢ
      closedBall (0 : (D.B k).unstable) (D.r k), q.1 = 0 → (D.Φ k s q).1 = 0)
    (hadd : ∀ s s' : ℝ, ∀ q ∈ closedBall (0 : (D.B k).stable) (D.r k) ×ˢ
      closedBall (0 : (D.B k).unstable) (D.r k),
      D.Φ k s' q ∈ closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k) →
        D.Φ k (s + s') q = D.Φ k s (D.Φ k s' q))
    (hcont : ∀ q ∈ closedBall (0 : (D.B k).stable) (D.r k) ×ˢ
      closedBall (0 : (D.B k).unstable) (D.r k), ContinuousOn (fun s ↦ D.Φ k (-s) q) (Icc 0 1))
    (hax' : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : (D.B k).stable) (D.r k) ×ˢ
      closedBall (0 : (D.B k).unstable) (D.r k), q.1 = 0 → (D.Φ k (-s) q).1 = 0)
    (hexp : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : (D.B k).stable) (D.r k) ×ˢ
      closedBall (0 : (D.B k).unstable) (D.r k), q.1 = 0 → ‖q.2‖ ≤ ‖(D.Φ k s q).2‖)
    (hρr : D.ρ₀ k ≤ D.r k)
    (hγr : ∀ p ∈ A, MapsTo (γ p) (closedBall 0 (D.ρ₀ k)) (closedBall 0 (D.r k))) (ha₁ : a ≤ 1)
    (hm : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ s ∈ Icc 0 a, ∀ y ∈ S,
      m (Function.update τ (Fin.last k) s, y) = m (τ, y))
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    (hΦk₁ : IsBoxSemiflow (D.Φ (k + 1)) r') {S₁ : ℝ≥0}
    (hFB : FlowBoxEstimates (D.Φ (k + 1)) r' S₁)
    (hadd₁ : ∀ s s' : ℝ, ∀ q ∈ closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ
      closedBall (0 : (D.B (k + 1)).unstable) r',
      D.Φ (k + 1) s' q ∈ closedBall 0 r' ×ˢ closedBall 0 r' →
        D.Φ (k + 1) (s + s') q = D.Φ (k + 1) s (D.Φ (k + 1) s' q))
    (hcont₁ : ContinuousOn
      (fun s : ℝ × ((D.B (k + 1)).stable × (D.B (k + 1)).unstable) ↦ D.Φ (k + 1) (-s.1) s.2)
      (Icc 0 1 ×ˢ (closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) r')))
    (hax₁ : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ
      closedBall (0 : (D.B (k + 1)).unstable) r', q.2 = 0 → (D.Φ (k + 1) (-s) q).2 = 0)
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ closedBall (0 : (D.B (k + 1)).unstable) r')
      (D.B (k + 1)).q.target)
    (hΓc : ContinuousOn (fun x : (ℝ × X × W) × (D.B (k + 1)).unstable ↦
        Γ' x.1.1 x.1.2.1 x.1.2.2 x.2)
      ((Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : W) δ₁') ×ˢ closedBall 0 ρ₂))
    (hzr : ‖z‖ < D.r k) (hε' : 0 < ε') {H : Submodule ℝ W} {x₁ : M}
    (hπ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, W) 1 (fun x ↦ pr ((D.B (k + 1)).readStable x)) x₁)
    (hx₁ : pr ((D.B (k + 1)).readStable x₁) ∈ H)
    (hK : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      IsCompl (ℝ ∙ mvfderiv 𝓘(ℝ, E) (fun x ↦ pr ((D.B (k + 1)).readStable x)) x₁
        (-mgradient 𝓘(ℝ, E) f x₁)) H)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ε₀ > (0 : ℝ), ∃ a₀ > (0 : ℝ), ∃ U ∈ 𝓝 x₁, ∀ {x₀ : M} {τ : Fin (k + 1) → ℝ}
      {p : Fin (k + 1) → M × M} {b : ℝ} {q : M × M},
      (x₀, (Fin.snoc τ b : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
        (D.updateBox (k + 1) ρ₂ r' T).paramChains
          (Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr))
          (Icc 0 a') (k + 2) →
      τ ∈ univ.pi (fun _ ↦ Icc 0 a) → τ (Fin.last k) < a₀ → b < a₀ → ∀ y ∈ S,
      ∀ v : (D.B k).unstable, ‖v - z‖ < ε₀ → P (τ, y, v) = (x₀, τ, p) → q.1 ∈ U →
      ∃ t, |t| < ε ∧ ∃ v'' : (D.B k).unstable, ‖v'' - v‖ < ε ∧
        P (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y, v'') =
          (x₀, Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)),
            Function.update p (Fin.last k)
              ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2)) ∧
        ∃ s ∈ closedBall (0 : W) δ₁' ∩ H, ∃ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) r',
          (x₀, (Fin.snoc (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)))
              (b * Real.exp t) : Fin (k + 2) → ℝ),
            (Fin.snoc (Function.update p (Fin.last k)
                ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2))
              (negGradientFlow g hf t q.1, q.2) : Fin (k + 2) → M × M)) =
          P' (Fin.snoc (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)))
              (b * Real.exp t), (y, s), v') := by
  -- The move is asked for a closeness `ε₁ ≤ ε' / 2`, so that the new exit coordinate stays in
  -- the ball of radius `ε'` about `z` that `exists_eq_of_continues` needs.
  set ε₁ := min ε (ε' / 2)
  have hε₁ : 0 < ε₁ := lt_min hε (by linarith)
  obtain ⟨ε₀m, hε₀m, a₀, ha₀, ηm, hηm, hmove⟩ :=
    hs.exists_forall_snoc_negGradientFlow_mem_paramChains_of_abs_lt hP hE hdet hind hρ₂0 hρ₂ ha'0
      ha' hΦ hΦk hΦkc hax hadd hcont hax' hexp hρr hγr ha₁ hm hread hΦk₁ hFB hadd₁ hcont₁ hax₁
      hread' hΓc hzr hε' hε₁
  set η := min ηm ε
  have hη : 0 < η := lt_min hηm hε
  -- The orbits near `x₁` reach the slice `pr ∘ readStable ∈ H` in a time `|t| < η`.
  have hU : ∀ᶠ x in 𝓝 x₁, ∃ t, |t| < η ∧
      pr ((D.B (k + 1)).readStable (negGradientFlow g hf t x)) ∈ H := by
    let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    exact Flow.eventually_exists_abs_lt_apply_flow_mem_of_isCompl
      (contMDiff_neg_mgradient_one hf) (flowOf_neg_mgradient_eq_negGradientFlow g hf) hπ hx₁ hK hη
  refine ⟨min ε₀m (ε' / 2), lt_min hε₀m (by linarith), a₀, ha₀, {x | ∃ t, |t| < η ∧
    pr ((D.B (k + 1)).readStable (negGradientFlow g hf t x)) ∈ H}, hU,
    fun {x₀ τ p b q} hx hτ hτk hb y hy v hv hPx hq ↦ ?_⟩
  obtain ⟨t, ht, htH⟩ := hq
  obtain ⟨v'', hv'', hx', hP''⟩ := hmove hx hτ hτk hb y hy v (hv.trans_le (min_le_left _ _)) hPx t
    (ht.trans_le (min_le_left _ _))
  refine ⟨t, ht.trans_le (min_le_right _ _), v'', hv''.trans_le (min_le_left _ _), hP'', ?_⟩
  -- The moved chain continues `P (τ'', y, v'')` with `v''` near `z`, so it is a value of `P'`.
  have hv''z : v'' ∈ closedBall z ε' := by
    rw [mem_closedBall, dist_eq_norm]
    calc ‖v'' - z‖ ≤ ‖v'' - v‖ + ‖v - z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε' / 2 + ε' / 2 := add_le_add (hv''.le.trans (min_le_right _ _))
          (hv.le.trans (min_le_right _ _))
      _ = ε' := add_halves ε'
  obtain ⟨s, hs', v', hv', hxeq, hspr⟩ := hs.exists_eq_of_continues _
    (fun j _ ↦ (D.updateBox (k + 1) ρ₂ r' T).param_mem_of_mem_pieceChains hx' j) y hy v''
    hv''z _ hx' rfl (by simpa only [Fin.init_snoc] using hP'')
  refine ⟨s, ⟨hs', ?_⟩, v', hv', hxeq⟩
  rw [hspr]
  simpa using htH

/-- **A piece of a box on another disc through its entrance point.** Let box `j` read the points
of its closed box of radius `r j`, let `ρ₀ j ≤ r j`, and let the disc `γ₁` map the closed ball of
radius `ρ₀ j` into that of radius `r j`. If `q` is a piece of box `j` with parameter `τ` along
`γ₁`, and its entrance point `q.1` is read from a point `(γ₂ w, w)` of a second disc `γ₂`, with
`‖w‖ ≤ ρ₀ j` and `‖γ₂ w‖ ≤ r j`, then `q` is also a piece of box `j` with parameter `τ` along
`γ₂`: the entrance point has the same coordinates on both discs. -/
theorem mem_boxPieces_of_read_eq {j : ℕ} {γ₁ γ₂ : (D.B j).unstable → (D.B j).stable}
    {X : Set ((D.B j).stable × (D.B j).unstable)} {τ : ℝ} {q : M × M}
    (hread : MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j))
      (D.B j).q.target)
    (hρr : D.ρ₀ j ≤ D.r j) (hγ₁ : MapsTo γ₁ (closedBall 0 (D.ρ₀ j)) (closedBall 0 (D.r j)))
    (hq : q ∈ D.boxPieces j γ₁ X τ) {w : (D.B j).unstable}
    (hw : w ∈ closedBall 0 (D.ρ₀ j)) (hγ₂ : γ₂ w ∈ closedBall 0 (D.r j))
    (he : (D.B j).read (γ₂ w, w) = q.1) :
    q ∈ D.boxPieces j γ₂ X τ := by
  have hw' : (γ₂ w, w) ∈ closedBall (0 : (D.B j).stable) (D.r j) ×ˢ
      closedBall (0 : (D.B j).unstable) (D.r j) := ⟨hγ₂, closedBall_subset_closedBall hρr hw⟩
  rcases lt_or_ge 0 τ with hτ | hτ
  · rw [D.boxPieces_of_pos hτ, D.mem_segmentPieces] at hq ⊢
    obtain ⟨w₁, hw₁, hseg, hX, rfl⟩ := hq
    have heq : (γ₂ w, w) = (γ₁ w₁, w₁) := (D.B j).injOn_read hread hw'
      ⟨hγ₁ hw₁, closedBall_subset_closedBall hρr hw₁⟩ he
    exact ⟨w, hw, heq ▸ hseg, heq ▸ hX, by rw [heq]⟩
  · rw [D.boxPieces_of_nonpos hτ] at hq ⊢
    obtain ⟨y, hy, hX, rfl⟩ := hq
    have h0 : (0 : (D.B j).unstable) ∈ closedBall 0 (D.ρ₀ j) :=
      mem_closedBall_self ((norm_nonneg w).trans (mem_closedBall_zero_iff.1 hw))
    have heq : (γ₂ w, w) = (γ₁ 0, 0) := (D.B j).injOn_read hread hw'
      ⟨hγ₁ h0, closedBall_subset_closedBall hρr h0⟩ he
    have hw0 : w = 0 := congrArg Prod.snd heq
    subst hw0
    have h₁ : γ₂ 0 = γ₁ 0 := congrArg Prod.fst heq
    exact ⟨y, hy, hX, by rw [h₁]⟩

/-- **The first `k + 1` pieces of a chain through `k + 2` boxes, for the data before the
update.** A chain `(x₀, snoc τ b, snoc p q)` through the first `k + 2` boxes with box parameters
in `I`, for the data `D.updateBox (k + 1) ρ r T` and the discs `Γ` with the disc of box `k + 1`
replaced by `Γ₁`, has its first point and first `k + 1` pieces in `D.paramChains Γ I (k + 1)`:
these chains see neither box `k + 1` nor its disc. -/
theorem mem_paramChains_of_snoc_mem_paramChains_updateBox {I : Set ℝ} {k : ℕ} {ρ r T : ℝ}
    {Γ₁ : M → (Fin (k + 1) → ℝ) → (Fin (k + 1) → M × M) → ℝ → (D.B (k + 1)).unstable →
      (D.B (k + 1)).stable}
    {x₀ : M} {τ : Fin (k + 1) → ℝ} {p : Fin (k + 1) → M × M} {b : ℝ} {q : M × M}
    (hx : (x₀, (Fin.snoc τ b : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
      (D.updateBox (k + 1) ρ r T).paramChains (Function.update Γ (k + 1) Γ₁) I (k + 2)) :
    (x₀, τ, p) ∈ D.paramChains Γ I (k + 1) := by
  have hpre : (x₀, τ, p) ∈ (D.updateBox (k + 1) ρ r T).paramChains
      (Function.update Γ (k + 1) Γ₁) I (k + 1) :=
    ((D.updateBox (k + 1) ρ r T).mem_pieceChains_snoc.1 hx).1
  rwa [(D.updateBox (k + 1) ρ r T).paramChains_update_of_le _ le_rfl,
    D.paramChains_updateBox _ _ _ le_rfl] at hpre

/-- **Replacing the first `k + 1` pieces of a chain of the step's output by another value of
`P` with the same last exit point.** Let `P`, `h`, `m`, the step `Γ'`, `pr`, `a' ≤ a`, `ν`
through box `k + 1` for `D' = D.updateBox (k + 1) ρ₂ r' T` form a step
(`BoxChainData.IsSuccChart`) with `ρ₂ ≤ r'`, let the chart of box `k + 1` read its box of radius
`r'`, and let `Γ₁ = Function.update Γ (k + 1) (D'.succDisc μ Γ' pr)`. Let
`(x₀, snoc τ b, snoc p q)` be a chain of `D'.paramChains Γ₁ (Icc 0 a') (k + 2)` whose first point
and first `k + 1` pieces are `P (τ, y, v)`, with `y ∈ S` and `‖v - z‖ ≤ ε'`. Let
`P (τ'', y'', v'') = (x₀'', τ'', p'')` with `τ'' ∈ [0, a'] ^ (k + 1)`, `y'' ∈ S` and
`‖v'' - z‖ ≤ ε'`, with the same last exit point as `p`. Then `(x₀'', snoc τ'' b, snoc p'' q)` is
again a chain of `D'.paramChains Γ₁ (Icc 0 a') (k + 2)`, whether `b > 0` or `b = 0`.

The entrance point `q.1` is the image of the common last exit point under the transition, and
the step's cover `BoxChainData.IsSuccChart.exists_exit_eq` puts it on the disc of box `k + 1` over
`P (τ'', y'', v'')`; the piece `q` of the old disc is then a piece of the new one
(`BoxChainData.mem_boxPieces_of_read_eq`). -/
theorem IsSuccChart.snoc_mem_paramChains_of_snd_last_eq
    {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [SeminormedAddCommGroup W]
    {k : ℕ} {ρ₂ r' T : ℝ} {z : (D.B k).unstable} {a : ℝ} {S : Set Y}
    {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} {pr : (D.B (k + 1)).stable → W} {S' : Set (Y × W)} {G' : Set (Chains M (k + 2))}
    {δ₁' τ₁ a' T₁ : ℝ} {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {h₁ : ℝ × X × W → ℝ → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {P' : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Chains M (k + 2)} {ε' : ℝ}
    {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}
    (hs : D.IsSuccChart Γ k ρ₂ r' T z S P A m μ h pr S' G' δ₁' τ₁ a' T₁ Γ' h₁ P' ε' ν)
    (hP : D.IsParamChart Γ k a S G P) (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hρ₂ : ρ₂ ≤ r') (ha' : a' ≤ a)
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ closedBall (0 : (D.B (k + 1)).unstable) r')
      (D.B (k + 1)).q.target)
    {x₀ : M} {τ : Fin (k + 1) → ℝ} {p : Fin (k + 1) → M × M} {b : ℝ} {q : M × M}
    (hx : (x₀, (Fin.snoc τ b : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
      (D.updateBox (k + 1) ρ₂ r' T).paramChains
        (Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr))
        (Icc 0 a') (k + 2))
    {y : Y} (hy : y ∈ S) {v : (D.B k).unstable} (hv : v ∈ closedBall z ε')
    (hPx : P (τ, y, v) = (x₀, τ, p))
    {x₀'' : M} {τ'' : Fin (k + 1) → ℝ} {p'' : Fin (k + 1) → M × M}
    (hτ'' : τ'' ∈ univ.pi (fun _ ↦ Icc 0 a')) {y'' : Y} (hy'' : y'' ∈ S)
    {v'' : (D.B k).unstable} (hv'' : v'' ∈ closedBall z ε')
    (hPx'' : P (τ'', y'', v'') = (x₀'', τ'', p''))
    (hend : (p'' (Fin.last k)).2 = (p (Fin.last k)).2) :
    (x₀'', (Fin.snoc τ'' b : Fin (k + 2) → ℝ), (Fin.snoc p'' q : Fin (k + 2) → M × M)) ∈
      (D.updateBox (k + 1) ρ₂ r' T).paramChains
        (Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr))
        (Icc 0 a') (k + 2) := by
  set D' := D.updateBox (k + 1) ρ₂ r' T
  have hρ' : D'.ρ₀ (k + 1) = ρ₂ := D.ρ₀_updateBox_self _ _ _ _
  have hr' : D'.r (k + 1) = r' := D.r_updateBox_self _ _ _ _
  have hT' : D'.T (k + 1) = T := D.T_updateBox_self _ _ _ _
  have hρr : D'.ρ₀ (k + 1) ≤ D'.r (k + 1) := by rw [hρ', hr']; exact hρ₂
  obtain ⟨-, hb, hq, hfst⟩ := D'.mem_pieceChains_snoc.1 hx
  rw [Function.update_self] at hq
  -- The box parameters of the old first pieces lie in `[0, a']`, hence in `[0, a]`.
  have hτa' : ∀ i, τ i ∈ Icc 0 a' := D'.param_mem_of_snoc_mem_pieceChains hx
  have hτ : τ ∈ univ.pi (fun _ ↦ Icc 0 a) := fun i _ ↦ Icc_subset_Icc_right ha' (hτa' i)
  have hτ''a : τ'' ∈ univ.pi (fun _ ↦ Icc 0 a) :=
    pi_mono (fun _ _ ↦ Icc_subset_Icc_right ha') hτ''
  -- The old disc is a disc of the step, so it maps the ball of radius `ρ₂` into the box.
  obtain ⟨s₁, hQ₁, hdisc₁⟩ := hs.exists_succDisc_eq hP hE hρ₂ hread' hτ (hτa' _) hy hv hPx
  -- The new exit coordinate is covered by the step, at a member `(τ'' k, m (τ'', y''), s₂)`.
  have hmA : m (τ'', y'') ∈ A := hE.mapsTo ⟨hτ''a, hy''⟩
  obtain ⟨s₂, hs₂, u, hu, hνv⟩ := hs.exists_exit_eq _ (hτ'' _ trivial) _ hmA v'' hv''
  have hQ₂ : (τ'' (Fin.last k), m (τ'', y''), s₂) ∈ Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : W) δ₁' :=
    ⟨⟨(hτ'' _ trivial).1, (hτ'' _ trivial).2.trans hs.le_τ₁⟩, hmA, hs₂⟩
  have hv''r : v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k) := hνv ▸ hs.exit_mem _ hQ₂ u hu
  have hdisc₂r := hs.mapsTo_disc _ hQ₂ hu
  -- The entrance point `q.1` is read from `(Γ' (τ'' k) (m (τ'', y'')) s₂ u, u)`.
  have hent : (D.B (k + 1)).read (Γ' (τ'' (Fin.last k)) (m (τ'', y'')) s₂ u, u) = q.1 := by
    have hexit := hE.read_exit τ'' hτ''a y'' hy'' v'' hv''r
    rw [hPx''] at hexit
    rw [hfst, chainEnd_succ, ← hend, hT', hexit, ← hνv]
    exact (hs.negGradientFlow_read_eq _ hQ₂ u hu).symm
  have hentr : (D.B (k + 1)).addL (Γ' (τ'' (Fin.last k)) (m (τ'', y'')) s₂ u, u) ∈
      (D.B (k + 1)).q.target :=
    hread' ⟨ball_subset_closedBall hdisc₂r.1, closedBall_subset_closedBall hρ₂ hu⟩
  -- The new disc is `Γ' (τ'' k) (m (τ'', y'')) s₂`.
  have hdisc₂ : D'.succDisc μ Γ' pr x₀'' τ'' p'' b =
      Γ' (τ'' (Fin.last k)) (m (τ'', y'')) s₂ := by
    have hμ := hE.apply_eq τ'' hτ''a y'' hy'' v'' hv''r
    rw [hPx''] at hμ
    rw [succDisc_apply, hμ, chainEnd_succ, hend, ← chainEnd_succ x₀ p, ← hfst,
      ← hent, NegGradientBoxChart.readStable_read _ hentr, hs.pr_disc _ hQ₂ u hu]
  have hpre : (x₀'', τ'', p'') ∈ D'.paramChains
      (Function.update Γ (k + 1) (D'.succDisc μ Γ' pr)) (Icc 0 a') (k + 1) := by
    rw [D'.paramChains_update_of_le _ le_rfl, D.paramChains_updateBox _ _ _ le_rfl]
    have hmem := hP.mem_paramChains (τ'', y'', v'') ⟨hτ''a, hy'', hv''r⟩
    rw [hPx''] at hmem
    exact D.mem_pieceChains_of_forall_mem hmem fun i ↦ hτ'' i trivial
  refine D'.mem_pieceChains_snoc.2 ⟨hpre, hb, ?_, ?_⟩
  · rw [Function.update_self, hdisc₂]
    rw [hdisc₁] at hq
    refine D'.mem_boxPieces_of_read_eq (by rwa [hr']) hρr ?_ hq (by rwa [hρ']) ?_ hent
    · rw [hρ', hr']
      exact fun w hw ↦ ball_subset_closedBall (hs.mapsTo_disc _ hQ₁ hw).1
    · rw [hr']
      exact ball_subset_closedBall hdisc₂r.1
  · rw [hfst, chainEnd_succ, chainEnd_succ, hend]

end BoxChainData

end SymplecticGeometry

end
