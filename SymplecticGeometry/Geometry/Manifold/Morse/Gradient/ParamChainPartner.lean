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
# The partner of a chain of the step's output, moved along the flow at one box

The step `BoxChainData.IsParamChart.exists_succ_of_brokenChain` (`ParamChainInduction.lean`)
parametrizes its chains by `P'` only over the slices `closedBall 0 δ₁' ∩ H`, cut to a complement
`H` of the direction of the flow. A chain of the step's output whose slice coordinate is not in
`H` still has a partner in the image of `P'`: moving the exit point of box `k` and the entrance
point of box `k + 1` along their common orbit by a small time brings the slice coordinate of the
entrance point into `H`. This file proves this, for all the chains near the broken chain at
once.

## Main results

* `BoxChainData.IsSuccChart.exists_eq_negGradientFlow_snoc_of_mem_nhds`: for every `ε > 0`
  there are `ε₀ > 0`, `a₀ > 0` and a neighbourhood `U` of a point `x₁` at which the slice
  coordinate of box `k + 1` is transverse to the flow (in the induction, the entrance point of
  the broken orbit into box `k + 1`) such that every chain of the step's output that continues
  `P (τ, y, v)` with `‖v - z‖ < ε₀`, whose last two box parameters are below `a₀` and whose
  entrance point into box `k + 1` lies in `U`, moved along the flow by some time `|t| < ε`, is a
  value `P' (τ'', (y, s), v')` with `s ∈ closedBall 0 δ₁' ∩ H`, and its first `k + 1` pieces are
  `P (τ'', y, v'')` with `‖v'' - v‖ < ε`.

The time `t` is a hitting time of the slice `H`, small by
`Flow.eventually_exists_abs_lt_apply_flow_mem_of_isCompl` (`Flow/TransverseSlice.lean`), applied
to the slice coordinate `pr ∘ readStable` at `x₁`. By the sign of `t`, the chain is moved by
`BoxChainData.IsSuccChart.exists_forall_snoc_negGradientFlow_mem_paramChains_of_nonneg` or
`…_of_nonpos` (`ParamChainMove/Succ/Uniform.lean`), whose time bounds do not depend on the
chain; then `BoxChainData.IsSuccChart.exists_eq_of_continues` writes the moved chain as a value
of `P'`, with slice parameter the slice coordinate of its new entrance point, which is in `H`.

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
is `C¹`, with `π x₁ ∈ H`, and with nonzero derivative along `-∇f` spanning a line complementary
to `H`. Let `ε > 0`.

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
    (hw : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      mvfderiv 𝓘(ℝ, E) (fun x ↦ pr ((D.B (k + 1)).readStable x)) x₁
        (-mgradient 𝓘(ℝ, E) f x₁) ≠ 0)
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
  -- The moves are asked for a closeness `ε₁ ≤ ε' / 2`, so that the new exit coordinate stays in
  -- the ball of radius `ε'` about `z` that `exists_eq_of_continues` needs.
  set ε₁ := min ε (ε' / 2)
  have hε₁ : 0 < ε₁ := lt_min hε (by linarith)
  obtain ⟨ε₀f, hε₀f, a₀f, ha₀f, ηf, hηf, hfwd⟩ :=
    hs.exists_forall_snoc_negGradientFlow_mem_paramChains_of_nonneg hP hE hdet hind hρ₂.le hΦ
      hΦk hΦkc hax hρr hγr ha₁ hm hread hΦk₁ hFB hread' hzr hε' hε₁
  obtain ⟨ε₀b, hε₀b, ηb, hηb, hbwd⟩ :=
    hs.exists_forall_snoc_negGradientFlow_mem_paramChains_of_nonpos hP hE hdet hind hρ₂0 hρ₂ ha'
      hΦ hΦk hadd hcont hax' hexp hρr hγr ha₁ hm hread hΦk₁ hadd₁ hcont₁ hax₁ hread' hΓc hzr hε'
      hε₁
  -- One time bound `η` for both moves and for the required smallness of the time.
  set η := min (min ηf ηb) ε
  have hη : 0 < η := lt_min (lt_min hηf hηb) hε
  set ε₀ := min (min ε₀f ε₀b) (ε' / 2)
  have hε₀ : 0 < ε₀ := lt_min (lt_min hε₀f hε₀b) (by linarith)
  -- The parameters below `a₀` stay below `min a' 1` and `Real.exp (-T₀)` after a time `|t| < η`.
  set c := min (min a' 1) (Real.exp (-T₀))
  have hc : 0 < c := lt_min (lt_min ha'0 one_pos) (Real.exp_pos _)
  set a₀ := min a₀f (c * Real.exp (-η))
  have ha₀ : 0 < a₀ := lt_min ha₀f (mul_pos hc (Real.exp_pos _))
  have hgrow {u t : ℝ} (hu0 : 0 ≤ u) (hu : u < a₀) (ht : t ≤ η) : u * Real.exp t ≤ c := by
    calc u * Real.exp t ≤ u * Real.exp η := by gcongr
      _ ≤ c * Real.exp (-η) * Real.exp η :=
        mul_le_mul_of_nonneg_right (hu.le.trans (min_le_right _ _)) (Real.exp_pos _).le
      _ = c := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  -- The orbits near `x₁` reach the slice `pr ∘ readStable ∈ H` in a time `|t| < η`.
  have hU : ∀ᶠ x in 𝓝 x₁, ∃ t, |t| < η ∧
      pr ((D.B (k + 1)).readStable (negGradientFlow g hf t x)) ∈ H := by
    let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    exact Flow.eventually_exists_abs_lt_apply_flow_mem_of_isCompl
      (contMDiff_neg_mgradient_one hf) (flowOf_neg_mgradient_eq_negGradientFlow g hf) hπ hx₁ hw
      hK hη
  refine ⟨ε₀, hε₀, a₀, ha₀, {x | ∃ t, |t| < η ∧
    pr ((D.B (k + 1)).readStable (negGradientFlow g hf t x)) ∈ H}, hU,
    fun {x₀ τ p b q} hx hτ hτk hb y hy v hv hPx hq ↦ ?_⟩
  obtain ⟨t, ht, htH⟩ := hq
  have hηt : |t| < ε := ht.trans_le (min_le_right _ _)
  have hb0 : 0 ≤ b := by
    simpa using ((D.updateBox (k + 1) ρ₂ r' T).param_mem_of_mem_pieceChains hx (Fin.last _)).1
  have hτk0 : 0 ≤ τ (Fin.last k) := (hτ _ (mem_univ _)).1
  -- The moved chain, its prefix and the closeness of its new exit coordinate, by the sign of `t`.
  obtain ⟨v'', hv'', hx', hP''⟩ : ∃ v'' : (D.B k).unstable, ‖v'' - v‖ < ε₁ ∧
      (x₀, (Fin.snoc (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)))
          (b * Real.exp t) : Fin (k + 2) → ℝ),
        (Fin.snoc (Function.update p (Fin.last k)
            ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2))
          (negGradientFlow g hf t q.1, q.2) : Fin (k + 2) → M × M)) ∈
        (D.updateBox (k + 1) ρ₂ r' T).paramChains
          (Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr))
          (Icc 0 a') (k + 2) ∧
      P (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y, v'') =
        (x₀, Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)),
          Function.update p (Fin.last k)
            ((p (Fin.last k)).1, negGradientFlow g hf t (p (Fin.last k)).2)) := by
    have htη : |t| < η := ht
    rcases le_total 0 t with ht0 | ht0
    · have hbt := hgrow hb0 hb (le_of_abs_le htη.le)
      obtain ⟨v'', -, hv'', -, hx', hP''⟩ := hfwd hx hτ
        (hτk.trans_le (min_le_left _ _)) y hy v
        (hv.trans_le ((min_le_left _ _).trans (min_le_left _ _))) hPx t ht0
        (by
          have : η ≤ ηf := (min_le_left _ _).trans (min_le_left _ _)
          linarith [le_abs_self t])
        (hbt.trans ((min_le_left _ _).trans (min_le_right _ _)))
        ⟨mul_nonneg hb0 (Real.exp_pos _).le, hbt.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
      exact ⟨v'', hv'', hx', hP''⟩
    · have hτt := hgrow hτk0 hτk (t := -t) (by rw [← abs_of_nonpos ht0]; exact htη.le)
      obtain ⟨v'', -, hv'', -, hx', hP''⟩ := hbwd hx hτ y hy v
        (hv.trans_le ((min_le_left _ _).trans (min_le_right _ _))) hPx t
        (by
          have : η ≤ ηb := (min_le_left _ _).trans (min_le_right _ _)
          linarith [abs_lt.1 htη])
        ht0 (hτt.trans (min_le_right _ _))
        (hτt.trans ((min_le_left _ _).trans (min_le_left _ _)))
      exact ⟨v'', hv'', hx', hP''⟩
  refine ⟨t, hηt, v'', hv''.trans_le (min_le_left _ _), hP'', ?_⟩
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

end BoxChainData

end SymplecticGeometry

end
