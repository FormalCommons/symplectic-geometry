/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Basic
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainMove.Succ.Uniform
import SymplecticGeometry.Geometry.Manifold.Flow.TransverseSlice
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainMove.Basic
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

The file also replaces the first `k + 1` pieces of a chain of the step's output, whose member
lies in the step's set of members, by a value of `P` near the broken chain with the same last
exit point: the result is again a chain of the step's output, whatever the parameter of box
`k + 1`.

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
  `(x₀, snoc τ b, snoc p q)` of the step's output stays a chain of the step's output when its
  first `k + 1` pieces are replaced by a value `P (τ'', y'', v'')` with the same last exit point,
  `τ'' ∈ [0, a'] ^ (k + 1)` and `v''` in the ball of radius `ε'` about `z`, whether `b > 0` or
  `b = 0`, provided that the member of the chain for the step's exit graphs lies in the step's
  set of members, as it does for the values of `P'`.
* `BoxChainData.IsSuccChart.exists_eq_negGradientFlow_snoc_of_snd_last_eq`: the two results
  above combined. Take a chain of the step's output whose member lies in the step's set of
  members and whose entrance point into box `k + 1` is near `x₁`, and a value
  `P (τ'', y'', v'')` near the broken chain with the same last exit point. Put
  `P (τ'', y'', v'')` in place of the first `k + 1` pieces, then move the exit point of box `k`
  and the entrance point of box `k + 1` by a small time: the result is a value of `P'` with
  slice parameter in `H`, whose first pieces are `P (τ''', y'', v''')` with `v'''` near `v''`.

The time `t` is a hitting time of the slice `H`, small by
`Flow.eventually_exists_abs_lt_apply_flow_mem_of_isCompl` (`Flow/TransverseSlice.lean`), applied
to the slice coordinate `pr ∘ readStable` at `x₁`. The chain is moved by
`BoxChainData.IsSuccChart.exists_forall_snoc_negGradientFlow_mem_paramChains_of_abs_lt`
(`ParamChainMove/Succ/Uniform.lean`), whose time bound does not depend on the chain; then
`BoxChainData.IsSuccChart.exists_eq_of_continues` writes the moved chain as a value of `P'`,
with slice parameter the slice coordinate of its new entrance point, which is in `H`.

For the replacement of the first pieces, the cover of the step
(`BoxChainData.IsSuccChart.exists_exit_eq`) writes the new exit coordinate `v''` through a
member of the step, and
`BoxChainData.HasChainExitGraphs.disc_eq_and_read_eq_and_mem_paramChains_of_eq`
(`ParamChainMove/Basic.lean`), at the time `0`, puts the entrance point `q.1` on the disc of box
`k + 1` over `P (τ'', y'', v'')`. The member of the old first pieces lies in the step's set of
members, so the old disc maps into the box, and `q` enters the box at a point of the old disc in
the box. The chart reads the points of the box injectively, so `q` is a piece along the new disc
(`BoxChainData.mem_boxPieces_of_read_eq`, `CornerModel/BoxPieces.lean`).

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

universe u

open Bundle Filter Metric Set Topology TauCeti TauCeti.Manifold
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
point and first `k + 1` pieces are those of `P (τ, y, v)`, with `τ k < a₀`, `b < a₀`, `y ∈ S`,
`‖v - z‖ < ε₀`, and whose entrance point `q.1` into box `k + 1` lies in `U`. Then there are a
time `|t| < ε` and `v''` with `‖v'' - v‖ < ε` such that, writing `τ''` for `τ` with the
parameter of box `k` replaced by `τ k * Real.exp (-t)` and `p''` for `p` with the exit point of
box `k` moved by the flow for the time `t`:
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
    (hΦk : IsBoxFlow (D.Φ k) (D.r k))
    (hρr : D.ρ₀ k ≤ D.r k)
    (hγr : ∀ p ∈ A, MapsTo (γ p) (closedBall 0 (D.ρ₀ k)) (closedBall 0 (D.r k))) (ha₁ : a ≤ 1)
    (hm : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ s ∈ Icc 0 a, ∀ y ∈ S,
      m (Function.update τ (Fin.last k) s, y) = m (τ, y))
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    (hΦk₁ : IsBoxFlow (D.Φ (k + 1)) r')
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ closedBall (0 : (D.B (k + 1)).unstable) r')
      (D.B (k + 1)).q.target)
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
      τ (Fin.last k) < a₀ → b < a₀ → ∀ y ∈ S,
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
      ha' hΦ hΦk hρr hγr ha₁ hm hread hΦk₁ hread' hzr hε' hε₁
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
    fun {x₀ τ p b q} hx hτk hb y hy v hv hPx hq ↦ ?_⟩
  obtain ⟨t, ht, htH⟩ := hq
  obtain ⟨v'', hv'', hx', hP''⟩ := hmove hx hτk hb y hy v (hv.trans_le (min_le_left _ _)) hPx t
    (ht.trans_le (min_le_left _ _))
  simp only [Chains.flowMove_single_snoc, Chains.flowMove_single_last] at hx' hP''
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

/-- **Replacing the first `k + 1` pieces of a chain of the step's output by a value of `P` with
the same last exit point.** Let `P`, `h`, `m`, the step `Γ'`, `pr`, `a' ≤ a`, `ν` through box
`k + 1` for `D' = D.updateBox (k + 1) ρ₂ r' T` form a step (`BoxChainData.IsSuccChart`) with
`ρ₂ ≤ r'`, let the chart of box `k + 1` read its box of radius `r'`, and let
`Γ₁ = Function.update Γ (k + 1) (D'.succDisc μ Γ' pr)`. Let `(x₀, snoc τ b, snoc p q)` be a chain
of `D'.paramChains Γ₁ (Icc 0 a') (k + 2)` whose member `(τ k, μ (x₀, τ, p), pr (readStable q.1))`
for the step's exit graphs lies in the step's set of members `[0, τ₁] × A × closedBall 0 δ₁'`, as
it does for every value of `P'` on its cube. Let `P (τ'', y'', v'') = (x₀'', τ'', p'')` with
`τ'' ∈ [0, a'] ^ (k + 1)`, `y'' ∈ S` and `‖v'' - z‖ ≤ ε'`, with the same last exit point as `p`.
Then `(x₀'', snoc τ'' b, snoc p'' q)` is again a chain of `D'.paramChains Γ₁ (Icc 0 a') (k + 2)`.
-/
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
    (hμ : (τ (Fin.last k), μ (x₀, τ, p), pr ((D.B (k + 1)).readStable q.1)) ∈
      Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : W) δ₁')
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
  have hk : k < k + 1 := k.lt_succ_self
  have hrk : D'.r k = D.r k := D.r_updateBox_of_ne hk.ne _ _ _
  have hρ₁ : D'.ρ₀ (k + 1) = ρ₂ := D.ρ₀_updateBox_self _ _ _ _
  have hr₁ : D'.r (k + 1) = r' := D.r_updateBox_self _ _ _ _
  obtain ⟨-, hb, hq, hfst⟩ := D'.mem_pieceChains_snoc.1 hx
  rw [Function.update_self] at hq
  have hτ''a : τ'' ∈ univ.pi (fun _ ↦ Icc 0 a) :=
    pi_mono (fun _ _ ↦ Icc_subset_Icc_right ha') hτ''
  -- The new exit coordinate is covered by the step, at a member `(τ'' k, m (τ'', y''), s)`.
  have hmA : m (τ'', y'') ∈ A := hE.mapsTo ⟨hτ''a, hy''⟩
  obtain ⟨s, hs', u, hu, hνv⟩ := hs.exists_exit_eq _ (hτ'' _ trivial) _ hmA v'' hv''
  have hQ : (τ'' (Fin.last k), m (τ'', y''), s) ∈ Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : W) δ₁' :=
    ⟨⟨(hτ'' _ trivial).1, (hτ'' _ trivial).2.trans hs.le_τ₁⟩, hmA, hs'⟩
  have hv''r : v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k) := hνv ▸ hs.exit_mem _ hQ u hu
  -- The disc of box `k + 1` on the new first pieces, and the entrance point `q.1` on it.
  obtain ⟨hdisc, hent, hpre⟩ :=
    (hE.updateBox hk ρ₂ r' T).disc_eq_and_read_eq_and_mem_paramChains_of_eq
      ((hP.updateBox hk ρ₂ r' T).update_of_lt hk _) (Function.update_self _ _ _)
      (Q := Icc 0 τ₁ ×ˢ A ×ˢ closedBall 0 δ₁')
      hs.negGradientFlow_read_eq_updateBox hs.mapsTo_closedBall_updateBox
      (by rwa [hρ₁, hr₁]) (by rwa [hr₁]) hx hy'' hτ''a (fun i ↦ hτ'' i trivial)
      (by rwa [hrk]) hPx''.symm (by rw [hend, Flow.map_zero_apply]) (by rwa [hρ₁]) hQ hνv
  rw [Flow.map_zero_apply] at hent
  refine D'.mem_pieceChains_snoc.2 ⟨hpre, hb, ?_, ?_⟩
  · have hdisc₁ := hdisc b
    rw [Function.update_self] at hdisc₁
    rw [Function.update_self, hdisc₁]
    refine D'.mem_boxPieces_of_read_eq (by rwa [hr₁]) (by rwa [hρ₁, hr₁]) ?_ hq (by rwa [hρ₁])
      ?_ hent
    · -- The disc of the old first pieces maps into the box, since their member is in `Q`.
      rw [succDisc_apply, ← hfst]
      exact hs.mapsTo_closedBall_updateBox _ hμ
    · rw [hr₁]
      exact ball_subset_closedBall (hs.mapsTo_disc _ hQ hu).1
  · rw [hfst, chainEnd_succ, chainEnd_succ, hend]

/-- **The partner of a chain of the step's output whose first pieces have one.** Let the data
satisfy the hypotheses of `BoxChainData.IsSuccChart.exists_eq_negGradientFlow_snoc_of_mem_nhds`
and let `ε > 0`. Then there are `ε₀ > 0`, `a₀ > 0` and a neighbourhood `U` of `x₁` with the
following property. Let `(x₀, snoc τ b, snoc p q)` be a chain of
`D'.paramChains Γ₁ (Icc 0 a') (k + 2)` whose member `(τ k, μ (x₀, τ, p), pr (readStable q.1))`
for the step's exit graphs lies in `[0, τ₁] × A × closedBall 0 δ₁'`, with `b < a₀` and
`q.1 ∈ U`, and let `P (τ'', y'', v'') = (x₀'', τ'', p'')` with `τ'' ∈ [0, a'] ^ (k + 1)`,
`τ'' k < a₀`, `y'' ∈ S`, `‖v'' - z‖ < ε₀` and the same last exit point as `p`. Then there are a
time `|t| < ε` and `v'''` with `‖v''' - v''‖ < ε` such that, writing `τ'''` for `τ''` with the
parameter of box `k` replaced by `τ'' k * Real.exp (-t)` and `p'''` for `p''` with the exit point
of box `k` moved by the flow for the time `t`:
* `P (τ''', y'', v''')` has the first point `x₀''` and the pieces `p'''`;
* the chain with the first point `x₀''`, the parameters `snoc τ''' (b * Real.exp t)` and the
  pieces `snoc p''' (φ t q.1, q.2)` is `P' (snoc τ''' (b * Real.exp t), (y'', s), v')` for some
  `s ∈ closedBall 0 δ₁' ∩ H` and `‖v'‖ ≤ r'`. -/
theorem IsSuccChart.exists_eq_negGradientFlow_snoc_of_snd_last_eq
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
    (hΦk : IsBoxFlow (D.Φ k) (D.r k))
    (hρr : D.ρ₀ k ≤ D.r k)
    (hγr : ∀ p ∈ A, MapsTo (γ p) (closedBall 0 (D.ρ₀ k)) (closedBall 0 (D.r k))) (ha₁ : a ≤ 1)
    (hm : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ s ∈ Icc 0 a, ∀ y ∈ S,
      m (Function.update τ (Fin.last k) s, y) = m (τ, y))
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    (hΦk₁ : IsBoxFlow (D.Φ (k + 1)) r')
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ closedBall (0 : (D.B (k + 1)).unstable) r')
      (D.B (k + 1)).q.target)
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
      (τ (Fin.last k), μ (x₀, τ, p), pr ((D.B (k + 1)).readStable q.1)) ∈
        Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : W) δ₁' →
      b < a₀ → q.1 ∈ U →
      ∀ {x₀'' : M} {τ'' : Fin (k + 1) → ℝ} {p'' : Fin (k + 1) → M × M},
      τ'' ∈ univ.pi (fun _ ↦ Icc 0 a') → τ'' (Fin.last k) < a₀ → ∀ y'' ∈ S,
      ∀ v'' : (D.B k).unstable, ‖v'' - z‖ < ε₀ → P (τ'', y'', v'') = (x₀'', τ'', p'') →
      (p'' (Fin.last k)).2 = (p (Fin.last k)).2 →
      ∃ t, |t| < ε ∧ ∃ v''' : (D.B k).unstable, ‖v''' - v''‖ < ε ∧
        P (Function.update τ'' (Fin.last k) (τ'' (Fin.last k) * Real.exp (-t)), y'', v''') =
          (x₀'', Function.update τ'' (Fin.last k) (τ'' (Fin.last k) * Real.exp (-t)),
            Function.update p'' (Fin.last k)
              ((p'' (Fin.last k)).1, negGradientFlow g hf t (p'' (Fin.last k)).2)) ∧
        ∃ s ∈ closedBall (0 : W) δ₁' ∩ H, ∃ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) r',
          (x₀'', (Fin.snoc (Function.update τ'' (Fin.last k)
                (τ'' (Fin.last k) * Real.exp (-t))) (b * Real.exp t) : Fin (k + 2) → ℝ),
            (Fin.snoc (Function.update p'' (Fin.last k)
                ((p'' (Fin.last k)).1, negGradientFlow g hf t (p'' (Fin.last k)).2))
              (negGradientFlow g hf t q.1, q.2) : Fin (k + 2) → M × M)) =
          P' (Fin.snoc (Function.update τ'' (Fin.last k) (τ'' (Fin.last k) * Real.exp (-t)))
              (b * Real.exp t), (y'', s), v') := by
  obtain ⟨ε₀, hε₀, a₀, ha₀, U, hU, hpartner⟩ :=
    hs.exists_eq_negGradientFlow_snoc_of_mem_nhds hP hE hdet hind hρ₂0 hρ₂ ha'0 ha' hΦ hΦk hρr
      hγr ha₁ hm hread hΦk₁ hread' hzr hε' hπ hx₁ hK hε
  -- `ε₀ ≤ ε'` puts the new exit coordinate in the ball that the replacement asks for.
  refine ⟨min ε₀ ε', lt_min hε₀ hε', a₀, ha₀, U, hU,
    fun {x₀ τ p b q} hx hμ hb hq {x₀'' τ'' p''} hτ'' hτ''k y'' hy'' v'' hv'' hPx'' hend ↦ ?_⟩
  have hv''z : v'' ∈ closedBall z ε' := by
    rw [mem_closedBall, dist_eq_norm]
    exact (hv''.trans_le (min_le_right _ _)).le
  exact hpartner (hs.snoc_mem_paramChains_of_snd_last_eq hP hE hρ₂.le ha' hread' hx hμ hτ'' hy''
    hv''z hPx'' hend) hτ''k hb y'' hy'' v'' (hv''.trans_le (min_le_left _ _)) hPx'' hq

end BoxChainData

end SymplecticGeometry

end
