/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelPoint
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelNormal.End
import SymplecticGeometry.Analysis.Normed.Group.Pi
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transition

/-!
# The gluing through several boxes: the normal coordinates after the last box at a minimum end

Let `φ = SymplecticGeometry.negGradientFlow g hf` be the negative gradient flow of `f`, let `ht`
be a tower of charts through `n + 1` boxes (`SymplecticGeometry.BoxChainData.IsGluingTower`), and
let `e` be a continuous chart of the chains of the ends over it
(`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart`). Let `o` be a point of `M`, let `q₀` be
a point whose chain leaves box `n` at `o`, and let `σ : M → ℝ` be a section that is `C¹` at `o`
and transverse to the flow there, and that takes the value `σ o` at the exit point from box `n` of
the chain `e q`, for every `q` near `q₀`.
Such is, at a point `o = (D.B n).read (0, z₀)` of the unstable factor of box `n`, the section
`ℓ (ι ((D.B n).readUnstable · - z₀))`, with `ι = (D.B n).unstableEquivKer`, that
`SymplecticGeometry.NegGradientBoxChart.exists_continuousLinearMap_readUnstable_sub_section`
provides, when it vanishes at `o` and `ℓ` vanishes on `ι (K - z₀)`: every chain of `e` leaves box
`n` at a point whose unstable coordinate lies in the set `K` of the chart
(`SymplecticGeometry.BoxChainData.mem_brokenEndChains_iff`). Let `z₁ = φ t₁ o` lie on a
regular level `lv i` between the values of `f` at the ends.

For `q` near `q₀`, with `R` the point of `e q` on the
level `lv i` (`SymplecticGeometry.BoxChainData.chainLevelPoints`) and `p` its exit point from box
`n`, this file shows that `p = flowTransition (-∇f) σ (-t₁) z₁ R`, and so that the normal
coordinates `SymplecticGeometry.NegGradientBoxChart.lastLevelNormalCoord` of the level at `z₁`,
read at the chart image of `R`, are the stable coordinate of `p` in box `n` and `0`.

By
`SymplecticGeometry.BoxChainData.IsGluingTower.exists_chainLevelPoints_eq_flowTransition_of_exit`,
`R` lies on the level and is the transition `flowTransition (-∇f) f t₁ o p` once `p` is near
`o`. As `σ p = σ o`, the reverse transition to the section gives back `p`, and `R` lies in the
source of the extended chart at `z₁`
(`SymplecticGeometry.eventually_eq_flowTransition_neg_mgradient_and_mem_extChartAt_source`). The
second theorem passes from a neighbourhood of `q₀`
to a product of small box parameters and a neighbourhood of the other parameters, as
`SymplecticGeometry.BoxChainData.IsGluingTower.exists_forall_levelNormalCoord_chainLevelPoints_eq`
does at the interior breaks, by `Filter.Eventually.exists_forall_le_of_nhds_subtype`.

The statements hold for every `be`, as their counterparts at the start of the chains
(`ParamChainNear/LevelNormal/Chain/First.lean`) do for every `bs`. They are used at an end that is
a minimum (`be = false`), where the levels after box `n` are not reached by the lemmas at the
interior breaks.

## Main results

* `BoxChainData.IsGluingTower.eventually_lastLevelNormalCoord_chainLevelPoints_eq`: near `q₀`,
  the exit point of `e q` from the last box is the transition of its point on the level to the
  section, and the normal coordinates of the level read there are its stable coordinate and `0`.
* `BoxChainData.IsGluingTower.exists_forall_lastLevelNormalCoord_chainLevelPoints_eq`: the same
  for box parameters at most some `a₁ > 0` and the other parameters in a neighbourhood of those
  of `q₀`.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 3, §1
  (transversal sections and flow boxes).
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

universe u

open Bundle Filter Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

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
  {x : ℕ → M} {S₀ : Set (D.B 0).stable} {w : ℕ → M} {ρ₀ r T : ℕ → ℝ} {a₀ : ℝ}
  {Y : Type u} [TopologicalSpace Y] {S : Set Y} {G : Set (Chains M (n + 1))}
  {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)} {X : Type u}
  [TopologicalSpace X] {A : Set X} {μ' : (Fin (n + 1) → ℝ) × Y → X} {μ : Chains M (n + 1) → X}
  {γ : X → (D.B n).unstable → (D.B n).stable} {h : X → ℝ → (D.B n).unstable → (D.B n).stable}
  {T₀ : ℝ} {bs be : Bool} {k : ℕ} {hk : n + 1 = bs.toNat + k + be.toNat} {a : ℝ}
  {K : Set (D.B n).unstable}

namespace IsGluingTower

/-- **The exit point of the chains of the ends from the last box, and the normal coordinates of
a level after it.** Let `ht`, `D`, `e`, `xs'`, `ye'` and the regular level `lv i` be as in
`BoxChainData.IsGluingTower.exists_chainLevelPoints_eq_flowTransition_of_exit`, with `e`
continuous. Let `o` be a point of `M`, let `q₀` be a point at which the chain `e q₀`
leaves box `n` at `o`, and let `σ : M → ℝ` be a section through `o` such that
* `σ` is `C¹` at `o`, and its derivative along the orbit of `o` at time `0` is nonzero;
* for every `q` near `q₀`, `σ` takes the value `σ o` at the exit point of `e q` from box `n`.

Let `t₁` be a time with `lv i = f (φ t₁ o)`, and put `z₁ = φ t₁ o`. Then for every `q` near
`q₀`, with `R` the point of `e q` on the level `lv i` (`BoxChainData.chainLevelPoints`) and `p`
the exit point of `e q` from box `n`:
* `p = flowTransition (-∇f) σ (-t₁) z₁ R`;
* the normal coordinates `(D.B n).lastLevelNormalCoord σ t₁ z₁ (lv i)` at the point of `R` in
  the extended chart at `z₁` are `((D.B n).readStable p, 0)`. -/
theorem eventually_lastLevelNormalCoord_chainLevelPoints_eq
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hec : Continuous e) {ι : Type*} {lv : ι → ℝ}
    {i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    (hlv : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i) {σ : M → ℝ} {o : M}
    (hσ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 σ o)
    (hσv : deriv (fun s ↦ σ (negGradientFlow g hf s o)) 0 ≠ 0)
    {t₁ : ℝ} (hi : lv i = f (negGradientFlow g hf t₁ o))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀ : ((e q₀ : Chains M (n + 1)).2.2 (Fin.last n)).2 = o)
    (hpσ : ∀ᶠ q in 𝓝 q₀, σ ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2 = σ o) :
    ∀ᶠ q in 𝓝 q₀,
      letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2 = flowTransition (-mgradient 𝓘(ℝ, E) f) σ
          (-t₁) (negGradientFlow g hf t₁ o)
          (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
            (f (cond bs (D.c 1) xs)) i) ∧
      (D.B n).lastLevelNormalCoord σ t₁ (negGradientFlow g hf t₁ o) (lv i)
          (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf t₁ o)
            (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) i)) =
        ((D.B n).readStable ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2, 0) := by
  -- The exit point from box `n` of `e q`, a continuous function of `q`.
  set p : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) → M :=
    fun q ↦ ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2
  have hp : Continuous p :=
    continuous_snd.comp ((continuous_apply _).comp
      (continuous_snd.comp (continuous_snd.comp (continuous_subtypeVal.comp hec))))
  have hpq₀ : p q₀ = o := hq₀
  obtain ⟨U, hU, hUR⟩ :=
    ht.exists_chainLevelPoints_eq_flowTransition_of_exit hΦ hcrit he hlv (Fin.last n) o hi
  have hpU : ∀ᶠ q in 𝓝 q₀, p q ∈ U := hp.continuousAt.preimage_mem_nhds (hpq₀ ▸ hU)
  -- Near `q₀`, the exit points lie on the section, so the reverse transition from the level
  -- gives them back.
  filter_upwards [eventually_eq_flowTransition_neg_mgradient_and_mem_extChartAt_source g hf
    (hpq₀ ▸ hp.continuousAt) hσ hσv (fun hz ↦ hlv _ hz hi.symm)
    (hpU.mono fun q hq ↦ (hUR q hq).2) hpσ, hpU]
    with q ⟨hex, hsrc⟩ hqU
  refine ⟨hex, ?_⟩
  rw [NegGradientBoxChart.lastLevelNormalCoord_def]
  simp only [NegGradientBoxChart.carriedBoxCoord_fst, (extChartAt 𝓘(ℝ, E) _).left_inv hsrc]
  rw [← hex, (hUR q hqU).1, sub_self]

/-- **The exit point of the chains of the ends from the last box, and the normal coordinates of
a level after it, for small box parameters.** Let `ht`, `D`, `e`, `lv i`, `o`, `q₀`, `σ`, `t₁`
and `z₁ = φ t₁ o` be as in
`BoxChainData.IsGluingTower.eventually_lastLevelNormalCoord_chainLevelPoints_eq`, with
`q₀ = (0, w₀)` a point of the cube of `e` with box parameters `0`.

Then there are `a₁ > 0` and a neighbourhood `N` of `w₀` such that for every point `q = (τ, w')`
of the cube of `e` with `τ ∈ [0, a₁] ^ k` and `w' ∈ N`, with `R` the point of `e q` on the level
`lv i` and `p` its exit point from box `n`, `p = flowTransition (-∇f) σ (-t₁) z₁ R`, and the
normal coordinates `(D.B n).lastLevelNormalCoord σ t₁ z₁ (lv i)` at the point of `R` in the
extended chart at `z₁` are `((D.B n).readStable p, 0)`. -/
theorem exists_forall_lastLevelNormalCoord_chainLevelPoints_eq
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hec : Continuous e) {ι : Type*} {lv : ι → ℝ}
    {i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    (hlv : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i) {σ : M → ℝ} {o : M}
    (hσ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 σ o)
    (hσv : deriv (fun s ↦ σ (negGradientFlow g hf s o)) 0 ≠ 0)
    {t₁ : ℝ} (hi : lv i = f (negGradientFlow g hf t₁ o))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀τ : (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).1 = 0)
    (hq₀ : ((e q₀ : Chains M (n + 1)).2.2 (Fin.last n)).2 = o)
    (hpσ : ∀ᶠ q in 𝓝 q₀, σ ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2 = σ o) :
    ∃ a₁ > 0, ∃ N ∈ 𝓝 (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2,
      ∀ q : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _),
        (∀ l, (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₁) →
        (q : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N →
      letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2 = flowTransition (-mgradient 𝓘(ℝ, E) f) σ
          (-t₁) (negGradientFlow g hf t₁ o)
          (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
            (f (cond bs (D.c 1) xs)) i) ∧
      (D.B n).lastLevelNormalCoord σ t₁ (negGradientFlow g hf t₁ o) (lv i)
          (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf t₁ o)
            (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) i)) =
        ((D.B n).readStable ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2, 0) :=
  (ht.eventually_lastLevelNormalCoord_chainLevelPoints_eq hΦ hcrit he hec hlv hσ hσv hi
    hq₀ hpσ).exists_forall_le_of_nhds_subtype (fun _ hq l ↦ (hq.1 l (mem_univ l)).1) hq₀τ

end IsGluingTower

end BoxChainData

end SymplecticGeometry

end
