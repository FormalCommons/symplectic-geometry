/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelPoint
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelNormal.End
import SymplecticGeometry.Analysis.Normed.Group.Pi
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelTransition

/-!
# The gluing through several boxes: the normal coordinates before box `0` at a maximum start

Let `φ = SymplecticGeometry.negGradientFlow g hf` be the negative gradient flow of `f`, let `ht`
be a tower of charts through `n + 1` boxes over a base set `S₀` of stable vectors of box `0`
(`SymplecticGeometry.BoxChainData.IsGluingTower`), and let `e` be a continuous chart of the chains
of the ends over it (`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart`). Every chain of `e`
enters box `0` at a point whose stable coordinate lies in `S₀`
(`SymplecticGeometry.BoxChainData.IsGluingTower.readStable_mem_of_isBrokenEndChainsChart`). Let
`o` be a point of `M`, and let `σ : M → ℝ` be a section that is `C¹` at `o` and transverse to the
flow there, and that takes the value `σ o` at every point whose stable coordinate in box `0` lies
in `S₀`. Such is, at a point `o = (D.B 0).read (y₀, 0)` of the stable factor of box `0`, the
section `ℓ₀ ((D.B 0).readStable · - y₀)` that
`SymplecticGeometry.BoxChainData.IsBrokenEndChainsSetup.`
`exists_continuousLinearMap_readStable_sub_section` provides at a start that is a maximum, when it
vanishes at `o`: there `S₀` lies in the slice `y₀ + H₀` on which it vanishes. Let `z₀ = φ (-t₀) o`
lie on a regular level `lv i` between the values of `f` at the ends.

For `q` near a point `q₀` whose chain enters box `0` at `o`, with `R` the point of `e q` on the
level `lv i` (`SymplecticGeometry.BoxChainData.chainLevelPoints`) and `p` its entrance point into
box `0`, this file shows that `p = flowTransition (-∇f) σ t₀ z₀ R`, and so that the normal
coordinates `SymplecticGeometry.NegGradientBoxChart.firstLevelNormalCoord` of the level at `z₀`,
read at the chart image of `R`, are the unstable coordinate of `p` in box `0` and `0`.

This is the counterpart at the start of the chains of
`SymplecticGeometry.BoxChainData.IsGluingTower.eventually_lastLevelNormalCoord_chainLevelPoints_eq`
(`ParamChainNear/LevelNormal/Chain/Last.lean`), and the proof follows it, with the entrance point
into box `0` in place of the exit point from box `n`. By
`SymplecticGeometry.BoxChainData.IsGluingTower.`
`exists_chainLevelPoints_eq_flowTransition_of_entrance`, `R` lies on the level and is the
transition `flowTransition (-∇f) f (-t₀) o p` once `p` is near `o`. As `σ p = σ o`, the reverse
transition to the section gives back `p`, and `R` lies in the source of the extended chart at
`z₀` (`SymplecticGeometry.eventually_eq_flowTransition_neg_mgradient_and_mem_extChartAt_source`).
The second theorem passes from a neighbourhood of `q₀`
to a product of small box parameters and a neighbourhood of the other parameters, as
`SymplecticGeometry.BoxChainData.IsGluingTower.exists_forall_levelNormalCoord_chainLevelPoints_eq`
does at the interior breaks, by `Filter.Eventually.exists_forall_le_of_nhds_subtype`.

The statements hold for every `bs`; they are used at a start that is a maximum (`bs = false`),
where the levels before box `0` are not reached by the lemmas at the interior breaks.

## Main results

* `BoxChainData.IsGluingTower.eventually_firstLevelNormalCoord_chainLevelPoints_eq`: near `q₀`,
  the entrance point of `e q` into box `0` is the transition of its point on the level to the
  section, and the normal coordinates of the level read there are its unstable coordinate and `0`.
* `BoxChainData.IsGluingTower.exists_forall_firstLevelNormalCoord_chainLevelPoints_eq`: the same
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

/-- **The entrance point of the chains of the ends into box `0`, and the normal coordinates of a
level before it.** Let `ht`, `D`, `e`, `xs'`, `ye'` and the regular level `lv i` be as in
`BoxChainData.IsGluingTower.exists_chainLevelPoints_eq_flowTransition_of_entrance`, with `e`
continuous, and let `S₀` be the base set of the tower. Let `o` be a point of `M` and
`σ : M → ℝ` a section through it, and assume that
* `σ` is `C¹` at `o`, and its derivative along the orbit of `o` at time `0` is nonzero;
* `σ` takes the value `σ o` at every point whose stable coordinate in box `0` lies in `S₀`.

Let `t₀` be a time with `lv i = f (φ (-t₀) o)`, put `z₀ = φ (-t₀) o`, and let `q₀` be a point at
which the chain `e q₀` enters box `0` at `o`. Then for every `q` near `q₀`, with `R` the point
of `e q` on the level `lv i` (`BoxChainData.chainLevelPoints`) and `p` the entrance point of
`e q` into box `0`:
* `p = flowTransition (-∇f) σ t₀ z₀ R`;
* the normal coordinates `(D.B 0).firstLevelNormalCoord σ t₀ z₀ (lv i)` at the point of `R`
  in the extended chart at `z₀` are `((D.B 0).readUnstable p, 0)`. -/
theorem eventually_firstLevelNormalCoord_chainLevelPoints_eq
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
    (hS₀σ : ∀ y, (D.B 0).readStable y ∈ S₀ → σ y = σ o)
    {t₀ : ℝ} (hi : lv i = f (negGradientFlow g hf (-t₀) o))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀ : ((e q₀ : Chains M (n + 1)).2.2 0).1 = o) :
    ∀ᶠ q in 𝓝 q₀,
      letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ((e q : Chains M (n + 1)).2.2 0).1 = flowTransition (-mgradient 𝓘(ℝ, E) f) σ
          t₀ (negGradientFlow g hf (-t₀) o)
          (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
            (f (cond bs (D.c 1) xs)) i) ∧
      (D.B 0).firstLevelNormalCoord σ t₀ (negGradientFlow g hf (-t₀) o) (lv i)
          (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-t₀) o)
            (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) i)) =
        ((D.B 0).readUnstable ((e q : Chains M (n + 1)).2.2 0).1, 0) := by
  -- The entrance point into box `0` of `e q`, a continuous function of `q`.
  set p : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) → M :=
    fun q ↦ ((e q : Chains M (n + 1)).2.2 0).1
  have hp : Continuous p :=
    continuous_fst.comp ((continuous_apply _).comp
      (continuous_snd.comp (continuous_snd.comp (continuous_subtypeVal.comp hec))))
  have hpq₀ : p q₀ = o := hq₀
  obtain ⟨U, hU, hUR⟩ :=
    ht.exists_chainLevelPoints_eq_flowTransition_of_entrance hΦ hcrit he hlv 0 o hi
  have hpU : ∀ᶠ q in 𝓝 q₀, p q ∈ U := hp.continuousAt.preimage_mem_nhds (hpq₀ ▸ hU)
  -- Every entrance point lies on the section, since its stable coordinate lies in `S₀`, so the
  -- reverse transition from the level gives it back.
  filter_upwards [eventually_eq_flowTransition_neg_mgradient_and_mem_extChartAt_source g hf
    hp.continuousAt hpq₀ hσ hσv (fun hz ↦ hlv _ hz hi.symm)
    (hpU.mono fun q hq ↦ (hUR q hq).2)
    (.of_forall fun q ↦ hS₀σ _ (ht.readStable_mem_of_isBrokenEndChainsChart he q)), hpU]
    with q ⟨hent, hsrc⟩ hqU
  rw [neg_neg] at hent
  refine ⟨hent, ?_⟩
  rw [NegGradientBoxChart.firstLevelNormalCoord_def]
  simp only [(extChartAt 𝓘(ℝ, E) _).left_inv hsrc]
  rw [← hent, (hUR q hqU).1, sub_self]

/-- **The entrance point of the chains of the ends into box `0`, and the normal coordinates of a
level before it, for small box parameters.** Let `ht`, `D`, `S₀`, `e`, `lv i`, `o`, `σ`, `t₀` and
`z₀ = φ (-t₀) o` be as in
`BoxChainData.IsGluingTower.eventually_firstLevelNormalCoord_chainLevelPoints_eq`, and let
`q₀ = (0, w₀)` be a point of the cube of `e` with box parameters `0` whose chain enters box `0`
at `o`.

Then there are `a₁ > 0` and a neighbourhood `N` of `w₀` such that for every point `q = (τ, w')`
of the cube of `e` with `τ ∈ [0, a₁] ^ k` and `w' ∈ N`, with `R` the point of `e q` on the level
`lv i` and `p` its entrance point into box `0`, `p = flowTransition (-∇f) σ t₀ z₀ R`, and the
normal coordinates `(D.B 0).firstLevelNormalCoord σ t₀ z₀ (lv i)` at the point of `R` in the
extended chart at `z₀` are `((D.B 0).readUnstable p, 0)`. -/
theorem exists_forall_firstLevelNormalCoord_chainLevelPoints_eq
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
    (hS₀σ : ∀ y, (D.B 0).readStable y ∈ S₀ → σ y = σ o)
    {t₀ : ℝ} (hi : lv i = f (negGradientFlow g hf (-t₀) o))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀τ : (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).1 = 0)
    (hq₀ : ((e q₀ : Chains M (n + 1)).2.2 0).1 = o) :
    ∃ a₁ > 0, ∃ N ∈ 𝓝 (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2,
      ∀ q : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _),
        (∀ l, (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₁) →
        (q : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N →
      letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ((e q : Chains M (n + 1)).2.2 0).1 = flowTransition (-mgradient 𝓘(ℝ, E) f) σ
          t₀ (negGradientFlow g hf (-t₀) o)
          (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
            (f (cond bs (D.c 1) xs)) i) ∧
      (D.B 0).firstLevelNormalCoord σ t₀ (negGradientFlow g hf (-t₀) o) (lv i)
          (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-t₀) o)
            (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) i)) =
        ((D.B 0).readUnstable ((e q : Chains M (n + 1)).2.2 0).1, 0) :=
  (ht.eventually_firstLevelNormalCoord_chainLevelPoints_eq hΦ hcrit he hec hlv hσ hσv hS₀σ hi
    hq₀).exists_forall_le_of_nhds_subtype (fun _ hq l ↦ (hq.1 l (mem_univ l)).1) hq₀τ

end IsGluingTower

end BoxChainData

end SymplecticGeometry

end
