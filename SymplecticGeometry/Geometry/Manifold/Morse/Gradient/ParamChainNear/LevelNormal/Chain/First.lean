/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelPoint
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelNormal.End
import SymplecticGeometry.Analysis.Normed.Group.Pi
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Field
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelTransition

/-!
# The gluing through several boxes: the normal coordinates before box `0` at a maximum start

Let `φ = SymplecticGeometry.negGradientFlow g hf` be the negative gradient flow of `f`, let `ht`
be a tower of charts through `n + 1` boxes over a base set `S₀` of stable vectors of box `0`
(`SymplecticGeometry.BoxChainData.IsGluingTower`), and let `e` be a continuous chart of the chains
of the ends over it (`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart`). Every chain of `e`
enters box `0` at a point whose stable coordinate lies in `S₀`. Let `e₀ = (D.B 0).read (y₀, 0)`
be a point of the stable factor of box `0`, and let `hEnt₀ = ℓ₀ ((D.B 0).readStable · - y₀)` be a
section that is `C¹` at `e₀` and transverse to the flow there, as
`SymplecticGeometry.BoxChainData.IsBrokenEndChainsSetup.`
`exists_continuousLinearMap_readStable_sub_section` provides at a start that is a maximum,
and that vanishes at every point whose stable coordinate lies in `S₀`: this holds there, since
`S₀` lies in the slice `y₀ + H₀ = {hEnt₀ = 0}`. Let
`z₀ = φ (-t₀) e₀` lie on a regular level `lv i` between the values of `f` at the ends.

For `q` near a point `q₀` whose chain enters box `0` at `e₀`, with `R` the point of `e q` on the
level `lv i` (`SymplecticGeometry.BoxChainData.chainLevelPoints`) and `p` its entrance point into
box `0`, this file shows that `p = flowTransition (-∇f) hEnt₀ t₀ z₀ R`, and so that the normal
coordinates `SymplecticGeometry.NegGradientBoxChart.firstLevelNormalCoord` of the level at `z₀`,
read at the chart image of `R`, are the unstable coordinate of `p` in box `0` and `0`.

This is the counterpart at the start of the chains of
`SymplecticGeometry.BoxChainData.IsGluingTower.eventually_lastLevelNormalCoord_chainLevelPoints_eq`
(`ParamChainNear/LevelNormal/Chain/Last.lean`), and the proof follows it, with the entrance point
into box `0` in place of the exit point from box `n`. By
`SymplecticGeometry.BoxChainData.IsGluingTower.`
`exists_chainLevelPoints_eq_flowTransition_of_entrance`, `R` lies on the level and is the
transition `flowTransition (-∇f) f (-t₀) e₀ p` once `p` is near `e₀`. As `hEnt₀ p = 0 = hEnt₀ e₀`,
the reverse transition to the section gives back `p`
(`SymplecticGeometry.eventually_flowTransition_neg_mgradient`). The transition to the level is
continuous at `e₀` (`TauCeti.continuousAt_flowTransition`), with value `z₀` there, so `R` lies in
the source of the extended chart at `z₀`. The second theorem passes from a neighbourhood of `q₀`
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
continuous, and let `S₀` be the base set of the tower. Let `e₀ = (D.B 0).read (y₀, 0)` and
`hEnt₀ = ℓ₀ ((D.B 0).readStable · - y₀)` for a continuous linear form `ℓ₀`, and assume that
* `hEnt₀` is `C¹` at `e₀`, and its derivative along the orbit of `e₀` at time `0` is nonzero;
* `ℓ₀ (y - y₀) = 0` for every `y ∈ S₀`, so that `hEnt₀` vanishes at every point whose stable
  coordinate lies in `S₀`.

Let `t₀` be a time with `lv i = f (φ (-t₀) e₀)`, put `z₀ = φ (-t₀) e₀`, and let `q₀` be a point at
which the chain `e q₀` enters box `0` at `e₀`. Then for every `q` near `q₀`, with `R` the point
of `e q` on the level `lv i` (`BoxChainData.chainLevelPoints`) and `p` the entrance point of
`e q` into box `0`:
* `p = flowTransition (-∇f) hEnt₀ t₀ z₀ R`;
* the normal coordinates `(D.B 0).firstLevelNormalCoord hEnt₀ t₀ z₀ (lv i)` at the point of `R`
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
    (hlv : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i) {y₀ : (D.B 0).stable}
    {ℓ₀ : (D.B 0).stable →L[ℝ] ℝ}
    (hℓ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (fun y ↦ ℓ₀ ((D.B 0).readStable y - y₀))
      ((D.B 0).read (y₀, 0)))
    (hv : deriv (fun s ↦ ℓ₀ ((D.B 0).readStable
      (negGradientFlow g hf s ((D.B 0).read (y₀, 0))) - y₀)) 0 ≠ 0)
    (hS₀ℓ : ∀ y ∈ S₀, ℓ₀ (y - y₀) = 0)
    {t₀ : ℝ} (hi : lv i = f (negGradientFlow g hf (-t₀) ((D.B 0).read (y₀, 0))))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀ : ((e q₀ : Chains M (n + 1)).2.2 0).1 = (D.B 0).read (y₀, 0)) :
    ∀ᶠ q in 𝓝 q₀,
      letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ((e q : Chains M (n + 1)).2.2 0).1 = flowTransition (-mgradient 𝓘(ℝ, E) f)
          (fun y ↦ ℓ₀ ((D.B 0).readStable y - y₀))
          t₀ (negGradientFlow g hf (-t₀) ((D.B 0).read (y₀, 0)))
          (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
            (f (cond bs (D.c 1) xs)) i) ∧
      (D.B 0).firstLevelNormalCoord (fun y ↦ ℓ₀ ((D.B 0).readStable y - y₀)) t₀
          (negGradientFlow g hf (-t₀) ((D.B 0).read (y₀, 0))) (lv i)
          (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-t₀) ((D.B 0).read (y₀, 0)))
            (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) i)) =
        ((D.B 0).readUnstable ((e q : Chains M (n + 1)).2.2 0).1, 0) := by
  set e₀ := (D.B 0).read (y₀, 0)
  set hEnt : M → ℝ := fun y ↦ ℓ₀ ((D.B 0).readStable y - y₀)
  set z₀ := negGradientFlow g hf (-t₀) e₀
  -- The entrance point into box `0` of `e q`, a continuous function of `q`.
  set p : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) → M :=
    fun q ↦ ((e q : Chains M (n + 1)).2.2 0).1
  have hp : Continuous p :=
    continuous_fst.comp ((continuous_apply _).comp
      (continuous_snd.comp (continuous_snd.comp (continuous_subtypeVal.comp hec))))
  -- Every entrance point lies on the section, since its stable coordinate lies in `S₀`.
  have hpS : ∀ q, hEnt (p q) = 0 := by
    intro q
    refine hS₀ℓ _ ?_
    simp only [p]
    rw [(isPadEndsChart_def.1 he.isPadEndsChart q).1]
    exact ht.readStable_mem_of_mem _ (IsPadEndsChart.mem_cube
      (D := { D with ρ₀ := ρ₀, r := r, T := T }) he.le_size he.subset_closedBall
      he.isPadEndsChart q)
  have hℓ0 : hEnt e₀ = 0 := hq₀ ▸ hpS q₀
  obtain ⟨U, hU, hUR⟩ :=
    ht.exists_chainLevelPoints_eq_flowTransition_of_entrance hΦ hcrit he hlv 0 e₀ hi
  -- The level is regular at `z₀`, and the reverse transition to the section `hEnt` undoes the
  -- transition to the level on the points of the section near `e₀`.
  have hz₀ : z₀ ∉ criticalPoints 𝓘(ℝ, E) f := fun hz ↦ hlv _ hz hi.symm
  have hfC : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 f z₀ := (hf.of_le one_le_two).contMDiffAt
  have hback := (eventually_flowTransition_neg_mgradient g hf (h₁ := hEnt) (h₂ := f) rfl hℓ hv
    hfC (deriv_self_comp_negGradientFlow_ne_zero g hf hz₀)).2.2.1
  -- The transition to the level is continuous at `e₀`, with value `z₀` there, so it carries a
  -- neighbourhood of `e₀` into the source of the extended chart at `z₀`.
  have hsrc : (letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      ⟨g.toRiemannianMetric⟩
      flowTransition (-mgradient 𝓘(ℝ, E) f) f (-t₀) e₀ ⁻¹' (extChartAt 𝓘(ℝ, E) z₀).source) ∈
      𝓝 e₀ := by
    let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    have hv' : CMDiff 1 (fun y ↦ (⟨y, (-mgradient 𝓘(ℝ, E) f) y⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
      contMDiff_neg_mgradient_one hf
    have hR : ContinuousAt (flowTransition (-mgradient 𝓘(ℝ, E) f) f (-t₀) e₀) e₀ :=
      continuousAt_flowTransition hv'
        ((isCompleteVectorField_of_compactSpace hv').mem_flowDomain (-t₀) e₀)
    have hRz : flowTransition (-mgradient 𝓘(ℝ, E) f) f (-t₀) e₀ e₀ = z₀ :=
      flowTransition_neg_mgradient_self_of_negGradientFlow_eq g hf f rfl
    exact hR.preimage_mem_nhds (hRz ▸ extChartAt_source_mem_nhds _)
  have hpq₀ : p q₀ = e₀ := hq₀
  filter_upwards [hp.continuousAt.preimage_mem_nhds
    (by rw [hpq₀]; exact inter_mem hU (inter_mem hsrc hback))]
    with q ⟨hqU, hqs, hqb⟩
  obtain ⟨hfR, hRq⟩ := hUR q hqU
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hent : p q = flowTransition (-mgradient 𝓘(ℝ, E) f) hEnt t₀ z₀
      (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
        (f (cond bs (D.c 1) xs)) i) := by
    rw [hRq]
    have hb := (hqb ((hpS q).trans hℓ0.symm)).symm
    rwa [neg_neg] at hb
  refine ⟨hent, ?_⟩
  have hsrc' : D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
      (f (cond bs (D.c 1) xs)) i ∈ (extChartAt 𝓘(ℝ, E) z₀).source := by
    rw [hRq]
    exact hqs
  rw [NegGradientBoxChart.firstLevelNormalCoord_def]
  simp only [(extChartAt 𝓘(ℝ, E) z₀).left_inv hsrc']
  rw [← hent, hfR, sub_self]

/-- **The entrance point of the chains of the ends into box `0`, and the normal coordinates of a
level before it, for small box parameters.** Let `ht`, `D`, `S₀`, `e`, `lv i`,
`e₀ = (D.B 0).read (y₀, 0)`, `hEnt₀`, `t₀` and `z₀ = φ (-t₀) e₀` be as in
`BoxChainData.IsGluingTower.eventually_firstLevelNormalCoord_chainLevelPoints_eq`, and let
`q₀ = (0, w₀)` be a point of the cube of `e` with box parameters `0` whose chain enters box `0`
at `e₀`.

Then there are `a₁ > 0` and a neighbourhood `N` of `w₀` such that for every point `q = (τ, w')`
of the cube of `e` with `τ ∈ [0, a₁] ^ k` and `w' ∈ N`, with `R` the point of `e q` on the level
`lv i` and `p` its entrance point into box `0`, `p = flowTransition (-∇f) hEnt₀ t₀ z₀ R`, and the
normal coordinates `(D.B 0).firstLevelNormalCoord hEnt₀ t₀ z₀ (lv i)` at the point of `R` in the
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
    (hlv : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i) {y₀ : (D.B 0).stable}
    {ℓ₀ : (D.B 0).stable →L[ℝ] ℝ}
    (hℓ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (fun y ↦ ℓ₀ ((D.B 0).readStable y - y₀))
      ((D.B 0).read (y₀, 0)))
    (hv : deriv (fun s ↦ ℓ₀ ((D.B 0).readStable
      (negGradientFlow g hf s ((D.B 0).read (y₀, 0))) - y₀)) 0 ≠ 0)
    (hS₀ℓ : ∀ y ∈ S₀, ℓ₀ (y - y₀) = 0)
    {t₀ : ℝ} (hi : lv i = f (negGradientFlow g hf (-t₀) ((D.B 0).read (y₀, 0))))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀τ : (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).1 = 0)
    (hq₀ : ((e q₀ : Chains M (n + 1)).2.2 0).1 = (D.B 0).read (y₀, 0)) :
    ∃ a₁ > 0, ∃ N ∈ 𝓝 (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2,
      ∀ q : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _),
        (∀ l, (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₁) →
        (q : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N →
      letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ((e q : Chains M (n + 1)).2.2 0).1 = flowTransition (-mgradient 𝓘(ℝ, E) f)
          (fun y ↦ ℓ₀ ((D.B 0).readStable y - y₀))
          t₀ (negGradientFlow g hf (-t₀) ((D.B 0).read (y₀, 0)))
          (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
            (f (cond bs (D.c 1) xs)) i) ∧
      (D.B 0).firstLevelNormalCoord (fun y ↦ ℓ₀ ((D.B 0).readStable y - y₀)) t₀
          (negGradientFlow g hf (-t₀) ((D.B 0).read (y₀, 0))) (lv i)
          (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-t₀) ((D.B 0).read (y₀, 0)))
            (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) i)) =
        ((D.B 0).readUnstable ((e q : Chains M (n + 1)).2.2 0).1, 0) :=
  (ht.eventually_firstLevelNormalCoord_chainLevelPoints_eq hΦ hcrit he hec hlv hℓ hv hS₀ℓ hi
    hq₀).exists_forall_le_of_nhds_subtype (fun _ hq l ↦ (hq.1 l (mem_univ l)).1) hq₀τ

end IsGluingTower

end BoxChainData

end SymplecticGeometry

end
