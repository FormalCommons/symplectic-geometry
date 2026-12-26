/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelPoint
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelNormal.End
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Field
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelTransition

/-!
# The gluing through several boxes: the normal coordinates after the last box at a minimum end

Let `φ = SymplecticGeometry.negGradientFlow g hf` be the negative gradient flow of `f`, let `ht`
be a tower of charts through `n + 1` boxes (`SymplecticGeometry.BoxChainData.IsGluingTower`), and
let `e` be a continuous chart of the chains of the ends over it
(`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart`) whose end `ye` is not a box
(`be = false`), so that every chain of `e` leaves the last box `n` at a point whose unstable
coordinate lies in the set `K` of the chart. Let `o₀ = (D.B n).read (0, z₀)` be a point of the
unstable factor of box `n`, and let the slice `{y | ι ((D.B n).readUnstable y - z₀) ∈ H}`, with
`ι = (D.B n).unstableEquivKer`, contain the points read in `K` and be the zero level of a section
`hEx = ℓ (ι ((D.B n).readUnstable · - z₀))` that is `C¹` at `o₀` and transverse to the flow
there, as
`SymplecticGeometry.NegGradientBoxChart.exists_continuousLinearMap_readUnstable_sub_section`
provides. Let `z₁ = φ t₁ o₀` lie on a regular level `lv i` between the values of `f` at the ends.

For `q` near a point `q₀` whose chain leaves box `n` at `o₀`, with `R` the point of `e q` on the
level `lv i` (`SymplecticGeometry.BoxChainData.chainLevelPoints`) and `p` its exit point from box
`n`, this file shows that `p = flowTransition (-∇f) hEx (-t₁) z₁ R`, and so that the normal
coordinates `SymplecticGeometry.NegGradientBoxChart.lastLevelNormalCoord` of the level at `z₁`,
read at the chart image of `R`, are the stable coordinate of `p` in box `n` and `0`.

By
`SymplecticGeometry.BoxChainData.IsGluingTower.exists_chainLevelPoints_eq_flowTransition_of_exit`,
`R` lies on the level and is the transition `flowTransition (-∇f) f t₁ o₀ p` once `p` is near
`o₀`. As `hEx p = 0 = hEx o₀`, the reverse transition to the section gives back `p`
(`SymplecticGeometry.eventually_flowTransition_neg_mgradient`). The transition to the level is
continuous at `o₀` (`TauCeti.continuousAt_flowTransition`), with value `z₁` there, so `R` lies in
the source of the extended chart at `z₁`. The second theorem passes from a neighbourhood of `q₀`
to a product of small box parameters and a neighbourhood of the other parameters, as
`SymplecticGeometry.BoxChainData.IsGluingTower.exists_forall_levelNormalCoord_chainLevelPoints_eq`
does at the interior breaks; `Filter.Eventually.exists_forall_le_of_nhds_subtype` states that
step.

## Main results

* `Filter.Eventually.exists_forall_le_of_nhds_subtype`: a property of the points of a set of
  pairs `(τ, w)` with `τ ≥ 0`, true near a point `(0, w₀)`, holds for `τ ≤ a₁` and `w` in a
  neighbourhood of `w₀`, for some `a₁ > 0`.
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

/-- **Small box parameters and nearby other parameters.** Let `T` be a set of pairs `(τ, w)`,
with `τ` in `ι → ℝ` for a finite type `ι`, and every `τ l ≥ 0` on `T`. If a property holds for
the points of `T` near a point `q₀` of `T` with `τ = 0`, then there are `a₁ > 0` and a
neighbourhood `N` of the second entry of `q₀` such that it holds for every point `(τ, w)` of `T`
with every `τ l ≤ a₁` and `w ∈ N`. -/
theorem Filter.Eventually.exists_forall_le_of_nhds_subtype {ι Z : Type*} [Finite ι]
    [TopologicalSpace Z] {T : Set ((ι → ℝ) × Z)} (hT : ∀ q ∈ T, ∀ l, 0 ≤ q.1 l) {q₀ : T}
    (hq₀ : (q₀ : (ι → ℝ) × Z).1 = 0) {p : T → Prop} (hp : ∀ᶠ q in 𝓝 q₀, p q) :
    ∃ a₁ > 0, ∃ N ∈ 𝓝 (q₀ : (ι → ℝ) × Z).2,
      ∀ q : T, (∀ l, (q : (ι → ℝ) × Z).1 l ≤ a₁) → (q : (ι → ℝ) × Z).2 ∈ N → p q := by
  have := Fintype.ofFinite ι
  obtain ⟨u, hu, hus⟩ := (mem_nhds_subtype _ q₀ _).1 hp
  rw [← Prod.mk.eta (p := (q₀ : (ι → ℝ) × Z)), hq₀] at hu
  obtain ⟨u₁, hu₁, N, hN, hu₁N⟩ := mem_nhds_prod_iff.1 hu
  obtain ⟨ε, hε, hεu₁⟩ := Metric.mem_nhds_iff.1 hu₁
  refine ⟨ε / 2, half_pos hε, N, hN, fun q hqτ hqN ↦ hus (hu₁N ⟨hεu₁ ?_, hqN⟩)⟩
  rw [mem_ball_zero_iff, pi_norm_lt_iff hε]
  intro l
  rw [Real.norm_of_nonneg (hT _ q.property l)]
  exact (hqτ l).trans_lt (half_lt_self hε)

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
  {T₀ : ℝ} {bs : Bool} {k : ℕ} {hk : n + 1 = bs.toNat + k + false.toNat} {a : ℝ}
  {K : Set (D.B n).unstable}

namespace IsGluingTower

/-- **The exit point of the chains of the ends from the last box, and the normal coordinates of
a level after it.** Let `ht`, `D`, `e`, `xs'`, `ye'` and the regular level `lv i` be as in
`BoxChainData.IsGluingTower.exists_chainLevelPoints_eq_flowTransition_of_exit`, with `be = false`
and `e` continuous. Let `o₀ = (D.B n).read (0, z₀)`, put `ι = (D.B n).unstableEquivKer` and
`hEx = ℓ (ι ((D.B n).readUnstable · - z₀))` for a continuous linear form `ℓ`, and assume that
* `hEx` vanishes exactly where `ι ((D.B n).readUnstable · - z₀)` lies in a subspace `H`;
* `hEx` vanishes at `o₀`, is `C¹` there, and its derivative along the orbit of `o₀` at time `0`
  is nonzero;
* `ι (v - z₀) ∈ H` for every `v ∈ K`.

Let `t₁` be a time with `lv i = f (φ t₁ o₀)`, put `z₁ = φ t₁ o₀`, and let `q₀` be a point at
which the chain `e q₀` leaves box `n` at `o₀`. Then for every `q` near `q₀`, with `R` the point
of `e q` on the level `lv i` (`BoxChainData.chainLevelPoints`) and `p` the exit point of `e q`
from box `n`:
* `p = flowTransition (-∇f) hEx (-t₁) z₁ R`;
* the normal coordinates `(D.B n).lastLevelNormalCoord hEx t₁ z₁ (lv i)` at the point of `R` in
  the extended chart at `z₁` are `((D.B n).readStable p, 0)`. -/
theorem eventually_lastLevelNormalCoord_chainLevelPoints_eq
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs false a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hec : Continuous e) {ι : Type*} {lv : ι → ℝ}
    {i : lv ⁻¹' Ioo (f (cond false (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    (hlv : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i) {z₀ : (D.B n).unstable}
    {H : Submodule ℝ (LinearMap.ker ((D.B n).P : E →ₗ[ℝ] E))}
    {ℓ : LinearMap.ker ((D.B n).P : E →ₗ[ℝ] E) →L[ℝ] ℝ}
    (hℓH : ∀ y, ℓ ((D.B n).unstableEquivKer ((D.B n).readUnstable y - z₀)) = 0 ↔
      (D.B n).unstableEquivKer ((D.B n).readUnstable y - z₀) ∈ H)
    (hℓ0 : ℓ ((D.B n).unstableEquivKer ((D.B n).readUnstable ((D.B n).read (0, z₀)) - z₀)) = 0)
    (hℓ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1
      (fun y ↦ ℓ ((D.B n).unstableEquivKer ((D.B n).readUnstable y - z₀))) ((D.B n).read (0, z₀)))
    (hv : deriv (fun s ↦ ℓ ((D.B n).unstableEquivKer
      ((D.B n).readUnstable (negGradientFlow g hf s ((D.B n).read (0, z₀))) - z₀))) 0 ≠ 0)
    (hKH : ∀ v ∈ K, (D.B n).unstableEquivKer (v - z₀) ∈ H)
    {t₁ : ℝ} (hi : lv i = f (negGradientFlow g hf t₁ ((D.B n).read (0, z₀))))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀ : ((e q₀ : Chains M (n + 1)).2.2 (Fin.last n)).2 = (D.B n).read (0, z₀)) :
    ∀ᶠ q in 𝓝 q₀,
      letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2 = flowTransition (-mgradient 𝓘(ℝ, E) f)
          (fun y ↦ ℓ ((D.B n).unstableEquivKer ((D.B n).readUnstable y - z₀)))
          (-t₁) (negGradientFlow g hf t₁ ((D.B n).read (0, z₀)))
          (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond false (D.c (n + 1)) ye))
            (f (cond bs (D.c 1) xs)) i) ∧
      (D.B n).lastLevelNormalCoord
          (fun y ↦ ℓ ((D.B n).unstableEquivKer ((D.B n).readUnstable y - z₀))) t₁
          (negGradientFlow g hf t₁ ((D.B n).read (0, z₀))) (lv i)
          (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf t₁ ((D.B n).read (0, z₀)))
            (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond false (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) i)) =
        ((D.B n).readStable ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2, 0) := by
  set o₀ := (D.B n).read (0, z₀)
  set hEx : M → ℝ := fun y ↦ ℓ ((D.B n).unstableEquivKer ((D.B n).readUnstable y - z₀))
  set z₁ := negGradientFlow g hf t₁ o₀
  -- The exit point from box `n` of `e q`, a continuous function of `q`.
  set p : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) → M :=
    fun q ↦ ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2
  have hp : Continuous p :=
    continuous_snd.comp ((continuous_apply _).comp
      (continuous_snd.comp (continuous_snd.comp (continuous_subtypeVal.comp hec))))
  obtain ⟨U, hU, hUR⟩ :=
    ht.exists_chainLevelPoints_eq_flowTransition_of_exit hΦ hcrit he hlv (Fin.last n) o₀ hi
  -- The level is regular at `z₁`, and the reverse transition to the section `hEx` undoes the
  -- transition to the level on the points of the section near `o₀`.
  have hz₁ : z₁ ∉ criticalPoints 𝓘(ℝ, E) f := fun hz ↦ hlv _ hz hi.symm
  have hfC : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 f z₁ := (hf.of_le one_le_two).contMDiffAt
  have hback := (eventually_flowTransition_neg_mgradient g hf (h₁ := hEx) (h₂ := f) rfl hℓ hv hfC
    (deriv_self_comp_negGradientFlow_ne_zero g hf hz₁)).2.2.1
  -- The transition to the level is continuous at `o₀`, with value `z₁` there, so it carries a
  -- neighbourhood of `o₀` into the source of the extended chart at `z₁`.
  have hsrc : (letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      ⟨g.toRiemannianMetric⟩
      flowTransition (-mgradient 𝓘(ℝ, E) f) f t₁ o₀ ⁻¹' (extChartAt 𝓘(ℝ, E) z₁).source) ∈
      𝓝 o₀ := by
    let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    have hv' : CMDiff 1 (fun y ↦ (⟨y, (-mgradient 𝓘(ℝ, E) f) y⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
      contMDiff_neg_mgradient_one hf
    have hR : ContinuousAt (flowTransition (-mgradient 𝓘(ℝ, E) f) f t₁ o₀) o₀ :=
      continuousAt_flowTransition hv'
        ((isCompleteVectorField_of_compactSpace hv').mem_flowDomain t₁ o₀)
    have hRz : flowTransition (-mgradient 𝓘(ℝ, E) f) f t₁ o₀ o₀ = z₁ :=
      flowTransition_neg_mgradient_self_of_negGradientFlow_eq g hf f rfl
    exact hR.preimage_mem_nhds (hRz ▸ extChartAt_source_mem_nhds _)
  have hpq₀ : p q₀ = o₀ := hq₀
  filter_upwards [hp.continuousAt.preimage_mem_nhds
    (by rw [hpq₀]; exact inter_mem hU (inter_mem hsrc hback))]
    with q ⟨hqU, hqs, hqb⟩
  obtain ⟨hfR, hRq⟩ := hUR q hqU
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- The exit point lies on the section, since its unstable coordinate lies in `K`.
  have hpK : hEx (p q) = hEx o₀ :=
    ((hℓH _).2 (hKH _ ((mem_brokenEndChains_iff _).1 (e q).property).2.2.2.2)).trans hℓ0.symm
  have hex : p q = flowTransition (-mgradient 𝓘(ℝ, E) f) hEx (-t₁) z₁
      (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond false (D.c (n + 1)) ye))
        (f (cond bs (D.c 1) xs)) i) := by
    rw [hRq]
    exact (hqb hpK).symm
  refine ⟨hex, ?_⟩
  have hsrc' : D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond false (D.c (n + 1)) ye))
      (f (cond bs (D.c 1) xs)) i ∈ (extChartAt 𝓘(ℝ, E) z₁).source := by
    rw [hRq]
    exact hqs
  rw [NegGradientBoxChart.lastLevelNormalCoord_def]
  simp only [(extChartAt 𝓘(ℝ, E) z₁).left_inv hsrc']
  rw [← hex, hfR, sub_self]

/-- **The exit point of the chains of the ends from the last box, and the normal coordinates of
a level after it, for small box parameters.** Let `ht`, `D`, `e`, `lv i`, `o₀ = (D.B n).read
(0, z₀)`, `hEx`, `t₁` and `z₁ = φ t₁ o₀` be as in
`BoxChainData.IsGluingTower.eventually_lastLevelNormalCoord_chainLevelPoints_eq`, and let
`q₀ = (0, w₀)` be a point of the cube of `e` with box parameters `0` whose chain leaves box `n`
at `o₀`.

Then there are `a₁ > 0` and a neighbourhood `N` of `w₀` such that for every point `q = (τ, w')`
of the cube of `e` with `τ ∈ [0, a₁] ^ k` and `w' ∈ N`, with `R` the point of `e q` on the level
`lv i` and `p` its exit point from box `n`, `p = flowTransition (-∇f) hEx (-t₁) z₁ R`, and the
normal coordinates `(D.B n).lastLevelNormalCoord hEx t₁ z₁ (lv i)` at the point of `R` in the
extended chart at `z₁` are `((D.B n).readStable p, 0)`. -/
theorem exists_forall_lastLevelNormalCoord_chainLevelPoints_eq
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs false a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hec : Continuous e) {ι : Type*} {lv : ι → ℝ}
    {i : lv ⁻¹' Ioo (f (cond false (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    (hlv : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i) {z₀ : (D.B n).unstable}
    {H : Submodule ℝ (LinearMap.ker ((D.B n).P : E →ₗ[ℝ] E))}
    {ℓ : LinearMap.ker ((D.B n).P : E →ₗ[ℝ] E) →L[ℝ] ℝ}
    (hℓH : ∀ y, ℓ ((D.B n).unstableEquivKer ((D.B n).readUnstable y - z₀)) = 0 ↔
      (D.B n).unstableEquivKer ((D.B n).readUnstable y - z₀) ∈ H)
    (hℓ0 : ℓ ((D.B n).unstableEquivKer ((D.B n).readUnstable ((D.B n).read (0, z₀)) - z₀)) = 0)
    (hℓ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1
      (fun y ↦ ℓ ((D.B n).unstableEquivKer ((D.B n).readUnstable y - z₀))) ((D.B n).read (0, z₀)))
    (hv : deriv (fun s ↦ ℓ ((D.B n).unstableEquivKer
      ((D.B n).readUnstable (negGradientFlow g hf s ((D.B n).read (0, z₀))) - z₀))) 0 ≠ 0)
    (hKH : ∀ v ∈ K, (D.B n).unstableEquivKer (v - z₀) ∈ H)
    {t₁ : ℝ} (hi : lv i = f (negGradientFlow g hf t₁ ((D.B n).read (0, z₀))))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀τ : (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).1 = 0)
    (hq₀ : ((e q₀ : Chains M (n + 1)).2.2 (Fin.last n)).2 = (D.B n).read (0, z₀)) :
    ∃ a₁ > 0, ∃ N ∈ 𝓝 (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2,
      ∀ q : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _),
        (∀ l, (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₁) →
        (q : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N →
      letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2 = flowTransition (-mgradient 𝓘(ℝ, E) f)
          (fun y ↦ ℓ ((D.B n).unstableEquivKer ((D.B n).readUnstable y - z₀)))
          (-t₁) (negGradientFlow g hf t₁ ((D.B n).read (0, z₀)))
          (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond false (D.c (n + 1)) ye))
            (f (cond bs (D.c 1) xs)) i) ∧
      (D.B n).lastLevelNormalCoord
          (fun y ↦ ℓ ((D.B n).unstableEquivKer ((D.B n).readUnstable y - z₀))) t₁
          (negGradientFlow g hf t₁ ((D.B n).read (0, z₀))) (lv i)
          (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf t₁ ((D.B n).read (0, z₀)))
            (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond false (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) i)) =
        ((D.B n).readStable ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2, 0) :=
  (ht.eventually_lastLevelNormalCoord_chainLevelPoints_eq hΦ hcrit he hec hlv hℓH hℓ0 hℓ hv hKH
    hi hq₀).exists_forall_le_of_nhds_subtype (fun _ hq l ↦ (hq.1 l (mem_univ l)).1) hq₀τ

end IsGluingTower

end BoxChainData

end SymplecticGeometry

end
