/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Orbit
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainChart

/-!
# The gluing through several boxes: the cut to fewer slices and the step at one box

The gluing through several boxes of `SymplecticGeometry.BoxChainData` is built by induction on
the number of boxes, by the step `SymplecticGeometry.BoxChainData.IsParamChart.exists_succ`. At
each box the induction keeps only a compact part of the slices that the step produces. This
file shows that the hypotheses that the induction carries restrict to a compact set `S₀ ⊆ S` of
slices. It then puts the step together with the choices that the induction makes at one box:
the radius of the new box after the slope bound, the transition time after the radius, the
cut of the slices to a complement of the direction of the flow, and the exit vector on the next
orbit, so that the output has the form of the input.

## Main results

* `SymplecticGeometry.BoxChainData.IsParamChart.mono`: a parametrization of chains by the cube
  `[0, a] ^ (k + 1) × S × closedBall 0 (r k)` restricts, for a compact `S₀ ⊆ S`, to one by
  `[0, a] ^ (k + 1) × S₀ × closedBall 0 (r k)` of the image of the positive part of that cube.
* `SymplecticGeometry.BoxChainData.HasChainExitGraphs.mono`: exit graphs along a
  parametrization over `S` are exit graphs along it over any `S₀ ⊆ S`.
* `SymplecticGeometry.BoxChainData.IsParamChart.exists_succ_of_brokenChain`: from a
  parametrization with exit graphs through the first `k + 1` boxes and an exit vector of box `k`
  on the broken trajectory, the same data through the first `k + 2` boxes, with the slices cut
  to a complement of the line of the velocity of the slice coordinate along the orbit, and with
  the slice coordinate and the reachability clause of `BoxChainData.IsParamChart.exists_succ`.

## References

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

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {D : BoxChainData g hf}
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}

/-- A parametrization `P` of chains through the first `k + 1` boxes by the cube
`[0, a] ^ (k + 1) × S × closedBall 0 (r k)` (`BoxChainData.IsParamChart`) restricts, for a
compact set `S₀ ⊆ S`, to a parametrization by `[0, a] ^ (k + 1) × S₀ × closedBall 0 (r k)` of
the image under `P` of the positive part `(0, a] ^ (k + 1) × S₀ × closedBall 0 (r k)`. -/
theorem IsParamChart.mono {Y : Type*} [TopologicalSpace Y] {k : ℕ} {a : ℝ}
    {S : Set Y} {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    (hP : D.IsParamChart Γ k a S G P) {S₀ : Set Y} (hS₀ : IsCompact S₀) (hS : S₀ ⊆ S) :
    D.IsParamChart Γ k a S₀
      (P '' ((univ.pi fun _ ↦ Ioc 0 a) ×ˢ (S₀ ×ˢ closedBall 0 (D.r k)))) P := by
  have hK : (univ.pi fun _ : Fin (k + 1) ↦ Icc 0 a) ×ˢ (S₀ ×ˢ closedBall 0 (D.r k)) ⊆
      (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall (0 : (D.B k).unstable) (D.r k)) :=
    prod_mono subset_rfl (prod_mono hS subset_rfl)
  exact
    { isCompact := hS₀
      pos := hP.pos
      continuousOn := hP.continuousOn.mono hK
      injOn := hP.injOn.mono hK
      mem_paramChains := fun q hq ↦ hP.mem_paramChains q (hK hq)
      snd_fst := fun q hq ↦ hP.snd_fst q (hK hq)
      image_eq := rfl
      eq_zero_iff := fun τ hτ y hy ↦ hP.eq_zero_iff τ hτ y (hS hy) }

/-- Exit graphs along a parametrization of chains over the set of slices `S`
(`BoxChainData.HasChainExitGraphs`) are exit graphs along it over any `S₀ ⊆ S`, with the same
compact set, member maps, discs, graphs and bound. -/
theorem HasChainExitGraphs.mono {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {k : ℕ} {a : ℝ} {S : Set Y} {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    {A : Set X} {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀) {S₀ : Set Y} (hS : S₀ ⊆ S) :
    D.HasChainExitGraphs k a S₀ P A m μ γ h T₀ where
  isCompact := hE.isCompact
  nonneg := hE.nonneg
  isBoxExitGraphs := hE.isBoxExitGraphs
  continuousOn := hE.continuousOn.mono (prod_mono subset_rfl hS)
  mapsTo := hE.mapsTo.mono_left (prod_mono subset_rfl hS)
  read_exit := fun τ hτ y hy ↦ hE.read_exit τ hτ y (hS hy)
  apply_eq := fun τ hτ y hy ↦ hE.apply_eq τ hτ y (hS hy)

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The point `B.q.symm v` of an exit vector `z` of box `k` (`v` its image in the kernel of `P`)
is not the critical point `c (k + 2)` at which the next box sits, when the two critical points
differ: it lies in the unstable set of `c (k + 1)`, and if it were `c (k + 2)`, a rest point,
then `c (k + 2)` would be `c (k + 1)`. -/
private theorem symm_unstableEquivKer_ne {k : ℕ} {ρ : ℝ}
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      ((D.B k).q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (k + 1)) ↔
        (D.B k).P w = 0))
    (hcc : D.c (k + 1) ≠ D.c (k + 1 + 1))
    {z : (D.B k).unstable} (hzρ : ‖((D.B k).unstableEquivKer z : E)‖ < ρ)
    (hz : Tendsto (fun t ↦ negGradientFlow g hf t ((D.B k).q.symm ((D.B k).unstableEquivKer z)))
      atTop (𝓝 (D.c (k + 1 + 1)))) :
    (D.B k).q.symm ((D.B k).unstableEquivKer z) ≠ D.c (k + 1 + 1) := by
  intro h
  have hu := (hU _ (mem_closedBall_zero_iff.2 hzρ.le)).2 ((D.B k).unstableEquivKer z).property
  have hfix := Flow.fixed_of_mem_stableSet (Flow.mem_stableSet.2 hz)
  rw [h] at hu
  exact hcc (Flow.eq_of_mem_unstableSet hfix hu).symm

/-- **The step of the gluing through several boxes at one box.** Let `P` parametrize chains
through the first `k + 1` boxes (`BoxChainData.IsParamChart`) with exit graphs along it
(`BoxChainData.HasChainExitGraphs`), and let `z` be an exit vector of box `k` on the orbit from
`c (k + 1)` to `c (k + 2)` of the broken trajectory, with the bounds `hzδ`, `hzρ` and the limit
`hz` of `BoxChainData.IsParamChart.exists_succ`. Assume the Morse data of that theorem, that
`c (k + 1) ≠ c (k + 2)`, that box `k + 1` reads its box and has its axes in the stable and
unstable sets of `c (k + 2)` at the radius `r (k + 1) > 0`, and that it has, for every slope
bound `σ > 0`, constants with slope bound `S₁ ≥ σ` for which the flow `Φ (k + 1)` is a
continuous box semiflow with the box estimates on every small enough box, in the form of
`exists_flowBoxEstimates_comp_negGradientFlow_comp_symm`. Let `x` be a point of the next orbit,
from `c (k + 2)` to `c (k + 3)`, and `ρ₁ > 0` a radius on which the chart of box `k + 1` reads
its unstable set in the kernel of its projection.

Write `x₀` for the point of the exit vector `z`. Then there are an entrance radius
`ρ₂ ∈ (0, r']`, a radius `r' ∈ (0, r (k + 1)]` and a transition time `T` of box `k + 1` such
that the entrance point `φ T x₀` is read by the chart of box `k + 1` in the range of its
projection, as the vector `z₀`, and, for the tangent space `V` that `T` gives
(`NegGradientBoxChart.transportedTangent`) and the slice space `W = V.comap inl`, there are a
complement `C` of `W` and the slice coordinate `pr`, the projection of `w - z₀` onto `W` along
`C`; a complement `H` in `W` of the line spanned by the velocity at time `0` of `pr` along the
orbit through `φ T x₀`; and `δ₁' > 0`, `τ₁ > 0`, `a' ∈ (0, a]`, `T₁` with `a' ≤ e ^ (-T₁)`,
discs `Γ'`, exit graphs `h₁`, a map `P'` and `ε' > 0` such that, for
`D' = D.updateBox (k + 1) ρ₂ r' T`, the discs `Γ₁ = Γ` updated at `k + 1` by
`D'.succDisc μ Γ' pr` and the compact set `S' = S × (closedBall 0 δ₁' ∩ H)` of parameters:
* `P'` parametrizes along `Γ₁` the image of the positive part of its cube over `S'`;
* it has the exit graphs `h₁` of box `k + 1` along it over `S'`, with the member maps of
  `BoxChainData.IsParamChart.exists_succ`;
* at `τ' = 0`, for `y ∈ S` and every `v'`, the chain `P' (0, (y, 0), v')` has the first point and
  the first `k + 1` pieces of the broken chain `P (0, y, z)`;
* every chain of `D'` along `Γ₁` with box parameters `τ' ∈ [0, a'] ^ (k + 2)` that continues a
  chain `P (Fin.init τ', y, v)` with `y ∈ S` and `‖v - z‖ ≤ ε'` is `P' (τ', (y, s), v')` for some
  `s ∈ W` with `‖s‖ ≤ δ₁'` and `‖v'‖ ≤ r'`, as in `BoxChainData.IsParamChart.exists_succ`;
* there is an exit vector `z'` of box `k + 1` on the next orbit, with `‖z'‖ < D'.r (k + 1)`,
  with its image in the kernel of the projection of norm less than `ρ₁`, and with the orbit
  through its point tending to `c (k + 3)`.

So the output has the form of the input at box `k + 1`, and the step can be iterated. -/
theorem IsParamChart.exists_succ_of_brokenChain (hMS : IsMorseSmaleGradient g f) {k : ℕ}
    (hc : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (D.c (k + 1)) = 0)
    (hc' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (D.c (k + 1 + 1)) = 0)
    (hnd' : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c (k + 1 + 1)))
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f (D.c (k + 1 + 1)))
    (hind' : manifoldMorseIndex 𝓘(ℝ, E) f (D.c (k + 1 + 1)) < Module.finrank ℝ E) {ρ ρ' : ℝ}
    (hρ' : 0 < ρ')
    (hρq : closedBall (0 : E) ρ ⊆ (D.B k).q.target)
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      ((D.B k).q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (k + 1)) ↔
        (D.B k).P w = 0))
    (hρq' : closedBall (0 : E) ρ' ⊆ (D.B (k + 1)).q.target)
    (hS' : ∀ w ∈ closedBall (0 : E) ρ',
      ((D.B (k + 1)).q.symm w ∈ Flow.stableSet (negGradientFlow g hf) (D.c (k + 1 + 1)) ↔
        w ∈ range (D.B (k + 1)).P))
    (hcc : D.c (k + 1) ≠ D.c (k + 1 + 1))
    {z : (D.B k).unstable} (hzδ : ‖z‖ < D.r k) (hzρ : ‖((D.B k).unstableEquivKer z : E)‖ < ρ)
    (hz : Tendsto (fun t ↦ negGradientFlow g hf t ((D.B k).q.symm ((D.B k).unstableEquivKer z)))
      atTop (𝓝 (D.c (k + 1 + 1))))
    (hΦ : D.ReadsFlow)
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    (hr₁ : 0 < D.r (k + 1))
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) (D.r (k + 1)) ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1))) (D.B (k + 1)).q.target)
    (hSs : ∀ y : (D.B (k + 1)).stable, ‖y‖ ≤ D.r (k + 1) →
      (D.B (k + 1)).read (y, 0) ∈ (negGradientFlow g hf).stableSet (D.c (k + 1 + 1)))
    (hUu : ∀ y : (D.B (k + 1)).unstable, ‖y‖ ≤ D.r (k + 1) →
      (D.B (k + 1)).read (0, y) ∈ (negGradientFlow g hf).unstableSet (D.c (k + 1 + 1)))
    (hest : ∀ σ : ℝ≥0, 0 < σ → ∃ (κ θ ε S₁ : ℝ≥0)
      (L : (D.B (k + 1)).unstable ≃L[ℝ] (D.B (k + 1)).unstable),
      κ < 1 ∧ 1 < θ ∧ σ ≤ S₁ ∧
      θ + ε * (1 + S₁) ≤
        ‖(L.symm : (D.B (k + 1)).unstable →L[ℝ] (D.B (k + 1)).unstable)‖₊⁻¹ ∧
      κ * S₁ + ε ≤ θ * S₁ ∧
      ∀ᶠ δ in 𝓝[>] 0, IsBoxSemiflow (D.Φ (k + 1)) δ ∧
        ContinuousOn
          (fun q : ℝ × ((D.B (k + 1)).stable × (D.B (k + 1)).unstable) ↦ D.Φ (k + 1) q.1 q.2)
          (Icc 0 1 ×ˢ (closedBall (0 : (D.B (k + 1)).stable) δ ×ˢ
            closedBall (0 : (D.B (k + 1)).unstable) δ)) ∧
        FlowBoxEstimates (D.Φ (k + 1)) δ S₁ ∧ SlabBoxEstimates (D.Φ (k + 1) 1) δ κ ε L)
    {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁)
    (hU₁ : ∀ w ∈ closedBall (0 : E) ρ₁,
      (D.B (k + 1)).q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (k + 1 + 1)) →
        (D.B (k + 1)).P w = 0)
    {x : M} (hx : x ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (k + 1 + 1)))
    (hx' : Tendsto (fun t ↦ negGradientFlow g hf t x) atTop (𝓝 (D.c (k + 1 + 1 + 1))))
    {Y : Type*} [TopologicalSpace Y] {a : ℝ} {S : Set Y} {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    (hP : D.IsParamChart Γ k a S G P) {X : Type*} [TopologicalSpace X] {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀) :
    ∃ ρ₂ r' T : ℝ, ∃ C : Submodule ℝ (LinearMap.range ((D.B (k + 1)).P : E →ₗ[ℝ] E)),
    ∃ hC : IsCompl (((D.B k).transportedTangent (D.B (k + 1)) T
        ((D.B k).unstableEquivKer z)).comap (LinearMap.inl ℝ _ _)) C,
    ∃ pr : (D.B (k + 1)).stable → (((D.B k).transportedTangent (D.B (k + 1)) T
        ((D.B k).unstableEquivKer z)).comap (LinearMap.inl ℝ _ _)),
    (∃ hPT : (D.B (k + 1)).q (negGradientFlow g hf T
        ((D.B k).q.symm ((D.B k).unstableEquivKer z))) ∈ range (D.B (k + 1)).P,
      ∀ w, pr w = Submodule.projectionOnto _ C hC
        ((D.B (k + 1)).stableEquivRange w - ⟨_, hPT⟩)) ∧
    ∃ H : Submodule ℝ (((D.B k).transportedTangent (D.B (k + 1)) T
        ((D.B k).unstableEquivKer z)).comap (LinearMap.inl ℝ _ _)),
      IsCompl (ℝ ∙ deriv (fun t ↦ pr ((D.B (k + 1)).readStable (negGradientFlow g hf t
        (negGradientFlow g hf T ((D.B k).q.symm ((D.B k).unstableEquivKer z)))))) 0) H ∧
    ∃ δ₁' > (0 : ℝ), ∃ τ₁ > (0 : ℝ), ∃ a' ∈ Ioc 0 a, ∃ T₁ : ℝ,
    ∃ Γ' : ℝ → X → (((D.B k).transportedTangent (D.B (k + 1)) T
        ((D.B k).unstableEquivKer z)).comap (LinearMap.inl ℝ _ _)) → (D.B (k + 1)).unstable →
      (D.B (k + 1)).stable,
    ∃ h₁ : ℝ × X × (((D.B k).transportedTangent (D.B (k + 1)) T
        ((D.B k).unstableEquivKer z)).comap (LinearMap.inl ℝ _ _)) → ℝ → (D.B (k + 1)).unstable →
      (D.B (k + 1)).stable,
    ∃ P' : (Fin (k + 2) → ℝ) × (Y × (((D.B k).transportedTangent (D.B (k + 1)) T
        ((D.B k).unstableEquivKer z)).comap (LinearMap.inl ℝ _ _))) ×
      (D.B (k + 1)).unstable → Chains M (k + 2),
    ∃ ε' > (0 : ℝ),
      ρ₂ ∈ Ioc 0 r' ∧ 0 < r' ∧ r' ≤ D.r (k + 1) ∧ a' ≤ Real.exp (-T₁) ∧
      (D.updateBox (k + 1) ρ₂ r' T).IsParamChart
        (Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr)) (k + 1)
        a' (S ×ˢ (closedBall 0 δ₁' ∩ H))
        (P' '' ((univ.pi fun _ ↦ Ioc 0 a') ×ˢ ((S ×ˢ (closedBall 0 δ₁' ∩ H)) ×ˢ
          closedBall 0 ((D.updateBox (k + 1) ρ₂ r' T).r (k + 1))))) P' ∧
      (D.updateBox (k + 1) ρ₂ r' T).HasChainExitGraphs
        (k + 1) a' (S ×ˢ (closedBall 0 δ₁' ∩ H)) P' (Icc 0 τ₁ ×ˢ A ×ˢ closedBall 0 δ₁')
        (fun q ↦ (q.1 (Fin.last k).castSucc, m (Fin.init q.1, q.2.1), q.2.2))
        (fun x ↦ (x.2.1 (Fin.last k).castSucc, μ (x.1, Fin.init x.2.1, Fin.init x.2.2),
          pr ((D.B (k + 1)).readStable (x.2.2 (Fin.last (k + 1))).1)))
        (fun q ↦ Γ' q.1 q.2.1 q.2.2) h₁ T₁ ∧
      (∀ y ∈ S, ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) r',
        (P' (0, (y, 0), v')).1 = (P (0, y, z)).1 ∧
          Fin.init (P' (0, (y, 0), v')).2.2 = (P (0, y, z)).2.2) ∧
      (∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ y ∈ S, ∀ v ∈ closedBall z ε',
        ∀ x' ∈ (D.updateBox (k + 1) ρ₂ r' T).paramChains
          (Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr))
          (Icc 0 a') (k + 2),
        x'.2.1 = τ' → P (Fin.init τ', y, v) = (x'.1, Fin.init τ', Fin.init x'.2.2) →
        ∃ s ∈ closedBall (0 : (((D.B k).transportedTangent (D.B (k + 1)) T
            ((D.B k).unstableEquivKer z)).comap (LinearMap.inl ℝ _ _))) δ₁',
          ∃ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) r', x' = P' (τ', (y, s), v')) ∧
      ∃ z' : (D.B (k + 1)).unstable, ‖z'‖ < (D.updateBox (k + 1) ρ₂ r' T).r (k + 1) ∧
        ‖((D.B (k + 1)).unstableEquivKer z' : E)‖ < ρ₁ ∧
        Tendsto (fun t ↦ negGradientFlow g hf t
          ((D.B (k + 1)).q.symm ((D.B (k + 1)).unstableEquivKer z'))) atTop
          (𝓝 (D.c (k + 1 + 1 + 1))) := by
  set x₀ := (D.B k).q.symm ((D.B k).unstableEquivKer z)
  -- The slope `L'` and the time `T₂`, from the step with the slope chosen first.
  obtain ⟨L', T₂, -, Hs⟩ := IsParamChart.exists_succ D hMS hc hc' hnd' hind hind' hρ' hρq hU hρq'
    hS' hzδ hzρ hz hΦ hread hP hE
  -- The constants of box `k + 1` for a slope bound above `L'`, and then the radius `r'`, small
  -- enough for the box estimates at that slope.
  obtain ⟨κ, θ, ε, S₁, L, hκ, hθ, hσ, hθS, hS, hev⟩ := hest (L' + 1) (by positivity)
  obtain ⟨r', ⟨hΦ', hΦc', hΦs, hΦ₁⟩, hr'⟩ :=
    (hev.and (Ioc_mem_nhdsGT hr₁)).exists
  have hLS : L' ≤ S₁ := le_self_add.trans hσ
  -- The time `T`, at which the entrance vector lies in the ball of radius `r'`.
  obtain ⟨T, hT, hPT, hR⟩ := ((eventually_ge_atTop T₂).and
    ((D.B (k + 1)).eventually_stableEquivRange_symm_mem_ball_diff hρ' (fun w hw ↦ (hS' w hw).1)
      hz (symm_unstableEquivKer_ne hU hcc hzρ hz) hr'.1)).exists
  -- The step of `exists_succ` at `T`, with the complement `C` and the slice coordinate `pr`.
  obtain ⟨hsrc, hlt, -, Hs⟩ := Hs T hT
  have hTz : negGradientFlow g hf T x₀ =
      (D.B (k + 1)).q.symm ((D.B (k + 1)).q (negGradientFlow g hf T x₀)) :=
    ((D.B (k + 1)).q.left_inv hsrc).symm
  obtain ⟨C, hC, pr, hpr, Hs⟩ := Hs hlt hPT hTz rfl
  obtain ⟨δ₁', hδ₁', δ₂', hδ₂', Hs⟩ := Hs r' hr'.2
    (hread'.mono (prod_mono (closedBall_subset_closedBall hr'.2)
      (closedBall_subset_closedBall hr'.2)) subset_rfl) hΦ' hΦc'
    (fun y hy ↦ hSs y (hy.trans hr'.2)) (fun y hy ↦ hUu y (hy.trans hr'.2)) hR
  -- The entrance radius `ρ₂`.
  set ρ₂ := min δ₂' r'
  obtain ⟨τ₁, hτ₁, a', ha', T₁, Γ', h₁, P', ε', hε', haT₁, hP', hE', hbroken, hreach⟩ :=
    Hs ρ₂ ⟨lt_min hδ₂' hr'.1, le_rfl⟩ hLS hΦs hΦ₁ hκ hθ hθS hS
  -- The complement `H` of the line of the velocity of the slice coordinate; the cut to `H` is
  -- by `IsParamChart.mono` and `HasChainExitGraphs.mono`.
  obtain ⟨H, hH⟩ := Submodule.exists_isCompl (ℝ ∙ deriv (fun t ↦ pr ((D.B (k + 1)).readStable
    (negGradientFlow g hf t (negGradientFlow g hf T x₀)))) 0)
  -- The exit vector of box `k + 1` on the next orbit.
  obtain ⟨z', hz'r, hz'ρ, hz'⟩ :=
    (D.B (k + 1)).exists_unstableEquivKer_tendsto_negGradientFlow hρ₁ hU₁ hx hx' hr'.1
  refine ⟨ρ₂, r', T, C, hC, pr, ⟨hPT, hpr⟩, H, hH, δ₁', hδ₁', τ₁, hτ₁, a', ha', T₁, Γ', h₁, P',
    ε', hε', ⟨lt_min hδ₂' hr'.1, min_le_right _ _⟩, hr'.1, hr'.2, haT₁,
    hP'.mono (hP.isCompact.prod ((isCompact_closedBall _ _).inter_right
      H.isClosed_of_finiteDimensional)) (prod_mono subset_rfl inter_subset_left),
    hE'.mono (prod_mono subset_rfl inter_subset_left), hbroken, hreach, z', ?_, hz'ρ, hz'⟩
  rwa [D.r_updateBox_self]

end BoxChainData

end SymplecticGeometry

end
