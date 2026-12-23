/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Orbit
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainBase

/-!
# The gluing through several boxes: the step at one box and the induction over the boxes

The gluing through several boxes of `SymplecticGeometry.BoxChainData` is built by induction on
the number of boxes, by the step `SymplecticGeometry.BoxChainData.IsParamChart.exists_succ`. At
each box the induction keeps only a compact part of the slices that the step produces. This
file shows that the hypotheses that the induction carries restrict to a compact set `S₀ ⊆ S` of
slices. It then puts the step together with the choices that the induction makes at one box:
the radius of the new box after the slope bound, the transition time after the radius, the
cut of the slices to a complement of the direction of the flow. Last, it iterates the step from
the chart at box `0` of `SymplecticGeometry.BoxChainData.exists_isParamChart_zero`, choosing at
each box the exit vector on the next orbit of the broken trajectory inside the radius just chosen.
The maps that it builds have their first pieces determined by the entrance point of their last
piece, and independent of its exit when the last box parameter vanishes: at box `0` by
`SymplecticGeometry.BoxChainData.isDeterminedByLastEntrance_zero` and
`SymplecticGeometry.BoxChainData.isIndependentOfExitAtBrokenLast_zero`, and at each later box
by the step.

## Main results

* `SymplecticGeometry.BoxChainData.IsParamChart.mono`: a parametrization of chains by the cube
  `[0, a] ^ (k + 1) × S × closedBall 0 (r k)` restricts, for a compact `S₀ ⊆ S`, to one by
  `[0, a] ^ (k + 1) × S₀ × closedBall 0 (r k)` of the image of the positive part of that cube.
* `SymplecticGeometry.BoxChainData.HasChainExitGraphs.mono`: exit graphs along a
  parametrization over `S` are exit graphs along it over any `S₀ ⊆ S`.
* `SymplecticGeometry.BoxChainData.IsParamChart.exists_succ_of_brokenChain`: from a
  parametrization with exit graphs through the first `k + 1` boxes and an exit vector of box `k`
  on the broken trajectory, the same through the first `k + 2` boxes, with the slices cut
  to a complement of the line of the velocity of the slice coordinate along the orbit, and with
  the slice coordinate, the exit coordinate of the new discs and the reachability clause of
  `BoxChainData.IsParamChart.exists_succ`.
* `SymplecticGeometry.BoxChainData.exists_isParamChart_of_brokenChain`: for every `n`, a
  parametrization with exit graphs of chains through the first `n + 1` boxes, for the data with
  the radii and transition times of the boxes `1, …, n` changed, whose chains at the parameter
  `τ = 0` are broken along the given trajectory.
* `SymplecticGeometry.BoxChainData.HasChainExitGraphs.snd_last_zero`: along exit graphs, the
  chain at the parameter `τ = 0` leaves the last box at the point read from `(0, v)`.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

universe u

open Bundle Filter Metric Set Topology TauCeti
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

/-- Along a parametrization of chains with exit graphs (`BoxChainData.HasChainExitGraphs`), the
chain `P (0, y, v)` at the parameter `τ = 0` leaves box `k` at the point read from `(0, v)`: the
exit graphs vanish at `τ = 0`. -/
theorem HasChainExitGraphs.snd_last_zero {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {k : ℕ} {a : ℝ} {S : Set Y} {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    {A : Set X} {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀) (ha : 0 ≤ a) {y : Y} (hy : y ∈ S)
    {v : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k)) :
    ((P (0, y, v)).2.2 (Fin.last k)).2 = (D.B k).read (0, v) := by
  have h0 : (0 : Fin (k + 1) → ℝ) ∈ univ.pi fun _ ↦ Icc 0 a := fun _ _ ↦ ⟨le_rfl, ha⟩
  rw [hE.read_exit 0 h0 y hy v hv, Pi.zero_apply,
    hE.isBoxExitGraphs.apply_zero (hE.mapsTo ⟨h0, hy⟩) hv]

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
`exists_flowBoxEstimates_comp_negGradientFlow_comp_symm`.

Write `x₀` for the point of the exit vector `z`. Then there are an entrance radius
`ρ₂ ∈ (0, r']`, a radius `r' ∈ (0, r (k + 1)]` and a transition time `T` of box `k + 1` such
that the entrance point `φ T x₀` is read by the chart of box `k + 1` in the range of its
projection, as the vector `z₀`, and, for the tangent space `V` that `T` gives
(`NegGradientBoxChart.transportedTangent`) and the slice space `W = V.comap inl`, there are a
complement `C` of `W` and the slice coordinate `pr`, the projection of `w - z₀` onto `W` along
`C`; a complement `H` in `W` of the line spanned by the velocity at time `0` of `pr` along the
orbit through `φ T x₀`; and `δ₁' > 0`, `τ₁ > 0`, `a' ∈ (0, a]` with `a' ≤ τ₁`,
`T₁` with `a' ≤ e ^ (-T₁)`, discs `Γ'`, exit graphs `h₁`, a map `P'`, `ε' > 0` and an exit
coordinate `ν` such that, for `D' = D.updateBox (k + 1) ρ₂ r' T`, the discs `Γ₁ = Γ`
updated at `k + 1` by `D'.succDisc μ Γ' pr` and the compact set
`S' = S × (closedBall 0 δ₁' ∩ H)` of parameters:
* `P'` parametrizes along `Γ₁` the image of the positive part of its cube over `S'`;
* it has the exit graphs `h₁` of box `k + 1` along it over `S'`, with the member maps of
  `BoxChainData.IsParamChart.exists_succ`;
* over `S'`, its first point and first `k + 1` pieces are determined by the entrance point of
  its last piece (`BoxChainData.IsDeterminedByLastEntrance`);
* over `S'`, they do not depend on the exit at a broken last box
  (`BoxChainData.IsIndependentOfExitAtBrokenLast`);
* at `τ' = 0`, for `y ∈ S` and every `v'`, the chain `P' (0, (y, 0), v')` has the first point and
  the first `k + 1` pieces of the broken chain `P (0, y, z)`;
* for every member `q = (τ, p, s)` of `[0, τ₁] × A × closedBall 0 δ₁'` and `‖u‖ ≤ ρ₂`, the
  transition `negGradientFlow g hf T` carries the point read from `(h p τ (ν τ p s u), ν τ p s u)`
  in box `k`, with `‖ν τ p s u‖ ≤ r k`, to the point read from `(Γ' τ p s u, u)` in box `k + 1`,
  and `pr (Γ' τ p s u) = s`;
* for `τ ∈ [0, a']` and `p ∈ A`, every `v` with `‖v - z‖ ≤ ε'` is `ν τ p s u` for some
  `‖s‖ ≤ δ₁'` and `‖u‖ ≤ ρ₂`;
* every chain of `D'` along `Γ₁` with box parameters `τ' ∈ [0, a'] ^ (k + 2)` that continues a
  chain `P (Fin.init τ', y, v)` with `y ∈ S` and `‖v - z‖ ≤ ε'` is `P' (τ', (y, s), v')` for some
  `s ∈ W` with `‖s‖ ≤ δ₁'` and `‖v'‖ ≤ r'`, as in `BoxChainData.IsParamChart.exists_succ`.

So the output has the form of the input at box `k + 1`, once an exit vector of box `k + 1` on
the next orbit is chosen inside the radius `r'`
(`NegGradientBoxChart.exists_unstableEquivKer_eq_negGradientFlow`), and the step can be
iterated, as in `BoxChainData.exists_isParamChart_of_brokenChain`. -/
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
    ∃ ν : ℝ → X → (((D.B k).transportedTangent (D.B (k + 1)) T
        ((D.B k).unstableEquivKer z)).comap (LinearMap.inl ℝ _ _)) → (D.B (k + 1)).unstable →
      (D.B k).unstable,
      ρ₂ ∈ Ioc 0 r' ∧ 0 < r' ∧ r' ≤ D.r (k + 1) ∧ a' ≤ Real.exp (-T₁) ∧ a' ≤ τ₁ ∧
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
      (D.updateBox (k + 1) ρ₂ r' T).IsDeterminedByLastEntrance (k + 1) a'
        (S ×ˢ (closedBall 0 δ₁' ∩ H)) P' ∧
      (D.updateBox (k + 1) ρ₂ r' T).IsIndependentOfExitAtBrokenLast (k + 1) a'
        (S ×ˢ (closedBall 0 δ₁' ∩ H)) P' ∧
      (∀ y ∈ S, ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) r',
        (P' (0, (y, 0), v')).1 = (P (0, y, z)).1 ∧
          Fin.init (P' (0, (y, 0), v')).2.2 = (P (0, y, z)).2.2) ∧
      (∀ q ∈ Icc 0 τ₁ ×ˢ A ×ˢ closedBall 0 δ₁',
        ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) ρ₂,
        (ν q.1 q.2.1 q.2.2 u ∈ closedBall (0 : (D.B k).unstable) (D.r k) ∧
          negGradientFlow g hf T ((D.B k).read
            (h q.2.1 q.1 (ν q.1 q.2.1 q.2.2 u), ν q.1 q.2.1 q.2.2 u)) =
            (D.B (k + 1)).read (Γ' q.1 q.2.1 q.2.2 u, u)) ∧
        pr (Γ' q.1 q.2.1 q.2.2 u) = q.2.2) ∧
      (∀ τ ∈ Icc 0 a', ∀ p ∈ A, ∀ v ∈ closedBall z ε',
        ∃ s ∈ closedBall 0 δ₁', ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) ρ₂, ν τ p s u = v) ∧
      (∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ y ∈ S, ∀ v ∈ closedBall z ε',
        ∀ x' ∈ (D.updateBox (k + 1) ρ₂ r' T).paramChains
          (Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr))
          (Icc 0 a') (k + 2),
        x'.2.1 = τ' → P (Fin.init τ', y, v) = (x'.1, Fin.init τ', Fin.init x'.2.2) →
        ∃ s ∈ closedBall (0 : (((D.B k).transportedTangent (D.B (k + 1)) T
            ((D.B k).unstableEquivKer z)).comap (LinearMap.inl ℝ _ _))) δ₁',
          ∃ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) r', x' = P' (τ', (y, s), v')) := by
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
  obtain ⟨τ₁, hτ₁, a', ha', T₁, Γ', h₁, P', ε', hε', ν, haT₁, haτ₁, hP', hE', hdet, hexit,
    hbroken, hν, hcov, hreach⟩ :=
    Hs ρ₂ ⟨lt_min hδ₂' hr'.1, le_rfl⟩ hLS hΦs hΦ₁ hκ hθ hθS hS
  -- The complement `H` of the line of the velocity of the slice coordinate; the cut to `H` is
  -- by `IsParamChart.mono` and `HasChainExitGraphs.mono`.
  obtain ⟨H, hH⟩ := Submodule.exists_isCompl (ℝ ∙ deriv (fun t ↦ pr ((D.B (k + 1)).readStable
    (negGradientFlow g hf t (negGradientFlow g hf T x₀)))) 0)
  refine ⟨ρ₂, r', T, C, hC, pr, ⟨hPT, hpr⟩, H, hH, δ₁', hδ₁', τ₁, hτ₁, a', ha', T₁, Γ', h₁, P',
    ε', hε', ν, ⟨lt_min hδ₂' hr'.1, min_le_right _ _⟩, hr'.1, hr'.2, haT₁, haτ₁,
    hP'.mono (hP.isCompact.prod ((isCompact_closedBall _ _).inter_right
      H.isClosed_of_finiteDimensional)) (prod_mono subset_rfl inter_subset_left),
    hE'.mono (prod_mono subset_rfl inter_subset_left),
    hdet.mono (prod_mono subset_rfl inter_subset_left),
    hexit.mono (prod_mono subset_rfl inter_subset_left), hbroken, hν, hcov, hreach⟩

/-- **The gluing through the first `n + 1` boxes.** Let the critical points `c 1, …, c (n + 1)`
of `D` be joined by the orbits of a broken trajectory: for `j < n`, the point `x j` lies in the
unstable set of `c (j + 1)` and its forward orbit tends to `c (j + 2)`. Assume at box `0` the
hypotheses of the base chart `BoxChainData.exists_isParamChart_zero`, for a compact set `S` of
nonzero stable vectors of norm at most `r 0` and the base disc `Γ 0 = D.baseDisc`, and at each
step `j < n` the hypotheses of `BoxChainData.IsParamChart.exists_succ_of_brokenChain`: the Morse
data at `c (j + 1)` and `c (j + 2)`, the chart radii `ρ j` and `ρ' j > 0`, `r (j + 1) > 0`, the
reading of the boxes `j` and `j + 1`, and the box estimates of box `j + 1` for every slope bound
on every small enough box. The radius `ρ j > 0` is the one inside which the exit vector of box
`j` on the orbit through `x j` is chosen.

Then there are new entrance radii `ρ₀'`, radii `r'` and transition times `T'`, equal to those of
`D` at box `0` and at the boxes after `n`, with `0 < r' j` for `j ≤ n`, `r' j ≤ r j` for all `j`
and `ρ₀' j ∈ (0, r' j]` for `1 ≤ j ≤ n`, and, for the data `D'` of `D` with these fields, discs
`Γ'`, a type `Y` of parameters in the universe of `E` with a compact set `S'`, a map `ι` from the
stable vectors of box `0` to `Y`, a map `P` and exit graphs such that `P` parametrizes chains of
`D'` through the first `n + 1` boxes (`BoxChainData.IsParamChart`) with exit graphs along it
(`BoxChainData.HasChainExitGraphs`), whose first point and first `n` pieces are determined by
the entrance point of the last piece (`BoxChainData.IsDeterminedByLastEntrance`) and do not
depend on the exit at a broken last box (`BoxChainData.IsIndependentOfExitAtBrokenLast`). For
`y ∈ S`
and `‖v‖ ≤ r' n`, `ι y ∈ S'` and the chain
`P (0, ι y, v)` is broken along the given trajectory: it starts at the point that the transition
into box `0` carries to the point read from `(y, 0)` and enters box `0` there, its piece `j < n`
leaves box `j` at a point of the orbit through `x j`, and its last piece leaves box `n` at the
point read from `(0, v)`. -/
theorem exists_isParamChart_of_brokenChain (hMS : IsMorseSmaleGradient g f) (n : ℕ)
    (hc : ∀ j ≤ n, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (D.c (j + 1)) = 0)
    (hnd : ∀ j < n, IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c (j + 1 + 1)))
    (hind : ∀ j < n, 0 < manifoldMorseIndex 𝓘(ℝ, E) f (D.c (j + 1 + 1)))
    (hind' : ∀ j < n, manifoldMorseIndex 𝓘(ℝ, E) f (D.c (j + 1 + 1)) < Module.finrank ℝ E)
    {ρ ρ' : ℕ → ℝ} (hρ : ∀ j < n, 0 < ρ j) (hρ' : ∀ j < n, 0 < ρ' j)
    (hρq : ∀ j < n, closedBall (0 : E) (ρ j) ⊆ (D.B j).q.target)
    (hU : ∀ j < n, ∀ w ∈ closedBall (0 : E) (ρ j),
      ((D.B j).q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (j + 1)) ↔
        (D.B j).P w = 0))
    (hρq' : ∀ j < n, closedBall (0 : E) (ρ' j) ⊆ (D.B (j + 1)).q.target)
    (hS' : ∀ j < n, ∀ w ∈ closedBall (0 : E) (ρ' j),
      ((D.B (j + 1)).q.symm w ∈ Flow.stableSet (negGradientFlow g hf) (D.c (j + 1 + 1)) ↔
        w ∈ range (D.B (j + 1)).P))
    (hcc : ∀ j < n, D.c (j + 1) ≠ D.c (j + 1 + 1))
    (hΦ : D.ReadsFlow) (hr : ∀ j < n, 0 < D.r (j + 1))
    (hread : ∀ j ≤ n, MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j))
      (D.B j).q.target)
    (hSs : ∀ j ≤ n, ∀ y : (D.B j).stable, ‖y‖ ≤ D.r j →
      (D.B j).read (y, 0) ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)))
    (hUu : ∀ j ≤ n, ∀ y : (D.B j).unstable, ‖y‖ ≤ D.r j →
      (D.B j).read (0, y) ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)))
    (hΦb : IsBoxSemiflow (D.Φ 0) (D.r 0))
    (hΦc : ContinuousOn (fun q : ℝ × ((D.B 0).stable × (D.B 0).unstable) ↦ D.Φ 0 q.1 q.2)
      (Icc 0 1 ×ˢ (closedBall (0 : (D.B 0).stable) (D.r 0) ×ˢ
        closedBall (0 : (D.B 0).unstable) (D.r 0))))
    {σ : ℝ≥0} (hΦs : FlowBoxEstimates (D.Φ 0) (D.r 0) σ)
    {κ ε : ℝ≥0} {L : (D.B 0).unstable ≃L[ℝ] (D.B 0).unstable}
    (hΦ₁ : SlabBoxEstimates (D.Φ 0 1) (D.r 0) κ ε L)
    {θ : ℝ≥0} (hκ : κ < 1) (hθ : 1 < θ)
    (hθσ : θ + ε * (1 + σ) ≤ ‖(L.symm : (D.B 0).unstable →L[ℝ] (D.B 0).unstable)‖₊⁻¹)
    (hσ : κ * σ + ε ≤ θ * σ) (hρ₀ : 0 < D.ρ₀ 0) (hρ₀r : D.ρ₀ 0 ≤ D.r 0)
    (hest : ∀ j < n, ∀ σ : ℝ≥0, 0 < σ → ∃ (κ θ ε S₁ : ℝ≥0)
      (L : (D.B (j + 1)).unstable ≃L[ℝ] (D.B (j + 1)).unstable),
      κ < 1 ∧ 1 < θ ∧ σ ≤ S₁ ∧
      θ + ε * (1 + S₁) ≤
        ‖(L.symm : (D.B (j + 1)).unstable →L[ℝ] (D.B (j + 1)).unstable)‖₊⁻¹ ∧
      κ * S₁ + ε ≤ θ * S₁ ∧
      ∀ᶠ δ in 𝓝[>] 0, IsBoxSemiflow (D.Φ (j + 1)) δ ∧
        ContinuousOn
          (fun q : ℝ × ((D.B (j + 1)).stable × (D.B (j + 1)).unstable) ↦ D.Φ (j + 1) q.1 q.2)
          (Icc 0 1 ×ˢ (closedBall (0 : (D.B (j + 1)).stable) δ ×ˢ
            closedBall (0 : (D.B (j + 1)).unstable) δ)) ∧
        FlowBoxEstimates (D.Φ (j + 1)) δ S₁ ∧ SlabBoxEstimates (D.Φ (j + 1) 1) δ κ ε L)
    {x : ℕ → M} (hx : ∀ j < n, x j ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (j + 1)))
    (hx' : ∀ j < n, Tendsto (fun t ↦ negGradientFlow g hf t (x j)) atTop (𝓝 (D.c (j + 1 + 1))))
    {S : Set (D.B 0).stable} (hSc : IsCompact S) (hS0 : (0 : (D.B 0).stable) ∉ S)
    (hSr : S ⊆ closedBall 0 (D.r 0)) (hΓ : Γ 0 = D.baseDisc) :
    ∃ ρ₀' r' T' : ℕ → ℝ,
      (∀ j, (j = 0 ∨ n < j) → ρ₀' j = D.ρ₀ j ∧ r' j = D.r j ∧ T' j = D.T j) ∧
      (∀ j ≤ n, 0 < r' j) ∧ (∀ j, r' j ≤ D.r j) ∧
      (∀ j, 0 < j → j ≤ n → ρ₀' j ∈ Ioc 0 (r' j)) ∧
      ∃ Γ' : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable →
        (D.B j).stable,
      ∃ (Y : Type u) (_ : TopologicalSpace Y) (S' : Set Y) (ι : (D.B 0).stable → Y) (a : ℝ)
        (G : Set (Chains M (n + 1)))
        (P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1))
        (X : Type u) (_ : TopologicalSpace X) (A : Set X) (m : (Fin (n + 1) → ℝ) × Y → X)
        (μ : Chains M (n + 1) → X) (γ : X → (D.B n).unstable → (D.B n).stable)
        (h : X → ℝ → (D.B n).unstable → (D.B n).stable) (T₀ : ℝ),
        ({ D with ρ₀ := ρ₀', r := r', T := T' } : BoxChainData g hf).IsParamChart Γ' n a S' G P ∧
        ({ D with ρ₀ := ρ₀', r := r', T := T' } : BoxChainData g hf).HasChainExitGraphs
          n a S' P A m μ γ h T₀ ∧
        ({ D with ρ₀ := ρ₀', r := r', T := T' } : BoxChainData g hf).IsDeterminedByLastEntrance
          n a S' P ∧
        ({ D with ρ₀ := ρ₀', r := r', T := T' } : BoxChainData g hf).IsIndependentOfExitAtBrokenLast
          n a S' P ∧
        ∀ y ∈ S, ι y ∈ S' ∧ ∀ v ∈ closedBall (0 : (D.B n).unstable) (r' n),
          (P (0, ι y, v)).1 = negGradientFlow g hf (-D.T 0) ((D.B 0).read (y, 0)) ∧
          ((P (0, ι y, v)).2.2 0).1 = (D.B 0).read (y, 0) ∧
          (∀ j : Fin n, ∃ t : ℝ,
            ((P (0, ι y, v)).2.2 j.castSucc).2 = negGradientFlow g hf t (x j)) ∧
          ((P (0, ι y, v)).2.2 (Fin.last n)).2 = (D.B n).read (0, v) := by
  induction n with
  | zero =>
    obtain ⟨T, -, P, h, hP, hE, hbr⟩ := D.exists_isParamChart_zero hΦ (hread 0 le_rfl) hΦb hΦc
      hΦs hΦ₁ hκ hθ hθσ hσ hρ₀ hρ₀r (hSs 0 le_rfl) (hUu 0 le_rfl) hSc hS0 hSr hΓ
    refine ⟨D.ρ₀, D.r, D.T, fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun j hj ↦ ?_, fun _ ↦ le_rfl,
      fun j hj hj' ↦ absurd hj' (by omega), Γ, _, _, S, id, _, _, P, _, _, _, _, _, _, _, _, hP,
      hE, D.isDeterminedByLastEntrance_zero hP.mem_paramChains,
      D.isIndependentOfExitAtBrokenLast_zero hbr, fun y hy ↦ ⟨hy, fun v hv ↦ ?_⟩⟩
    · rw [Nat.le_zero.1 hj]
      exact hρ₀.trans_le hρ₀r
    · rw [id, hbr y hy v hv]
      exact ⟨rfl, rfl, fun j ↦ j.elim0, rfl⟩
  | succ k ih =>
    -- The chart through the boxes `0, …, k`, from the families restricted to `j < k`.
    obtain ⟨ρ₀k, rk, Tk, hagree, hpos, hle, hρ₀k, Γk, Y, _, S', ι, a, G, P, X, _, A, m, μ, γ, h,
      T₀, hP, hE, -, -, hbr⟩ := ih (fun j hj ↦ hc j (by omega)) (fun j hj ↦ hnd j (by omega))
        (fun j hj ↦ hind j (by omega)) (fun j hj ↦ hind' j (by omega))
        (fun j hj ↦ hρ j (by omega)) (fun j hj ↦ hρ' j (by omega)) (fun j hj ↦ hρq j (by omega))
        (fun j hj ↦ hU j (by omega)) (fun j hj ↦ hρq' j (by omega))
        (fun j hj ↦ hS' j (by omega)) (fun j hj ↦ hcc j (by omega)) (fun j hj ↦ hr j (by omega))
        (fun j hj ↦ hread j (by omega)) (fun j hj ↦ hSs j (by omega))
        (fun j hj ↦ hUu j (by omega)) (fun j hj ↦ hest j (by omega))
        (fun j hj ↦ hx j (by omega)) (fun j hj ↦ hx' j (by omega))
    have hk1 : rk (k + 1) = D.r (k + 1) := (hagree (k + 1) (Or.inr (by omega))).2.1
    -- The exit vector `z` of box `k` on the orbit through `x k`, reached from `x k` at time `t₀`.
    obtain ⟨z, t₀, hzr, hzρ, hzx, hz⟩ :=
      (D.B k).exists_unstableEquivKer_tendsto_negGradientFlow (hρ k (by omega))
        (fun w hw ↦ (hU k (by omega) w hw).1) (hx k (by omega)) (hx' k (by omega))
        (hpos k (by omega))
    -- The step at box `k + 1`, applied to the data with the boxes `1, …, k` already changed.
    obtain ⟨ρ₂, r'', T, C, hC, pr, -, H, -, δ₁', hδ₁', τ₁, -, a', ha', T₁, Γ', h₁, P', ε', -, -,
      hρ₂, hr''0, hr''le, -, -, hP', hE', hdet, hexit, hbroken, -, -, -⟩ :=
      IsParamChart.exists_succ_of_brokenChain (D := { D with ρ₀ := ρ₀k, r := rk, T := Tk }) hMS
        (hc k (by omega)) (hc (k + 1) le_rfl) (hnd k (by omega)) (hind k (by omega))
        (hind' k (by omega)) (hρ' k (by omega)) (hρq k (by omega)) (hU k (by omega))
        (hρq' k (by omega)) (hS' k (by omega)) (hcc k (by omega)) hzr hzρ hz (hΦ.of_le hle)
        ((hread k (by omega)).mono (prod_mono (closedBall_subset_closedBall (hle k))
          (closedBall_subset_closedBall (hle k))) subset_rfl)
        ((hr k (by omega)).trans_eq hk1.symm)
        ((hread (k + 1) le_rfl).mono (prod_mono (closedBall_subset_closedBall hk1.le)
          (closedBall_subset_closedBall hk1.le)) subset_rfl)
        (fun y hy ↦ hSs (k + 1) le_rfl y (hy.trans hk1.le))
        (fun y hy ↦ hUu (k + 1) le_rfl y (hy.trans hk1.le)) (hest k (by omega)) hP hE
    refine ⟨Function.update ρ₀k (k + 1) ρ₂, Function.update rk (k + 1) r'',
      Function.update Tk (k + 1) T, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j ↦ ?_, fun j hj hj' ↦ ?_,
      _, _, _, _, fun y ↦ (ι y, 0), _, _, P', _, _, _, _, _, _, _, _, hP', hE', hdet, hexit,
      fun y hy ↦ ?_⟩
    -- The new fields: they agree with the old ones away from box `k + 1`, and their bounds.
    · have hne : j ≠ k + 1 := by omega
      rw [Function.update_of_ne hne, Function.update_of_ne hne, Function.update_of_ne hne]
      exact hagree j (by omega)
    · rcases eq_or_ne j (k + 1) with rfl | hne
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hne]
        exact hpos j (by omega)
    · rcases eq_or_ne j (k + 1) with rfl | hne
      · rw [Function.update_self, ← hk1]
        exact hr''le
      · rw [Function.update_of_ne hne]
        exact hle j
    · rcases eq_or_ne j (k + 1) with rfl | hne
      · rwa [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hne, Function.update_of_ne hne]
        exact hρ₀k j hj (by omega)
    -- The broken chain at `τ = 0`: its first `k + 1` pieces are those of `P (0, ι y, z)`.
    obtain ⟨hyS, hyv⟩ := hbr y hy
    refine ⟨⟨hyS, mem_closedBall_self hδ₁'.le, H.zero_mem⟩, fun v hv ↦ ?_⟩
    have hv' : v ∈ closedBall 0 r'' := by rwa [Function.update_self] at hv
    obtain ⟨e₁, e₂⟩ := hbroken (ι y) hyS v hv'
    obtain ⟨f₁, f₂, f₃, f₄⟩ := hyv z (mem_closedBall_zero_iff.2 hzr.le)
    have hpiece : ∀ j : Fin (k + 1),
        (P' (0, (ι y, 0), v)).2.2 j.castSucc = (P (0, ι y, z)).2.2 j :=
      congrFun e₂
    refine ⟨e₁.trans f₁, by rw [← Fin.castSucc_zero, hpiece, f₂], fun j ↦ ?_,
      hE'.snd_last_zero ha'.1.le ⟨hyS, mem_closedBall_self hδ₁'.le, H.zero_mem⟩ hv⟩
    -- Piece `j ≤ k` leaves box `j` on the orbit through `x j`; for `j = k`, at the point of `z`.
    rw [hpiece]
    induction j using Fin.lastCases with
    | last =>
      refine ⟨t₀, ?_⟩
      rw [f₄, NegGradientBoxChart.read_eq_symm_add, map_zero, Submodule.coe_zero, zero_add, hzx,
        Fin.val_last]
    | cast i => exact f₃ i

end BoxChainData

end SymplecticGeometry

end
