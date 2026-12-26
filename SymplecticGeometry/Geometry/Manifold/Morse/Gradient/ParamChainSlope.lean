/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainExits
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.SliceSlope

/-!
# Chains through one more box, with the slope chosen before the radius and the time

This file restates the step of the gluing through several boxes of
`SymplecticGeometry.BoxChainData` that goes from chains through the boxes `0, …, k` to chains
through the boxes `0, …, k + 1`, so that the slope bound `L'` of the entrance discs of box `k + 1`
is chosen before the radius `r (k + 1)` and the transition time `T (k + 1)` of that box. The
induction over the boxes needs this order: the box estimates at box `k + 1` hold at slope `L'`
only on boxes of small radius, and the entrance point of the orbit into box `k + 1` lies inside
such a box only after a long transition time.

`SymplecticGeometry.BoxChainData.exists_continuousOn_mem_paramChains_succ` takes `L'` and a time
`T₂` from
`SymplecticGeometry.exists_forall_ge_lipschitzOnWith_read_image_exits_comp_negGradientFlow`,
which bounds the linear slices uniformly along the orbit into box `k + 1`, and then, for every
transition time `T ≥ T₂` and every radius `r' ≤ D.r (k + 1)` of box `k + 1` that contains the
entrance point, applies
`SymplecticGeometry.BoxChainData.exists_continuousOn_mem_paramChains_succ_of_discs`
(`ParamChainExits.lean`) to the data `D` updated at box `k + 1` (`BoxChainData.updateBox`).

## Main results

* `SymplecticGeometry.BoxChainData.IsSuccStep`: the hypotheses of the step through box `k + 1`
  on the critical points `c (k + 1)`, `c (k + 2)` and on the charts of the boxes `k` and `k + 1`
  on the closed balls of radii `ρ` and `ρ'`.
* `SymplecticGeometry.BoxChainData.exists_continuousOn_mem_paramChains_succ`: the chains through
  one more box with exit graphs at the new box, with the slope bound of the new box chosen before
  its radius, its transition time, the entrance point, the complement of the slice space and the
  discs.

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

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} (D : BoxChainData g hf)
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- **The hypotheses of the step through box `k + 1` on the boxes `k` and `k + 1`.** At box `k`
and for chart radii `ρ` and `ρ'`:
* `c (k + 1)` and `c (k + 2)` are critical points of `f`, and `c (k + 2)` is nondegenerate of
  Morse index neither `0` nor `finrank ℝ E`;
* `ρ' > 0`, the closed ball of radius `ρ` lies in the target of the chart of box `k`, which reads
  the unstable set of `c (k + 1)` there as the kernel of `P`, and the closed ball of radius `ρ'`
  lies in the target of the chart of box `k + 1`, which reads the stable set of `c (k + 2)` there
  as the range of `P`.

These are the hypotheses of `BoxChainData.exists_continuousOn_mem_paramChains_succ` and of
`BoxChainData.IsParamChart.exists_succ` on the critical points `c (k + 1)`, `c (k + 2)` and on the
charts of boxes `k` and `k + 1` on the closed balls of radii `ρ` and `ρ'`;
`BoxChainData.IsBrokenChainStep` extends them. -/
structure IsSuccStep (k : ℕ) (ρ ρ' : ℝ) : Prop where
  mfderiv_eq_zero : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (D.c (k + 1)) = 0
  mfderiv_eq_zero_succ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (D.c (k + 1 + 1)) = 0
  nondegenerate : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c (k + 1 + 1))
  index_pos : 0 < manifoldMorseIndex 𝓘(ℝ, E) f (D.c (k + 1 + 1))
  index_lt : manifoldMorseIndex 𝓘(ℝ, E) f (D.c (k + 1 + 1)) < Module.finrank ℝ E
  ρ'_pos : 0 < ρ'
  closedBall_ρ_subset : closedBall (0 : E) ρ ⊆ (D.B k).q.target
  mem_unstableSet_iff : ∀ w ∈ closedBall (0 : E) ρ,
    ((D.B k).q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (k + 1)) ↔
      (D.B k).P w = 0)
  closedBall_ρ'_subset : closedBall (0 : E) ρ' ⊆ (D.B (k + 1)).q.target
  mem_stableSet_iff : ∀ w ∈ closedBall (0 : E) ρ',
    ((D.B (k + 1)).q.symm w ∈ Flow.stableSet (negGradientFlow g hf) (D.c (k + 1 + 1)) ↔
      w ∈ range (D.B (k + 1)).P)

/-- **Chains with exit graphs, one box further, with the slope chosen first.** Let the negative
gradient be Morse–Smale, `c (k + 1)` and `c (k + 2)` critical points with the box charts
`D.B k` and `D.B (k + 1)`, `c (k + 2)` nondegenerate of Morse index neither `0` nor
`finrank ℝ E`, and let the radii `ρ` and `ρ' > 0` and the exit vector `z` of box `k` satisfy the
hypotheses of
`SymplecticGeometry.exists_forall_ge_lipschitzOnWith_read_image_exits_comp_negGradientFlow`
for these boxes, with `δ = D.r k`, `ρ₀ = D.ρ₀ k` and `Φ = D.Φ k`, those on the critical points
and on the charts of the two boxes as `BoxChainData.IsSuccStep`: in particular the orbit through
the point `x` read from `z` tends to `c (k + 2)`. Let each `Φ j` read the flow in its box
(`BoxChainData.ReadsFlow`), the chart of box `k` read its whole box, `h p τ`, for `p` in a compact
set `A`, be exit graphs of box `k` along discs `γ p` (`SymplecticGeometry.IsBoxExitGraphs`) at a
time `T₀ ≥ 0`, and `P`, `m` be as in
`BoxChainData.exists_continuousOn_mem_paramChains_succ_of_discs`.

Then there are a slope bound `L'` and a time `T₂` such that the entrance point `(D.B (k + 1)).q
(φ T x)` tends to `0` as `T → ∞`, and for every transition time `T ≥ T₂` the point `φ T x` lies
in the source of `(D.B (k + 1)).q` and is read there in the range of `(D.B (k + 1)).P` with norm
less than `ρ'`, and for the entrance vector `z'`, the
transition `Ψ` and the tangent space `V` that `T` gives, there are a complement `C` of the slice
space `W = V.comap (LinearMap.inl ℝ _ _)`, `τ₀, δ₁, δ₂ > 0`, discs `Γ'` and a map `ν` as in
`SymplecticGeometry.exists_lipschitzOnWith_read_image_exits_comp_negGradientFlow` at time `T`,
both jointly continuous on `([0, τ₀] × A) × closedBall 0 δ₁ × closedBall 0 δ₂`,
such that for every radius `r' ≤ D.r (k + 1)` of box `k + 1` at which the chart of box `k + 1`
reads its box and `Φ (k + 1)` is a continuous box semiflow, and that contains the stable vector
read as `z'`, which is not `0`, and for every neighbourhood `O` of `φ T x`, the conclusion of
`BoxChainData.exists_continuousOn_mem_paramChains_succ_of_discs` holds for the data `D` with
`ρ₀ (k + 1) = ρ₂`, `r (k + 1) = r'` and `T (k + 1) = T`, at every slope bound `S₁ ≥ L'`, with
`pr` the projection onto `W` along `C`; the reachability clause is the last conjunct.

So `L'` comes before the radius and the time of box `k + 1`, and before `z'`, `Ψ`, `V`, `C`
and the discs, which all depend on the time. -/
theorem exists_continuousOn_mem_paramChains_succ (hMS : IsMorseSmaleGradient g f) {k : ℕ}
    {ρ ρ' : ℝ} (hs : D.IsSuccStep k ρ ρ')
    {z : (D.B k).unstable} (hzδ : ‖z‖ < D.r k) (hzρ : ‖((D.B k).unstableEquivKer z : E)‖ < ρ)
    (hz : Tendsto (fun t ↦ negGradientFlow g hf t ((D.B k).q.symm ((D.B k).unstableEquivKer z)))
      atTop (𝓝 (D.c (k + 1 + 1))))
    (hΦ : D.ReadsFlow)
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsCompact A)
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hT₀ : 0 ≤ T₀)
    (hh : IsBoxExitGraphs (D.Φ k) (D.r k) (D.ρ₀ k) T₀ γ A h)
    {Y : Type*} [TopologicalSpace Y] {I : Set ℝ} {a : ℝ} {S : Set Y}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    (hPc : ContinuousOn P ((univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall 0 (D.r k))))
    {m : (Fin (k + 1) → ℝ) × Y → X} (hmc : ContinuousOn m ((univ.pi fun _ ↦ Icc 0 a) ×ˢ S))
    (hm : MapsTo m ((univ.pi fun _ ↦ Icc 0 a) ×ˢ S) A)
    (hPh : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ y ∈ S,
      ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k),
        ((P (τ, y, v)).2.2 (Fin.last k)).2 = (D.B k).read (h (m (τ, y)) (τ (Fin.last k)) v, v)) :
    ∃ L' : ℝ≥0, ∃ T₂ : ℝ,
    Tendsto (fun T ↦ (D.B (k + 1)).q
      (negGradientFlow g hf T ((D.B k).q.symm ((D.B k).unstableEquivKer z)))) atTop (𝓝 0) ∧
    ∀ T ≥ T₂,
    negGradientFlow g hf T ((D.B k).q.symm ((D.B k).unstableEquivKer z)) ∈
      (D.B (k + 1)).q.source ∧
    ‖(D.B (k + 1)).q (negGradientFlow g hf T ((D.B k).q.symm ((D.B k).unstableEquivKer z)))‖ <
      ρ' ∧
    (D.B (k + 1)).q (negGradientFlow g hf T ((D.B k).q.symm ((D.B k).unstableEquivKer z))) ∈
      range (D.B (k + 1)).P ∧
    ∀ {z' : E}, ‖z'‖ < ρ' → ∀ hPz' : z' ∈ range (D.B (k + 1)).P,
    negGradientFlow g hf T ((D.B k).q.symm ((D.B k).unstableEquivKer z)) =
      (D.B (k + 1)).q.symm z' →
    ∀ {Ψ : LinearMap.range ((D.B k).P : E →ₗ[ℝ] E) × LinearMap.ker ((D.B k).P : E →ₗ[ℝ] E) →
      LinearMap.range ((D.B (k + 1)).P : E →ₗ[ℝ] E) ×
        LinearMap.ker ((D.B (k + 1)).P : E →ₗ[ℝ] E)},
    (∀ x, Ψ x = (D.B (k + 1)).rangeProdKerEquiv.symm
        (((D.B (k + 1)).q ∘ negGradientFlow g hf T ∘ (D.B k).q.symm)
          ((D.B k).rangeProdKerEquiv x))) →
    ∀ {V : Submodule ℝ (LinearMap.range ((D.B (k + 1)).P : E →ₗ[ℝ] E) ×
      LinearMap.ker ((D.B (k + 1)).P : E →ₗ[ℝ] E))},
    V = (D.B k).transportedTangent (D.B (k + 1)) T ((D.B k).unstableEquivKer z) →
    ∃ C : Submodule ℝ (LinearMap.range ((D.B (k + 1)).P : E →ₗ[ℝ] E)),
    ∃ hC : IsCompl (V.comap (LinearMap.inl ℝ _ _)) C,
    ∃ τ₀ > (0 : ℝ), ∃ δ₁ > (0 : ℝ), ∃ δ₂ > (0 : ℝ),
      ∃ Γ' : ℝ → X → V.comap (LinearMap.inl ℝ _ _) → (D.B (k + 1)).unstable → (D.B (k + 1)).stable,
      ∃ ν : ℝ → X → V.comap (LinearMap.inl ℝ _ _) → (D.B (k + 1)).unstable → (D.B k).unstable,
      (∀ τ ∈ Icc 0 τ₀, ∀ p ∈ A, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁,
        ∀ v ∈ closedBall (0 : (D.B (k + 1)).unstable) δ₂,
        (D.B (k + 1)).stableEquivRange (Γ' τ p s v) - ⟨z', hPz'⟩ - s ∈ C ∧
          Submodule.projectionOnto _ C hC
            ((D.B (k + 1)).stableEquivRange (Γ' τ p s v) - ⟨z', hPz'⟩) = s) ∧
      (∀ p ∈ A, ∀ p' ∈ A, Γ' 0 p = Γ' 0 p') ∧
      (∀ p ∈ A, Γ' 0 p 0 0 = (D.B (k + 1)).stableEquivRange.symm ⟨z', hPz'⟩) ∧
      ContinuousOn (fun x : (ℝ × X) × V.comap (LinearMap.inl ℝ _ _) × (D.B (k + 1)).unstable ↦
          Γ' x.1.1 x.1.2 x.2.1 x.2.2)
        ((Icc 0 τ₀ ×ˢ A) ×ˢ closedBall 0 δ₁ ×ˢ closedBall 0 δ₂) ∧
      ContinuousOn (fun x : (ℝ × X) × V.comap (LinearMap.inl ℝ _ _) × (D.B (k + 1)).unstable ↦
          ν x.1.1 x.1.2 x.2.1 x.2.2)
        ((Icc 0 τ₀ ×ˢ A) ×ˢ closedBall 0 δ₁ ×ˢ closedBall 0 δ₂) ∧
      (∀ τ ∈ Icc 0 τ₀, ∀ p ∈ A, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁,
        ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) δ₂,
        ν τ p s u ∈ closedBall (0 : (D.B k).unstable) (D.r k) ∧
          negGradientFlow g hf T ((D.B k).read (h p τ (ν τ p s u), ν τ p s u)) =
            (D.B (k + 1)).read (Γ' τ p s u, u)) ∧
      ∀ r' ≤ D.r (k + 1),
      MapsTo (D.B (k + 1)).addL
        (closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ closedBall (0 : (D.B (k + 1)).unstable) r')
        (D.B (k + 1)).q.target →
      IsBoxSemiflow (D.Φ (k + 1)) r' →
      ContinuousOn
        (fun q : ℝ × ((D.B (k + 1)).stable × (D.B (k + 1)).unstable) ↦ D.Φ (k + 1) q.1 q.2)
        (Icc 0 1 ×ˢ (closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ
          closedBall (0 : (D.B (k + 1)).unstable) r')) →
      (D.B (k + 1)).stableEquivRange.symm ⟨z', hPz'⟩ ∈ ball 0 r' \ {0} →
      ∀ O ∈ 𝓝 (negGradientFlow g hf T ((D.B k).q.symm ((D.B k).unstableEquivKer z))),
      ∃ τ₁ ∈ Ioc 0 τ₀, ∃ δ₁' ∈ Ioc 0 δ₁, ∃ δ₂' ∈ Ioc 0 δ₂,
        (∀ q ∈ Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁',
          ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) δ₂',
            (D.B (k + 1)).read (Γ' q.1 q.2.1 q.2.2 u, u) ∈ O) ∧
        ∀ ρ₂ ∈ Ioc 0 (min δ₂' r'),
        ∃ τ₃ ∈ Ioc 0 τ₁, ∃ ε' > (0 : ℝ),
        (∀ τ ∈ Icc 0 τ₃, ∀ p ∈ A, ∀ v ∈ closedBall z ε',
          ∃ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁',
            ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) ρ₂, ν τ p s u = v) ∧
        ∀ {S₁ : ℝ≥0}, L' ≤ S₁ → FlowBoxEstimates (D.Φ (k + 1)) r' S₁ →
        ∀ {κ ε : ℝ≥0} {L : (D.B (k + 1)).unstable ≃L[ℝ] (D.B (k + 1)).unstable},
          SlabBoxEstimates (D.Φ (k + 1) 1) r' κ ε L → κ < 1 →
        ∀ {μ : ℝ≥0}, 1 < μ →
          μ + ε * (1 + S₁) ≤
            ‖(L.symm : (D.B (k + 1)).unstable →L[ℝ] (D.B (k + 1)).unstable)‖₊⁻¹ →
          κ * S₁ + ε ≤ μ * S₁ →
        ∃ T₁ : ℝ, 0 ≤ T₁ ∧
        ∃ h₁ : ℝ × X × V.comap (LinearMap.inl ℝ _ _) → ℝ → (D.B (k + 1)).unstable →
          (D.B (k + 1)).stable,
          IsCompact (Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁') ∧
          IsBoxExitGraphs (D.Φ (k + 1)) r' ρ₂ T₁ (fun q ↦ Γ' q.1 q.2.1 q.2.2)
            (Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁') h₁ ∧
          (∀ q ∈ Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁',
            MapsTo (Γ' q.1 q.2.1 q.2.2) (closedBall 0 ρ₂) (ball 0 r' \ {0})) ∧
          ∀ {a' : ℝ}, a' ≤ a → Icc 0 a' ⊆ I → a' ≤ τ₃ → a' ≤ Real.exp (-T₁) →
          ∀ {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable →
            (D.B j).stable},
          (∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ y ∈ S,
            ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k),
              P (τ, y, v) ∈ D.paramChains Γ I (k + 1) ∧ (P (τ, y, v)).2.1 = τ) →
          (∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a'), ∀ y ∈ S,
            ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁',
            ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) ρ₂, ∀ t ∈ Icc 0 a',
              Γ (k + 1) (P (τ, y, ν (τ (Fin.last k)) (m (τ, y)) s u)).1 τ
                  (P (τ, y, ν (τ (Fin.last k)) (m (τ, y)) s u)).2.2 t =
                Γ' (τ (Fin.last k)) (m (τ, y)) s) →
          ∃ (σ : (Fin (k + 2) → ℝ) × (Y × V.comap (LinearMap.inl ℝ _ _)) ×
              (D.B (k + 1)).unstable → Y × (D.B k).unstable)
            (P' : (Fin (k + 2) → ℝ) × (Y × V.comap (LinearMap.inl ℝ _ _)) ×
              (D.B (k + 1)).unstable → Chains M (k + 2)),
            (∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ y ∈ S,
              ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁',
              ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) r',
              ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) ρ₂,
                σ (τ', (y, s), v') = (y, ν (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s u) ∧
                ((P' (τ', (y, s), v')).2.2 (Fin.last (k + 1))).1 = (D.B (k + 1)).read
                  (Γ' (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s u, u)) ∧
            ContinuousOn σ ((univ.pi fun _ ↦ Icc 0 a') ×ˢ
              ((S ×ˢ closedBall 0 δ₁') ×ˢ closedBall 0 r')) ∧
            MapsTo σ ((univ.pi fun _ ↦ Icc 0 a') ×ˢ
              ((S ×ˢ closedBall 0 δ₁') ×ˢ closedBall 0 r'))
              (S ×ˢ closedBall 0 (D.r k)) ∧
            (∀ τ' x, (P' (τ', x)).1 = (P (Fin.init τ', σ (τ', x))).1 ∧ (P' (τ', x)).2.1 = τ' ∧
              Fin.init (P' (τ', x)).2.2 = (P (Fin.init τ', σ (τ', x))).2.2) ∧
            ContinuousOn P' ((univ.pi fun _ ↦ Icc 0 a') ×ˢ
              ((S ×ˢ closedBall 0 δ₁') ×ˢ closedBall 0 r')) ∧
            (∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'),
              ∀ x ∈ S ×ˢ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁',
              ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) r',
                P' (τ', x, v') ∈ (D.updateBox (k + 1) ρ₂ r' T).paramChains Γ I (k + 2) ∧
                  (P' (τ', x, v')).2.1 = τ') ∧
            ContinuousOn (fun q : (Fin (k + 2) → ℝ) × Y × V.comap (LinearMap.inl ℝ _ _) ↦
                (q.1 (Fin.last k).castSucc, m (Fin.init q.1, q.2.1), q.2.2))
              ((univ.pi fun _ ↦ Icc 0 a') ×ˢ (S ×ˢ closedBall 0 δ₁')) ∧
            MapsTo (fun q : (Fin (k + 2) → ℝ) × Y × V.comap (LinearMap.inl ℝ _ _) ↦
                (q.1 (Fin.last k).castSucc, m (Fin.init q.1, q.2.1), q.2.2))
              ((univ.pi fun _ ↦ Icc 0 a') ×ˢ (S ×ˢ closedBall 0 δ₁'))
              (Icc 0 τ₁ ×ˢ A ×ˢ closedBall 0 δ₁') ∧
            (∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'),
              ∀ x ∈ S ×ˢ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁',
              ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) r',
                ((P' (τ', x, v')).2.2 (Fin.last (k + 1))).2 = (D.B (k + 1)).read
                  (h₁ (τ' (Fin.last k).castSucc, m (Fin.init τ', x.1), x.2)
                    (τ' (Fin.last (k + 1))) v', v')) ∧
            (InjOn P ((univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall 0 (D.r k))) →
              InjOn P' ((univ.pi fun _ ↦ Icc 0 a') ×ˢ
                ((S ×ˢ closedBall 0 δ₁') ×ˢ closedBall 0 r'))) ∧
            ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ y ∈ S, ∀ v ∈ closedBall z ε',
              ∀ x ∈ (D.updateBox (k + 1) ρ₂ r' T).paramChains Γ I (k + 2),
              x.2.1 = τ' → P (Fin.init τ', y, v) = (x.1, Fin.init τ', Fin.init x.2.2) →
              ∃ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁',
                ∃ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) r',
                  x = P' (τ', (y, s), v') := by
  -- The slope `L'` and the time `T₂`, from the bound on the linear slices along the orbit.
  obtain ⟨L', T₂, hlim, H⟩ :=
    exists_forall_ge_lipschitzOnWith_read_image_exits_comp_negGradientFlow g hMS hf
      hs.mfderiv_eq_zero hs.mfderiv_eq_zero_succ hs.nondegenerate hs.index_pos hs.index_lt
      (D.B k) (D.B (k + 1)) hs.ρ'_pos hs.closedBall_ρ_subset hs.mem_unstableSet_iff
      hs.closedBall_ρ'_subset hs.mem_stableSet_iff hh.eventuallyFlatOn hh.continuousOn
      (D.exists_negGradientFlow_eq_read_of_image_eq_boxExits hΦ hread hT₀ hh.image_eq) hzδ hzρ hz
  refine ⟨L', T₂, hlim, fun T hT ↦ ?_⟩
  obtain ⟨hsrc, hlt, hmem, H⟩ := H T hT
  refine ⟨hsrc, hlt, hmem, fun {z'} hz' hPz' hTz {Ψ} hΨ {V} hV ↦ ?_⟩
  obtain ⟨C, hC, τ₀, hτ₀, -, -, δ₁, hδ₁, δ₂, hδ₂, Γ', ν, hΓL, hΓc, hslice, -, hΓ0, -, -, hΓ00,
      hνc, hν, hcover⟩ := H hz' hPz' hTz hΨ hV
  refine ⟨C, hC, τ₀, hτ₀, δ₁, hδ₁, δ₂, hδ₂, Γ', ν, hslice, hΓ0, hΓ00, hΓc, hνc, hν,
    fun r' hr' hread' hΦ' hΦc' hR O hO ↦ ?_⟩
  -- The step at the radius `r'` and the time `T`, with the slice of a disc point its projection
  -- onto the slice space along `C`.
  exact D.exists_continuousOn_mem_paramChains_succ_of_discs hΦ hr' hread' hΦ' hΦc' hA hτ₀ hδ₁
    hδ₂ hΓL hΓc (fun p hp ↦ by rw [hΓ00 p hp]; exact hR) (O := O)
    (fun p hp ↦ by
      rwa [hΓ00 p hp, NegGradientBoxChart.read_zero_right,
        ContinuousLinearEquiv.apply_symm_apply, ← hTz])
    (pr := fun w ↦ Submodule.projectionOnto _ C hC ((D.B (k + 1)).stableEquivRange w - ⟨z', hPz'⟩))
    (fun τ hτ p hp s hs v hv ↦ (hslice τ hτ p hp s hs v hv).2) hνc hν hcover hPc hmc hm hPh

end BoxChainData

end SymplecticGeometry

end
