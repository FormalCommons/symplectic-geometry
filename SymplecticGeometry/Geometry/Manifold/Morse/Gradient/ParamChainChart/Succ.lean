/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainChart.Basic
import SymplecticGeometry.Data.Fin.Tuple.Set
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainSlope

/-!
# The step of the gluing through one more box

The gluing through several boxes of `SymplecticGeometry.BoxChainData` is built by induction on
the number of boxes. This file proves the step of that induction,
`SymplecticGeometry.BoxChainData.IsParamChart.exists_succ`: a parametrization of chains through
the first `k + 1` boxes (`SymplecticGeometry.BoxChainData.IsParamChart`) with exit graphs along
it (`SymplecticGeometry.BoxChainData.HasChainExitGraphs`) gives one through the first `k + 2`.

It applies `exists_continuousOn_mem_paramChains_succ` (`ParamChainSlope.lean`), which chooses the
slope bound `L'` of box `k + 1` before its radius `r'` and its transition time `T`, with the disc
`succDisc` at box `k + 1` of the data updated to `r'` and `T`, which meets the hypothesis on the
discs by `SymplecticGeometry.BoxChainData.apply_eq_of_eq_succDisc`, and shows that the new family
`P'` is again a parametrization, now of `succChains` of `G`, with exit graphs along it, with the
broken chain of `P` at the corner `τ' = 0`, and reaching every chain that continues a chain of
`P` near the broken one, whose first pieces are determined by the entrance point of the last
one, and, when the last box parameter vanishes, do not depend on the exit of the last one: there
the last piece enters box `k + 1` at the centre of its disc
(`SymplecticGeometry.BoxChainData.eq_zero_of_mem_paramChains_of_nonpos`), whatever its exit.
It also returns the exit coordinate `ν` of the discs `Γ'`: the transport of the exits of box `k`
onto the discs, the slices of the disc points, and the covering of the exit vectors near `z` by
`ν`; and it bounds the discs: each `Γ'` maps `closedBall 0 ρ₂`, `ρ₂` the entrance radius of box
`k + 1`, into `ball 0 r' \ {0}`. It keeps the order of choices of that theorem.

The step through one more box adapts the proof of Tau Ceti's two-box corner chart
`TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs_corner`
(`TauCeti/Analysis/Calculus/Morse/Gluing/Corner.lean`), with chains through several boxes in
place of two and continuity in place of smoothness.

## Main results

* `SymplecticGeometry.BoxChainData.IsSuccStep`: the hypotheses of the step through box `k + 1`
  on the critical points `c (k + 1)`, `c (k + 2)` and on the charts of the boxes `k` and `k + 1`
  on the closed balls of radii `ρ` and `ρ'`.
* `SymplecticGeometry.BoxChainData.IsSuccChart`: the conclusion of the step through box `k + 1`,
  with named fields: the new parametrization with its exit graphs, the broken chain, the old
  chain that each new one continues, the transport of the exits onto the new discs, the bound of
  the discs, the covering of the exit vectors near `z`, and the reachability of the chains that
  continue an old one.
* `SymplecticGeometry.BoxChainData.IsParamChart.exists_succ`: the step through box `k + 1` turns
  a parametrization with exit graphs into one through one more box, with the slope bound of box
  `k + 1` chosen before its radius and its transition time.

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
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}

/-- A step of the proof of `BoxChainData.IsParamChart.exists_succ`: on the new family `P'` of the
step through box `k + 1`, the member map built from `μ`, the box parameter of box `k` and the slice
`pr` of the entrance of the last piece gives back the new member map
`(τ', y, s) ↦ (τ' k, m (Fin.init τ', y), s)`. -/
private theorem succ_memberMap_apply_eq {X Y W : Type*} [SeminormedAddCommGroup W] {k : ℕ}
    {a a' δ₁' : ℝ} (ha : a' ≤ a)
    {S : Set Y} {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    (hPτ : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ y ∈ S,
      ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k), (P (τ, y, v)).2.1 = τ)
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    (hμ : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ y ∈ S,
      ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k), μ (P (τ, y, v)) = m (τ, y))
    {A₁ : Set (ℝ × X × W)}
    (hm : MapsTo (fun q : (Fin (k + 2) → ℝ) × Y × W ↦
        (q.1 (Fin.last k).castSucc, m (Fin.init q.1, q.2.1), q.2.2))
      ((univ.pi fun _ ↦ Icc 0 a') ×ˢ (S ×ˢ closedBall 0 δ₁')) A₁)
    {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}
    (hν : ∀ q ∈ A₁, ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
      ν q.1 q.2.1 q.2.2 u ∈ closedBall (0 : (D.B k).unstable) (D.r k))
    {pr : (D.B (k + 1)).stable → W}
    (hpr : ∀ q ∈ A₁, ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
      pr (Γ' q.1 q.2.1 q.2.2 u) = q.2.2)
    {σ : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Y × (D.B k).unstable}
    {P' : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Chains M (k + 2)}
    (hsucc : D.IsSuccOfDiscs k a' δ₁' (D.ρ₀ (k + 1)) (D.r (k + 1)) S P m Γ' ν σ P') :
    ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ x ∈ S ×ˢ closedBall (0 : W) δ₁',
      ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
        ((P' (τ', x, v')).2.1 (Fin.last k).castSucc,
          μ (P' (τ', x, v')).init,
          pr ((D.B (k + 1)).readStable ((P' (τ', x, v')).2.2 (Fin.last (k + 1))).1)) =
          (τ' (Fin.last k).castSucc, m (Fin.init τ', x.1), x.2) := by
  rintro τ' hτ' ⟨y, s⟩ ⟨hy, hs⟩ v' hv'
  obtain ⟨u, hu, hσ, hΓu, hentr⟩ := hsucc.exists_entrance τ' hτ' y hy s hs v' hv'
  obtain ⟨h1, h2, h3⟩ := hsucc.apply_eq τ' ((y, s), v')
  have hq := hm (x := (τ', y, s)) ⟨hτ', hy, hs⟩
  have hinit : Fin.init τ' ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a) :=
    mapsTo_finInit_univ_pi (s := fun _ ↦ Icc 0 a') (fun _ ↦ Icc_subset_Icc_right ha) hτ'
  have hνr := hν _ hq u hu
  have hx : ((P (Fin.init τ', y, ν (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s u)).1,
      Fin.init τ',
        (P (Fin.init τ', y, ν (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s u)).2.2) =
      P (Fin.init τ', y, ν (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s u) :=
    Prod.ext rfl (Prod.ext (hPτ _ hinit y hy _ hνr).symm rfl)
  rw [Chains.init_def, h2, h1, h3, hσ, hentr, NegGradientBoxChart.readStable_read _
    (hsucc.mapsTo_addL ⟨hΓu, closedBall_subset_closedBall hsucc.le hu⟩), hpr _ hq u hu, hx,
    hμ _ hinit y hy _ hνr]

/-- A step of the proof of `BoxChainData.IsParamChart.exists_succ`: the new family `P'` of the
step through box `k + 1` has its first pieces determined by the entrance point of its last piece
(`BoxChainData.IsDeterminedByLastEntrance`). Two values with the same `Fin.init τ'` and `(y, s)`
whose last pieces enter at the same point have the same `u`, since box `k + 1` reads its box
injectively, so they continue the same value of `P`. -/
private theorem isDeterminedByLastEntrance_succ_of_discs {X Y W : Type*}
    [SeminormedAddCommGroup W] {k : ℕ} {a' δ₁' : ℝ}
    {S : Set Y} {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    {m : (Fin (k + 1) → ℝ) × Y → X}
    {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}
    {σ : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Y × (D.B k).unstable}
    {P' : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Chains M (k + 2)}
    (hsucc : D.IsSuccOfDiscs k a' δ₁' (D.ρ₀ (k + 1)) (D.r (k + 1)) S P m Γ' ν σ P') :
    D.IsDeterminedByLastEntrance (k + 1) a' (S ×ˢ closedBall 0 δ₁') P' := by
  refine (D.isDeterminedByLastEntrance_def _ _ _ _).2 ?_
  rintro τ hτ τ' hτ' hinit ⟨y, s⟩ ⟨hy, hs⟩ v hv v' hv' he
  obtain ⟨u, hu, hσ, hΓu, hentr⟩ := hsucc.exists_entrance τ hτ y hy s hs v hv
  obtain ⟨u', hu', hσ', hΓu', hentr'⟩ := hsucc.exists_entrance τ' hτ' y hy s hs v' hv'
  have hlast : τ (Fin.last k).castSucc = τ' (Fin.last k).castSucc := by
    simpa only [Fin.init_def] using congrFun hinit (Fin.last k)
  rw [hentr, hentr', ← hinit, ← hlast] at he
  rw [← hinit, ← hlast] at hΓu'
  have huu : u = u' := (Prod.mk.inj ((D.B (k + 1)).injOn_read hsucc.mapsTo_addL
    ⟨hΓu, closedBall_subset_closedBall hsucc.le hu⟩
    ⟨hΓu', closedBall_subset_closedBall hsucc.le hu'⟩ he)).2
  obtain ⟨h1, -, h3⟩ := hsucc.apply_eq τ ((y, s), v)
  obtain ⟨h1', -, h3'⟩ := hsucc.apply_eq τ' ((y, s), v')
  rw [h1, h3, h1', h3', hσ, hσ', huu, hinit, hlast]
  exact ⟨rfl, rfl⟩

/-- A step of the proof of `BoxChainData.IsParamChart.exists_succ`: when the last box parameter
of `τ'` vanishes, the map `σ` of the step through box `k + 1` sends `(τ', (y, s), v')` to
`(y, ν (τ' k) (m (Fin.init τ', y)) s 0)`, whatever `v'`. The last piece is broken, so it enters
at the centre `u = 0` of its disc (`BoxChainData.eq_zero_of_mem_paramChains_of_nonpos`). -/
private theorem sigma_eq_of_last_eq_zero_succ_of_discs {X Y W : Type*} [SeminormedAddCommGroup W]
    {k : ℕ} {a a' δ₁' : ℝ} {S : Set Y}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    {m : (Fin (k + 1) → ℝ) × Y → X} {A₁ : Set (ℝ × X × W)}
    (hm : MapsTo (fun q : (Fin (k + 2) → ℝ) × Y × W ↦
        (q.1 (Fin.last k).castSucc, m (Fin.init q.1, q.2.1), q.2.2))
      ((univ.pi fun _ ↦ Icc 0 a') ×ˢ (S ×ˢ closedBall 0 δ₁')) A₁)
    {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}
    (hΓr : ∀ q ∈ A₁, MapsTo (Γ' q.1 q.2.1 q.2.2) (closedBall 0 (D.ρ₀ (k + 1)))
      (closedBall 0 (D.r (k + 1))))
    (htie : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a'), ∀ y ∈ S,
      ∀ s ∈ closedBall (0 : W) δ₁', ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.ρ₀ (k + 1)),
        ∀ t ∈ Icc 0 a', Γ (k + 1) (P (τ, y, ν (τ (Fin.last k)) (m (τ, y)) s u)).1 τ
            (P (τ, y, ν (τ (Fin.last k)) (m (τ, y)) s u)).2.2 t =
          Γ' (τ (Fin.last k)) (m (τ, y)) s)
    {σ : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Y × (D.B k).unstable}
    {P' : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Chains M (k + 2)}
    (hsucc : D.IsSuccOfDiscs k a' δ₁' (D.ρ₀ (k + 1)) (D.r (k + 1)) S P m Γ' ν σ P')
    (hP'mem : ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ x ∈ S ×ˢ closedBall (0 : W) δ₁',
      ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
        P' (τ', x, v') ∈ D.paramChains Γ (Icc 0 a) (k + 2) ∧ (P' (τ', x, v')).2.1 = τ') :
    ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), τ' (Fin.last (k + 1)) = 0 →
      ∀ y ∈ S, ∀ s ∈ closedBall (0 : W) δ₁',
        ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) (D.r (k + 1)),
          σ (τ', (y, s), v') = (y, ν (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s 0) := by
  intro τ' hτ' hb y hy s hs v' hv'
  obtain ⟨u, hu, hσ, -, hentr⟩ := hsucc.exists_entrance τ' hτ' y hy s hs v' hv'
  obtain ⟨h1, h2, h3⟩ := hsucc.apply_eq τ' ((y, s), v')
  have hq := hm (x := (τ', y, s)) ⟨hτ', hy, hs⟩
  obtain ⟨hmem, hpar⟩ := hP'mem τ' hτ' (y, s) ⟨hy, hs⟩ v' hv'
  have hdisc : Γ (k + 1) (P' (τ', (y, s), v')).1 (Fin.init (P' (τ', (y, s), v')).2.1)
      (Fin.init (P' (τ', (y, s), v')).2.2) ((P' (τ', (y, s), v')).2.1 (Fin.last (k + 1))) =
      Γ' (τ' (Fin.last k).castSucc) (m (Fin.init τ', y)) s := by
    rw [h1, h2, h3, hσ]
    exact htie (Fin.init τ') (mapsTo_finInit_univ_pi (fun _ ↦ subset_rfl) hτ') y hy s hs u hu _
      (hτ' _ (mem_univ _))
  have hu0 : u = 0 := D.eq_zero_of_mem_paramChains_of_nonpos hmem
    (by rw [hpar, hb]) hsucc.mapsTo_addL hsucc.le (hdisc ▸ hΓr _ hq) hu (hdisc ▸ hentr)
  rw [hσ, hu0]

variable {D} in
/-- A step of the proof of `BoxChainData.IsParamChart.exists_succ`: for `a' ≤ a` and `a' ≤ τ₁`,
the new member map `(τ', y, s) ↦ (τ' k, m (Fin.init τ', y), s)` maps
`[0, a'] ^ (k + 2) × S × closedBall 0 δ₁'` into `[0, τ₁] × A × closedBall 0 δ₁'`, since the member
map `m` of the exit graphs maps `[0, a] ^ (k + 1) × S` into `A`. -/
private theorem HasChainExitGraphs.mapsTo_succ {X Y W : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [SeminormedAddCommGroup W] {k : ℕ} {a : ℝ} {S : Set Y}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀) {a' τ₁ δ₁' : ℝ} (ha : a' ≤ a)
    (hτ₁ : a' ≤ τ₁) :
    MapsTo (fun q : (Fin (k + 2) → ℝ) × Y × W ↦
        (q.1 (Fin.last k).castSucc, m (Fin.init q.1, q.2.1), q.2.2))
      ((univ.pi fun _ ↦ Icc 0 a') ×ˢ (S ×ˢ closedBall 0 δ₁'))
      (Icc 0 τ₁ ×ˢ A ×ˢ closedBall 0 δ₁') := by
  rintro ⟨τ', y, s⟩ ⟨hτ', hy, hs⟩
  exact ⟨⟨(hτ' _ (mem_univ _)).1, (hτ' _ (mem_univ _)).2.trans hτ₁⟩,
    hE.mapsTo ⟨mapsTo_finInit_univ_pi (s := fun _ ↦ Icc 0 a')
      (fun _ ↦ Icc_subset_Icc_right ha) hτ', hy⟩, hs⟩

/-- A step of the proof of `BoxChainData.IsParamChart.exists_succ`: let `D'` be `D` with entrance
radius `ρ₂ ≤ r'`, radius `r'` and transition time `T` at box `k + 1`
(`BoxChainData.updateBox`). Then the disc `D'.succDisc μ Γ' pr`, put at box `k + 1` of `Γ`, is
`Γ' (τ k) (m (τ, y)) s` at every box parameter in `[0, a']` on the chain
`P (τ, y, ν (τ k) (m (τ, y)) s u)`, for `τ ∈ [0, a'] ^ (k + 1)`, `y ∈ S`, `‖s‖ ≤ δ₁'` and
`‖u‖ ≤ ρ₂`, as `BoxChainData.exists_continuousOn_mem_paramChains_succ_of_discs` asks of the
discs. This is `BoxChainData.apply_eq_of_eq_succDisc` for `D'`, with the hypotheses stated for
`D`. -/
private theorem apply_eq_succDisc_updateBox {X Y W : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [SeminormedAddCommGroup W] {k : ℕ} {a a' δ₁' ρ₂ r' T T₀ : ℝ}
    (ha : a' ≤ a) (hρr : ρ₂ ≤ r')
    (hread' : MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ closedBall (0 : (D.B (k + 1)).unstable) r')
      (D.B (k + 1)).q.target)
    {S : Set Y} {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    (hP : D.IsParamChart Γ k a S G P) {A : Set X} {m : (Fin (k + 1) → ℝ) × Y → X}
    {μ : Chains M (k + 1) → X} {γ : X → (D.B k).unstable → (D.B k).stable}
    {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀) {A₁ : Set (ℝ × X × W)}
    (hm : MapsTo (fun q : (Fin (k + 2) → ℝ) × Y × W ↦
        (q.1 (Fin.last k).castSucc, m (Fin.init q.1, q.2.1), q.2.2))
      ((univ.pi fun _ ↦ Icc 0 a') ×ˢ (S ×ˢ closedBall 0 δ₁')) A₁)
    {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}
    (hν : ∀ q ∈ A₁, ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) ρ₂,
      ν q.1 q.2.1 q.2.2 u ∈ closedBall (0 : (D.B k).unstable) (D.r k) ∧
        negGradientFlow g hf T ((D.B k).read
          (h q.2.1 q.1 (ν q.1 q.2.1 q.2.2 u), ν q.1 q.2.1 q.2.2 u)) =
          (D.B (k + 1)).read (Γ' q.1 q.2.1 q.2.2 u, u))
    (hΓr : ∀ q ∈ A₁, MapsTo (Γ' q.1 q.2.1 q.2.2) (closedBall 0 ρ₂) (closedBall 0 r'))
    {pr : (D.B (k + 1)).stable → W}
    (hpr : ∀ q ∈ A₁, ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) ρ₂,
      pr (Γ' q.1 q.2.1 q.2.2 u) = q.2.2) :
    ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a'), ∀ y ∈ S,
      ∀ s ∈ closedBall (0 : W) δ₁', ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) ρ₂,
        ∀ t ∈ Icc 0 a', Function.update Γ (k + 1)
            ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr) (k + 1)
            (P (τ, y, ν (τ (Fin.last k)) (m (τ, y)) s u)).1 τ
            (P (τ, y, ν (τ (Fin.last k)) (m (τ, y)) s u)).2.2 t =
          Γ' (τ (Fin.last k)) (m (τ, y)) s := by
  have hP₁ := hP.updateBox k.lt_succ_self ρ₂ r' T
  have hE₁ := hE.updateBox k.lt_succ_self ρ₂ r' T
  set D' := D.updateBox (k + 1) ρ₂ r' T
  have hr : D'.r (k + 1) = r' := D.r_updateBox_self _ _ _ _
  have hrk : D'.r k = D.r k := D.r_updateBox_of_ne (by omega) _ _ _
  have hTT : D'.T (k + 1) = T := D.T_updateBox_self _ _ _ _
  rw [← hrk, ← hTT] at hν
  rw [← hr] at hread' hΓr hρr
  exact D'.apply_eq_of_eq_succDisc ha hρr hread' hP₁.snd_fst_apply hE₁.read_exit hE₁.apply_eq hm
    hν hΓr hpr (Function.update_self _ _ _)

/-- The step through box `k + 1` once the data at the new box are given, in the form of the
conclusion of `BoxChainData.exists_continuousOn_mem_paramChains_succ_of_discs`, for the data
`D'`, which is `D` with entrance radius `ρ₂`, radius `r'` and transition time `T` at box `k + 1`
(`BoxChainData.updateBox`), and for `Γ` with the disc `D'.succDisc μ Γ' pr` at box `k + 1`: the
new family `P'` is a parametrization of `succChains` (`BoxChainData.IsParamChart`), it has exit
graphs `h₁` along it (`BoxChainData.HasChainExitGraphs`), its first pieces are determined by the
entrance point of its last piece (`BoxChainData.IsDeterminedByLastEntrance`), they do not depend
on the exit at a broken last box (`BoxChainData.IsIndependentOfExitAtBrokenLast`), and at
`τ' = 0` it continues `P (0, y, z)`. The step from the discs (`BoxChainData.IsSuccOfDiscs`) is
stated for `D`, with the radii `ρ₂` and `r'`. -/
private theorem isParamChart_succ_aux (hΦ : D.ReadsFlow) {X Y W : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [SeminormedAddCommGroup W] [ProperSpace W] {k : ℕ}
    {a a' δ₁' T₀ T₁ ρ₂ r' T : ℝ} (hr' : r' ≤ D.r (k + 1)) (ha' : 0 < a') (ha : a' ≤ a)
    (haT₀ : a' ≤ Real.exp (-T₀)) (hT₁ : 0 ≤ T₁) (he : a' ≤ Real.exp (-T₁)) (hδ₁' : 0 ≤ δ₁')
    (hρ₀ : 0 ≤ ρ₂)
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    (hS : ∀ y : (D.B (k + 1)).stable, ‖y‖ ≤ r' →
      (D.B (k + 1)).read (y, 0) ∈ (negGradientFlow g hf).stableSet (D.c (k + 1 + 1)))
    (hU : ∀ y : (D.B (k + 1)).unstable, ‖y‖ ≤ r' →
      (D.B (k + 1)).read (0, y) ∈ (negGradientFlow g hf).unstableSet (D.c (k + 1 + 1)))
    {S : Set Y} {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    (hP : D.IsParamChart Γ k a S G P) {A : Set X} {m : (Fin (k + 1) → ℝ) × Y → X}
    {μ : Chains M (k + 1) → X} {γ : X → (D.B k).unstable → (D.B k).stable}
    {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀) {A₁ : Set (ℝ × X × W)}
    (hA₁ : IsCompact A₁)
    (hmc : ContinuousOn (fun q : (Fin (k + 2) → ℝ) × Y × W ↦
        (q.1 (Fin.last k).castSucc, m (Fin.init q.1, q.2.1), q.2.2))
      ((univ.pi fun _ ↦ Icc 0 a') ×ˢ (S ×ˢ closedBall 0 δ₁')))
    (hm : MapsTo (fun q : (Fin (k + 2) → ℝ) × Y × W ↦
        (q.1 (Fin.last k).castSucc, m (Fin.init q.1, q.2.1), q.2.2))
      ((univ.pi fun _ ↦ Icc 0 a') ×ˢ (S ×ˢ closedBall 0 δ₁')) A₁)
    {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}
    (hν : ∀ q ∈ A₁, ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) ρ₂,
      ν q.1 q.2.1 q.2.2 u ∈ closedBall (0 : (D.B k).unstable) (D.r k) ∧
        negGradientFlow g hf T ((D.B k).read
          (h q.2.1 q.1 (ν q.1 q.2.1 q.2.2 u), ν q.1 q.2.1 q.2.2 u)) =
          (D.B (k + 1)).read (Γ' q.1 q.2.1 q.2.2 u, u))
    (hΓr : ∀ q ∈ A₁, MapsTo (Γ' q.1 q.2.1 q.2.2) (closedBall 0 ρ₂) (ball 0 r' \ {0}))
    {pr : (D.B (k + 1)).stable → W}
    (hpr : ∀ q ∈ A₁, ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) ρ₂,
      pr (Γ' q.1 q.2.1 q.2.2 u) = q.2.2)
    {h₁ : ℝ × X × W → ℝ → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    (hh₁ : IsBoxExitGraphs (D.Φ (k + 1)) r' ρ₂ T₁ (fun q ↦ Γ' q.1 q.2.1 q.2.2) A₁ h₁)
    {σ : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Y × (D.B k).unstable}
    (hσm : MapsTo σ ((univ.pi fun _ ↦ Icc 0 a') ×ˢ
      ((S ×ˢ closedBall 0 δ₁') ×ˢ closedBall 0 r')) (S ×ˢ closedBall 0 (D.r k)))
    {P' : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Chains M (k + 2)}
    (hsucc : D.IsSuccOfDiscs k a' δ₁' ρ₂ r' S P m Γ' ν σ P')
    (hP'c : ContinuousOn P' ((univ.pi fun _ ↦ Icc 0 a') ×ˢ
      ((S ×ˢ closedBall 0 δ₁') ×ˢ closedBall 0 r')))
    (hP'inj : InjOn P' ((univ.pi fun _ ↦ Icc 0 a') ×ˢ
      ((S ×ˢ closedBall 0 δ₁') ×ˢ closedBall 0 r')))
    (hP'mem : ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ x ∈ S ×ˢ closedBall (0 : W) δ₁',
      ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) r',
        P' (τ', x, v') ∈ (D.updateBox (k + 1) ρ₂ r' T).paramChains (Function.update Γ (k + 1)
          ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr)) (Icc 0 a) (k + 2) ∧
        (P' (τ', x, v')).2.1 = τ')
    (hP'h : ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ x ∈ S ×ˢ closedBall (0 : W) δ₁',
      ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) r',
        ((P' (τ', x, v')).2.2 (Fin.last (k + 1))).2 = (D.B (k + 1)).read
          (h₁ (τ' (Fin.last k).castSucc, m (Fin.init τ', x.1), x.2) (τ' (Fin.last (k + 1))) v',
            v'))
    {z : (D.B k).unstable}
    (hνz : ∀ p ∈ A, ν 0 p 0 0 = z) :
    (D.updateBox (k + 1) ρ₂ r' T).IsParamChart
        (Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr)) (k + 1) a'
        (S ×ˢ closedBall 0 δ₁') ((D.updateBox (k + 1) ρ₂ r' T).succChains G
          (Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr))
          a' δ₁' pr) P' ∧
      (D.updateBox (k + 1) ρ₂ r' T).HasChainExitGraphs (k + 1) a' (S ×ˢ closedBall 0 δ₁') P' A₁
        (fun q ↦ (q.1 (Fin.last k).castSucc, m (Fin.init q.1, q.2.1), q.2.2))
        (fun x ↦ (x.2.1 (Fin.last k).castSucc, μ x.init,
          pr ((D.B (k + 1)).readStable (x.2.2 (Fin.last (k + 1))).1)))
        (fun q ↦ Γ' q.1 q.2.1 q.2.2) h₁ T₁ ∧
      (D.updateBox (k + 1) ρ₂ r' T).IsDeterminedByLastEntrance (k + 1) a'
        (S ×ˢ closedBall 0 δ₁') P' ∧
      (D.updateBox (k + 1) ρ₂ r' T).IsIndependentOfExitAtBrokenLast (k + 1) a'
        (S ×ˢ closedBall 0 δ₁') P' ∧
      ∀ y ∈ S, ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) r',
        (P' (0, (y, 0), v')).1 = (P (0, y, z)).1 ∧
          Fin.init (P' (0, (y, 0), v')).2.2 = (P (0, y, z)).2.2 := by
  have ha₁ : a' ≤ 1 := haT₀.trans (Real.exp_le_one_iff.2 (neg_nonpos.2 hE.nonneg))
  have hP' := hsucc.apply_eq
  have hΓr' : ∀ q ∈ A₁, MapsTo (Γ' q.1 q.2.1 q.2.2) (closedBall 0 ρ₂) (closedBall 0 r') :=
    fun q hq ↦ (hΓr q hq).mono_right (sdiff_subset.trans ball_subset_closedBall)
  have htie := D.apply_eq_succDisc_updateBox ha hsucc.le hsucc.mapsTo_addL hP hE hm hν hΓr' hpr
  -- The radii and the transition time of box `k + 1` are those of the data `D'`.
  have hP₁ := (hP.updateBox k.lt_succ_self ρ₂ r' T).update_of_lt k.lt_succ_self
    ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr)
  have hE₁ := hE.updateBox k.lt_succ_self ρ₂ r' T
  have hΦ₁ := hΦ.updateBox hr' ρ₂ T
  set D' := D.updateBox (k + 1) ρ₂ r' T
  have hD : D'.ρ₀ (k + 1) = ρ₂ := D.ρ₀_updateBox_self _ _ _ _
  have hr : D'.r (k + 1) = r' := D.r_updateBox_self _ _ _ _
  have hrk : D'.r k = D.r k := D.r_updateBox_of_ne (by omega) _ _ _
  have hTT : D'.T (k + 1) = T := D.T_updateBox_self _ _ _ _
  rw [← hTT] at hν
  simp only [← hr, ← hrk, ← hD] at hread hS hU hν hΓr hΓr' hpr hh₁ hσm hP'c hP'inj ⊢
  simp only [← hr, ← hD] at hP'mem hP'h htie hρ₀
  replace hΓr : ∀ q ∈ A₁, MapsTo (Γ' q.1 q.2.1 q.2.2) (closedBall 0 (D'.ρ₀ (k + 1)))
      (closedBall 0 (D'.r (k + 1)) \ {0}) := fun q hq ↦
    (hΓr q hq).mono_right (sdiff_subset_sdiff_left ball_subset_closedBall)
  -- The step from the discs, for the radii of box `k + 1` of the data `D'`.
  replace hsucc : D'.IsSuccOfDiscs k a' δ₁' (D'.ρ₀ (k + 1)) (D'.r (k + 1)) S P m Γ' ν σ P' := by
    rw [hD, hr]
    exact hsucc.updateBox (k + 1) ρ₂ r' T
  have hσ0 := D'.sigma_eq_of_last_eq_zero_succ_of_discs hm hΓr' htie hsucc hP'mem
  refine ⟨⟨hP₁.isCompact.prod (isCompact_closedBall _ _), ha', hP'c, hP'inj,
    fun ⟨τ', x, v'⟩ hq ↦ ?_, fun ⟨τ', x, v'⟩ hq ↦ (hP'mem τ' hq.1 x hq.2.1 v' hq.2.2).2, ?_,
    D'.eq_zero_iff_mem_stableSet_and_mem_unstableSet_succ_of_discs hΦ₁ ha ha₁ hP₁.eq_zero_iff hσm
      hP'mem hS hU hρ₀ (fun τ' hτ' y hy s hs ↦ hm (x := (τ', y, s)) ⟨hτ', hy, hs⟩) hΓr hsucc
      htie⟩, ⟨hA₁, hT₁, hh₁, hmc, hm, hP'h, ?_⟩, ?_, ?_, ?_⟩
  · -- The new chains have box parameters in `[0, a']`.
    obtain ⟨hmem, hpar⟩ := hP'mem τ' hq.1 x hq.2.1 v' hq.2.2
    exact D'.mem_pieceChains_of_forall_mem hmem fun j ↦ by rw [hpar]; exact hq.1 j (mem_univ j)
  · -- The positive part of the new cube parametrizes `succChains`.
    rw [← hP₁.image_eq]
    refine D'.image_eq_succChains hΦ₁ ha (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ha))
      haT₀ hT₁ he le_rfl hread hP₁.snd_fst_apply hE₁ hm hν hΓr' hpr hh₁
      (Function.update_self _ _ _) hsucc hP'mem hP'h
  · -- The member map on the new chains gives back the new member map.
    exact D'.succ_memberMap_apply_eq ha hP₁.snd_fst_apply hE₁.apply_eq hm
      (fun q hq u hu ↦ (hν q hq u hu).1) hpr hsucc
  · exact D'.isDeterminedByLastEntrance_succ_of_discs hsucc
  · -- At a broken last box, `σ` does not depend on `v'`, so neither do the first pieces.
    refine (D'.isIndependentOfExitAtBrokenLast_def _ _ _ _).2 ?_
    rintro τ' hτ' hb ⟨y, s⟩ ⟨hy, hs⟩ v hv v' hv'
    obtain ⟨h1, -, h3⟩ := hP' τ' ((y, s), v)
    obtain ⟨h1', -, h3'⟩ := hP' τ' ((y, s), v')
    rw [h1, h3, h1', h3', hσ0 τ' hτ' hb y hy s hs v hv, hσ0 τ' hτ' hb y hy s hs v' hv']
    exact ⟨rfl, rfl⟩
  · -- At `τ' = 0` the new chains continue the chains of `P` at `τ = 0` and `v = z`.
    intro y hy v' hv'
    have h0 : (0 : Fin (k + 2) → ℝ) ∈ univ.pi fun _ ↦ Icc 0 a' := fun _ _ ↦ ⟨le_rfl, ha'.le⟩
    have hinit0 : Fin.init (0 : Fin (k + 2) → ℝ) = 0 := by ext; simp [Fin.init_def]
    obtain ⟨h1, -, h3⟩ := hP' 0 ((y, 0), v')
    rw [hσ0 0 h0 rfl y hy 0 (mem_closedBall_self hδ₁') v' hv', hinit0, Pi.zero_apply,
      hνz _ (hE.mapsTo ⟨fun _ _ ↦ ⟨le_rfl, hP.pos.le⟩, hy⟩)] at h1 h3
    exact ⟨h1, h3⟩

/-- A step of the proof of `BoxChainData.IsParamChart.exists_succ`: if `‖v‖ ≤ r k` and the
transition of time `T` carries the exit point of box `k` read from `(h p 0 v, v)`, with `p` a
member of exit graphs `h`, to the point of box `k + 1` read from `(w, 0)`, where `w` is the
stable vector read as the entrance vector `z'` of the orbit of the exit vector `z`, then
`v = z`, since an exit graph vanishes at `τ = 0`. -/
private theorem eq_of_negGradientFlow_read_exitGraph_zero {X : Type*} [TopologicalSpace X]
    {k : ℕ} {A : Set X} {γ : X → (D.B k).unstable → (D.B k).stable}
    {h : X → ℝ → (D.B k).unstable → (D.B k).stable} {T₀ : ℝ}
    (hh : IsBoxExitGraphs (D.Φ k) (D.r k) (D.ρ₀ k) T₀ γ A h)
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    {z : (D.B k).unstable} (hzδ : ‖z‖ < D.r k) {z' : E} (hPz' : z' ∈ range (D.B (k + 1)).P)
    {T : ℝ} (hTz : negGradientFlow g hf T ((D.B k).q.symm ((D.B k).unstableEquivKer z)) =
      (D.B (k + 1)).q.symm z')
    {p : X} (hp : p ∈ A) {w : (D.B (k + 1)).stable}
    (hw : w = (D.B (k + 1)).stableEquivRange.symm ⟨z', hPz'⟩) {v : (D.B k).unstable}
    (hflow : v ∈ closedBall 0 (D.r k) ∧
      negGradientFlow g hf T ((D.B k).read (h p 0 v, v)) = (D.B (k + 1)).read (w, 0)) :
    v = z := by
  obtain ⟨hv, hflow⟩ := hflow
  rw [hh.apply_zero hp hv, hw] at hflow
  have h0 := mem_closedBall_self (x := (0 : (D.B k).stable)) ((norm_nonneg z).trans hzδ.le)
  exact (D.B k).eq_of_negGradientFlow_read_eq (D.B (k + 1))
    (hread ⟨h0, mem_closedBall_zero_iff.2 hzδ.le⟩) (hread ⟨h0, hv⟩) hPz' hTz hflow

/-- **The output of the step through box `k + 1`.** For the data `D' = D.updateBox (k + 1) ρ₂ r' T`
with entrance radius `ρ₂`, radius `r'` and transition time `T` at box `k + 1`, discs `Γ'` of box
`k + 1` with slice coordinate `pr`, and `Γ₁` the discs `Γ` with `D'.succDisc μ Γ' pr` at box
`k + 1`, this says that the map `P'` continues the parametrization `P` of chains through the
first `k + 1` boxes, with exit graphs `h` of box `k` over `A` and broken chain at the exit vector
`z`, to a parametrization of the set `G'` of chains through the first `k + 2` boxes:
* `a' ≤ e ^ (-T₁)` and `a' ≤ τ₁`;
* `P'` parametrizes `G'` by the cube `[0, a'] ^ (k + 2) × S' × closedBall 0 r'`
  (`BoxChainData.IsParamChart`);
* it has the exit graphs `h₁` of box `k + 1` along it, over the compact set
  `[0, τ₁] × A × closedBall 0 δ₁'` of members, for the member maps
  `(τ', y, s) ↦ (τ' k, m (Fin.init τ', y), s)` and
  `x ↦ (x.2.1 k, μ (initial part of x), pr (readStable (entrance of the last piece of x)))`;
* over `S'`, the first point and first `k + 1` pieces of `P'` are determined by the entrance
  point of the last piece (`BoxChainData.IsDeterminedByLastEntrance`), and do not depend on the
  exit when the last box parameter vanishes (`BoxChainData.IsIndependentOfExitAtBrokenLast`);
* at `τ' = 0`, for `y ∈ S`, `s = 0` and `‖v'‖ ≤ r'`, the chain `P' (0, (y, 0), v')` has the first
  point and the first `k + 1` pieces of the broken chain `P (0, y, z)`;
* on the whole cube `[0, a'] ^ (k + 2) × S' × closedBall 0 r'`, each chain `P' (τ', (y, s), v')`
  has the first point and the first `k + 1` pieces of a chain `P (Fin.init τ', y, v)` with
  `‖v‖ ≤ r k`;
* for every member `(τ, p, s)` of `[0, τ₁] × A × closedBall 0 δ₁'` and `‖u‖ ≤ ρ₂`, the exit
  vector `ν τ p s u` has norm at most `r k`, the transition `negGradientFlow g hf T` carries the
  point read from `(h p τ (ν τ p s u), ν τ p s u)` in box `k` to the point read from
  `(Γ' τ p s u, u)` in box `k + 1`, and `pr (Γ' τ p s u) = s`;
* for every such member, the disc `Γ' τ p s` maps the closed ball of radius `ρ₂` into the open
  ball of radius `r'` with `0` removed;
* the discs are jointly continuous: `(q, u) ↦ Γ' q.1 q.2.1 q.2.2 u` is continuous on
  `([0, τ₁] × A × closedBall 0 δ₁') × closedBall 0 ρ₂`;
* for `τ ∈ [0, a']` and `p ∈ A`, every exit vector `v` with `‖v - z‖ ≤ ε'` is `ν τ p s u` for
  some `‖s‖ ≤ δ₁'` and `‖u‖ ≤ ρ₂`;
* every chain of `D'` along `Γ₁` with box parameters `τ' ∈ [0, a'] ^ (k + 2)` that continues a
  chain `P (Fin.init τ', y, v)` with `y ∈ S` and `‖v - z‖ ≤ ε'` is `P' (τ', (y, s), v')` for some
  `‖s‖ ≤ δ₁'` and `‖v'‖ ≤ r'`, where `s` is the slice coordinate `pr` of the entrance point of
  the last piece of the chain.

`BoxChainData.IsParamChart.exists_succ` gives it with `S' = S × closedBall 0 δ₁'` and `G'` the
chains `succChains`. -/
structure IsSuccChart
    (Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable)
    {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [SeminormedAddCommGroup W]
    (k : ℕ) (ρ₂ r' T : ℝ) (z : (D.B k).unstable) (S : Set Y)
    (P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)) (A : Set X)
    (m : (Fin (k + 1) → ℝ) × Y → X) (μ : Chains M (k + 1) → X)
    (h : X → ℝ → (D.B k).unstable → (D.B k).stable) (pr : (D.B (k + 1)).stable → W)
    (S' : Set (Y × W)) (G' : Set (Chains M (k + 2))) (δ₁' τ₁ a' T₁ : ℝ)
    (Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable)
    (h₁ : ℝ × X × W → ℝ → (D.B (k + 1)).unstable → (D.B (k + 1)).stable)
    (P' : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Chains M (k + 2)) (ε' : ℝ)
    (ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable) : Prop where
  le_exp_neg : a' ≤ Real.exp (-T₁)
  le_τ₁ : a' ≤ τ₁
  isParamChart : (D.updateBox (k + 1) ρ₂ r' T).IsParamChart
    (Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr)) (k + 1) a' S' G'
    P'
  hasChainExitGraphs : (D.updateBox (k + 1) ρ₂ r' T).HasChainExitGraphs
    (k + 1) a' S' P' (Icc 0 τ₁ ×ˢ A ×ˢ closedBall 0 δ₁')
    (fun q ↦ (q.1 (Fin.last k).castSucc, m (Fin.init q.1, q.2.1), q.2.2))
    (fun x ↦ (x.2.1 (Fin.last k).castSucc, μ x.init,
      pr ((D.B (k + 1)).readStable (x.2.2 (Fin.last (k + 1))).1)))
    (fun q ↦ Γ' q.1 q.2.1 q.2.2) h₁ T₁
  isDeterminedByLastEntrance :
    (D.updateBox (k + 1) ρ₂ r' T).IsDeterminedByLastEntrance (k + 1) a' S' P'
  isIndependentOfExitAtBrokenLast :
    (D.updateBox (k + 1) ρ₂ r' T).IsIndependentOfExitAtBrokenLast (k + 1) a' S' P'
  broken : ∀ y ∈ S, ∀ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) r',
    (P' (0, (y, 0), v')).1 = (P (0, y, z)).1 ∧
      Fin.init (P' (0, (y, 0), v')).2.2 = (P (0, y, z)).2.2
  exists_init_eq : ∀ q ∈ (univ.pi fun _ ↦ Icc 0 a') ×ˢ (S' ×ˢ closedBall 0 r'),
    ∃ v ∈ closedBall (0 : (D.B k).unstable) (D.r k),
      (P' q).1 = (P (Fin.init q.1, q.2.1.1, v)).1 ∧
        Fin.init (P' q).2.2 = (P (Fin.init q.1, q.2.1.1, v)).2.2
  exit_mem : ∀ q ∈ Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : W) δ₁',
    ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) ρ₂,
    ν q.1 q.2.1 q.2.2 u ∈ closedBall (0 : (D.B k).unstable) (D.r k)
  negGradientFlow_read_eq : ∀ q ∈ Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : W) δ₁',
    ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) ρ₂,
    negGradientFlow g hf T ((D.B k).read
      (h q.2.1 q.1 (ν q.1 q.2.1 q.2.2 u), ν q.1 q.2.1 q.2.2 u)) =
      (D.B (k + 1)).read (Γ' q.1 q.2.1 q.2.2 u, u)
  pr_disc : ∀ q ∈ Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : W) δ₁',
    ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) ρ₂, pr (Γ' q.1 q.2.1 q.2.2 u) = q.2.2
  mapsTo_disc : ∀ q ∈ Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : W) δ₁',
    MapsTo (Γ' q.1 q.2.1 q.2.2) (closedBall 0 ρ₂) (ball 0 r' \ {0})
  continuousOn_disc : ContinuousOn (fun x : (ℝ × X × W) × (D.B (k + 1)).unstable ↦
      Γ' x.1.1 x.1.2.1 x.1.2.2 x.2)
    ((Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : W) δ₁') ×ˢ closedBall 0 ρ₂)
  exists_exit_eq : ∀ τ ∈ Icc 0 a', ∀ p ∈ A, ∀ v ∈ closedBall z ε',
    ∃ s ∈ closedBall (0 : W) δ₁', ∃ u ∈ closedBall (0 : (D.B (k + 1)).unstable) ρ₂, ν τ p s u = v
  exists_eq_of_continues : ∀ τ' ∈ univ.pi (fun _ : Fin (k + 2) ↦ Icc 0 a'), ∀ y ∈ S,
    ∀ v ∈ closedBall z ε',
    ∀ x ∈ (D.updateBox (k + 1) ρ₂ r' T).paramChains
      (Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr))
      (Icc 0 a') (k + 2),
    x.2.1 = τ' → P (Fin.init τ', y, v) = (x.1, Fin.init τ', Fin.init x.2.2) →
    ∃ s ∈ closedBall (0 : W) δ₁', ∃ v' ∈ closedBall (0 : (D.B (k + 1)).unstable) r',
      x = P' (τ', (y, s), v') ∧ s = pr ((D.B (k + 1)).readStable (x.2.2 (Fin.last (k + 1))).1)

section IsSuccChart

variable {D} {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [SeminormedAddCommGroup W] {k : ℕ} {ρ₂ r' T : ℝ} {z : (D.B k).unstable} {S : Set Y}
  {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
  {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
  {h : X → ℝ → (D.B k).unstable → (D.B k).stable} {pr : (D.B (k + 1)).stable → W}
  {S' : Set (Y × W)} {G' : Set (Chains M (k + 2))} {δ₁' τ₁ a' T₁ : ℝ}
  {Γ' : ℝ → X → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
  {h₁ : ℝ × X × W → ℝ → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
  {P' : (Fin (k + 2) → ℝ) × (Y × W) × (D.B (k + 1)).unstable → Chains M (k + 2)} {ε' : ℝ}
  {ν : ℝ → X → W → (D.B (k + 1)).unstable → (D.B k).unstable}

/-- For a step through box `k + 1`, with the entrance radius and the transition time of box
`k + 1` taken from `D.updateBox (k + 1) ρ₂ r' T`: for every member `q` of
`[0, τ₁] × A × closedBall 0 δ₁'` and every `u` in the closed ball of that entrance radius, the
transition of that time carries the point read from `(h q.2.1 q.1 (ν q u), ν q u)` in box `k` to
the point read from `(Γ' q u, u)` in box `k + 1`, and `pr (Γ' q u) = q.2.2`. -/
theorem IsSuccChart.negGradientFlow_read_eq_updateBox
    (hs : D.IsSuccChart Γ k ρ₂ r' T z S P A m μ h pr S' G' δ₁' τ₁ a' T₁ Γ' h₁ P' ε' ν) :
    ∀ q ∈ Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : W) δ₁',
    ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) ((D.updateBox (k + 1) ρ₂ r' T).ρ₀ (k + 1)),
      negGradientFlow g hf ((D.updateBox (k + 1) ρ₂ r' T).T (k + 1)) ((D.B k).read
          (h q.2.1 q.1 (ν q.1 q.2.1 q.2.2 u), ν q.1 q.2.1 q.2.2 u)) =
        (D.B (k + 1)).read (Γ' q.1 q.2.1 q.2.2 u, u) ∧
      pr (Γ' q.1 q.2.1 q.2.2 u) = q.2.2 := fun q hq u hu ↦ by
  rw [D.ρ₀_updateBox_self] at hu
  rw [D.T_updateBox_self]
  exact ⟨hs.negGradientFlow_read_eq q hq u hu, hs.pr_disc q hq u hu⟩

/-- For a step through box `k + 1`, the disc `Γ' q` of every member `q` of
`[0, τ₁] × A × closedBall 0 δ₁'` maps the closed ball of radius `ρ₂` into the closed ball of
radius `r'`. -/
theorem IsSuccChart.mapsTo_closedBall
    (hs : D.IsSuccChart Γ k ρ₂ r' T z S P A m μ h pr S' G' δ₁' τ₁ a' T₁ Γ' h₁ P' ε' ν) :
    ∀ q ∈ Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : W) δ₁',
      MapsTo (Γ' q.1 q.2.1 q.2.2) (closedBall 0 ρ₂) (closedBall 0 r') := fun q hq ↦
  (hs.mapsTo_disc q hq).mono_right (sdiff_subset.trans ball_subset_closedBall)

/-- For a step through box `k + 1`, the disc `Γ' q` of every member `q` of
`[0, τ₁] × A × closedBall 0 δ₁'` maps the closed ball of the entrance radius of box `k + 1` of
`D.updateBox (k + 1) ρ₂ r' T` into the closed ball of its radius. -/
theorem IsSuccChart.mapsTo_closedBall_updateBox
    (hs : D.IsSuccChart Γ k ρ₂ r' T z S P A m μ h pr S' G' δ₁' τ₁ a' T₁ Γ' h₁ P' ε' ν) :
    ∀ q ∈ Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : W) δ₁',
      MapsTo (Γ' q.1 q.2.1 q.2.2) (closedBall 0 ((D.updateBox (k + 1) ρ₂ r' T).ρ₀ (k + 1)))
        (closedBall 0 ((D.updateBox (k + 1) ρ₂ r' T).r (k + 1))) := fun q hq ↦ by
  rw [D.ρ₀_updateBox_self, D.r_updateBox_self]
  exact hs.mapsTo_closedBall q hq

end IsSuccChart

/-- **The hypotheses of the step through box `k + 1` on the boxes `k` and `k + 1`.** At box `k`
and for chart radii `ρ` and `ρ'`:
* `c (k + 1)` and `c (k + 2)` are critical points of `f`, and `c (k + 2)` is nondegenerate of
  Morse index neither `0` nor `finrank ℝ E`;
* `ρ' > 0`, the closed ball of radius `ρ` lies in the target of the chart of box `k`, which reads
  the unstable set of `c (k + 1)` there as the kernel of `P`, and the closed ball of radius `ρ'`
  lies in the target of the chart of box `k + 1`, which reads the stable set of `c (k + 2)` there
  as the range of `P`.

These are the hypotheses of `BoxChainData.IsParamChart.exists_succ` on the critical points
`c (k + 1)`, `c (k + 2)` and on the charts of boxes `k` and `k + 1` on the closed balls of radii
`ρ` and `ρ'`; `BoxChainData.IsBrokenChainStep` extends them. -/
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

/-- **The step of the gluing through one more box, as a parametrization of the next chains, with
the slope chosen first.** Let `P` parametrize a set `G` of chains through the first `k + 1` boxes
by the cube `[0, a] ^ (k + 1) × S × closedBall 0 (r k)` (`BoxChainData.IsParamChart`), with exit
graphs `h` of box `k` along it for the member maps `m` and `μ`
(`BoxChainData.HasChainExitGraphs`). Take the hypotheses of
`BoxChainData.exists_continuousOn_mem_paramChains_succ` at the boxes `k` and `k + 1`, those on
the critical points `c (k + 1)`, `c (k + 2)` and on the charts of boxes `k` and `k + 1` on the
closed balls of radii `ρ` and `ρ'` as `BoxChainData.IsSuccStep`: in particular `c (k + 2)` is
nondegenerate of Morse index neither `0` nor `finrank ℝ E`, and the orbit
through the point `x` read from the exit vector `z` of box `k` tends to `c (k + 2)`.

Then there are a slope bound `L'` and a time `T₂` such that the entrance point
`(D.B (k + 1)).q (φ T x)` tends to `0` as `T → ∞`, and for every transition time `T ≥ T₂` the
point `φ T x` lies in the source of `(D.B (k + 1)).q` and is read there in the range of
`(D.B (k + 1)).P` with norm less than `ρ'`, and for the entrance vector `z'` and the tangent
space `V` that `T` gives, there are a complement `C` of the slice space `W = V.comap inl` and the
slice coordinate `pr`, the projection of `w - w₀` onto `W` along `C`, `w₀` the stable vector read
as `z'`, with the following property. For every radius `r' ≤ r (k + 1)` of box `k + 1` at which
the chart of box `k + 1` reads its box, `Φ (k + 1)` is a continuous box semiflow, the axes of box
`k + 1` lie in the stable and unstable sets of `c (k + 2)`, and `w₀ ≠ 0` lies in the open ball of
radius `r'`, and for every neighbourhood `O` of `φ T x`, there are `δ₁', δ₂' > 0` such that, for
every entrance radius `ρ₂ ∈ (0, min δ₂' r']` and all box estimates at box `k + 1` of radius `r'`
with slope bound at least `L'`, there are `τ₁ > 0`, `a' ∈ (0, a]`, `T₁`, discs `Γ'`, exit graphs
`h₁`, a map
`P'`, `ε' > 0` and an exit coordinate `ν` that form a step through box `k + 1` for the data
`D` with entrance radius `ρ₂`, radius `r'` and transition time `T` at box `k + 1`
(`BoxChainData.IsSuccChart`), with the parameters `S × closedBall 0 δ₁'` and the chains
`succChains` along the discs `Γ` with `succDisc μ Γ' pr` at box `k + 1`: in particular
`a' ≤ τ₁` and `a' ≤ e ^ (-T₁)`, and `P'` parametrizes those chains by the cube
`[0, a'] ^ (k + 2) × (S × closedBall 0 δ₁') × closedBall 0 r'`, with exit graphs `h₁` along it.
Moreover, for every point `q` of that cube, the entrance point of the last piece of `P' q`, in
box `k + 1`, lies in `O`.

So `L'` comes before the radius and the transition time of box `k + 1`, and the conclusion has
the form of the hypothesis at the next box. By `BoxChainData.IsParamChart.exists_homeomorph` the
map `P'` is a homeomorphism from its cube onto the closure of the chains `succChains`, whose face
`τ' = 0` consists of chains broken at all `k + 2` boxes. -/
theorem IsParamChart.exists_succ (hMS : IsMorseSmaleGradient g f) {k : ℕ} {ρ ρ' : ℝ}
    (hs : D.IsSuccStep k ρ ρ')
    {z : (D.B k).unstable} (hzδ : ‖z‖ < D.r k) (hzρ : ‖((D.B k).unstableEquivKer z : E)‖ < ρ)
    (hz : Tendsto (fun t ↦ negGradientFlow g hf t ((D.B k).q.symm ((D.B k).unstableEquivKer z)))
      atTop (𝓝 (D.c (k + 1 + 1))))
    (hΦ : D.ReadsFlow)
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    {Y : Type*} [TopologicalSpace Y] {a : ℝ} {S : Set Y} {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    (hP : D.IsParamChart Γ k a S G P) {X : Type*} [TopologicalSpace X] {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀) :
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
    ∀ {V : Submodule ℝ (LinearMap.range ((D.B (k + 1)).P : E →ₗ[ℝ] E) ×
      LinearMap.ker ((D.B (k + 1)).P : E →ₗ[ℝ] E))},
    V = (D.B k).transportedTangent (D.B (k + 1)) T ((D.B k).unstableEquivKer z) →
    ∃ C : Submodule ℝ (LinearMap.range ((D.B (k + 1)).P : E →ₗ[ℝ] E)),
    ∃ hC : IsCompl (V.comap (LinearMap.inl ℝ _ _)) C,
    ∃ pr : (D.B (k + 1)).stable → V.comap (LinearMap.inl ℝ _ _),
    (∀ w, pr w = Submodule.projectionOnto _ C hC
      ((D.B (k + 1)).stableEquivRange w - ⟨z', hPz'⟩)) ∧
    ∀ r' ≤ D.r (k + 1),
    MapsTo (D.B (k + 1)).addL
      (closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ closedBall (0 : (D.B (k + 1)).unstable) r')
      (D.B (k + 1)).q.target →
    IsBoxSemiflow (D.Φ (k + 1)) r' →
    ContinuousOn
      (fun q : ℝ × ((D.B (k + 1)).stable × (D.B (k + 1)).unstable) ↦ D.Φ (k + 1) q.1 q.2)
      (Icc 0 1 ×ˢ (closedBall (0 : (D.B (k + 1)).stable) r' ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) r')) →
    (∀ y : (D.B (k + 1)).stable, ‖y‖ ≤ r' →
      (D.B (k + 1)).read (y, 0) ∈ (negGradientFlow g hf).stableSet (D.c (k + 1 + 1))) →
    (∀ y : (D.B (k + 1)).unstable, ‖y‖ ≤ r' →
      (D.B (k + 1)).read (0, y) ∈ (negGradientFlow g hf).unstableSet (D.c (k + 1 + 1))) →
    (D.B (k + 1)).stableEquivRange.symm ⟨z', hPz'⟩ ∈ ball 0 r' \ {0} →
    ∀ O ∈ 𝓝 (negGradientFlow g hf T ((D.B k).q.symm ((D.B k).unstableEquivKer z))),
    ∃ δ₁' > (0 : ℝ), ∃ δ₂' > (0 : ℝ), ∀ ρ₂ ∈ Ioc 0 (min δ₂' r'),
      ∀ {S₁ : ℝ≥0}, L' ≤ S₁ → FlowBoxEstimates (D.Φ (k + 1)) r' S₁ →
      ∀ {κ ε : ℝ≥0} {L : (D.B (k + 1)).unstable ≃L[ℝ] (D.B (k + 1)).unstable},
        SlabBoxEstimates (D.Φ (k + 1) 1) r' κ ε L → κ < 1 →
      ∀ {θ : ℝ≥0}, 1 < θ →
        θ + ε * (1 + S₁) ≤
          ‖(L.symm : (D.B (k + 1)).unstable →L[ℝ] (D.B (k + 1)).unstable)‖₊⁻¹ →
        κ * S₁ + ε ≤ θ * S₁ →
      ∃ τ₁ > (0 : ℝ), ∃ a' ∈ Ioc 0 a, ∃ T₁ : ℝ,
      ∃ Γ' : ℝ → X → V.comap (LinearMap.inl ℝ _ _) → (D.B (k + 1)).unstable →
        (D.B (k + 1)).stable,
      ∃ h₁ : ℝ × X × V.comap (LinearMap.inl ℝ _ _) → ℝ → (D.B (k + 1)).unstable →
        (D.B (k + 1)).stable,
      ∃ P' : (Fin (k + 2) → ℝ) × (Y × V.comap (LinearMap.inl ℝ _ _)) × (D.B (k + 1)).unstable →
        Chains M (k + 2),
      ∃ ε' > (0 : ℝ),
      ∃ ν : ℝ → X → V.comap (LinearMap.inl ℝ _ _) → (D.B (k + 1)).unstable → (D.B k).unstable,
        D.IsSuccChart Γ k ρ₂ r' T z S P A m μ h pr (S ×ˢ closedBall 0 δ₁')
          ((D.updateBox (k + 1) ρ₂ r' T).succChains G
            (Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr))
            a' δ₁' pr) δ₁' τ₁ a' T₁ Γ' h₁ P' ε' ν ∧
        ∀ q ∈ (univ.pi fun _ ↦ Icc 0 a') ×ˢ ((S ×ˢ closedBall 0 δ₁') ×ˢ closedBall 0 r'),
          ((P' q).2.2 (Fin.last (k + 1))).1 ∈ O := by
  -- The slope `L'` and the time `T₂`, from the step with the slope chosen first.
  obtain ⟨L', T₂, hlim, H⟩ := D.exists_continuousOn_mem_paramChains_succ hMS
    hs.mfderiv_eq_zero hs.mfderiv_eq_zero_succ hs.nondegenerate hs.index_pos hs.index_lt
    hs.ρ'_pos hs.closedBall_ρ_subset hs.mem_unstableSet_iff hs.closedBall_ρ'_subset
    hs.mem_stableSet_iff hzδ hzρ hz hΦ hread hE.isCompact hE.nonneg hE.isBoxExitGraphs
    (I := Icc 0 a) hP.continuousOn hE.continuousOn hE.mapsTo hE.read_exit
  refine ⟨L', T₂, hlim, fun T hT ↦ ?_⟩
  obtain ⟨hsrc, hlt, hmem, H⟩ := H T hT
  refine ⟨hsrc, hlt, hmem, fun {z'} hz' hPz' hTz {V} hV ↦ ?_⟩
  obtain ⟨C, hC, τ₀, hτ₀, δ₁, hδ₁, δ₂, hδ₂, Γ', ν, hslice, -, hΓ00, hΓc, -, hν, H⟩ :=
    H hz' hPz' hTz (fun _ ↦ rfl) hV
  set pr : (D.B (k + 1)).stable → V.comap (LinearMap.inl ℝ _ _) := fun w ↦
    Submodule.projectionOnto _ C hC ((D.B (k + 1)).stableEquivRange w - ⟨z', hPz'⟩)
  refine ⟨C, hC, pr, fun _ ↦ rfl, fun r' hr' hread' hΦ' hΦc' hSs hUu hR O hO ↦ ?_⟩
  obtain ⟨τ₁, hτ₁, δ₁', hδ₁', δ₂', hδ₂', hO', hρ⟩ := H r' hr' hread' hΦ' hΦc' hR O hO
  refine ⟨δ₁', hδ₁'.1, δ₂', hδ₂'.1, fun ρ₂ hρ₂ {S₁} hLS hΦs {κ ε L} hΦ₁ hκ {θ} hθ hθS hS ↦ ?_⟩
  obtain ⟨τ₃, hτ₃, ε', hε', hcov, hrest⟩ := hρ ρ₂ hρ₂
  obtain ⟨T₁, hT₁, h₁, hA₁, hh₁, hball, hP'⟩ := hrest hLS hΦs hΦ₁ hκ hθ hθS hS
  have hρδ : ρ₂ ≤ δ₂ := (le_min_iff.1 hρ₂.2).1.trans hδ₂'.2
  -- The bound `a'` on the new box parameters.
  obtain ⟨a', ha', haa, ha3, haT₀, haT₁⟩ : ∃ a' > 0, a' ≤ a ∧ a' ≤ τ₃ ∧ a' ≤ Real.exp (-T₀) ∧
      a' ≤ Real.exp (-T₁) :=
    ⟨min (min a τ₃) (min (Real.exp (-T₀)) (Real.exp (-T₁))), by simp [hP.pos, hτ₃.1, Real.exp_pos],
      by simp, by simp, by simp, by simp⟩
  have hm := hE.mapsTo_succ (W := V.comap (LinearMap.inl ℝ _ _)) (δ₁' := δ₁') haa
    (ha3.trans hτ₃.2)
  -- The exit coordinate of the broken trajectory is `z`.
  have hνz : ∀ p ∈ A, ν 0 p 0 0 = z := fun p hp ↦
    D.eq_of_negGradientFlow_read_exitGraph_zero hE.isBoxExitGraphs hread hzδ hPz' hTz hp
      (hΓ00 p hp) (hν 0 ⟨le_rfl, hτ₀.le⟩ p hp 0 (mem_closedBall_self hδ₁.le) 0
        (mem_closedBall_self hδ₂.le))
  -- The transport and the slices over the new members, for the data `D` and the time `T`.
  have hνT : ∀ q ∈ Icc 0 τ₁ ×ˢ A ×ˢ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁',
      ∀ u ∈ closedBall (0 : (D.B (k + 1)).unstable) ρ₂,
      (ν q.1 q.2.1 q.2.2 u ∈ closedBall (0 : (D.B k).unstable) (D.r k) ∧
        negGradientFlow g hf T ((D.B k).read
          (h q.2.1 q.1 (ν q.1 q.2.1 q.2.2 u), ν q.1 q.2.1 q.2.2 u)) =
          (D.B (k + 1)).read (Γ' q.1 q.2.1 q.2.2 u, u)) ∧
      pr (Γ' q.1 q.2.1 q.2.2 u) = q.2.2 := fun q hq u hu ↦ by
    have hq₁ := Icc_subset_Icc_right hτ₁.2 hq.1
    have hq₃ := closedBall_subset_closedBall hδ₁'.2 hq.2.2
    have hu' := closedBall_subset_closedBall hρδ hu
    exact ⟨hν q.1 hq₁ q.2.1 hq.2.1 q.2.2 hq₃ u hu',
      (hslice q.1 hq₁ q.2.1 hq.2.1 q.2.2 hq₃ u hu').2⟩
  have hρr : ρ₂ ≤ r' := (le_min_iff.1 hρ₂.2).2
  -- The step with the disc `D'.succDisc μ Γ' pr` at box `k + 1`, `D'` the updated data.
  obtain ⟨σ, P', hP'e, -, hσm, hP'eq, hP'c, hP'mem, hmc, -, hP'h, hinj, hreach⟩ :=
    hP' haa (Icc_subset_Icc_right haa) ha3 haT₁
      (Γ := Function.update Γ (k + 1) ((D.updateBox (k + 1) ρ₂ r' T).succDisc μ Γ' pr))
      (fun τ hτ y hy v hv ↦ ⟨(hP.update_of_lt k.lt_succ_self _).mem_paramChains _ ⟨hτ, hy, hv⟩,
        hP.snd_fst_apply τ hτ y hy v hv⟩)
      (D.apply_eq_succDisc_updateBox haa hρr hread' hP hE hm (fun q hq u hu ↦ (hνT q hq u hu).1)
        (fun q hq ↦ (hball q hq).mono_right (sdiff_subset.trans ball_subset_closedBall))
        (fun q hq u hu ↦ (hνT q hq u hu).2))
  -- The new entrance points are read from the discs over the members, with `‖u‖ ≤ ρ₂ ≤ δ₂'`.
  have hOP' : ∀ q ∈ (univ.pi fun _ ↦ Icc 0 a') ×ˢ
      ((S ×ˢ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁') ×ˢ
        closedBall (0 : (D.B (k + 1)).unstable) r'),
      ((P' q).2.2 (Fin.last (k + 1))).1 ∈ O := by
    rintro ⟨τ', ⟨y, s⟩, v'⟩ ⟨hτ', ⟨hy, hs⟩, hv'⟩
    obtain ⟨u, hu, -, hentr⟩ := hP'e τ' hτ' y hy s hs v' hv'
    rw [hentr]
    exact hO' _ (hm (x := (τ', y, s)) ⟨hτ', hy, hs⟩) u
      (closedBall_subset_closedBall (le_min_iff.1 hρ₂.2).1 hu)
  refine ⟨τ₁, hτ₁.1, a', ⟨ha', haa⟩, T₁, Γ', h₁, P', ε', hε', ν, ?_, hOP'⟩
  -- The step from the discs, for the radii `ρ₂` and `r'` of box `k + 1`.
  have hsucc : D.IsSuccOfDiscs k a' δ₁' ρ₂ r' S P m Γ' ν σ P' :=
    ⟨hρr, hread', hP'eq, fun τ' hτ' y hy s hs v' hv' ↦
      (hP'e τ' hτ' y hy s hs v' hv').imp fun u ⟨hu, hσ, hentr⟩ ↦
        ⟨hu, hσ, ball_subset_closedBall (hball _ (hm (x := (τ', y, s)) ⟨hτ', hy, hs⟩) hu).1,
          hentr⟩⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := D.isParamChart_succ_aux hΦ hr' ha' haa haT₀ hT₁ haT₁ hδ₁'.1.le
    hρ₂.1.le hread hSs hUu hP hE hA₁ hmc hm (fun q hq u hu ↦ (hνT q hq u hu).1) hball
    (fun q hq u hu ↦ (hνT q hq u hu).2) hh₁ hσm hsucc hP'c (hinj hP.injOn) hP'mem hP'h hνz
  -- A chain with box parameters in `[0, a']` is one with box parameters in `[0, a]`.
  exact
    { le_exp_neg := haT₁
      le_τ₁ := ha3.trans hτ₃.2
      isParamChart := h1
      hasChainExitGraphs := h2
      isDeterminedByLastEntrance := h3
      isIndependentOfExitAtBrokenLast := h4
      broken := h5
      -- The first pieces continue `P` at the exit vector `ν (τ' k) (m (Fin.init τ', y)) s u`.
      exists_init_eq := by
        rintro ⟨τ', ⟨y, s⟩, v'⟩ ⟨hτ', ⟨hy, hs⟩, hv'⟩
        obtain ⟨u, hu, hσ, -⟩ := hsucc.exists_entrance τ' hτ' y hy s hs v' hv'
        obtain ⟨h1, -, h3⟩ := hsucc.apply_eq τ' ((y, s), v')
        rw [hσ] at h1 h3
        exact ⟨_, (hνT _ (hm (x := (τ', y, s)) ⟨hτ', hy, hs⟩) u hu).1.1, h1, h3⟩
      exit_mem := fun q hq u hu ↦ (hνT q hq u hu).1.1
      negGradientFlow_read_eq := fun q hq u hu ↦ (hνT q hq u hu).1.2
      pr_disc := fun q hq u hu ↦ (hνT q hq u hu).2
      mapsTo_disc := hball
      -- The continuity of the discs on the larger set `([0, τ₀] × A) × closedBall 0 δ₁ ×
      -- closedBall 0 δ₂`, restricted and with the factors regrouped.
      continuousOn_disc := hΓc.comp
        (f := fun x : (ℝ × X × V.comap (LinearMap.inl ℝ _ _)) × (D.B (k + 1)).unstable ↦
          ((x.1.1, x.1.2.1), x.1.2.2, x.2)) (by fun_prop) fun x hx ↦
        ⟨⟨Icc_subset_Icc_right hτ₁.2 hx.1.1, hx.1.2.1⟩,
          closedBall_subset_closedBall hδ₁'.2 hx.1.2.2, closedBall_subset_closedBall hρδ hx.2⟩
      exists_exit_eq := fun τ hτ ↦ hcov τ (Icc_subset_Icc_right ha3 hτ)
      exists_eq_of_continues := fun τ' hτ' y hy v hv x hx hpar hcont ↦ by
        obtain ⟨s, hs, v', hv', rfl⟩ := hreach τ' hτ' y hy v hv x
          ((D.updateBox (k + 1) ρ₂ r' T).pieceChains_mono (Icc_subset_Icc_right haa) _ hx) hpar
          hcont
        -- The slice coordinate of the last entrance point is `s`, by the member map `h2`.
        have hv'' : v' ∈ closedBall (0 : (D.B (k + 1)).unstable)
            ((D.updateBox (k + 1) ρ₂ r' T).r (k + 1)) := by
          rwa [D.r_updateBox_self]
        exact ⟨s, hs, v', hv', rfl,
          (congrArg (fun q ↦ q.2.2) (h2.apply_eq τ' hτ' (y, s) ⟨hy, hs⟩ v' hv'')).symm⟩ }

end BoxChainData

end SymplecticGeometry

end
