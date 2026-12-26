/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainChart.Basic

/-!
# The chart of the gluing at the first box

The gluing through several boxes of `SymplecticGeometry.BoxChainData` is built by induction on
the number of boxes, and `SymplecticGeometry.BoxChainData.IsParamChart.exists_succ` is its step.
This file gives the chart that the induction starts from, through box `0` alone.

Its chains go through box `0` and nothing else. They are parametrized by a box parameter
`τ ∈ [0, a]`, a stable vector `y` of box `0` taken from a compact set `S` that misses `0`, and the
exit coordinate `v`. The entrance disc of box `0` is the horizontal disc through the stable
coordinate of the entrance point (`SymplecticGeometry.BoxChainData.baseDisc`). On the chain of
parameters `(τ, y, v)` the entrance point is read from `(y, w)` for some unstable vector `w`, so
this disc is the constant disc `y` there
(`SymplecticGeometry.BoxChainData.baseDisc_eq_of_negGradientFlow_eq_read`). The first point of the
chain is the entrance point moved back by the transition time `D.T 0`. The chains of positive
parameter are then those of `SymplecticGeometry.BoxChainData.baseChains`: the chains with a
parameter in `(0, a]` whose entrance point has stable coordinate in `S`.

The pieces themselves come from
`SymplecticGeometry.BoxChainData.exists_continuousOn_mem_boxPieces_univ` for the constant discs
`y ↦ fun _ ↦ y`, which also gives the exit graphs of box `0` over `S`. The faces of the cube are
`SymplecticGeometry.BoxChainData.eq_zero_iff_mem_stableSet_and_mem_unstableSet_of_mem_boxPieces`.

## Main definitions

* `SymplecticGeometry.BoxChainData.baseDisc`: the entrance disc of box `0`.
* `SymplecticGeometry.BoxChainData.baseChains`: the chains through box `0` with box parameter in
  `(0, a]` whose entrance point has stable coordinate in `S`.

## Main results

* `SymplecticGeometry.BoxChainData.baseDisc_eq_of_negGradientFlow_eq_read`: the disc is constant,
  equal to the stable coordinate of the entrance point.
* `SymplecticGeometry.BoxChainData.mem_paramChains_one_of_eq_baseDisc`: a piece of box `0` along
  the constant disc through its entrance point makes a chain through box `0` along the disc.
* `SymplecticGeometry.BoxChainData.baseDisc_eq_readStable_of_followsFlow`: on a chain that
  follows the flow, the disc is constant, equal to the stable reading of its entrance point
  into box `0`.
* `SymplecticGeometry.BoxChainData.snd_snd_zero_fst_eq_read_of_mem_paramChains`: in any chain
  through several boxes along this disc whose parameter at box `0` is `≤ 0`, the entrance point
  into box `0` is read from `(y, 0)`, for its stable coordinate `y`.
* `SymplecticGeometry.BoxChainData.exists_isParamChart_zero`: the chart at box `0`, with exit
  graphs along it, its broken chains at `τ = 0`, and its values on the whole cube, which are all
  the chains through box `0` with parameter in `[0, a]` and entrance point read in `S`.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Metric Set TauCeti
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} (D : BoxChainData g hf)

/-- The entrance disc of box `0` on a chain with first point `x₀`: for every box parameter and
every unstable vector, the stable coordinate, in the chart of box `0`, of the point
`negGradientFlow g hf (D.T 0) x₀` to which the transition carries `x₀`. -/
noncomputable def baseDisc :
    M → (Fin 0 → ℝ) → (Fin 0 → M × M) → ℝ → (D.B 0).unstable → (D.B 0).stable :=
  fun x₀ _ _ _ _ ↦ (D.B 0).readStable (negGradientFlow g hf (D.T 0) x₀)

theorem baseDisc_apply (x₀ : M) (τ : Fin 0 → ℝ) (p : Fin 0 → M × M) (t : ℝ)
    (u : (D.B 0).unstable) :
    D.baseDisc x₀ τ p t u = (D.B 0).readStable (negGradientFlow g hf (D.T 0) x₀) :=
  (rfl)

/-- Changing the entrance radii `ρ₀`, the radii `r` of the boxes and the transition times `T` of
the data keeps its entrance disc of box `0`, as long as the transition time `T 0` of box `0` stays
`D.T 0`. -/
theorem baseDisc_eq_of_T_eq {ρ₀ r T : ℕ → ℝ} (hT : T 0 = D.T 0) :
    ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).baseDisc = D.baseDisc := by
  funext x₀ τ p t u
  simp only [baseDisc_apply, hT]

/-- **The entrance disc of box `0` is the constant disc through the entrance point.** If the
transition carries `x₀` to the point read in box `0` from `(y, u)`, and `(y, u)` lies where
box `0` reads points, then the disc `BoxChainData.baseDisc` on a chain with first point `x₀` is
the constant disc `y`. -/
theorem baseDisc_eq_of_negGradientFlow_eq_read {x₀ : M} {y : (D.B 0).stable}
    {u : (D.B 0).unstable} (hq : (D.B 0).addL (y, u) ∈ (D.B 0).q.target)
    (hx₀ : negGradientFlow g hf (D.T 0) x₀ = (D.B 0).read (y, u)) (τ : Fin 0 → ℝ)
    (p : Fin 0 → M × M) (t : ℝ) :
    D.baseDisc x₀ τ p t = fun _ ↦ y := by
  funext v
  rw [baseDisc_apply, hx₀, NegGradientBoxChart.readStable_read _ hq]

/-- **The disc `BoxChainData.baseDisc` on a chain that follows the flow.** On a chain through
the first `k + 1` boxes that follows the flow (`BoxChainData.FollowsFlow`), the disc
`BoxChainData.baseDisc` is the constant disc at the stable reading of the entrance point into
box `0`. -/
theorem baseDisc_eq_readStable_of_followsFlow {k : ℕ} {c : Chains M (k + 1)}
    (hc : D.FollowsFlow c) (τ : Fin 0 → ℝ) (p : Fin 0 → M × M) (t : ℝ) :
    D.baseDisc c.1 τ p t = fun _ ↦ (D.B 0).readStable (c.2.2 0).1 :=
  funext fun _ ↦ by rw [baseDisc_apply, hc.entrance_zero]

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}

variable (Γ) in
/-- The chains through box `0` along the discs `Γ` with box parameter in `(0, a]`
(`BoxChainData.paramChains`) whose entrance point into box `0` has stable coordinate in `S`. -/
def baseChains (a : ℝ) (S : Set (D.B 0).stable) : Set (Chains M 1) :=
  {x | x ∈ D.paramChains Γ (Ioc 0 a) 1 ∧ (D.B 0).readStable (x.2.2 0).1 ∈ S}

/-- **A chain through box `0` along `BoxChainData.baseDisc`.** Let the entrance disc of box `0` be
`BoxChainData.baseDisc`, let box `0` read `z` inside its chart, and let `((D.B 0).read z, y)` be a
piece of box `0` with parameter `b ∈ I` along the constant disc `z.1`. Then the chain through
box `0` with first point `negGradientFlow g hf (-D.T 0) ((D.B 0).read z)`, box parameter `b` and
that piece lies in `D.paramChains Γ I 1`. -/
theorem mem_paramChains_one_of_eq_baseDisc (hΓ : Γ 0 = D.baseDisc)
    {z : (D.B 0).stable × (D.B 0).unstable} (hz : (D.B 0).addL z ∈ (D.B 0).q.target)
    {I : Set ℝ} {b : ℝ} (hb : b ∈ I) {y : M}
    (hy : ((D.B 0).read z, y) ∈ D.boxPieces 0 (fun _ ↦ z.1) univ b) :
    ((negGradientFlow g hf (-D.T 0) ((D.B 0).read z), fun _ ↦ b, fun _ ↦ ((D.B 0).read z, y)) :
      Chains M 1) ∈ D.paramChains Γ I 1 := by
  have hx₀ : negGradientFlow g hf (D.T 0) (negGradientFlow g hf (-D.T 0) ((D.B 0).read z)) =
      (D.B 0).read z :=
    Flow.map_apply_map_neg _ _ _
  refine D.mem_pieceChains_succ.2 ⟨D.mem_pieceChains_zero _, hb, ?_, ?_⟩
  · rw [hΓ, D.baseDisc_eq_of_negGradientFlow_eq_read hz hx₀]
    exact hy
  · rw [chainEnd_zero]
    exact hx₀.symm

theorem mem_baseChains_iff {a : ℝ} {S : Set (D.B 0).stable} {x : Chains M 1} :
    x ∈ D.baseChains Γ a S ↔
      x ∈ D.paramChains Γ (Ioc 0 a) 1 ∧ (D.B 0).readStable (x.2.2 0).1 ∈ S :=
  Iff.rfl

/-- **The entrance point into box `0` of a chain broken at box `0`.** Let the entrance disc of
box `0` be `BoxChainData.baseDisc`. In a chain through the first `k + 1` boxes whose box
parameter at box `0` is `≤ 0`, the entrance point into box `0` is the point that box `0` reads
from `(y, 0)`, for `y` the stable reading of that entrance point. -/
theorem snd_snd_zero_fst_eq_read_of_mem_paramChains (hΓ : Γ 0 = D.baseDisc) {I : Set ℝ} {k : ℕ}
    {c : Chains M (k + 1)} (hc : c ∈ D.paramChains Γ I (k + 1)) (hτ : c.2.1 0 ≤ 0) :
    (c.2.2 0).1 = (D.B 0).read ((D.B 0).readStable (c.2.2 0).1, 0) := by
  obtain ⟨_, -, hq⟩ := D.exists_apply_eq_of_mem_paramChains hc hτ
  have h := congrArg Prod.fst hq
  simp only [Fin.val_zero, hΓ] at h
  rwa [D.baseDisc_eq_readStable_of_followsFlow (D.followsFlow_of_mem_pieceChains hc)] at h

/-- **The chart at box `0`.** Let box `0` read the flow (`BoxChainData.ReadsFlow`), read its box
of radius `r 0` inside its chart, with the points of the stable factor in the stable set of
`c 1` and those of the unstable factor in its unstable set, and let `Φ 0` have the box estimates
of `BoxChainData.exists_continuousOn_mem_boxPieces_univ`. Let `S` be a compact set of stable
vectors of norm at most `r 0`, with `0 ∉ S`, and let the entrance disc of box `0` be
`BoxChainData.baseDisc`.

Then there are `T ≥ 0`, a map `P` and maps `h` such that, for `a = e ^ (-T)`, `P` parametrizes
the chains `BoxChainData.baseChains Γ a S` by the cube `[0, a] × S × closedBall 0 (r 0)`
(`BoxChainData.IsParamChart`), with exit graphs `h` of box `0` over `S` along it for the
discs `y ↦ fun _ ↦ y`, the member map `(τ, y) ↦ y` on the cube and the stable coordinate of the
entrance point on chains (`BoxChainData.HasChainExitGraphs`). At `τ = 0` the chain `P (0, y, v)`
is broken at `c 1`: it enters box `0` at the point `e` read from `(y, 0)`, leaves it at the point
read from `(0, v)`, and its first point is `e` moved back by the transition time `D.T 0`.
Last, every chain through box `0` with box parameter in `[0, a]` whose entrance point has stable
coordinate in `S` is `P q` for a point `q` of the cube: for a positive parameter it lies in
`BoxChainData.baseChains Γ a S`, and for the parameter `0` it is the broken chain through that
stable coordinate. -/
theorem exists_isParamChart_zero (hΦ : D.ReadsFlow)
    (hread : MapsTo (D.B 0).addL
      (closedBall (0 : (D.B 0).stable) (D.r 0) ×ˢ closedBall (0 : (D.B 0).unstable) (D.r 0))
      (D.B 0).q.target)
    (hΦb : IsBoxSemiflow (D.Φ 0) (D.r 0))
    (hΦc : ContinuousOn (fun q : ℝ × ((D.B 0).stable × (D.B 0).unstable) ↦ D.Φ 0 q.1 q.2)
      (Icc 0 1 ×ˢ (closedBall (0 : (D.B 0).stable) (D.r 0) ×ˢ
        closedBall (0 : (D.B 0).unstable) (D.r 0))))
    {σ : ℝ≥0} (hΦs : FlowBoxEstimates (D.Φ 0) (D.r 0) σ)
    {k ε : ℝ≥0} {L : (D.B 0).unstable ≃L[ℝ] (D.B 0).unstable}
    (hΦ₁ : SlabBoxEstimates (D.Φ 0 1) (D.r 0) k ε L)
    {m : ℝ≥0} (hk : k < 1) (hm : 1 < m)
    (hmσ : m + ε * (1 + σ) ≤ ‖(L.symm : (D.B 0).unstable →L[ℝ] (D.B 0).unstable)‖₊⁻¹)
    (hσ : k * σ + ε ≤ m * σ) (hρ₀ : 0 < D.ρ₀ 0) (hρ₀r : D.ρ₀ 0 ≤ D.r 0)
    (hS : ∀ y : (D.B 0).stable, ‖y‖ ≤ D.r 0 →
      (D.B 0).read (y, 0) ∈ (negGradientFlow g hf).stableSet (D.c 1))
    (hU : ∀ y : (D.B 0).unstable, ‖y‖ ≤ D.r 0 →
      (D.B 0).read (0, y) ∈ (negGradientFlow g hf).unstableSet (D.c 1))
    {S : Set (D.B 0).stable} (hSc : IsCompact S) (hS0 : (0 : (D.B 0).stable) ∉ S)
    (hSr : S ⊆ closedBall 0 (D.r 0)) (hΓ : Γ 0 = D.baseDisc) :
    ∃ T : ℝ, 0 ≤ T ∧ ∃ (P : (Fin 1 → ℝ) × (D.B 0).stable × (D.B 0).unstable → Chains M 1)
      (h : (D.B 0).stable → ℝ → (D.B 0).unstable → (D.B 0).stable),
      D.IsParamChart Γ 0 (Real.exp (-T)) S (D.baseChains Γ (Real.exp (-T)) S) P ∧
      D.HasChainExitGraphs 0 (Real.exp (-T)) S P S (fun q ↦ q.2)
        (fun x ↦ (D.B 0).readStable (x.2.2 0).1) (fun y _ ↦ y) h T ∧
      (∀ y ∈ S, ∀ v ∈ closedBall (0 : (D.B 0).unstable) (D.r 0),
        P (0, y, v) = (negGradientFlow g hf (-D.T 0) ((D.B 0).read (y, 0)), 0,
          fun _ ↦ ((D.B 0).read (y, 0), (D.B 0).read (0, v)))) ∧
      ∀ c ∈ D.paramChains Γ (Icc 0 (Real.exp (-T))) 1, (D.B 0).readStable (c.2.2 0).1 ∈ S →
        ∃ q ∈ paramCube (Icc 0 (Real.exp (-T))) S (D.r 0), P q = c := by
  obtain ⟨T, hT, F, h, w, hFc, -, hF, hw0, hh0, hsurj, hh⟩ :=
    D.exists_continuousOn_mem_boxPieces_univ hread hΦb hΦc hΦs hΦ₁ hk hm hmσ hσ hρ₀ hρ₀r
      (A := S) (γ' := fun y _ ↦ y) (fun _ _ ↦ (LipschitzWith.const' _).lipschitzOnWith)
      (fun _ hy _ _ ↦ hSr hy) (fun _ _ ↦ continuousOn_id)
  set a := Real.exp (-T)
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hT)
  have hrd : ∀ y ∈ S, ∀ u ∈ closedBall (0 : (D.B 0).unstable) (D.ρ₀ 0),
      (D.B 0).addL (y, u) ∈ (D.B 0).q.target :=
    fun y hy u hu ↦ hread ⟨hSr hy, closedBall_subset_closedBall hρ₀r hu⟩
  have hinj := (D.B 0).injOn_read hread
  have hτ0 : ∀ τ ∈ univ.pi (fun _ : Fin 1 ↦ Icc 0 a), τ 0 ∈ Icc 0 a :=
    fun τ hτ ↦ hτ 0 (mem_univ _)
  set P : (Fin 1 → ℝ) × (D.B 0).stable × (D.B 0).unstable → Chains M 1 :=
    fun q ↦ (negGradientFlow g hf (-D.T 0) (F (q.1 0, q.2)).1, q.1, fun _ ↦ F (q.1 0, q.2))
    with hP
  -- The stable coordinate of the entrance point of `P (τ, y, v)` is `y`.
  have hst : ∀ τ ∈ Icc 0 a, ∀ y ∈ S, ∀ v ∈ closedBall (0 : (D.B 0).unstable) (D.r 0),
      (D.B 0).readStable (F (τ, y, v)).1 = y := by
    intro τ hτ y hy v hv
    obtain ⟨-, h1, hw, -⟩ := hF τ hτ y hy v hv
    rw [h1, NegGradientBoxChart.readStable_read _ (hrd y hy _ hw)]
  -- The values of `P` are chains with box parameters.
  have hmem : ∀ (I : Set ℝ) (τ : Fin 1 → ℝ), τ 0 ∈ I → τ 0 ∈ Icc 0 a → ∀ y ∈ S,
      ∀ v ∈ closedBall (0 : (D.B 0).unstable) (D.r 0), P (τ, y, v) ∈ D.paramChains Γ I 1 := by
    intro I τ hI hτ y hy v hv
    obtain ⟨hpiece, h1, hw, -⟩ := hF _ hτ y hy v hv
    -- `P (τ, y, v)` is the chain through box `0` along `baseDisc` whose entrance point is read
    -- from `(y, w (τ 0, y, v))`.
    have hPτ : P (τ, y, v) = (negGradientFlow g hf (-D.T 0) ((D.B 0).read (y, w (τ 0, y, v))),
        fun _ ↦ τ 0, fun _ ↦ ((D.B 0).read (y, w (τ 0, y, v)), (F (τ 0, y, v)).2)) := by
      rw [hP, ← h1]
      exact Prod.ext rfl (Prod.ext (funext fun i ↦ by rw [Fin.eq_zero i]) rfl)
    rw [hPτ]
    exact D.mem_paramChains_one_of_eq_baseDisc hΓ (hrd y hy _ hw) hI (by rwa [← h1])
  -- The positive part of the cube goes onto `baseChains`.
  have himg : P '' paramCube (Ioc 0 a) S (D.r 0) = D.baseChains Γ a S := by
    ext x
    constructor
    · rintro ⟨⟨τ, y, v⟩, hq, rfl⟩
      obtain ⟨hτ, hy, hv⟩ := mk_mem_paramCube.1 hq
      have hτc : τ 0 ∈ Icc 0 a := Ioc_subset_Icc_self (hτ 0 (mem_univ _))
      exact ⟨hmem _ τ (hτ 0 (mem_univ _)) hτc y hy v hv, (hst _ hτc y hy v hv).symm ▸ hy⟩
    · rintro ⟨hx, hxS⟩
      obtain ⟨x₀, τ, p⟩ := x
      obtain ⟨-, hτI, hpiece, -⟩ := D.mem_pieceChains_succ.1 hx
      have hentr0 : (p 0).1 = negGradientFlow g hf (D.T 0) x₀ :=
        (D.followsFlow_of_mem_pieceChains hx).entrance_zero
      rw [hΓ, D.baseDisc_eq_readStable_of_followsFlow (D.followsFlow_of_mem_pieceChains hx)]
        at hpiece
      obtain ⟨v, hv, hpv⟩ := hsurj _ hτI _ hxS _ hpiece
      have hpv0 : p 0 = F (τ 0, (D.B 0).readStable (p 0).1, v) := hpv
      have hτ : τ ∈ univ.pi fun _ : Fin 1 ↦ Ioc 0 a := fun i _ ↦ by
        rw [Fin.eq_zero i]
        exact hτI
      refine ⟨(τ, (D.B 0).readStable (p 0).1, v), mk_mem_paramCube.2 ⟨hτ, hxS, hv⟩, ?_⟩
      have hp : (fun _ : Fin 1 ↦ F (τ 0, (D.B 0).readStable (p 0).1, v)) = p := by
        funext i
        rw [Fin.eq_zero i]
        exact hpv0.symm
      refine Prod.ext ?_ (Prod.ext rfl hp)
      rw [hP]
      dsimp only
      rw [← hpv0, hentr0, Flow.map_neg_apply_map]
  -- The broken chains at `τ = 0`.
  have hbr : ∀ y ∈ S, ∀ v ∈ closedBall (0 : (D.B 0).unstable) (D.r 0),
      P (0, y, v) = (negGradientFlow g hf (-D.T 0) ((D.B 0).read (y, 0)), 0,
        fun _ ↦ ((D.B 0).read (y, 0), (D.B 0).read (0, v))) := by
    intro y hy v hv
    obtain ⟨-, h1, -, h2⟩ := hF 0 ⟨le_rfl, (Real.exp_pos _).le⟩ y hy v hv
    rw [hw0 y hy v hv] at h1
    rw [hh0, Pi.zero_apply] at h2
    have hF0 : F (0, y, v) = ((D.B 0).read (y, 0), (D.B 0).read (0, v)) := Prod.ext h1 h2
    simp only [hP, Pi.zero_apply, hF0]
  refine ⟨T, hT, P, h,
    ⟨hSc, Real.exp_pos _, ?_, ?_, ?_, fun _ _ ↦ rfl, himg, ?_⟩,
    ⟨hSc, hT, hh, continuousOn_snd, fun q hq ↦ hq.2,
      fun τ hτ y hy v hv ↦ (hF _ (hτ0 τ hτ) y hy v hv).2.2.2,
      fun τ hτ y hy v hv ↦ hst _ (hτ0 τ hτ) y hy v hv⟩, hbr, ?_⟩
  · -- Continuity.
    have hFg : ContinuousOn (fun q : (Fin 1 → ℝ) × (D.B 0).stable × (D.B 0).unstable ↦
        F (q.1 0, q.2)) (paramCube (Icc 0 a) S (D.r 0)) :=
      hFc.comp (((continuous_apply 0).comp continuous_fst).prodMk continuous_snd).continuousOn
        fun q hq ↦ ⟨hτ0 _ (mem_paramCube.1 hq).1, (mem_paramCube.1 hq).2⟩
    exact (((negGradientFlow g hf).continuous_toFun _).comp_continuousOn
      (continuous_fst.comp_continuousOn hFg)).prodMk
      (continuousOn_fst.prodMk (continuousOn_pi.2 fun _ ↦ hFg))
  · -- Injectivity: `τ` is read off the chain, then `v` from the exit point and `y` from the
    -- entrance point.
    rintro ⟨τ, y, v⟩ hq ⟨τ', y', v'⟩ hq' he
    obtain ⟨hτ, hy, hv⟩ := mk_mem_paramCube.1 hq
    obtain ⟨-, hy', hv'⟩ := mk_mem_paramCube.1 hq'
    obtain rfl : τ = τ' := congrArg (fun x : Chains M 1 ↦ x.2.1) he
    have hFF : F (τ 0, y, v) = F (τ 0, y', v') :=
      congrFun (congrArg (fun x : Chains M 1 ↦ x.2.2) he) 0
    obtain ⟨-, h1, hw, h2⟩ := hF _ (hτ0 τ hτ) y hy v hv
    obtain ⟨-, h1', hw', h2'⟩ := hF _ (hτ0 τ hτ) y' hy' v' hv'
    obtain rfl : v = v' := (Prod.mk.inj (hinj
      (mk_mem_prod (hh.mapsTo_closedBall hT (hτ0 τ hτ) hy hv) hv)
      (mk_mem_prod (hh.mapsTo_closedBall hT (hτ0 τ hτ) hy' hv') hv')
      (h2.symm.trans ((congrArg Prod.snd hFF).trans h2')))).2
    obtain rfl : y = y' := (Prod.mk.inj (hinj
      (mk_mem_prod (hSr hy) (closedBall_subset_closedBall hρ₀r hw))
      (mk_mem_prod (hSr hy') (closedBall_subset_closedBall hρ₀r hw'))
      (h1.symm.trans ((congrArg Prod.fst hFF).trans h1')))).1
    rfl
  · rintro ⟨τ, y, v⟩ hq
    obtain ⟨hτ, hy, hv⟩ := mk_mem_paramCube.1 hq
    exact hmem _ τ (hτ0 τ hτ) (hτ0 τ hτ) y hy v hv
  · -- The faces.
    intro τ hτ y hy v hv j
    obtain rfl : j = 0 := Fin.eq_zero j
    exact D.eq_zero_iff_mem_stableSet_and_mem_unstableSet_of_mem_boxPieces hΦ
      (hF _ (hτ0 τ hτ) y hy v hv).1 ⟨(hτ0 τ hτ).1, (hτ0 τ hτ).2.trans ha1⟩ hS hU hinj
      hρ₀.le hρ₀r (fun _ _ ↦ hSr hy) fun h0 ↦ hS0 (h0 ▸ hy)
  · -- Every chain through box `0` whose entrance point has stable reading in `S` is a value
    -- of `P`: for a positive parameter by `himg`, and for the parameter `0` it is the broken
    -- chain of `hbr` through that reading.
    rintro ⟨x₀, τ, p⟩ hx hxS
    obtain ⟨-, hτI, -, -⟩ := D.mem_pieceChains_succ.1 hx
    rcases hτI.1.eq_or_lt with h0 | hpos
    · have hentr0 : (p 0).1 = negGradientFlow g hf (D.T 0) x₀ :=
        (D.followsFlow_of_mem_pieceChains hx).entrance_zero
      obtain ⟨v, hv, hpv0⟩ := D.exists_apply_eq_of_mem_paramChains hx (j := 0) h0.ge
      simp only [Fin.val_zero, hΓ,
        D.baseDisc_eq_readStable_of_followsFlow (D.followsFlow_of_mem_pieceChains hx)] at hpv0
      refine ⟨(0, (D.B 0).readStable (p 0).1, v),
        mk_mem_paramCube.2 ⟨fun _ _ ↦ ⟨le_rfl, (Real.exp_pos _).le⟩, hxS, hv⟩, ?_⟩
      rw [hbr _ hxS v hv]
      have he : (D.B 0).read ((D.B 0).readStable (p 0).1, 0) = (p 0).1 :=
        (D.snd_snd_zero_fst_eq_read_of_mem_paramChains hΓ hx h0.ge).symm
      refine Prod.ext ?_ (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)) <;> dsimp only
      · rw [he, hentr0, Flow.map_neg_apply_map]
      · rw [Fin.eq_zero i, Pi.zero_apply]
        exact h0
      · rw [Fin.eq_zero i]
        exact hpv0.symm
    · have hx' : (x₀, τ, p) ∈ D.baseChains Γ a S :=
        ⟨D.mem_pieceChains_of_forall_mem hx fun j ↦ Fin.eq_zero j ▸ ⟨hpos, hτI.2⟩, hxS⟩
      rw [← himg] at hx'
      obtain ⟨q, hq, hPq⟩ := hx'
      exact ⟨q, paramCube_mono Ioc_subset_Icc_self subset_rfl le_rfl hq, hPq⟩

end BoxChainData

end SymplecticGeometry

end
