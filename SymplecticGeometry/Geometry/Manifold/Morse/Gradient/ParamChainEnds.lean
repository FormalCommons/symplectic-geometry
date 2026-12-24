/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainInduction
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainMaximum
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainMinimum

/-!
# The gluing through several boxes: the chains of the ends of a broken trajectory

The chart of the induction over the boxes of `SymplecticGeometry.BoxChainData`
(`SymplecticGeometry.BoxChainData.exists_isParamChart_of_brokenChain`) parametrizes chains near
a broken trajectory by a corner cube. This file cuts it down to the chains whose ends are those
of the trajectory: at an end with a box, the box parameter of that box vanishes, so that the
chain is broken at the end; at the last box, the unstable reading of the last exit point lies in
a given compact set, which is `{0}` at an end with a box.

## Main definitions

* `SymplecticGeometry.BoxChainData.brokenEndChains`: the chains of the closure of a set `G`
  with box parameters in `[0, a]`, the first box parameter `0` if the first box sits at the
  start, the last box parameter `0` if the last box sits at the end, and the unstable reading
  of the last exit point in a set `K`.

## Main results

* `SymplecticGeometry.BoxChainData.IsGluingChart.brokenEndChains_eq_image`: for a chart `P` of
  `G` with exit graphs (`SymplecticGeometry.BoxChainData.IsGluingChart`), this set is the image
  under `P` of the face of the cube given by the same conditions on the parameters, when `a` is
  at most the size of the cube and `e ^ (-T₀)`, and `K` lies in the closed ball of radius `r n`.
* `SymplecticGeometry.BoxChainData.exists_homeomorph_brokenEndChains`: for a trajectory broken
  at `k` critical points, with a box at each of its critical points but a start that is a
  maximum and an end that is a minimum, a homeomorphism from `[0, a] ^ k × S × K` onto the
  chains of its ends, whose box parameters are the corner coordinates with a `0` put at each end
  with a box. At a maximum, the base set is a compact slice through a stable vector, from
  `SymplecticGeometry.BoxChainData.exists_isCompact_forall_read_mem_unstableSet`, and the chains
  start in the unstable set of the maximum
  (`SymplecticGeometry.BoxChainData.IsGluingTower.fst_mem_unstableSet`); at a minimum, `K` is a
  compact slice through an exit vector on the last orbit, from
  `SymplecticGeometry.BoxChainData.IsGluingTower.exists_isCompact_forall_snd_last_mem_stableSet`,
  and the chains leave the last box in the stable set of the minimum. The homeomorphism is
  `SymplecticGeometry.BoxChainData.IsParamChart.exists_homeomorph_padEnds` on the chart of
  `SymplecticGeometry.BoxChainData.exists_isParamChart_of_brokenChain`.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

universe u

open Bundle Filter Metric Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} (D : BoxChainData g hf)

/-- **The chains of the ends of a broken trajectory.** For a set `G` of chains through the first
`n + 1` boxes, booleans `bs` and `be` saying whether the first and the last box sit at the start
and at the end of the trajectory, `a : ℝ` and a set `K` of unstable vectors of box `n`, the
chains of the closure of `G` with box parameters in `[0, a]`, first box parameter `0` if `bs`,
last box parameter `0` if `be`, and last exit point with unstable reading in `K` in box `n`. -/
def brokenEndChains {n : ℕ} (G : Set (Chains M (n + 1))) (bs be : Bool) (a : ℝ)
    (K : Set (D.B n).unstable) : Set (Chains M (n + 1)) :=
  {c | c ∈ closure G ∧ c.2.1 ∈ univ.pi (fun _ ↦ Icc 0 a) ∧ (bs = true → c.2.1 0 = 0) ∧
    (be = true → c.2.1 (Fin.last n) = 0) ∧ (D.B n).readUnstable (c.2.2 (Fin.last n)).2 ∈ K}

/-- Membership in `BoxChainData.brokenEndChains`, by definition. -/
theorem mem_brokenEndChains_iff {n : ℕ} {G : Set (Chains M (n + 1))} {bs be : Bool} {a : ℝ}
    {K : Set (D.B n).unstable} {c : Chains M (n + 1)} :
    c ∈ D.brokenEndChains G bs be a K ↔ c ∈ closure G ∧ c.2.1 ∈ univ.pi (fun _ ↦ Icc 0 a) ∧
      (bs = true → c.2.1 0 = 0) ∧ (be = true → c.2.1 (Fin.last n) = 0) ∧
      (D.B n).readUnstable (c.2.2 (Fin.last n)).2 ∈ K :=
  Iff.rfl

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}

variable {D} in
/-- **The chains of the ends are the image of a face of the cube.** Let `P` be a chart of the
set `G` of chains through the first `n + 1` boxes, by the cube
`[0, a] ^ (n + 1) × S × closedBall 0 (r n)`, with exit graphs of bound `T₀`
(`BoxChainData.IsGluingChart`). For `a' ≤ a` with `a' ≤ e ^ (-T₀)` and `K ⊆ closedBall 0 (r n)`,
the set `BoxChainData.brokenEndChains` of `G` is the image under `P` of the points `(τ, y, v)`
of the cube with `τ ∈ [0, a'] ^ (n + 1)`, `τ 0 = 0` if `bs`, `τ n = 0` if `be`, and `v ∈ K`. -/
theorem IsGluingChart.brokenEndChains_eq_image {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {n : ℕ} {a : ℝ} {S : Set Y} {G : Set (Chains M (n + 1))}
    {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)} {A : Set X}
    {m : (Fin (n + 1) → ℝ) × Y → X} {μ : Chains M (n + 1) → X}
    {γ : X → (D.B n).unstable → (D.B n).stable} {h : X → ℝ → (D.B n).unstable → (D.B n).stable}
    {T₀ : ℝ} (hg : D.IsGluingChart Γ n a S G P A m μ γ h T₀) (bs be : Bool) {a' : ℝ}
    (ha : a' ≤ a) (haT : a' ≤ Real.exp (-T₀)) {K : Set (D.B n).unstable}
    (hK : K ⊆ closedBall 0 (D.r n)) :
    D.brokenEndChains G bs be a' K =
      P '' {q | q.1 ∈ univ.pi (fun _ ↦ Icc 0 a') ∧ (bs = true → q.1 0 = 0) ∧
        (be = true → q.1 (Fin.last n) = 0) ∧ q.2.1 ∈ S ∧ q.2.2 ∈ K} := by
  obtain ⟨e, he⟩ := hg.isParamChart.exists_homeomorph
  have hI : Icc (0 : ℝ) a' ⊆ Icc 0 a := Icc_subset_Icc_right ha
  -- On the cube, the last exit point of `P (τ, y, v)` has unstable reading `v`.
  have hread : ∀ τ ∈ univ.pi (fun _ : Fin (n + 1) ↦ Icc 0 a'), ∀ y ∈ S,
      ∀ v ∈ closedBall (0 : (D.B n).unstable) (D.r n),
        (D.B n).readUnstable ((P (τ, y, v)).2.2 (Fin.last n)).2 = v := fun τ hτ y hy v hv ↦
    have hτ' : τ ∈ univ.pi (fun _ : Fin (n + 1) ↦ Icc 0 a) := fun i _ ↦ hI (hτ i (mem_univ i))
    hg.hasChainExitGraphs.readUnstable_snd_last hg.mapsTo_addL hτ' hy
      (hg.hasChainExitGraphs.mapsTo_closedBall_of_le_exp hτ'
        (((hτ _ (mem_univ _)).2).trans haT) hy) hv
  ext c
  constructor
  · rintro ⟨hc, hτ, hbs, hbe, hcK⟩
    obtain ⟨⟨⟨τ, y, v⟩, hq⟩, hqc⟩ := e.surjective ⟨c, hc⟩
    obtain rfl : P (τ, y, v) = c := (he _).symm.trans (congrArg Subtype.val hqc)
    obtain ⟨hτa, hy, hv⟩ := hq
    have hτc := hg.isParamChart.snd_fst_apply τ hτa y hy v hv
    rw [hτc] at hτ hbs hbe
    rw [hread τ hτ y hy v hv] at hcK
    exact ⟨(τ, y, v), ⟨hτ, hbs, hbe, hy, hcK⟩, rfl⟩
  · rintro ⟨⟨τ, y, v⟩, ⟨hτ, hbs, hbe, hy, hv⟩, rfl⟩
    have hq : (τ, y, v) ∈ (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall 0 (D.r n)) :=
      ⟨fun i _ ↦ hI (hτ i (mem_univ i)), hy, hK hv⟩
    have hτc := hg.isParamChart.snd_fst_apply τ hq.1 y hy v (hK hv)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← he ⟨_, hq⟩]
      exact (e ⟨_, hq⟩).property
    · rwa [hτc]
    · rwa [hτc]
    · rwa [hτc]
    · rwa [hread τ hτ y hy v (hK hv)]


/-- **The chains through `k` breaks near a broken trajectory, with their ends.** Take the data
of `BoxChainData.exists_isParamChart_of_brokenChain` for `n + 1` boxes, and let the booleans
`bs` and `be` say whether the first box sits at the start and the last box at the end of the
trajectory, with `n + 1 = bs.toNat + k + be.toNat`, so that the trajectory breaks at the `k`
critical points of the other boxes.
* Let `y₀ ≠ 0` be a stable vector of box `0` with `‖y₀‖ < r 0`. If `bs` is false, the start
  `xs` is a nondegenerate critical point of index `finrank ℝ E`, a maximum, the chart of box `0`
  reads `(y₀, 0)`, and the point read from `(y₀, 0)` lies in the unstable set of `xs`.
* If `be` is false, the end `ye` is a nondegenerate critical point of index `0`, a minimum, and
  the point `x n` lies in the unstable set of the critical point `c (n + 1)` of the last box,
  with forward orbit tending to `ye`, inside a ball of radius `ρ n > 0` on which box `n` reads
  that unstable set in `ker P`.

Then there are new entrance radii `ρ₀'`, radii `r'` and transition times `T'`, discs `Γ'`, a set
`G` of chains through the first `n + 1` boxes, `a > 0` and compact sets `S` and `K` such that,
for the data `D'` of `D` with these fields, every chain of `D'.brokenEndChains G bs be a K`
starts in the unstable set of `xs` if `bs` is false and leaves the last box in the stable set of
`ye` if `be` is false, and there is a homeomorphism `e` from `[0, a] ^ k × S × K` onto that set
whose box parameters at `(τ, s)` are `τ` with a `0` put first if `bs` and last if `be`
(`Fin.padEnds`). At each break where this box parameter is positive, the piece of `e (τ, s)` is a
piece of the box of box time `-Real.log` of it, along the disc of `Γ'`, and the parameter
vanishes exactly when that piece is broken at the critical point of its box. When `be` is true,
`K = {0}`. -/
theorem exists_homeomorph_brokenEndChains (hMS : IsMorseSmaleGradient g f) (bs be : Bool)
    {n k : ℕ} (hk : n + 1 = bs.toNat + k + be.toNat)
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
    (hΦ₀ : IsBoxFlow (D.Φ 0) (D.r 0))
    {σ : ℝ≥0} (hΦs : FlowBoxEstimates (D.Φ 0) (D.r 0) σ)
    {κ ε : ℝ≥0} {L : (D.B 0).unstable ≃L[ℝ] (D.B 0).unstable}
    (hΦ₁ : SlabBoxEstimates (D.Φ 0 1) (D.r 0) κ ε L)
    {θ : ℝ≥0} (hκ : κ < 1) (hθ : 1 < θ)
    (hθσ : θ + ε * (1 + σ) ≤ ‖(L.symm : (D.B 0).unstable →L[ℝ] (D.B 0).unstable)‖₊⁻¹)
    (hσ : κ * σ + ε ≤ θ * σ) (hρ₀ : 0 < D.ρ₀ 0) (hρ₀r : D.ρ₀ 0 ≤ D.r 0)
    (hflow : ∀ j < n, ∀ᶠ δ in 𝓝[>] 0, IsBoxFlow (D.Φ (j + 1)) δ)
    (hest : ∀ j < n, ∀ σ : ℝ≥0, 0 < σ → ∃ (κ θ ε S₁ : ℝ≥0)
      (L : (D.B (j + 1)).unstable ≃L[ℝ] (D.B (j + 1)).unstable),
      κ < 1 ∧ 1 < θ ∧ σ ≤ S₁ ∧
      θ + ε * (1 + S₁) ≤
        ‖(L.symm : (D.B (j + 1)).unstable →L[ℝ] (D.B (j + 1)).unstable)‖₊⁻¹ ∧
      κ * S₁ + ε ≤ θ * S₁ ∧
      ∀ᶠ δ in 𝓝[>] 0, FlowBoxEstimates (D.Φ (j + 1)) δ S₁ ∧
        SlabBoxEstimates (D.Φ (j + 1) 1) δ κ ε L)
    {x : ℕ → M} (hx : ∀ j < n, x j ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (j + 1)))
    (hx' : ∀ j < n, Tendsto (fun t ↦ negGradientFlow g hf t (x j)) atTop (𝓝 (D.c (j + 1 + 1))))
    (hΓ : Γ 0 = D.baseDisc)
    {y₀ : (D.B 0).stable} (hy₀ : y₀ ≠ 0) (hy₀r : ‖y₀‖ < D.r 0) {xs : M}
    (hxs : bs = false → IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f xs ∧
      manifoldMorseIndex 𝓘(ℝ, E) f xs = Module.finrank ℝ E ∧
      (D.B 0).addL (y₀, 0) ∈ (D.B 0).q.target ∧
      (D.B 0).read (y₀, 0) ∈ (negGradientFlow g hf).unstableSet xs)
    (H₀ : Submodule ℝ (D.B 0).stable) {ye : M}
    (hye : be = false → IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f ye ∧
      manifoldMorseIndex 𝓘(ℝ, E) f ye = 0 ∧
      x n ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (n + 1)) ∧
      Tendsto (fun t ↦ negGradientFlow g hf t (x n)) atTop (𝓝 ye) ∧ 0 < ρ n ∧
      ∀ w ∈ closedBall (0 : E) (ρ n),
        (D.B n).q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (n + 1)) →
          (D.B n).P w = 0)
    (H₁ : Submodule ℝ (D.B n).unstable) :
    ∃ ρ₀' r' T' : ℕ → ℝ,
      ∃ Γ' : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable →
        (D.B j).stable,
      ∃ (G : Set (Chains M (n + 1))) (a : ℝ) (Y : Type u) (_ : TopologicalSpace Y) (S : Set Y)
        (K : Set (D.B n).unstable), 0 < a ∧ IsCompact S ∧ IsCompact K ∧
        (be = true → K = {0}) ∧
        (∀ c ∈ ({ D with ρ₀ := ρ₀', r := r', T := T' } : BoxChainData g hf).brokenEndChains G bs
            be a K,
          (bs = false → c.1 ∈ (negGradientFlow g hf).unstableSet xs) ∧
          (be = false → (c.2.2 (Fin.last n)).2 ∈ (negGradientFlow g hf).stableSet ye)) ∧
        ∃ e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) ≃ₜ
            ({ D with ρ₀ := ρ₀', r := r', T := T' } : BoxChainData g hf).brokenEndChains G bs
              be a K,
          ∀ q, (e q : Chains M (n + 1)).2.1 = Fin.padEnds (Nat.le.intro hk.symm) q.val.1 ∧
            (∀ i : Fin (n + 1), 0 < Fin.padEnds (Nat.le.intro hk.symm) q.val.1 i →
              (e q : Chains M (n + 1)).2.2 i ∈
                ({ D with ρ₀ := ρ₀', r := r', T := T' } : BoxChainData g hf).segmentPieces i
                (Γ' i (e q : Chains M (n + 1)).1
                  (fun l : Fin i ↦
                    Fin.padEnds (Nat.le.intro hk.symm) q.val.1 (Fin.castLE i.isLt.le l))
                  (fun l : Fin i ↦ (e q : Chains M (n + 1)).2.2 (Fin.castLE i.isLt.le l))
                  (Fin.padEnds (Nat.le.intro hk.symm) q.val.1 i))
                univ (-Real.log (Fin.padEnds (Nat.le.intro hk.symm) q.val.1 i))) ∧
            ∀ i : Fin (n + 1), Fin.padEnds (Nat.le.intro hk.symm) q.val.1 i = 0 ↔
              ((e q : Chains M (n + 1)).2.2 i).1 ∈
                  (negGradientFlow g hf).stableSet (D.c (i + 1)) ∧
                ((e q : Chains M (n + 1)).2.2 i).2 ∈
                  (negGradientFlow g hf).unstableSet (D.c (i + 1)) := by
  -- The base set: `{y₀}` at a start with a box, a slice through `y₀` at a maximum.
  obtain ⟨S₀, hS₀c, hS₀0, hS₀r, ρs, hρs, hS₀U⟩ : ∃ S₀ : Set (D.B 0).stable, IsCompact S₀ ∧
      (0 : (D.B 0).stable) ∉ S₀ ∧ S₀ ⊆ closedBall 0 (D.r 0) ∧ ∃ ρs > 0, bs = false →
        ∀ y ∈ S₀, ∀ w : (D.B 0).unstable, ‖w‖ ≤ ρs →
          (D.B 0).read (y, w) ∈ (negGradientFlow g hf).unstableSet xs := by
    cases bs with
    | true =>
      exact ⟨{y₀}, isCompact_singleton, by simpa [eq_comm] using hy₀,
        by simpa using hy₀r.le, 1, one_pos, fun h ↦ absurd h (by decide)⟩
    | false =>
      obtain ⟨hxsnd, hxsi, hy₀t, hy₀u⟩ := hxs rfl
      obtain ⟨S₀, hS₀c, -, -, hS₀0, hS₀r, ρs, hρs, hU₀⟩ :=
        D.exists_isCompact_forall_read_mem_unstableSet hxsnd hxsi hy₀ hy₀r hy₀t hy₀u H₀
      exact ⟨S₀, hS₀c, hS₀0, hS₀r, ρs, hρs, fun _ ↦ hU₀⟩
  -- The data with the entrance radius of box `0` at most `ρs`.
  set D₁ : BoxChainData g hf := { D with ρ₀ := Function.update D.ρ₀ 0 (min (D.ρ₀ 0) ρs) }
  have hρ₁ : D₁.ρ₀ 0 = min (D.ρ₀ 0) ρs := Function.update_self 0 (min (D.ρ₀ 0) ρs) D.ρ₀
  have hΓ₁ : Γ 0 = D₁.baseDisc :=
    hΓ.trans (D.baseDisc_eq_of_T_eq (ρ₀ := D₁.ρ₀) (r := D.r) rfl).symm
  obtain ⟨ρ₀', r', T', -, hpos, -, -, Γ', hΓ', w, Y, _, S', ι, a, G, P, X, _, A, m, μ, γ,
      h, T₀, ht, -⟩ :=
    D₁.exists_isParamChart_of_brokenChain hMS n hc hnd hind hind' hρ hρ' hρq hU hρq' hS' hcc
      (D₁.readsFlow_def.2 (D.readsFlow_def.1 hΦ))
      hr hread hSs hUu hΦ₀ hΦs hΦ₁ hκ hθ hθσ hσ (hρ₁ ▸ lt_min hρ₀ hρs)
      (hρ₁ ▸ (min_le_left _ _).trans hρ₀r) hflow hest hx hx' hS₀c hS₀0 hS₀r
      hΓ₁
  have hg := ht.isGluingChart
  -- The last free coordinates: `{0}` at an end with a box, a slice at a minimum.
  obtain ⟨K, δ, hδ, hKc, hKr, hK0, hKs⟩ : ∃ (K : Set (D.B n).unstable) (δ : ℝ), 0 < δ ∧
      IsCompact K ∧ K ⊆ closedBall 0 (r' n) ∧ (be = true → K = {0}) ∧
      (be = false → ∀ τ ∈ univ.pi (fun _ : Fin (n + 1) ↦ Icc 0 a), τ (Fin.last n) < δ →
        ∀ y ∈ S', ∀ v ∈ K,
          ((P (τ, y, v)).2.2 (Fin.last n)).2 ∈ (negGradientFlow g hf).stableSet ye) := by
    cases be with
    | true =>
      exact ⟨{0}, 1, one_pos, isCompact_singleton,
        singleton_subset_iff.2 (mem_closedBall_self (hpos n le_rfl).le), fun _ ↦ rfl,
        fun h ↦ absurd h (by decide)⟩
    | false =>
      obtain ⟨hyend, hyei, hxn, hxn', hρn, hUn⟩ := hye rfl
      obtain ⟨z₀, -, hz₀, -, -, hz₀t⟩ := (D.B n).exists_unstableEquivKer_tendsto_negGradientFlow
        hρn hUn hxn hxn' (hpos n le_rfl)
      rw [← NegGradientBoxChart.read_zero_left] at hz₀t
      obtain ⟨ε', -, δ, hδ, hKc, -, hKs⟩ :=
        ht.exists_isCompact_forall_snd_last_mem_stableSet hyend hyei hz₀
          (Flow.mem_stableSet.2 hz₀t) H₁
      exact ⟨_ ∩ closedBall 0 (r' n), δ, hδ, hKc.inter_right isClosed_closedBall,
        inter_subset_right, fun h ↦ absurd h (by decide),
        fun _ τ hτ hτδ y hy v hv ↦ hKs τ hτ hτδ y hy v hv.1⟩
  -- The cube of the end chains.
  set a' := min a (min (δ / 2) (Real.exp (-T₀)))
  have ha' : 0 < a' :=
    lt_min hg.isParamChart.pos (lt_min (half_pos hδ) (Real.exp_pos _))
  have ha'a : a' ≤ a := min_le_left _ _
  have ha'δ : a' < δ := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
  have ha'T : a' ≤ Real.exp (-T₀) := (min_le_right _ _).trans (min_le_right _ _)
  have himg := hg.brokenEndChains_eq_image bs be ha'a ha'T hKr
  obtain ⟨e, he⟩ := hg.isParamChart.exists_homeomorph_padEnds bs be hk ha'.le ha'a
    hg.isParamChart.isCompact subset_rfl hKc hKr
  refine ⟨ρ₀', r', T', Γ', G, a', Y, inferInstance, S', K, ha', hg.isParamChart.isCompact, hKc,
    hK0, fun c hc ↦ ?_, e.trans (Homeomorph.setCongr himg.symm), fun q ↦ ?_⟩
  · rw [himg] at hc
    obtain ⟨⟨τ, y, v⟩, ⟨hτ, -, -, hy, hv⟩, rfl⟩ := hc
    have hτa : τ ∈ univ.pi (fun _ : Fin (n + 1) ↦ Icc 0 a) :=
      fun i _ ↦ Icc_subset_Icc_right ha'a (hτ i (mem_univ i))
    refine ⟨fun hbs ↦ ?_, fun hbe ↦
      hKs hbe τ hτa ((hτ _ (mem_univ _)).2.trans_lt ha'δ) y hy v hv⟩
    exact ht.fst_mem_unstableSet hρs.le (hρ₁.trans_le (min_le_right _ _)) (hS₀U hbs)
      (hΓ'.trans hΓ₁)
      _ ⟨hτa, hy, hKr hv⟩
  · obtain ⟨-, h₁, h₂, h₃⟩ := he q
    exact ⟨h₁, h₂, h₃⟩
end BoxChainData

end SymplecticGeometry

end
