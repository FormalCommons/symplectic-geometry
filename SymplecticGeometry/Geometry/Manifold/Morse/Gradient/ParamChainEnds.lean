/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainInduction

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

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

universe u

open Bundle Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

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

end BoxChainData

end SymplecticGeometry

end
