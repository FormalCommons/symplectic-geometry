/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainDiscs
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainRecords

/-!
# The gluing through several boxes: the equal-time boundary estimate, box by box

Let `P` be a chart of the induction through the first `k + 1` boxes
(`SymplecticGeometry.BoxChainData.IsGluingTower`) and `e` a chart of the chains of the ends
(`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart`) for the data of the tower. This file
compares, in one box `j`, the chains `e q` and `e q'` of two points with the same box
parameters: the unstable readings of their entrance points and the stable readings of their exit
points differ by at most `θ` times the differences of the other readings, once the box
parameters are small.

The box parameter of box `j` is read through `Fin.padEnds`, so that it is `0` at an end box that
the chart fixes. Where it vanishes, the piece of box `j` is a broken pair: its entrance point has
unstable reading `0`
(`BoxChainData.IsGluingTower.readUnstable_snd_snd_fst_eq_zero_of_isBrokenEndChainsChart`)
and its exit point has stable reading `0`, so both sides of the estimate are read from points of
the stable and unstable factors and the left side vanishes. Where it is a positive `s`, both
pieces are orbit segments of `D.Φ j` of the same time `-Real.log s` in the box of radius `r j`
of the tower, and the estimate is the equal-time boundary estimate of the box, in the form of
`SymplecticGeometry.exists_forall_norm_snd_sub_add_norm_fst_sub_le_of_negGradientFlow_read_eq`
(`Box/BoundaryData.lean`), at the radius `r j`: the maps `D.Φ j` read the negative gradient flow
(`SymplecticGeometry.BoxChainData.ReadsFlow`) in the boxes of the tower.

## Main results

* `BoxChainData.IsGluingTower.readStable_snd_snd_snd_eq_zero_of_isBrokenEndChainsChart`:
  at a box with box parameter `0`, the exit point of a chain of a chart of the chains of the
  ends has stable reading `0`.
* `BoxChainData.IsGluingTower.exists_norm_readUnstable_sub_add_norm_readStable_sub_le`:
  the equal-time boundary estimate, box by box, for the chains of a chart of the chains of the
  ends with the same box parameters.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
* [J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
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

namespace IsGluingTower

variable {x : ℕ → M} {S₀ : Set (D.B 0).stable} {w : ℕ → M} {ρ₀ r T : ℕ → ℝ} {k : ℕ} {a : ℝ}
  {Y : Type u} [TopologicalSpace Y] {S : Set Y} {G : Set (Chains M (k + 1))}
  {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {X : Type u}
  [TopologicalSpace X] {A : Set X} {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
  {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
  {T₀ : ℝ} {bs be : Bool} {l : ℕ} {hk : k + 1 = bs.toNat + l + be.toNat} {a' : ℝ}
  {K : Set (D.B k).unstable} {xs ye : M}
  {e : ((univ.pi fun _ : Fin l ↦ Icc 0 a') ×ˢ (S ×ˢ K) : Set _) →
    ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a' K}

/-- **A broken piece of a chain of the ends leaves on the unstable factor.** Let `P` be a chart of
the induction through the first `k + 1` boxes (`BoxChainData.IsGluingTower`), and let `e` be a
chart of the chains of the ends (`BoxChainData.IsBrokenEndChainsChart`) for the data of the
tower. At every box `j ≤ k` whose box parameter in the chain `e q` vanishes, the exit point of
box `j` of `e q` has stable reading `0` in box `j`. -/
theorem readStable_snd_snd_snd_eq_zero_of_isBrokenEndChainsChart
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀)
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a xs ye e)
    (q : ((univ.pi fun _ : Fin l ↦ Icc 0 a') ×ˢ (S ×ˢ K) : Set _)) {j : Fin (k + 1)}
    (hj : (e q : Chains M (k + 1)).2.1 j = 0) :
    (D.B j).readStable ((e q : Chains M (k + 1)).2.2 j).2 = 0 := by
  obtain ⟨y, hy, hpiece⟩ := BoxChainData.exists_apply_eq_of_mem_paramChains _
    (ht.mem_paramChains_of_isBrokenEndChainsChart he q) hj.le
  rw [hpiece]
  exact (D.B j).readStable_read ((D.B j).addL_zero_left_mem_target
    (ht.mapsTo_addL (Nat.le_of_lt_succ j.isLt)) (mem_closedBall_zero_iff.1 hy))

/-- The equal-time boundary estimate of box `j`, read on `M`. Let every map that reads the
negative gradient flow forward in the box of radius `ρ` satisfy the estimate at the time `t ≥ 0`
on the points of the box. Then the readings of the end points of two orbit segments of a map `Φ`
that reads the flow, over `[0, t]` in the box, satisfy it too, whether or not their starting
points `y₁`, `y₂` lie in the box: the estimate is applied to `Φ` with the points `Φ 0 yᵢ` of the
box, read at the same points of `M` as `yᵢ`, sent back to `yᵢ`. -/
private theorem norm_readUnstable_sub_add_norm_readStable_sub_le {j : ℕ} {ρ θ t : ℝ}
    (Φ : ℝ → (D.B j).stable × (D.B j).unstable → (D.B j).stable × (D.B j).unstable)
    (hread : MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) ρ ×ˢ closedBall (0 : (D.B j).unstable) ρ)
      (D.B j).q.target)
    (hΦ : ∀ t y, 0 ≤ t →
      (∀ u ∈ Icc 0 t, Φ u y ∈ closedBall (0 : (D.B j).stable) ρ ×ˢ
        closedBall (0 : (D.B j).unstable) ρ) →
        negGradientFlow g hf t ((D.B j).read y) = (D.B j).read (Φ t y))
    (hest : ∀ Ψ : ℝ → (D.B j).stable × (D.B j).unstable → (D.B j).stable × (D.B j).unstable,
      (∀ t y, 0 ≤ t →
        (∀ u ∈ Icc 0 t, Ψ u y ∈ closedBall (0 : (D.B j).stable) ρ ×ˢ
          closedBall (0 : (D.B j).unstable) ρ) →
          negGradientFlow g hf t ((D.B j).read y) = (D.B j).read (Ψ t y)) →
      ∀ y ∈ closedBall (0 : (D.B j).stable) ρ ×ˢ closedBall (0 : (D.B j).unstable) ρ,
      ∀ y' ∈ closedBall (0 : (D.B j).stable) ρ ×ˢ closedBall (0 : (D.B j).unstable) ρ,
      (∀ u ∈ Icc 0 t, Ψ u y ∈ closedBall (0 : (D.B j).stable) ρ ×ˢ
        closedBall (0 : (D.B j).unstable) ρ) →
      (∀ u ∈ Icc 0 t, Ψ u y' ∈ closedBall (0 : (D.B j).stable) ρ ×ˢ
        closedBall (0 : (D.B j).unstable) ρ) →
        ‖y.2 - y'.2‖ + ‖(Ψ t y).1 - (Ψ t y').1‖ ≤
          θ * (‖y.1 - y'.1‖ + ‖(Ψ t y).2 - (Ψ t y').2‖))
    (ht : 0 ≤ t) {y₁ y₂ : (D.B j).stable × (D.B j).unstable}
    (h₁ : ∀ u ∈ Icc 0 t, Φ u y₁ ∈ closedBall (0 : (D.B j).stable) ρ ×ˢ
      closedBall (0 : (D.B j).unstable) ρ)
    (h₂ : ∀ u ∈ Icc 0 t, Φ u y₂ ∈ closedBall (0 : (D.B j).stable) ρ ×ˢ
      closedBall (0 : (D.B j).unstable) ρ) :
    ‖(D.B j).readUnstable ((D.B j).read y₁) - (D.B j).readUnstable ((D.B j).read y₂)‖ +
        ‖(D.B j).readStable ((D.B j).read (Φ t y₁)) -
          (D.B j).readStable ((D.B j).read (Φ t y₂))‖ ≤
      θ * (‖(D.B j).readStable ((D.B j).read y₁) - (D.B j).readStable ((D.B j).read y₂)‖ +
        ‖(D.B j).readUnstable ((D.B j).read (Φ t y₁)) -
          (D.B j).readUnstable ((D.B j).read (Φ t y₂))‖) := by
  classical
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have htt : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  -- The points `Φ 0 yᵢ` lie in the box and are read at the same points of `M` as `yᵢ`.
  have hz : ∀ y : (D.B j).stable × (D.B j).unstable, (∀ u ∈ Icc 0 t, Φ u y ∈
      closedBall (0 : (D.B j).stable) ρ ×ˢ closedBall (0 : (D.B j).unstable) ρ) →
      (D.B j).read (Φ 0 y) = (D.B j).read y := fun y hy ↦ by
    rw [← hΦ 0 y le_rfl fun u hu ↦ hy u ⟨hu.1, hu.2.trans ht⟩, Flow.map_zero_apply]
  -- `Φ` with the starting points `Φ 0 y₁`, `Φ 0 y₂` sent back to `y₁`, `y₂`.
  let G : (D.B j).stable × (D.B j).unstable → (D.B j).stable × (D.B j).unstable :=
    fun y ↦ if y = Φ 0 y₁ then y₁ else if y = Φ 0 y₂ then y₂ else y
  have hGread : ∀ y, (D.B j).read (G y) = (D.B j).read y := fun y ↦ by
    simp only [G]
    split_ifs with hy₁ hy₂
    · rw [hy₁, hz y₁ h₁]
    · rw [hy₂, hz y₂ h₂]
    · rfl
  have hΨ : ∀ t y, 0 ≤ t →
      (∀ u ∈ Icc 0 t, Φ u (G y) ∈ closedBall (0 : (D.B j).stable) ρ ×ˢ
        closedBall (0 : (D.B j).unstable) ρ) →
        negGradientFlow g hf t ((D.B j).read y) = (D.B j).read (Φ t (G y)) := fun s y hs hy ↦ by
    rw [← hGread y]
    exact hΦ s (G y) hs hy
  have hG₁ : G (Φ 0 y₁) = y₁ := by simp only [G, ↓reduceIte]
  have hG₂ : ∀ u ∈ Icc 0 t, Φ u (G (Φ 0 y₂)) ∈ closedBall (0 : (D.B j).stable) ρ ×ˢ
      closedBall (0 : (D.B j).unstable) ρ := fun u hu ↦ by
    by_cases h : Φ 0 y₂ = Φ 0 y₁
    · simp only [G, h, ↓reduceIte]
      exact h₁ u hu
    · simp only [G, h, ↓reduceIte]
      exact h₂ u hu
  have hG₁' : ∀ u ∈ Icc 0 t, Φ u (G (Φ 0 y₁)) ∈ closedBall (0 : (D.B j).stable) ρ ×ˢ
      closedBall (0 : (D.B j).unstable) ρ := by
    rw [hG₁]
    exact h₁
  -- The exit points are read at the end points of the orbits of `Φ 0 y₁`, `Φ 0 y₂`.
  have ho₂ : (D.B j).read (Φ t y₂) = (D.B j).read (Φ t (G (Φ 0 y₂))) := by
    rw [← hΦ t y₂ ht h₂, ← hz y₂ h₂, hΨ t _ ht hG₂]
  have ho₁ : Φ t y₁ = Φ t (G (Φ 0 y₁)) := by rw [hG₁]
  rw [← hz y₁ h₁, ← hz y₂ h₂, ho₂, ho₁,
    (D.B j).readStable_read (hread (h₁ 0 h0)), (D.B j).readUnstable_read (hread (h₁ 0 h0)),
    (D.B j).readStable_read (hread (h₂ 0 h0)), (D.B j).readUnstable_read (hread (h₂ 0 h0)),
    (D.B j).readStable_read (hread (hG₁' t htt)), (D.B j).readUnstable_read (hread (hG₁' t htt)),
    (D.B j).readStable_read (hread (hG₂ t htt)), (D.B j).readUnstable_read (hread (hG₂ t htt))]
  exact hest (fun u y ↦ Φ u (G y)) hΨ _ (h₁ 0 h0) _ (h₂ 0 h0) hG₁' hG₂

/-- **The equal-time boundary estimate for the chains of the ends, box by box.** Let `P` be a
chart of the induction through the first `k + 1` boxes (`BoxChainData.IsGluingTower`) over a
base set `S₀` in the closed ball of radius `D.r 0`, with the entrance disc `Γ 0 = D.baseDisc` at
box `0`, whose maps `D.Φ i` read the negative gradient flow (`BoxChainData.ReadsFlow`). Let `e`
be a chart of the chains of the ends (`BoxChainData.IsBrokenEndChainsChart`) for the data of the
tower, on the cube `[0, a'] ^ l × (S × K)`, with `k + 1 = bs.toNat + l + be.toNat`; let
`w₀ ∈ Y × Eᵤ`, let `j ≤ k` be a box, write `r j` for its radius in the tower and
`(p, o)`, `(p', o')` for the entrance and exit points of box `j` of chains `e q` and `e q'`.

Suppose that, if the box parameter of box `j` is not fixed at `0` by `bs` and `be`
(`bs.toNat ≤ j < bs.toNat + l`), the box `j` of radius `r j` satisfies the equal-time boundary
estimate: for every `θ > 0` there is `T₁` such that for every map `Ψ` that reads the negative
gradient flow forward in the box of radius `r j`, every `t ≥ T₁` and all points `y`, `y'` of the
box whose orbits under `Ψ` stay in the box over `[0, t]`,
`‖y.2 - y'.2‖ + ‖(Ψ t y).1 - (Ψ t y').1‖ ≤ θ (‖y.1 - y'.1‖ + ‖(Ψ t y).2 - (Ψ t y').2‖)`.

Then for every `θ > 0` there are `a₁ > 0` and a neighbourhood `N` of `w₀` such that for all
points `q = (τ, w)` and `q' = (τ, w')` of the cube with the same box parameters
`τ ∈ [0, a₁] ^ l` and with `w, w' ∈ N`, in the box chart `D.B j`,
`‖readUnstable p - readUnstable p'‖ + ‖readStable o - readStable o'‖ ≤
  θ (‖readStable p - readStable p'‖ + ‖readUnstable o - readUnstable o'‖)`.
The neighbourhood `N` may be taken to be the whole space.

The hypothesis on box `j` is the conclusion of
`SymplecticGeometry.exists_forall_norm_snd_sub_add_norm_fst_sub_le_of_negGradientFlow_read_eq`
at the radius `r j`. That theorem gives it for every radius `r j ∈ (0, δ₀]`, with `δ₀` depending
only on the box chart, when the Morse index of the critical point `D.c (j + 1)` of box `j` is
neither `0` nor `finrank ℝ E`. The tower bounds `r j` only by `D.r j`
(`BoxChainData.IsGluingTower.r_le`) and says nothing of that Morse index, so the estimate at the
radius `r j` is asked of the construction of the tower, which may shrink the radius of each box
it adds. A box whose parameter is fixed at `0` needs no such hypothesis: its pieces are broken
pairs, and the left side vanishes. The hypotheses `Γ 0 = D.baseDisc` and `S₀ ⊆ closedBall 0
(D.r 0)` are used only there, at box `0`, where the tower leaves the entrance disc free
(`BoxChainData.IsGluingTower.readUnstable_snd_snd_fst_eq_zero_of_isBrokenEndChainsChart`). -/
theorem exists_norm_readUnstable_sub_add_norm_readStable_sub_le
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀) (hΓ : Γ 0 = D.baseDisc)
    (hS₀ : S₀ ⊆ closedBall 0 (D.r 0)) (hΦ : D.ReadsFlow)
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a xs ye e)
    (w₀ : Y × (D.B k).unstable) (j : Fin (k + 1))
    (hest : (j : ℕ) ∈ Ico bs.toNat (bs.toNat + l) →
      ∀ θ : ℝ≥0, 0 < θ → ∃ T₁ : ℝ,
        ∀ Ψ : ℝ → (D.B j).stable × (D.B j).unstable → (D.B j).stable × (D.B j).unstable,
        (∀ t y, 0 ≤ t →
          (∀ u ∈ Icc 0 t, Ψ u y ∈ closedBall (0 : (D.B j).stable) (r j) ×ˢ
            closedBall (0 : (D.B j).unstable) (r j)) →
            negGradientFlow g hf t ((D.B j).read y) = (D.B j).read (Ψ t y)) →
        ∀ t ≥ T₁,
          ∀ y ∈ closedBall (0 : (D.B j).stable) (r j) ×ˢ closedBall (0 : (D.B j).unstable) (r j),
          ∀ y' ∈ closedBall (0 : (D.B j).stable) (r j) ×ˢ closedBall (0 : (D.B j).unstable) (r j),
          (∀ u ∈ Icc 0 t, Ψ u y ∈ closedBall (0 : (D.B j).stable) (r j) ×ˢ
            closedBall (0 : (D.B j).unstable) (r j)) →
          (∀ u ∈ Icc 0 t, Ψ u y' ∈ closedBall (0 : (D.B j).stable) (r j) ×ˢ
            closedBall (0 : (D.B j).unstable) (r j)) →
            ‖y.2 - y'.2‖ + ‖(Ψ t y).1 - (Ψ t y').1‖ ≤
              θ * (‖y.1 - y'.1‖ + ‖(Ψ t y).2 - (Ψ t y').2‖))
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ a₁ > 0, ∃ N ∈ 𝓝 w₀, ∀ q q' : ((univ.pi fun _ : Fin l ↦ Icc 0 a') ×ˢ (S ×ˢ K) : Set _),
      q.val.1 = q'.val.1 → q.val.1 ∈ univ.pi (fun _ ↦ Icc 0 a₁) → q.val.2 ∈ N → q'.val.2 ∈ N →
        ‖(D.B j).readUnstable ((e q : Chains M (k + 1)).2.2 j).1 -
            (D.B j).readUnstable ((e q' : Chains M (k + 1)).2.2 j).1‖ +
          ‖(D.B j).readStable ((e q : Chains M (k + 1)).2.2 j).2 -
            (D.B j).readStable ((e q' : Chains M (k + 1)).2.2 j).2‖ ≤
        θ * (‖(D.B j).readStable ((e q : Chains M (k + 1)).2.2 j).1 -
            (D.B j).readStable ((e q' : Chains M (k + 1)).2.2 j).1‖ +
          ‖(D.B j).readUnstable ((e q : Chains M (k + 1)).2.2 j).2 -
            (D.B j).readUnstable ((e q' : Chains M (k + 1)).2.2 j).2‖) := by
  set D' : BoxChainData g hf := { D with ρ₀ := ρ₀, r := r, T := T }
  have hj : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.isLt
  have hread := ht.mapsTo_addL hj
  -- A threshold time for box `j`, if its parameter is free; none is needed otherwise.
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : ℝ, (j : ℕ) ∈ Ico bs.toNat (bs.toNat + l) →
      ∀ Ψ : ℝ → (D.B j).stable × (D.B j).unstable → (D.B j).stable × (D.B j).unstable,
        (∀ t y, 0 ≤ t →
          (∀ u ∈ Icc 0 t, Ψ u y ∈ closedBall (0 : (D.B j).stable) (r j) ×ˢ
            closedBall (0 : (D.B j).unstable) (r j)) →
            negGradientFlow g hf t ((D.B j).read y) = (D.B j).read (Ψ t y)) →
        ∀ t ≥ T₁,
          ∀ y ∈ closedBall (0 : (D.B j).stable) (r j) ×ˢ closedBall (0 : (D.B j).unstable) (r j),
          ∀ y' ∈ closedBall (0 : (D.B j).stable) (r j) ×ˢ closedBall (0 : (D.B j).unstable) (r j),
          (∀ u ∈ Icc 0 t, Ψ u y ∈ closedBall (0 : (D.B j).stable) (r j) ×ˢ
            closedBall (0 : (D.B j).unstable) (r j)) →
          (∀ u ∈ Icc 0 t, Ψ u y' ∈ closedBall (0 : (D.B j).stable) (r j) ×ˢ
            closedBall (0 : (D.B j).unstable) (r j)) →
            ‖y.2 - y'.2‖ + ‖(Ψ t y).1 - (Ψ t y').1‖ ≤
              θ * (‖y.1 - y'.1‖ + ‖(Ψ t y).2 - (Ψ t y').2‖) := by
    by_cases hfree : (j : ℕ) ∈ Ico bs.toNat (bs.toNat + l)
    · obtain ⟨T₁, hT₁⟩ := hest hfree ⟨θ, hθ.le⟩ hθ
      exact ⟨T₁, fun _ ↦ hT₁⟩
    · exact ⟨0, fun h ↦ absurd h hfree⟩
  refine ⟨Real.exp (-max T₁ 0), Real.exp_pos _, univ, univ_mem, ?_⟩
  rintro q q' hqq' hτ - -
  obtain ⟨-, hpar, hpos, -⟩ := isPadEndsChart_def.1 he.isPadEndsChart q
  obtain ⟨-, hpar', hpos', -⟩ := isPadEndsChart_def.1 he.isPadEndsChart q'
  set s := Fin.padEnds (Nat.le.intro hk.symm) q.val.1 j with hs
  rcases le_or_gt s 0 with hs0 | hs0
  · -- A vanishing parameter: both pieces are broken pairs, and the left side is `0`.
    have h0 : s = 0 := le_antisymm hs0 (by
      have := ((mem_brokenEndChains_iff _).1 (e q).property).2.1 j (mem_univ j)
      rw [hpar] at this
      exact this.1)
    have hq0 : (e q : Chains M (k + 1)).2.1 j = 0 := by rw [hpar]; exact h0
    have hq0' : (e q' : Chains M (k + 1)).2.1 j = 0 := by rw [hpar', ← hqq']; exact h0
    rw [ht.readUnstable_snd_snd_fst_eq_zero_of_isBrokenEndChainsChart hΓ hS₀ he q hq0,
      ht.readUnstable_snd_snd_fst_eq_zero_of_isBrokenEndChainsChart hΓ hS₀ he q' hq0',
      ht.readStable_snd_snd_snd_eq_zero_of_isBrokenEndChainsChart he q hq0,
      ht.readStable_snd_snd_snd_eq_zero_of_isBrokenEndChainsChart he q' hq0']
    simp only [sub_self, norm_zero, add_zero]
    positivity
  · -- A positive parameter: two orbit segments of `D.Φ j` of the same time in the box.
    have hfree : (j : ℕ) ∈ Ico bs.toNat (bs.toNat + l) := by
      by_contra hfree
      exact hs0.ne' (Fin.padEnds_apply_of_notMem_Ico _ hfree)
    have hsa : s ≤ Real.exp (-max T₁ 0) := by
      obtain ⟨i, hi⟩ : ∃ i : Fin l, Fin.castLE (Nat.le.intro hk.symm) (Fin.natAdd _ i) = j :=
        ⟨⟨(j : ℕ) - bs.toNat, by have := hfree.1; have := hfree.2; omega⟩, Fin.ext (by
          simp only [Fin.val_castLE, Fin.val_natAdd]; have := hfree.1; omega)⟩
      rw [hs, ← hi, Fin.padEnds_natAdd]
      exact (hτ i (mem_univ i)).2
    have htime : max T₁ 0 ≤ -Real.log s := by
      rw [le_neg, Real.log_le_iff_le_exp hs0]
      exact hsa
    have hs' : Fin.padEnds (Nat.le.intro hk.symm) q'.val.1 j = s := by rw [hs, hqq']
    obtain ⟨u, -, hseg, -, hpiece⟩ := D'.mem_segmentPieces.1 (hpos j hs0)
    obtain ⟨u', -, hseg', -, hpiece'⟩ := D'.mem_segmentPieces.1 (hpos' j (hs' ▸ hs0))
    rw [hs'] at hpiece' hseg'
    rw [hpiece, hpiece']
    exact norm_readUnstable_sub_add_norm_readStable_sub_le (D.Φ j) hread
      ((readsFlow_def _).1 (hΦ.of_le (ρ₀ := ρ₀) (T := T) ht.r_le) j)
      (fun Ψ hΨ ↦ hT₁ hfree Ψ hΨ _ ((le_max_left _ _).trans htime))
      ((le_max_right _ _).trans htime) hseg hseg'

end IsGluingTower

end BoxChainData

end SymplecticGeometry

end
