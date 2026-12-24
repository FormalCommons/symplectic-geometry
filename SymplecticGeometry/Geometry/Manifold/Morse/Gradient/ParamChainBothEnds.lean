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
# Uniqueness of the partner with both ends moved, from a maximum to a minimum

When a broken trajectory starts at a maximum and ends at a minimum of `f`, no box is put at
either end, and the chart `P` of the induction over the boxes
(`SymplecticGeometry.BoxChainData.IsGluingTower`) has a base set `S₀` in an affine slice
`y₀ + H₀` of the stable space of box `0`, transverse to the flow, and last free coordinates on a
slice `z₀ + H` of the unstable space of box `k`, also transverse to the flow. The partner of a
chain is then unique even when its first point and its entrance point into box `0` move along
their orbit by a small time, and its last exit point moves along its own orbit by another.

This file proves this by putting together the two ends: the time at box `0` vanishes because
the orbit of the entrance point meets the slice `y₀ + H₀` at one small time only
(`SymplecticGeometry.BoxChainData.exists_continuousOn_readStable_flowMove_mem_iff`), as in
`BoxChainData.IsGluingTower.exists_forall_eq_of_apply_eq_negGradientFlow_of_readStable_mem`;
then the first point is that of the chain moved by `BoxChainData.Chains.flowMove`, and the
uniqueness with the last exit moved,
`BoxChainData.IsGluingTower.exists_forall_eq_of_apply_eq_negGradientFlow_of_norm_sub_le`,
applies.

## Main results

* The uniqueness of the partner with both ends moved, `BoxChainData.IsGluingTower.`
  `exists_forall_eq_of_apply_eq_negGradientFlow_of_readStable_mem_of_norm_sub_le`.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

universe u

open Bundle Metric Set Topology TauCeti
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

namespace IsGluingTower

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {D : BoxChainData g hf}
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {x : ℕ → M} {S₀ : Set (D.B 0).stable} {w : ℕ → M} {ρ₀ r T : ℕ → ℝ}
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}
  {k : ℕ} {a : ℝ} {Y : Type u} [TopologicalSpace Y] {S : Set Y} {G : Set (Chains M (k + 1))}
  {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {X : Type u}
  [TopologicalSpace X] {A : Set X} {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
  {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
  {T₀ : ℝ}

/-- **Uniqueness of the partner, with both ends moved.** Let `P` be a chart of the induction
through the first `k + 1` boxes over a base set `S₀` of stable vectors of box `0`
(`BoxChainData.IsGluingTower`), and `φ` the negative gradient flow.

At box `0`, let `y₀` be a stable vector with `(D.B 0).addL (y₀, 0)` in the target of the chart,
`d ≠ 0` the velocity at time `0` of the stable coordinate along the orbit of the point read from
`(y₀, 0)`, and `H₀` a complement of `ℝ ∙ d`, with `S₀` inside the slice `y₀ + H₀`. At box `k`,
let `z₀`, `ρ` and `H` be as in
`BoxChainData.IsGluingTower.exists_forall_eq_of_apply_eq_negGradientFlow_of_mem_unstableSet`, and
`ι` the identification `unstableEquivKer` of the unstable subspace of box `k` with `ker P`.

Then there are `ε > 0`, the sets `N j` of
`BoxChainData.IsGluingTower.exists_forall_eq_of_apply_eq_negGradientFlow`, a neighbourhood `N₀`
of the point read in box `0` from `(y₀, 0)`, and `η > 0`, `δ > 0` with the following property.
Let `q` and `q'` be points of the cube `[0, a] ^ (k + 1) × S × closedBall 0 (r k)` of the chart,
with last box parameters `q.1 k < δ` and `q'.1 k ≤ e ^ (-T₀)`, with `‖q.2.2 - z₀‖ ≤ η`, and with
last free coordinates `v` such that `ι (v - z₀) ∈ H`, such that the piece `0` of `P q` enters
box `0` at a point of `N₀` and the piece `j` enters box `j` at a point of `N j` for
`1 ≤ j ≤ k`. Let `t j` be times with `|t j| < ε` and `t j = 0` for `j > k + 1`. If `P q'` is
the chain `(P q).flowMove φ t` (`BoxChainData.Chains.flowMove`) with its first point replaced by
that of `P q` moved by `φ (t 0)`, then `q' = q`.

This puts together
`BoxChainData.IsGluingTower.exists_forall_eq_of_apply_eq_negGradientFlow_of_readStable_mem`, where
`t (k + 1)` vanishes, and
`BoxChainData.IsGluingTower.exists_forall_eq_of_apply_eq_negGradientFlow_of_norm_sub_le`, where
`t 0` vanishes and the first point is not moved apart from the chain. -/
theorem exists_forall_eq_of_apply_eq_negGradientFlow_of_readStable_mem_of_norm_sub_le
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀) {y₀ : (D.B 0).stable}
    (hy₀t : (D.B 0).addL (y₀, 0) ∈ (D.B 0).q.target)
    (hd : deriv (fun t ↦ (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0 ≠
      0)
    {H₀ : Submodule ℝ (D.B 0).stable}
    (hH₀ : IsCompl (ℝ ∙ deriv (fun t ↦
      (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0) H₀)
    (hS₀ : S₀ ⊆ {y | y - y₀ ∈ H₀}) {ρ : ℝ}
    (hU : ∀ v ∈ closedBall (0 : E) ρ, (D.B k).q.symm v ∈
      Flow.unstableSet (negGradientFlow g hf) (D.c (k + 1)) → (D.B k).P v = 0)
    {z₀ : (D.B k).unstable} (hz₀ : ‖z₀‖ < r k)
    (hzρ : ‖((D.B k).unstableEquivKer z₀ : E)‖ < ρ) (hz₀0 : z₀ ≠ 0)
    (hzU : (D.B k).read (0, z₀) ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (k + 1)))
    {H : Submodule ℝ (LinearMap.ker ((D.B k).P : E →ₗ[ℝ] E))}
    (hH : IsCompl (ℝ ∙ deriv (fun t ↦ (D.B k).unstableEquivKer
      ((D.B k).readUnstable (negGradientFlow g hf t ((D.B k).read (0, z₀))) - z₀)) 0) H) :
    ∃ ε > (0 : ℝ), ∃ N : ℕ → Set M,
      (∀ j < k, N (j + 1) ∈ 𝓝 (negGradientFlow g hf (T (j + 1)) (w j))) ∧
      ∃ N₀ ∈ 𝓝 ((D.B 0).read (y₀, 0)), ∃ η > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ q ∈ (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall (0 : (D.B k).unstable) (r k)),
      ∀ q' ∈ (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall (0 : (D.B k).unstable) (r k)),
        q.1 (Fin.last k) < δ → q'.1 (Fin.last k) ≤ Real.exp (-T₀) → ‖q.2.2 - z₀‖ ≤ η →
        (D.B k).unstableEquivKer (q.2.2 - z₀) ∈ H →
        (D.B k).unstableEquivKer (q'.2.2 - z₀) ∈ H →
        ((P q).2.2 0).1 ∈ N₀ → (∀ j : Fin (k + 1), 0 < (j : ℕ) → ((P q).2.2 j).1 ∈ N j) →
        ∀ t : ℕ → ℝ, (∀ j, k + 1 < j → t j = 0) → (∀ j, |t j| < ε) →
        P q' = (negGradientFlow g hf (t 0) (P q).1,
          ((P q).flowMove (negGradientFlow g hf) t).2) → q' = q := by
  obtain ⟨ε₀, hε₀, N, hN, η, hη, δ, hδ, huniq⟩ :=
    ht.exists_forall_eq_of_apply_eq_negGradientFlow_of_norm_sub_le hU hz₀ hzρ hz₀0 hzU hH
  obtain ⟨ε₁, hε₁, U, hUo, heU, t₀, -, -, ht₀⟩ :=
    D.exists_continuousOn_readStable_flowMove_mem_iff hy₀t hd hH₀
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, N, hN, U, hUo.mem_nhds heU, η, hη, δ, hδ,
    fun q hq q' hq' hqδ hq'T hqη hqH hq'H hqU hqN t htk htε hPq ↦ ?_⟩
  have hiff := (ht₀ (P q) hqU).2.2
  -- The entrance points into box `0` of `P q` and of `P q'` lie on the slice `y₀ + H₀`.
  have hq0 : (D.B 0).readStable ((P q).2.2 0).1 - y₀ ∈ H₀ := hS₀ (ht.readStable_mem_of_mem q hq)
  have hq'0 :
      (D.B 0).readStable (((P q).flowMove (negGradientFlow g hf) t).2.2 0).1 - y₀ ∈ H₀ := by
    have := hS₀ (ht.readStable_mem_of_mem q' hq')
    rwa [hPq] at this
  -- So the orbit of the first meets the slice at the times `0` and `t 0`, and `t 0` vanishes.
  have ht0 : t 0 = 0 := by
    have h0 : (0 : ℕ → ℝ) 0 = t₀ ((P q).2.2 0).1 :=
      (hiff 0 (by rw [Pi.zero_apply, abs_zero]; exact hε₁)).1 (by rwa [Chains.flowMove_zero])
    rw [(hiff t ((htε 0).trans_le (min_le_right _ _))).1 hq'0, ← h0, Pi.zero_apply]
  -- Then `P q'` is `P q` moved by `t`, with the last exit moved by `t (k + 1)` only.
  rw [ht0, Flow.map_zero_apply, ← Chains.flowMove_fst (negGradientFlow g hf) t (P q),
    Prod.mk.eta] at hPq
  exact huniq q hq q' hq' hqδ hq'T hqη hqH hq'H hqN t ht0 htk
    (fun j ↦ (htε j).trans_le (min_le_left _ _)) hPq

end IsGluingTower

end BoxChainData

end SymplecticGeometry

end
