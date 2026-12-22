/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import SymplecticGeometry.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.IdempotentRange
import SymplecticGeometry.Topology.Algebra.Module.ContinuousLinearMap.Idempotent

/-!
# Regularity of graphs over the range of a projection

Let `P` be an idempotent continuous linear endomorphism of a finite-dimensional space `E`, and
`G : E → E` a graph map over its range: `P ∘ G = 0` and `G ∘ P = G`. This file shows that the
graph `w ↦ w + G w` gains the regularity of a straightening map: if a `C^n` map `φ`, with
invertible derivative at a point `x₀ = v₀ + G v₀` of the graph, sends the graph near `v₀` into the
range of `P`, and `G` is differentiable at `v₀`, then `G` is `C^n` at `v₀`
(`ContDiffAt.of_comp_graph_mem_range`). A map with `G ∘ P = G` that is `C^n` for every finite `n`
at the points of the range of `P` in a set `s` is smooth at every point that `P` sends into `s`
(`ContinuousLinearMap.contDiffAt_infty_of_forall_nat_mem_range`).

Two graph maps `G₁` and `G₂` with derivative zero at the origin, read through continuous linear
maps `L₁` and `L₂` (typically a projection and its complement), give a local diffeomorphism
`z ↦ z + G₁ (L₁ z) + G₂ (L₂ z)` near the origin, tangent there to the identity
(`ContinuousLinearMap.exists_openPartialHomeomorph_add_comp_add_comp`). This is Tau Ceti's
inverse function theorem `TauCeti.ContDiffOn.exists_openPartialHomeomorph`, with a `C^n` inverse
on the whole target. Unlike Tau Ceti's graph chart
`ContinuousLinearMap.exists_projectionGraphChart_ball`, which straightens one graph by an
explicit shear, this map has no explicit inverse.

## Proof

Let `ψ` be the local inverse of `φ` at `x₀` (Mathlib's `HasStrictFDerivAt.localInverse`), which
is `C^n` at `φ x₀` by `ContDiffAt.to_localInverse`. The maps
`K x = φ (P x + G x) + (x - P x)` and `H y = P (ψ (P y)) + (y - P y)` satisfy `H (K x) = x` near
`v₀`, `H` is `C^n` at `K v₀` and `K` is differentiable at `v₀`, so `K` is `C^n` at `v₀` by
`ContDiffAt.of_local_left_inverse_of_finrank_eq`. Near `v₀`, `G x = ψ (P (K x)) - P x`.
-/

public section

open Filter Metric Topology
open scoped ContDiff

namespace ContDiffAt

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **A graph straightened by a `C^n` map is `C^n`.** Let `E` be finite-dimensional, `P` an
idempotent continuous linear endomorphism of `E`, and `G : E → E` with `P (G x) = 0` and
`G (P x) = G x` for all `x`. Let `v₀ ∈ range P`, with `G` differentiable at `v₀`. Let `φ : E → E`
be `C^n` at `v₀ + G v₀`, `n ≠ 0`, with derivative there a continuous linear equivalence, and let
`φ (w + G w) ∈ range P` for every `w ∈ range P` near `v₀`. Then `G` is `C^n` at `v₀`. -/
theorem of_comp_graph_mem_range [FiniteDimensional 𝕜 E] {P : E →L[𝕜] E}
    (hP : IsIdempotentElem P) {G : E → E} (hPG : ∀ x, P (G x) = 0) (hGP : ∀ x, G (P x) = G x)
    {v₀ : E} (hv₀ : v₀ ∈ P.range) (hG : DifferentiableAt 𝕜 G v₀) {φ : E → E}
    {φ' : E ≃L[𝕜] E} {n : WithTop ℕ∞} (hφ : ContDiffAt 𝕜 n φ (v₀ + G v₀))
    (hφ' : HasFDerivAt φ (φ' : E →L[𝕜] E) (v₀ + G v₀)) (hn : n ≠ 0)
    (hmaps : ∀ᶠ w in 𝓝 v₀, w ∈ P.range → φ (w + G w) ∈ P.range) :
    ContDiffAt 𝕜 n G v₀ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  have hrange (y : E) (hy : y ∈ P.range) : P y = y :=
    ContinuousLinearMap.IsIdempotentElem.apply_coe_range hP ⟨y, hy⟩
  have hPP (x : E) : P (P x) = P x := ContinuousLinearMap.IsIdempotentElem.apply_apply hP x
  have hPv₀ : P v₀ = v₀ := hrange v₀ hv₀
  set x₀ := v₀ + G v₀
  have hstrict := hφ.hasStrictFDerivAt hφ' hn
  set ψ := hstrict.localInverse φ φ' x₀
  have hψ : ContDiffAt 𝕜 n ψ (φ x₀) := hφ.to_localInverse hφ' hn
  -- The graph map, read through `P`, tends to `x₀`.
  have hgraph : ContinuousAt (fun x ↦ P x + G x) v₀ :=
    P.continuous.continuousAt.add hG.continuousAt
  have hgraph₀ : P v₀ + G v₀ = x₀ := by rw [hPv₀]
  have hlim : Tendsto (fun x ↦ P x + G x) (𝓝 v₀) (𝓝 x₀) := by
    simpa only [hgraph₀] using hgraph.tendsto
  have hleft : ∀ᶠ x in 𝓝 v₀, ψ (φ (P x + G x)) = P x + G x :=
    hlim.eventually hstrict.eventually_left_inverse
  have hmapsP : ∀ᶠ x in 𝓝 v₀, φ (P x + G x) ∈ P.range := by
    have hPc : Tendsto P (𝓝 v₀) (𝓝 v₀) := by
      simpa [hPv₀] using P.continuous.tendsto v₀
    filter_upwards [hPc.eventually hmaps] with x hx
    simpa [hGP] using hx ⟨x, rfl⟩
  set K : E → E := fun x ↦ φ (P x + G x) + (x - P x)
  set H : E → E := fun y ↦ P (ψ (P y)) + (y - P y)
  have hPK (x : E) (hx : φ (P x + G x) ∈ P.range) : P (K x) = φ (P x + G x) := by
    simp [K, hrange _ hx, hPP]
  have hHK : ∀ᶠ x in 𝓝 v₀, H (K x) = x := by
    filter_upwards [hleft, hmapsP] with x hl hm
    simp only [H, hPK x hm, hl, map_add, hPG, hPP, add_zero, K]
    abel
  have hφx₀ : φ x₀ ∈ P.range := by
    have := hmapsP.self_of_nhds
    rwa [hgraph₀] at this
  have hKv₀ : K v₀ = φ x₀ := by simp [K, hPv₀, x₀]
  have hPKv₀ : P (K v₀) = φ x₀ := by rw [hKv₀, hrange _ hφx₀]
  have hH : ContDiffAt 𝕜 n H (K v₀) := by
    refine (P.contDiff.contDiffAt.comp _ ?_).add (contDiffAt_id.sub P.contDiff.contDiffAt)
    exact (hPKv₀ ▸ hψ).comp _ P.contDiff.contDiffAt
  have hK : DifferentiableAt 𝕜 K v₀ := by
    refine DifferentiableAt.add ?_ (differentiableAt_id.sub P.differentiableAt)
    refine DifferentiableAt.comp _ ?_ (P.differentiableAt.add hG)
    rw [hgraph₀]
    exact hφ.differentiableAt hn
  have hKn : ContDiffAt 𝕜 n K v₀ := hH.of_local_left_inverse_of_finrank_eq hK hHK hn rfl
  have hGK : ContDiffAt 𝕜 n (fun x ↦ ψ (P (K x)) - P x) v₀ :=
    ((hPKv₀ ▸ hψ).comp v₀ (P.contDiff.comp_contDiffAt v₀ hKn)).sub P.contDiff.contDiffAt
  refine hGK.congr_of_eventuallyEq ?_
  filter_upwards [hleft, hmapsP] with x hl hm
  simp [hPK x hm, hl]

end ContDiffAt

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **A map that factors through a projection is smooth where it is `C^n` on the range for every
finite `n`.** Let `P` be a continuous linear endomorphism of `E` and `G : E → F` with
`G (P x) = G x` for all `x`. If `G` is `C^n` at every point of `Set.range P ∩ s` for every finite
`n`, then `G` is `C^∞` at every `x` with `P x ∈ s`. -/
theorem contDiffAt_infty_of_forall_nat_mem_range (P : E →L[𝕜] E) {G : E → F}
    (hGP : ∀ x, G (P x) = G x) {s : Set E}
    (hG : ∀ n : ℕ, ∀ v ∈ Set.range P ∩ s, ContDiffAt 𝕜 n G v) {x : E} (hx : P x ∈ s) :
    ContDiffAt 𝕜 ∞ G x :=
  contDiffAt_infty.2 fun n ↦ ((hG n (P x) ⟨⟨x, rfl⟩, hx⟩).comp x P.contDiff.contDiffAt)
    |>.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (hGP y).symm)

section TwoGraphs

variable {𝕂 : Type*} [RCLike 𝕂] {E F₁ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E]
  [CompleteSpace E] [NormedAddCommGroup F₁] [NormedSpace 𝕂 F₁] [NormedAddCommGroup F₂]
  [NormedSpace 𝕂 F₂]

/-- **A local diffeomorphism that adds two graphs.** Let `E` be a Banach space over `ℝ` or `ℂ`,
`L₁ : E →L[𝕂] F₁` and `L₂ : E →L[𝕂] F₂` continuous linear maps, `1 ≤ n`, and `G₁ : F₁ → E`,
`G₂ : F₂ → E` maps with derivative zero at `0`, `C^n` on the open balls of radii `ρ₁ > 0` and
`ρ₂ > 0`. Then the map `z ↦ z + G₁ (L₁ z) + G₂ (L₂ z)` is the coercion of an open partial
homeomorphism `Θ` of `E`, whose source contains `0` and lies in the set where `‖L₁ z‖ < ρ₁` and
`‖L₂ z‖ < ρ₂`, which is `C^n` on its source with `C^n` inverse on its target, and has derivative
the identity at `0`. -/
theorem exists_openPartialHomeomorph_add_comp_add_comp (L₁ : E →L[𝕂] F₁) (L₂ : E →L[𝕂] F₂)
    {G₁ : F₁ → E} {G₂ : F₂ → E}
    {n : WithTop ℕ∞} (hn : 1 ≤ n) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hG₁ : ∀ v ∈ ball (0 : F₁) ρ₁, ContDiffAt 𝕂 n G₁ v)
    (hG₂ : ∀ v ∈ ball (0 : F₂) ρ₂, ContDiffAt 𝕂 n G₂ v)
    (hG₁d : HasFDerivAt G₁ (0 : F₁ →L[𝕂] E) 0) (hG₂d : HasFDerivAt G₂ (0 : F₂ →L[𝕂] E) 0) :
    ∃ Θ : OpenPartialHomeomorph E E, (∀ z, Θ z = z + G₁ (L₁ z) + G₂ (L₂ z)) ∧ 0 ∈ Θ.source ∧
      Θ.source ⊆ {z | ‖L₁ z‖ < ρ₁} ∩ {z | ‖L₂ z‖ < ρ₂} ∧
      (∀ z ∈ Θ.source, ContDiffAt 𝕂 n Θ z) ∧ (∀ z ∈ Θ.target, ContDiffAt 𝕂 n Θ.symm z) ∧
      HasFDerivAt Θ (ContinuousLinearMap.id 𝕂 E) 0 := by
  set Φ : E → E := fun z ↦ z + G₁ (L₁ z) + G₂ (L₂ z)
  set s : Set E := {z | ‖L₁ z‖ < ρ₁} ∩ {z | ‖L₂ z‖ < ρ₂}
  have hso : IsOpen s := (isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_lt (by fun_prop) continuous_const)
  have h0s : (0 : E) ∈ s := ⟨by simpa using hρ₁, by simpa using hρ₂⟩
  have hΦn : ContDiffOn 𝕂 n Φ s := fun z hz ↦
    ((contDiffAt_id.add ((hG₁ _ (mem_ball_zero_iff.2 hz.1)).comp z
      L₁.contDiff.contDiffAt)).add ((hG₂ _ (mem_ball_zero_iff.2 hz.2)).comp z
      L₂.contDiff.contDiffAt)).contDiffWithinAt
  have hΦd : HasFDerivAt Φ (ContinuousLinearMap.id 𝕂 E) 0 := by
    have h₁ : HasFDerivAt (G₁ ∘ L₁) (0 : E →L[𝕂] E) 0 := by
      simpa using (show HasFDerivAt G₁ (0 : F₁ →L[𝕂] E) (L₁ 0) by simpa using hG₁d).comp 0
        L₁.hasFDerivAt
    have h₂ : HasFDerivAt (G₂ ∘ L₂) (0 : E →L[𝕂] E) 0 := by
      simpa using (show HasFDerivAt G₂ (0 : F₂ →L[𝕂] E) (L₂ 0) by simpa using hG₂d).comp 0
        L₂.hasFDerivAt
    have h := ((hasFDerivAt_id (0 : E)).add h₁).add h₂
    rw [add_zero, add_zero] at h
    exact h
  obtain ⟨Θ, hΘ, h0Θ, hΘs, hΘsymm⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hΦn hso h0s hn
    (e := ContinuousLinearEquiv.refl 𝕂 E) (by rw [hΦd.fderiv, ContinuousLinearEquiv.coe_refl])
  refine ⟨Θ, fun z ↦ by rw [hΘ], h0Θ, hΘs, fun z hz ↦ ?_,
    fun z hz ↦ (hΘsymm z hz).contDiffAt (Θ.open_target.mem_nhds hz), hΘ ▸ hΦd⟩
  rw [hΘ]
  exact (hΦn z (hΘs hz)).contDiffAt (hso.mem_nhds (hΘs hz))

end TwoGraphs

end ContinuousLinearMap

end
