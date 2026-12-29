/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Orientation
public import Mathlib.Topology.Algebra.Module.Complement
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.Normed.Module.Orientation
import TauCeti.LinearAlgebra.Orientation.Basic

/-!
# Limits of linear images of graphs over a subspace

Let `F = V ⊕ H` be a topological direct sum of normed spaces over a nontrivially normed field
`𝕜` (`Submodule.IsTopCompl V H`), with `π : F → V` the projection along `H`, and let continuous
linear maps `B a : G → F` tend along a filter to `V.subtypeL ∘L e₀`, for a continuous linear
equivalence `e₀ : G ≃L[𝕜] V`. This file shows:

* eventually, `π ∘ B a` is a linear equivalence `G ≃ V`, which, for `𝕜 = ℝ` and `G`
  finite-dimensional, transports every orientation of `G` as `e₀` does;
* for `G` complete, the range of `B a` is eventually the graph `{v + ψ a v}` of a map
  `ψ a : V →L[𝕜] H`, where `ψ a → 0`.

Applied to `B a = A a ∘ (K.subtypeL + C.subtypeL ∘L φ a)` for subspaces `K`, `C` of a space `E`,
with `K` complete, maps `A a → A₀` that restrict to `e₀ : K ≃ V` in the limit, and `φ a → 0`,
this says that `A a` maps the graph of `φ a` over `K` onto a graph over `V` of slope tending to
`0`, and, for `K` finite-dimensional over `ℝ`, that projecting onto `V` keeps the orientation that
`A₀` gives.

`ContinuousLinearMap.exists_eventually_map_range_prod_eq_and_tendsto` in `ConeGraph.lean` is a
statement of the same kind on a product `Eₛ × Eᵤ`, for graphs of slope tending to any limit.

## Main results

* `ContinuousLinearMap.tendsto_projectionOntoL_comp`: `π ∘ B a` tends to `e₀`.
* `ContinuousLinearMap.eventually_exists_projectionOntoL_comp_eq_and_map_eq`: eventually
  `π ∘ B a` is a linear equivalence that transports each orientation of `G` as `e₀` does.
* `ContinuousLinearMap.exists_tendsto_zero_eventually_range_eq`: the range of `B a` is eventually
  the graph over `V` of maps `ψ a : V →L[𝕜] H` tending to `0`.
* `ContinuousLinearMap.eventually_exists_projectionOntoL_comp_graph_eq_and_map_eq`,
  `ContinuousLinearMap.exists_tendsto_zero_eventually_map_range_graph_eq`: the same two
  statements for the images under `A a` of the graphs of `φ a : K →L[𝕜] C`.

The orientation statement reduces to Tau Ceti's
`Orientation.eventually_map_eq_map_of_continuousAt`, and passes from one orientation to all of
them through Tau Ceti's `Orientation.map_eq_map_iff_det_pos`. The graph maps are
`ψ a = π_H ∘ B a ∘ (π ∘ B a)⁻¹`, with `π_H` the projection onto `H` along `V`; they tend to `0`
since inversion of continuous linear maps is continuous at an equivalence
(`contDiffAt_map_inverse`). These graph maps and the proof of their limit are adapted from Tau
Ceti's `TauCeti.HadamardPerron.slopeTransform` and
`TauCeti.HadamardPerron.continuousAt_slopeTransform`, carried from a product `U × S` to a
topological direct sum. That `B a` has the range of the graph map of `ψ a`, because it factors
through the surjection `π ∘ B a`, is the argument of
`ContinuousLinearMap.map_range_prod_eq_range_prod_of_surjective` in `ConeGraph.lean`.
-/

public section

open Filter
open scoped Topology

namespace ContinuousLinearMap

section Field

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {G F : Type*} [NormedAddCommGroup G]
  [NormedSpace 𝕜 G] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {V H : Submodule 𝕜 F}
  {α : Type*} {l : Filter α} {B : α → G →L[𝕜] F} {e₀ : G ≃L[𝕜] V}

/-- If continuous linear maps `B a : G → F` tend to `V.subtypeL ∘L e₀`, then their composites
with the projection of `F` onto `V` along a topological complement `H` tend to `e₀`. -/
theorem tendsto_projectionOntoL_comp (h : V.IsTopCompl H)
    (hB : Tendsto B l (𝓝 (V.subtypeL ∘L (e₀ : G →L[𝕜] V)))) :
    Tendsto (fun a ↦ V.projectionOntoL H h ∘L B a) l (𝓝 (e₀ : G →L[𝕜] V)) := by
  have hlim : V.projectionOntoL H h ∘L V.subtypeL ∘L (e₀ : G →L[𝕜] V) = e₀ := by
    ext g
    simp
  have hc : Continuous fun T : G →L[𝕜] F ↦ V.projectionOntoL H h ∘L T :=
    continuous_const.clm_comp continuous_id
  have hP := (hc.tendsto _).comp hB
  rw [hlim] at hP
  exact hP

/-- If continuous linear maps `B a : G → F`, `G` complete, tend to `V.subtypeL ∘L e₀`, then the
composite of `B a` with the projection of `F` onto `V` along a topological complement `H` is
eventually invertible. -/
theorem eventually_isInvertible_projectionOntoL_comp [CompleteSpace G] (h : V.IsTopCompl H)
    (hB : Tendsto B l (𝓝 (V.subtypeL ∘L (e₀ : G →L[𝕜] V)))) :
    ∀ᶠ a in l, (V.projectionOntoL H h ∘L B a).IsInvertible :=
  (tendsto_projectionOntoL_comp h hB).eventually (IsInvertible.eventually_nhds ⟨e₀, rfl⟩)

/-- Let `F = V ⊕ H` be a topological direct sum, and let continuous linear maps `B a : G → F`,
`G` complete, tend along `l` to `V.subtypeL ∘L e₀` for a continuous linear equivalence
`e₀ : G ≃L[𝕜] V`. Then there are continuous linear maps `ψ a : V → H` tending to `0` such that,
eventually along `l`, the range of `B a` is the graph `{v + ψ a v}` of `ψ a` over `V`. -/
theorem exists_tendsto_zero_eventually_range_eq [CompleteSpace G] (h : V.IsTopCompl H)
    (hB : Tendsto B l (𝓝 (V.subtypeL ∘L (e₀ : G →L[𝕜] V)))) :
    ∃ ψ : α → V →L[𝕜] H, Tendsto ψ l (𝓝 0) ∧
      ∀ᶠ a in l, LinearMap.range (B a : G →ₗ[𝕜] F) =
        LinearMap.range ((V.subtypeL + H.subtypeL ∘L ψ a : V →L[𝕜] F) : V →ₗ[𝕜] F) := by
  have hPinv : Tendsto (fun a ↦ (V.projectionOntoL H h ∘L B a).inverse) l
      (𝓝 (e₀.symm : V →L[𝕜] G)) := by
    rw [← inverse_equiv]
    exact (_root_.contDiffAt_map_inverse (n := 0) e₀).continuousAt.tendsto.comp
      (tendsto_projectionOntoL_comp h hB)
  -- `ψ a` is the `H`-component of `B a ∘ (π ∘ B a)⁻¹`.
  refine ⟨fun a ↦ H.projectionOntoL V h.symm ∘L
    (B a ∘L (V.projectionOntoL H h ∘L B a).inverse), ?_, ?_⟩
  · have hlim : H.projectionOntoL V h.symm ∘L
        ((V.subtypeL ∘L (e₀ : G →L[𝕜] V)) ∘L (e₀.symm : V →L[𝕜] G)) = 0 := by
      ext v
      simp [Submodule.projectionOntoL_apply_right h.symm]
    have hc : Continuous fun T : V →L[𝕜] F ↦ H.projectionOntoL V h.symm ∘L T :=
      continuous_const.clm_comp continuous_id
    rw [← hlim]
    exact (hc.tendsto _).comp
      ((isBoundedBilinearMap_comp.continuous.tendsto _).comp (hB.prodMk_nhds hPinv))
  · filter_upwards [eventually_isInvertible_projectionOntoL_comp h hB] with a ha
    have hinv (g : G) :
        (V.projectionOntoL H h ∘L B a).inverse (V.projectionOntoL H h (B a g)) = g := by
      simpa only [comp_apply] using ha.inverse_apply_self g
    -- `B a` is the graph map of `ψ a` composed with `π ∘ B a`, which is onto `V`.
    have hBN : (B a : G →ₗ[𝕜] F) = ((V.subtypeL + H.subtypeL ∘L (H.projectionOntoL V h.symm ∘L
        (B a ∘L (V.projectionOntoL H h ∘L B a).inverse)) : V →L[𝕜] F) : V →ₗ[𝕜] F) ∘ₗ
          ((V.projectionOntoL H h ∘L B a : G →L[𝕜] V) : G →ₗ[𝕜] V) := by
      ext g
      simp only [LinearMap.comp_apply, coe_coe, add_apply, comp_apply, hinv,
        Submodule.subtypeL_apply]
      rw [Submodule.coe_projectionOntoL_apply, Submodule.coe_projectionOntoL_apply,
        Submodule.projectionL_add_projectionL_eq_self]
    rw [hBN, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 ha.surjective)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {K C : Submodule 𝕜 E}
  {A : α → E →L[𝕜] F} {A₀ : E →L[𝕜] F} {φ : α → K →L[𝕜] C} {e₀ : K ≃L[𝕜] V}

/-- If `A a → A₀` and `φ a → 0`, and `A₀` restricts on `K` to `e₀ : K ≃L[𝕜] V`, then `A a`
restricted to the graph of `φ a` over `K`, read as a map on `K`, tends to `V.subtypeL ∘L e₀`. -/
theorem tendsto_comp_subtypeL_add_subtypeL_comp (hA : Tendsto A l (𝓝 A₀))
    (hφ : Tendsto φ l (𝓝 0)) (he₀ : ∀ k : K, (e₀ k : F) = A₀ k) :
    Tendsto (fun a ↦ A a ∘L (K.subtypeL + C.subtypeL ∘L φ a)) l
      (𝓝 (V.subtypeL ∘L (e₀ : K →L[𝕜] V))) := by
  have hlim : A₀ ∘L (K.subtypeL + C.subtypeL ∘L 0) = V.subtypeL ∘L (e₀ : K →L[𝕜] V) := by
    ext k
    simp [he₀]
  have hc : Continuous fun T : K →L[𝕜] C ↦ K.subtypeL + C.subtypeL ∘L T :=
    continuous_const.add (continuous_const.clm_comp continuous_id)
  rw [← hlim]
  exact (isBoundedBilinearMap_comp.continuous.tendsto _).comp
    (hA.prodMk_nhds ((hc.tendsto _).comp hφ))

/-- Let `K` be a complete subspace of `E`, `C` a subspace of `E`, and `F = V ⊕ H` a
topological direct sum. Let `A a → A₀` along `l`, where `A₀` restricts on `K` to a continuous
linear equivalence `e₀ : K ≃L[𝕜] V`, and let `φ a : K →L[𝕜] C` tend to `0`. Then there are
`ψ a : V →L[𝕜] H` tending to `0` such that eventually `A a` maps the graph `{k + φ a k}` of `φ a`
over `K` onto the graph `{v + ψ a v}` of `ψ a` over `V`. -/
theorem exists_tendsto_zero_eventually_map_range_graph_eq [CompleteSpace K]
    (h : V.IsTopCompl H) (hA : Tendsto A l (𝓝 A₀)) (hφ : Tendsto φ l (𝓝 0))
    (he₀ : ∀ k : K, (e₀ k : F) = A₀ k) :
    ∃ ψ : α → V →L[𝕜] H, Tendsto ψ l (𝓝 0) ∧
      ∀ᶠ a in l, Submodule.map (A a : E →ₗ[𝕜] F)
        (LinearMap.range ((K.subtypeL + C.subtypeL ∘L φ a : K →L[𝕜] E) : K →ₗ[𝕜] E)) =
          LinearMap.range ((V.subtypeL + H.subtypeL ∘L ψ a : V →L[𝕜] F) : V →ₗ[𝕜] F) := by
  obtain ⟨ψ, hψ, hev⟩ :=
    exists_tendsto_zero_eventually_range_eq h (tendsto_comp_subtypeL_add_subtypeL_comp hA hφ he₀)
  refine ⟨ψ, hψ, hev.mono fun a ha ↦ ?_⟩
  rw [← LinearMap.range_comp, ← ha, toLinearMap_comp]

end Field

section Real

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {V H : Submodule ℝ F} {α : Type*} {l : Filter α} {B : α → G →L[ℝ] F}
  {e₀ : G ≃L[ℝ] V}

/-- Let `F = V ⊕ H` be a topological direct sum, `π` the projection onto `V` along `H`, and let
continuous linear maps `B a : G → F`, `G` finite-dimensional, tend along `l` to
`V.subtypeL ∘L e₀` for a continuous linear equivalence `e₀ : G ≃L[ℝ] V`. Then eventually along `l`
the map `π ∘ B a` is a continuous linear equivalence `G ≃L[ℝ] V`, and it carries each orientation
of `G` to the same orientation of `V` as `e₀` does. -/
theorem eventually_exists_projectionOntoL_comp_eq_and_map_eq [FiniteDimensional ℝ G]
    {ι : Type*} [Fintype ι] (h : V.IsTopCompl H)
    (hB : Tendsto B l (𝓝 (V.subtypeL ∘L (e₀ : G →L[ℝ] V))))
    (hι : Fintype.card ι = Module.finrank ℝ G) :
    ∀ᶠ a in l, ∃ f : G ≃L[ℝ] V, (f : G →L[ℝ] V) = V.projectionOntoL H h ∘L B a ∧
      ∀ c : Orientation ℝ G ι,
        Orientation.map ι f.toLinearEquiv c = Orientation.map ι e₀.toLinearEquiv c := by
  have : CompleteSpace G := FiniteDimensional.completeSpace ℝ G
  have hinv := eventually_isInvertible_projectionOntoL_comp h hB
  rcases isEmpty_or_nonempty (Orientation ℝ G ι) with hO | hO
  · filter_upwards [hinv] with a ⟨f, hf⟩
    exact ⟨f, hf, fun c ↦ hO.elim c⟩
  obtain ⟨c₀⟩ := hO
  -- Whether `f` transports an orientation as `e₀` does depends only on `det (e₀⁻¹ ∘ f)`, so the
  -- statement for one orientation `c₀` gives it for all.
  filter_upwards [hinv, (tendsto_projectionOntoL_comp h hB).eventually
    (Orientation.eventually_map_eq_map_of_continuousAt hι c₀
    (L := id) (fun _ ↦ continuousAt_id) rfl)] with a ⟨f, hf⟩ ha
  refine ⟨f, hf, fun c ↦ ?_⟩
  rw [Orientation.map_eq_map_iff_det_pos c _ _ hι,
    ← Orientation.map_eq_map_iff_det_pos c₀ _ _ hι]
  exact ha f hf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K C : Submodule ℝ E}
  {A : α → E →L[ℝ] F} {A₀ : E →L[ℝ] F} {φ : α → K →L[ℝ] C} {e₀ : K ≃L[ℝ] V}

/-- Let `K` be a finite-dimensional subspace of `E`, `C` a subspace of `E`, and `F = V ⊕ H` a
topological direct sum with projection `π` onto `V`. Let `A a → A₀` along `l`, where `A₀`
restricts on `K` to a continuous linear equivalence `e₀ : K ≃L[ℝ] V`, and let `φ a : K →L[ℝ] C`
tend to `0`. Then eventually the map `k ↦ π (A a (k + φ a k))` is a continuous linear equivalence
`K ≃L[ℝ] V` that carries each orientation of `K` to the same orientation of `V` as `e₀` does. -/
theorem eventually_exists_projectionOntoL_comp_graph_eq_and_map_eq [FiniteDimensional ℝ K]
    {ι : Type*} [Fintype ι] (h : V.IsTopCompl H) (hA : Tendsto A l (𝓝 A₀))
    (hφ : Tendsto φ l (𝓝 0)) (he₀ : ∀ k : K, (e₀ k : F) = A₀ k)
    (hι : Fintype.card ι = Module.finrank ℝ K) :
    ∀ᶠ a in l, ∃ f : K ≃L[ℝ] V,
      (f : K →L[ℝ] V) = V.projectionOntoL H h ∘L A a ∘L (K.subtypeL + C.subtypeL ∘L φ a) ∧
      ∀ c : Orientation ℝ K ι,
        Orientation.map ι f.toLinearEquiv c = Orientation.map ι e₀.toLinearEquiv c :=
  eventually_exists_projectionOntoL_comp_eq_and_map_eq h
    (tendsto_comp_subtypeL_add_subtypeL_comp hA hφ he₀) hι

end Real

end ContinuousLinearMap

end
