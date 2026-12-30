/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Derivative
public import Mathlib.Topology.Algebra.Module.Determinant
import SymplecticGeometry.Analysis.Normed.Operator.ConeGraph
import SymplecticGeometry.Dynamics.Flow.Chart
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.SlopeLimit
import TauCeti.Analysis.Normed.Operator.FiniteDimensional
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# Orientations carried through a box chart

Let `B` be a box chart at a nondegenerate critical point `c` of a `C²` function `f` whose Morse
index is neither `0` nor `finrank ℝ E`, and `φ` the negative gradient flow. Points are read in
`B.stable × B.unstable` through `B.addL`, and `Dₙ(s)` is the derivative at `B.addL wₙ` of the
time-`s` map `B.q ∘ φ s ∘ B.q.symm`, read as a linear map of `B.stable × B.unstable`. Take
`wₙ → w₀` with the orbit of `w₀` on the stable axis of a small box, passage times `tₙ → ∞` with
the orbit of `wₙ` in the box on `[0, tₙ]`, and subspaces at `wₙ` that are the graphs
`Γₙ = {(τₙ u, u)}` of linear maps `τₙ → τ₀` in `B.unstable →L[ℝ] B.stable`.

`Box/SlopeLimit.lean` shows that `Dₙ(tₙ)` maps the graph of `τₙ` onto graphs of linear maps
tending to `0`. This file adds the orientation: for large `n`, the endomorphism
`u ↦ (Dₙ(tₙ) (τₙ u, u)).2` of `B.unstable`, that is, `Dₙ(tₙ)` on the graph of `τₙ` followed by the
projection onto the unstable factor along the stable one, has positive determinant, so it carries
every orientation of `B.unstable` to itself.

## Main results

* `eventually_exists_tendsto_zero_and_eventually_map_range_prod_eq_and_det_pos_of_tendsto`:
  the graphs at the end of the passage, with slopes tending to `0`, and the positive determinant.

The proof is a homotopy over the times of the passage. For large `n` and every `s ∈ [0, tₙ]`,
`Dₙ(s)` maps the graph of `τₙ` onto a graph over `B.unstable`
(`NegGradientBoxChart.exists_forall_eventually_map_range_prod_eq_of_tendsto`), so
`u ↦ (Dₙ(s) (τₙ u, u)).2` is invertible (`ContinuousLinearMap.map_range_prod_eq_range_prod_iff`).
It depends continuously on `s`
(`NegGradientBoxChart.continuousAt_addLEquiv_symm_comp_fderiv_comp_negGradientFlow_comp_addL`) and
is the identity at `s = 0`, so its determinant stays positive
(`TauCeti.det_pos_of_continuous_of_forall_det_ne_zero`). This is the argument of
`Flow.det_mapQ_mfderiv_comp_inverse_pos`, here for a family of subspaces that the derivative does
not keep, held transverse to the stable factor by the cones of the box. It follows the passage of
tangent spaces through a box in the λ-lemma ([PalisdeMelo1982], Chapter 2, §7).

## References

* [J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7 (the λ-lemma).
-/

public section

open Bundle Filter Metric Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

namespace NegGradientBoxChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {c : M} (B : NegGradientBoxChart g hf c)

/-- **Through a box chart passage, the projection onto the unstable factor keeps the orientation
of a carried graph.** Let `c` be a nondegenerate critical point of a `C²` function `f` whose
Morse index is neither `0` nor `finrank ℝ E`, `B` a box chart at `c` with chart `q = B.q`, and `φ`
the negative gradient flow. Then for every small `δ > 0` the following holds. Let `wₙ → w₀` in
`B.stable × B.unstable`, with `B.addL w₀` in the target of `q` and the orbit `φ u (B.read w₀)`,
`u ≥ 0`, in the source of `q` with readings in the open box of radius `δ` and on its stable axis;
let `tₙ → ∞`, and, for large `n`, let the orbit `φ u (B.read wₙ)`, `u ∈ [0, tₙ]`, stay in the
source of `q` with readings in that open box. Let `τₙ → τ₀` in `B.unstable →L[ℝ] B.stable`, and
`Dₙ` the derivative at `B.addL wₙ` of the time map `q ∘ φ tₙ ∘ q.symm`, read in
`B.stable × B.unstable`. Then there are linear maps `τₙ' : B.unstable →L[ℝ] B.stable` with
`τₙ' → 0` such that, for large `n`, `Dₙ` maps the graph `{(τₙ u, u)}` onto the graph
`{(τₙ' w, w)}`, and the endomorphism `u ↦ (Dₙ (τₙ u, u)).2` of `B.unstable` has positive
determinant. -/
theorem eventually_exists_tendsto_zero_and_eventually_map_range_prod_eq_and_det_pos_of_tendsto
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f c)
    (hind' : manifoldMorseIndex 𝓘(ℝ, E) f c < Module.finrank ℝ E) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ δ in 𝓝[>] 0,
      ∀ (w : ℕ → B.stable × B.unstable) (w₀ : B.stable × B.unstable) (t : ℕ → ℝ)
        (τ : ℕ → B.unstable →L[ℝ] B.stable) (τ₀ : B.unstable →L[ℝ] B.stable),
      Tendsto w atTop (𝓝 w₀) → Tendsto τ atTop (𝓝 τ₀) → Tendsto t atTop atTop →
      B.addL w₀ ∈ B.q.target →
      (∀ u, 0 ≤ u → negGradientFlow g hf u (B.read w₀) ∈ B.q.source ∧
        B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read w₀))) ∈
          ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ ∧
        B.readUnstable (negGradientFlow g hf u (B.read w₀)) = 0) →
      (∀ᶠ n in atTop, ∀ u ∈ Icc 0 (t n), negGradientFlow g hf u (B.read (w n)) ∈ B.q.source ∧
        B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read (w n)))) ∈
          ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ) →
      ∃ τ' : ℕ → B.unstable →L[ℝ] B.stable, Tendsto τ' atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
        Submodule.map ((((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
            (fderiv ℝ (B.q ∘ negGradientFlow g hf (t n) ∘ B.q.symm) (B.addL (w n)))).comp B.addL :
              B.stable × B.unstable →L[ℝ] B.stable × B.unstable) :
                B.stable × B.unstable →ₗ[ℝ] B.stable × B.unstable)
            (LinearMap.range
              ((τ n).prod (.id ℝ B.unstable) : B.unstable →ₗ[ℝ] B.stable × B.unstable)) =
          LinearMap.range ((τ' n).prod (.id ℝ B.unstable) :
            B.unstable →ₗ[ℝ] B.stable × B.unstable) ∧
        0 < (ContinuousLinearMap.snd ℝ B.stable B.unstable ∘L
          (((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
            (fderiv ℝ (B.q ∘ negGradientFlow g hf (t n) ∘ B.q.symm) (B.addL (w n)))).comp
              B.addL) ∘L (τ n).prod (.id ℝ B.unstable)).det := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  filter_upwards [B.exists_tendsto_zero_and_eventually_map_range_prod_eq_of_tendsto hc hind hind',
    B.exists_forall_eventually_map_range_prod_eq_of_tendsto hc hind hind' 1 one_pos
      (B.eventually_forall_mapsConeGraphs hc hind one_pos)]
    with δ hδ hδS w w₀ t τ τ₀ hw hτ ht hw₀q hw₀ hwn
  obtain ⟨τ', hτ'0, hτ'⟩ := hδ w w₀ t τ τ₀ hw hτ ht hw₀q hw₀ hwn
  obtain ⟨N, hS⟩ := hδS w w₀ t τ τ₀ hw hτ hw₀q hw₀ hwn
  have hwq : ∀ᶠ n in atTop, B.addL (w n) ∈ B.q.target :=
    ((B.addL.continuous.tendsto w₀).comp hw).eventually (B.q.open_target.mem_nhds hw₀q)
  refine ⟨τ', hτ'0, ?_⟩
  filter_upwards [hτ', hS, hwn, hwq, ht.eventually_ge_atTop 0] with n hτ' hS hwn hwq ht0
  refine ⟨hτ', ?_⟩
  -- The derivative of the time-`s` map at `B.addL (w n)`, read in the box chart, on the graph of
  -- `τ n`, followed by the projection onto the unstable factor.
  set A : Icc (0 : ℝ) (t n) → B.unstable →L[ℝ] B.unstable := fun s ↦
    ContinuousLinearMap.snd ℝ B.stable B.unstable ∘L
      (((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
        (fderiv ℝ (B.q ∘ negGradientFlow g hf s ∘ B.q.symm) (B.addL (w n)))).comp B.addL) ∘L
          (τ n).prod (.id ℝ B.unstable) with hA
  have : PreconnectedSpace (Icc (0 : ℝ) (t n)) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have hcont : Continuous A := continuous_iff_continuousAt.2 fun s ↦ by
    have h := B.continuousAt_addLEquiv_symm_comp_fderiv_comp_negGradientFlow_comp_addL hwq
      (hwn s s.property).1
    have hs : ContinuousAt (fun s : Icc (0 : ℝ) (t n) ↦ ((s : ℝ), w n)) s := by fun_prop
    exact continuousAt_const.clm_comp ((ContinuousAt.comp (x := s)
      (f := fun s : Icc (0 : ℝ) (t n) ↦ ((s : ℝ), w n)) h hs).clm_comp continuousAt_const)
  -- Along the passage the graph of `τ n` is carried onto graphs, so each `A s` is invertible.
  have hne (s : Icc (0 : ℝ) (t n)) : (A s).det ≠ 0 := by
    obtain ⟨σ, hσ, -⟩ := hS s s.property
    exact ((ContinuousLinearMap.map_range_prod_eq_range_prod_iff.1 hσ).1).det_ne_zero
  -- At time `0` the derivative is the identity, so `A 0` is the identity.
  have h₀ : 0 < (A ⟨0, le_rfl, ht0⟩).det := by
    have hid : A ⟨0, le_rfl, ht0⟩ = ContinuousLinearMap.id ℝ B.unstable := by
      rw [hA]
      dsimp only
      rw [(negGradientFlow g hf).fderiv_comp_zero_comp_symm hwq]
      ext u
      simp
    rw [hid, ContinuousLinearMap.det_id]
    exact one_pos
  exact TauCeti.det_pos_of_continuous_of_forall_det_ne_zero hcont hne h₀ ⟨t n, ht0, le_rfl⟩

end NegGradientBoxChart

end SymplecticGeometry

end
