/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.Analysis.InnerProductSpace.WeakSolution

/-!
# Solving `T u = g` from an estimate for the adjoint

Let `T : E →ₗ.[𝕜] F` be a closed densely defined partial linear map between Hilbert spaces. This
file proves Hörmander's criterion for solving `T u = g` with a bound on `u`: if
`‖⟪g, f⟫‖ ≤ C * ‖T† f‖` for every `f` in the domain of the adjoint, then `g = T u` for some `u`
with `‖u‖ ≤ C`.

For `C > 0`, the estimate is a lower bound `C⁻¹ * ‖ι f‖ ≤ ‖T† f‖` for the functional
`ι = ⟪g, ·⟫` on the domain of `T†`, read as a map into `𝕜`. Tau Ceti's bounded weak right
inverse, `LinearMap.exists_continuousLinearMap_inner_apply_eq_of_mul_norm_le`, then gives `u` with
`‖u‖ ≤ C` and `⟪u, T† f⟫ = ⟪g, f⟫` for all `f`. By Tau Ceti's
`LinearPMap.mem_graph_adjoint_iff`, this puts `(u, g)` on the graph of `T†† = T` (Tau Ceti's
`LinearPMap.adjoint_adjoint`). For `C = 0`, `g` is orthogonal to the domain of `T†`, which is
dense, so `g = 0`.

If `V` is a subspace with an orthogonal projection that contains the range of `T` and `g ∈ V`,
such as `V = ker S` in a complex `range T ≤ ker S` for the weak `∂̄` in two consecutive degrees,
the estimate needs only to be checked on the `f` that also lie in `V`: the part of `f` orthogonal to
`V` is orthogonal to `g` and lies in `(range T)ᗮ`, which is the kernel of `T†` (Tau Ceti's
`LinearPMap.orthogonal_range_eq_ker_adjoint`).

## Main results

* `LinearPMap.exists_apply_eq_of_norm_inner_le_mul_norm_adjoint`: the estimate for `T†` gives a
  solution of `T u = g` with `‖u‖ ≤ C`.
* `LinearPMap.exists_apply_eq_of_norm_inner_le_mul_norm_adjoint_of_mem`: the same, for `g ∈ V`
  and the estimate only on `V`, where `V` has an orthogonal projection and contains the range
  of `T`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, Chapter IV, §4.1.
-/

public section

namespace LinearPMap

open scoped InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {T : E →ₗ.[𝕜] F}

/-- **Hörmander's criterion for solving `T u = g`.** Let `T` be a closed densely defined partial
linear map between Hilbert spaces, and `C ≥ 0`. If `‖⟪g, f⟫‖ ≤ C * ‖T† f‖` for every `f` in the
domain of `T†`, then there is `u` in the domain of `T` with `T u = g` and `‖u‖ ≤ C`. -/
theorem exists_apply_eq_of_norm_inner_le_mul_norm_adjoint (hT : T.IsClosed)
    (hd : Dense (T.domain : Set E)) {C : ℝ} (hC : 0 ≤ C) {g : F}
    (h : ∀ f : T†.domain, ‖⟪g, (f : F)⟫_𝕜‖ ≤ C * ‖T† f‖) :
    ∃ u : T.domain, T u = g ∧ ‖(u : E)‖ ≤ C := by
  rcases hC.eq_or_lt with rfl | hC
  · -- For `C = 0`, `g` is orthogonal to the dense domain of `T†`, so `g = 0`.
    refine ⟨0, ?_, by simp⟩
    rw [map_zero, eq_comm]
    refine (dense_adjoint_domain hT.isClosable).eq_zero_of_inner_left 𝕜 fun f hf ↦ ?_
    simpa using h ⟨f, hf⟩
  -- A weak solution `u` of `T u = g`: `⟪u, T† f⟫ = ⟪g, f⟫` for every `f` in the domain of `T†`.
  obtain ⟨Q, hQ, -, hQi⟩ := LinearMap.exists_continuousLinearMap_inner_apply_eq_of_mul_norm_le
    T†.toFun ((innerₛₗ 𝕜 g).comp T†.domain.subtype) (inv_pos.mpr hC) fun f ↦ by
      rw [inv_mul_le_iff₀ hC, toFun_eq_coe]
      simpa using h f
  -- So `(u, g)` lies on the graph of `T†† = T`.
  have hg : ((Q 1 : E), g) ∈ T.graph := by
    rw [← adjoint_adjoint hT hd]
    exact (mem_graph_adjoint_iff (dense_adjoint_domain hT.isClosable)).2 fun f ↦ by
      rw [← toFun_eq_coe, hQi]
      simp [RCLike.inner_apply]
  obtain ⟨u, hu, hTu⟩ := T.mem_graph_iff.1 hg
  refine ⟨u, hTu, ?_⟩
  calc ‖(u : E)‖ = ‖Q 1‖ := by rw [hu]
    _ ≤ ‖Q‖ * ‖(1 : 𝕜)‖ := Q.le_opNorm 1
    _ ≤ C := by simpa using hQ

/-- **Hörmander's criterion on a subspace containing the range.** Let `T : E →ₗ.[𝕜] F` be closed
and densely defined, let `V` be a subspace of `F` with an orthogonal projection that contains the
range of `T`, and let `K ≥ 0`. If `g ∈ V` and `‖⟪g, f⟫‖ ≤ K * ‖T† f‖` for every `f` in the
domain of `T†` that lies in `V`, then there is `u` in the domain of `T` with `T u = g` and
`‖u‖ ≤ K`. -/
theorem exists_apply_eq_of_norm_inner_le_mul_norm_adjoint_of_mem (hT : T.IsClosed)
    (hd : Dense (T.domain : Set E)) {V : Submodule 𝕜 F} [V.HasOrthogonalProjection]
    (hV : LinearMap.range T.toFun ≤ V) {K : ℝ} (hK : 0 ≤ K) {g : F} (hg : g ∈ V)
    (h : ∀ f : T†.domain, (f : F) ∈ V → ‖⟪g, (f : F)⟫_𝕜‖ ≤ K * ‖T† f‖) :
    ∃ u : T.domain, T u = g ∧ ‖(u : E)‖ ≤ K := by
  refine exists_apply_eq_of_norm_inner_le_mul_norm_adjoint hT hd hK fun f ↦ ?_
  -- `f = P f + (f - P f)`, where `f - P f ∈ Vᗮ ≤ (range T)ᗮ = ker T†`, so `P f ∈ dom T†`.
  have hker : (f : F) - V.starProjection f ∈ T†.ker := by
    rw [← orthogonal_range_eq_ker_adjoint hd]
    exact Submodule.orthogonal_le hV (V.sub_starProjection_mem_orthogonal _)
  let f₁ : T†.domain := ⟨V.starProjection f, by
    simpa using T†.domain.sub_mem f.property (T†.ker_le_domain hker)⟩
  have hf : T† f = T† f₁ := by
    obtain ⟨y, hy, hy0⟩ := mem_ker_iff.mp hker
    rw [← sub_eq_zero, ← map_sub, show f - f₁ = y from Subtype.ext (by simpa [f₁] using hy), hy0]
  rw [← V.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨g, hg⟩ f, hf]
  exact h f₁ (V.starProjection_apply_mem _)

end LinearPMap

end
