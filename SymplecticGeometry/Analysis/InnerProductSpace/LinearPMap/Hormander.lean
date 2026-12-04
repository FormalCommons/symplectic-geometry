/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
import TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.Basic
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SubmoduleAdjoint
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
`‖u‖ ≤ C` and `⟪u, T† f⟫ = ⟪g, f⟫` for all `f`. This says that `u` lies in the domain of
`T†† = T` (Tau Ceti's `LinearPMap.adjoint_adjoint`), with `T u = g`. For `C = 0`, `g` is
orthogonal to the domain of `T†`, which is dense, so `g = 0`.

In a complex `range T ≤ ker S`, as for the weak `∂̄` in two consecutive degrees, the estimate
needs only to be checked on the `f` that also lie in `ker S`, when `g ∈ ker S`: the part of `f`
orthogonal to `ker S` is orthogonal to `g` and lies in the kernel of `T†`, by Tau Ceti's
`LinearPMap.sub_starProjection_mem_ker_adjoint` and `LinearPMap.starProjection_mem_adjoint_domain`.

## Main results

* `LinearPMap.exists_apply_eq_of_norm_inner_le_mul_norm_adjoint`: the estimate for `T†` gives a
  solution of `T u = g` with `‖u‖ ≤ C`.
* `LinearPMap.exists_apply_eq_of_norm_inner_le_mul_norm_adjoint_of_mem_ker`: the same, for
  `g ∈ ker S` and the estimate only on `ker S`, in a complex `range T ≤ ker S` with `S` closed.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, Chapter IV, §4.1.
-/

public section

namespace LinearPMap

open scoped InnerProductSpace

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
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
  set u := Q 1
  have hu (f : T†.domain) : ⟪g, (f : F)⟫_𝕜 = ⟪u, T† f⟫_𝕜 := by
    rw [← toFun_eq_coe, hQi]
    simp [RCLike.inner_apply]
  -- So `u` lies in the domain of `T†† = T`, with `T u = g`.
  have hdom : u ∈ T†.adjoint.domain := mem_adjoint_domain_of_exists u ⟨g, hu⟩
  have hTu : T†.adjoint ⟨u, hdom⟩ = g :=
    adjoint_apply_eq (dense_adjoint_domain hT.isClosable) ⟨u, hdom⟩ hu
  refine ⟨⟨u, adjoint_adjoint hT hd ▸ hdom⟩, ?_, ?_⟩
  · rw [← hTu]
    exact (adjoint_adjoint_apply hT hd _).symm
  · calc ‖u‖ ≤ ‖Q‖ * ‖(1 : 𝕜)‖ := Q.le_opNorm 1
      _ ≤ C := by simpa using hQ

/-- **Hörmander's criterion in a complex.** Let `T : E →ₗ.[𝕜] F` be closed and densely defined,
and `S : F →ₗ.[𝕜] G` closed, with `range T ≤ ker S`, and let `K ≥ 0`. If `g ∈ ker S` and
`‖⟪g, f⟫‖ ≤ K * ‖T† f‖` for every `f` in the domain of `T†` that lies in `ker S`, then there is
`u` in the domain of `T` with `T u = g` and `‖u‖ ≤ K`. -/
theorem exists_apply_eq_of_norm_inner_le_mul_norm_adjoint_of_mem_ker (hT : T.IsClosed)
    (hd : Dense (T.domain : Set E)) {S : F →ₗ.[𝕜] G} (hS : S.IsClosed)
    (hcomplex : LinearMap.range T.toFun ≤ S.ker) {K : ℝ} (hK : 0 ≤ K) {g : F} (hg : g ∈ S.ker)
    (h : ∀ f : T†.domain, (f : F) ∈ S.ker → ‖⟪g, (f : F)⟫_𝕜‖ ≤ K * ‖T† f‖) :
    ∃ u : T.domain, T u = g ∧ ‖(u : E)‖ ≤ K := by
  have := hS.isClosed_ker.completeSpace_coe
  refine exists_apply_eq_of_norm_inner_le_mul_norm_adjoint hT hd hK fun f ↦ ?_
  set P := S.ker.starProjection
  -- `f = P f + (f - P f)`, where `P f ∈ dom T† ∩ ker S` and `f - P f ∈ ker T† ∩ (ker S)ᗮ`.
  let f₁ : T†.domain := ⟨P f, starProjection_mem_adjoint_domain hd hcomplex f.property⟩
  have hker : (f : F) - P f ∈ T†.ker := sub_starProjection_mem_ker_adjoint hd hcomplex f
  have hf : T† f = T† f₁ := by
    obtain ⟨y, hy, hy0⟩ := mem_ker_iff.mp hker
    rw [← sub_eq_zero, ← map_sub, show f - f₁ = y from Subtype.ext (by simpa [f₁] using hy), hy0]
  have hinner : ⟪g, (f : F)⟫_𝕜 = ⟪g, P f⟫_𝕜 := by
    rw [← sub_eq_zero, ← inner_sub_right]
    exact Submodule.inner_right_of_mem_orthogonal hg (S.ker.sub_starProjection_mem_orthogonal _)
  rw [hinner, hf]
  exact h f₁ (S.ker.starProjection_apply_mem _)

end LinearPMap

end
