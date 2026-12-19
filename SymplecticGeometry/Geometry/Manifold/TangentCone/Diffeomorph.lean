/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.TangentCone.Diffeomorph

/-!
# Transversality of preimages under a diffeomorphism

A complement to Tau Ceti's `TauCeti/Geometry/Manifold/TangentCone/Diffeomorph.lean`. Let
`h : M → N` be a diffeomorphism. Two sets `t` and `t'` of `N` are transverse at `h x`, their
tangent spaces spanning the tangent space of `N`, exactly when their preimages `h⁻¹ t` and
`h⁻¹ t'` are transverse at `x`
(`Diffeomorph.span_mtangentConeAt_sup_span_mtangentConeAt_apply_eq_top_iff`).

For `h` a time map of a flow and `t`, `t'` invariant sets, which are their own preimages, this is
the manifold form of Tau Ceti's `Flow.span_tangentConeAt_sup_span_tangentConeAt_apply_eq_top_iff`
(`TauCeti/Dynamics/Flow/TangentCone.lean`). The proof combines Tau Ceti's
`Diffeomorph.map_span_mtangentConeAt_preimage` and
`Diffeomorph.map_span_mtangentConeAt_sup_eq_top_iff`.

## Main results

* `Diffeomorph.span_mtangentConeAt_sup_span_mtangentConeAt_apply_eq_top_iff`: `t` and `t'` are
  transverse at `h x` if and only if `h⁻¹ t` and `h⁻¹ t'` are transverse at `x`.
-/

public section

open scoped ContDiff Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {n : ℕ∞ω}

namespace Diffeomorph

/-- **A diffeomorphism preserves transversality.** If `h` is a diffeomorphism, the tangent
spaces of `t` and `t'` span the tangent space of `N` at `h x` if and only if the tangent spaces of
`h⁻¹ t` and `h⁻¹ t'` span the tangent space of `M` at `x`. -/
theorem span_mtangentConeAt_sup_span_mtangentConeAt_apply_eq_top_iff (h : M ≃ₘ^n⟮I, J⟯ N)
    (hn : n ≠ 0) (t t' : Set N) (x : M) :
    Submodule.span 𝕜 (TauCeti.mtangentConeAt J t (h x)) ⊔
        Submodule.span 𝕜 (TauCeti.mtangentConeAt J t' (h x)) = ⊤ ↔
      Submodule.span 𝕜 (TauCeti.mtangentConeAt I (h ⁻¹' t) x) ⊔
        Submodule.span 𝕜 (TauCeti.mtangentConeAt I (h ⁻¹' t') x) = ⊤ := by
  rw [← h.map_span_mtangentConeAt_preimage hn t x]
  exact h.map_span_mtangentConeAt_sup_eq_top_iff hn _ t' x

end Diffeomorph

end
