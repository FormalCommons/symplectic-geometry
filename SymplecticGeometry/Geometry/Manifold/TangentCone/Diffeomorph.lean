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
`h : M → N` be a diffeomorphism and `s = h⁻¹ t`, `s' = h⁻¹ t'`. The differential of `h` at `x`
carries the span of the tangent cone of `s` at `x` onto that of `t` at `h x`
(`Diffeomorph.map_span_mtangentConeAt_of_preimage_eq`), so `s` and `s'` are transverse at `x`,
their tangent spaces spanning the tangent space of `M`, exactly when `t` and `t'` are transverse
at `h x` (`Diffeomorph.span_mtangentConeAt_sup_span_mtangentConeAt_apply_eq_top_iff`).

For `h` a time map of a flow and `s = t`, `s' = t'` invariant sets, this is the manifold form of
Tau Ceti's `Flow.span_tangentConeAt_apply` and
`Flow.span_tangentConeAt_sup_span_tangentConeAt_apply_eq_top_iff`
(`TauCeti/Dynamics/Flow/TangentCone.lean`). The proofs combine Tau Ceti's
`Diffeomorph.map_span_mtangentConeAt_preimage` and
`Diffeomorph.map_span_mtangentConeAt_sup_eq_top_iff`.

## Main results

* `Diffeomorph.map_span_mtangentConeAt_of_preimage_eq`: if `h⁻¹ t = s`, the differential of `h`
  at `x` maps the tangent space of `s` at `x` onto that of `t` at `h x`.
* `Diffeomorph.span_mtangentConeAt_sup_span_mtangentConeAt_apply_eq_top_iff`: if `h⁻¹ t = s` and
  `h⁻¹ t' = s'`, then `t` and `t'` are transverse at `h x` if and only if `s` and `s'` are
  transverse at `x`.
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

/-- **A diffeomorphism carries the tangent space of a set onto that of its image.** If `h` is a
diffeomorphism with `h⁻¹ t = s`, its differential at `x` maps the span of the tangent cone of `s`
at `x` onto the span of the tangent cone of `t` at `h x`. -/
theorem map_span_mtangentConeAt_of_preimage_eq (h : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) {s : Set M}
    {t : Set N} (hst : h ⁻¹' t = s) (x : M) :
    (Submodule.span 𝕜 (TauCeti.mtangentConeAt I s x)).map
        ((mfderiv I J h x).toLinearMap : E →ₗ[𝕜] F) =
      Submodule.span 𝕜 (TauCeti.mtangentConeAt J t (h x)) := by
  rw [← hst]
  exact h.map_span_mtangentConeAt_preimage hn t x

/-- **A diffeomorphism preserves transversality.** If `h` is a diffeomorphism with `h⁻¹ t = s`
and `h⁻¹ t' = s'`, the tangent spaces of `t` and `t'` span the tangent space of `N` at `h x` if
and only if the tangent spaces of `s` and `s'` span the tangent space of `M` at `x`. -/
theorem span_mtangentConeAt_sup_span_mtangentConeAt_apply_eq_top_iff (h : M ≃ₘ^n⟮I, J⟯ N)
    (hn : n ≠ 0) {s s' : Set M} {t t' : Set N} (hst : h ⁻¹' t = s) (hst' : h ⁻¹' t' = s')
    (x : M) :
    Submodule.span 𝕜 (TauCeti.mtangentConeAt J t (h x)) ⊔
        Submodule.span 𝕜 (TauCeti.mtangentConeAt J t' (h x)) = ⊤ ↔
      Submodule.span 𝕜 (TauCeti.mtangentConeAt I s x) ⊔
        Submodule.span 𝕜 (TauCeti.mtangentConeAt I s' x) = ⊤ := by
  rw [← h.map_span_mtangentConeAt_of_preimage_eq hn hst, ← hst']
  exact h.map_span_mtangentConeAt_sup_eq_top_iff hn s t' x

end Diffeomorph

end
