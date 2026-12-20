/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Basic

/-!
# Domain-dependent hom sections along a moving base point

Tau Ceti's `TauCeti.DomainDependentHomSection I M IP P n` are `Cⁿ` sections over a product
`P × M` of the bundle of real-linear maps `T_x P → T_y M`. This file reads such a section `A`
along a moving point of `P × M`, with the value read in a fixed trivialization of the tangent
bundle of `M`:

* `TauCeti.DomainDependentHomSection.contMDiffAt_continuousLinearMapAt_comp_tangentHom_comp`:
  for `b : N → P × M` that is `Cⁿ` at `p₀` and linear maps `D p : T_z Q → T_{(b p).1} P` that
  are `Cⁿ` at `p₀` in tangent coordinates, the map `p ↦ T_{q₀}((b p).2) ∘ A (b p) ∘ D p` is
  `Cⁿ` at `p₀`, where `T_{q₀}` is the trivialization at `q₀` and `(b p₀).2` lies in the chart
  source at `q₀`.
* `TauCeti.DomainDependentHomSection.contMDiffOn_continuousLinearMapAt_comp_tangentHom`: its
  case at a fixed point `x : P`, with `D` the identity: the map `y ↦ T_{y₀}(y) ∘ A (x, y)` is
  `Cⁿ` on the chart source at `y₀`.

On the chart source at `q₀`, the trivialization `T_{q₀}` is the derivative of the extended chart
(`TangentBundle.continuousLinearMapAt_trivializationAt`). The first result is Tau Ceti's
`TauCeti.DomainDependentHomSection.contMDiffOn_inCoordinates` composed with `b` and with `D`
in tangent coordinates, with the trivializations of the tangent bundles of `P` at `(b p₀).1`
and of `Q` at `z` undone.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012]
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.DomainDependentHomSection

variable {E H M EP HP P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  [IsManifold IP ∞ P] {n : ℕ∞}

variable {EN HN N EQ HQ Q : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]
  [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ 1 Q]

/-- A `Cⁿ` section `A` over `P × M` of the bundle of linear maps `T_x P → T_y M`, read along a
moving base point `b p` of `P × M` and composed on the domain side with linear maps
`D p : T_z Q → T_{(b p).1} P` from the tangent space at a fixed point `z`, is `Cⁿ` at `p₀` when
`b` and `D` are, `D` in tangent coordinates. The value at `p` is read in the trivialization of
the tangent bundle of `M` at `q₀`, which is the derivative of the extended chart at `q₀` on its
source (`TangentBundle.continuousLinearMapAt_trivializationAt`); `(b p₀).2` lies in that source.
-/
theorem contMDiffAt_continuousLinearMapAt_comp_tangentHom_comp
    (A : DomainDependentHomSection I M IP P n) {b : N → P × M} {z : Q}
    {D : ∀ p, EQ →L[ℝ] TangentSpace IP (b p).1} {p₀ : N} {q₀ : M}
    (hb : ContMDiffAt IN (IP.prod I) n b p₀)
    (hD : ContMDiffAt IN 𝓘(ℝ, EQ →L[ℝ] EP) n
      (inTangentCoordinates IQ IP (fun _ ↦ z) (fun p ↦ (b p).1) D p₀) p₀)
    (hq : (b p₀).2 ∈ (chartAt H q₀).source) :
    ContMDiffAt (M' := EQ →L[ℝ] E) IN 𝓘(ℝ, EQ →L[ℝ] E) n
      (fun p ↦ ((trivializationAt E (TangentSpace I) q₀).continuousLinearMapAt ℝ (b p).2).comp
        ((A.tangentHom (b p)).comp (D p))) p₀ := by
  set Tx := trivializationAt EP (TangentSpace IP) (b p₀).1
  set Tz := trivializationAt EQ (TangentSpace IQ) z
  -- The reading of `A` at `b p` in the coordinates at `((b p₀).1, q₀)`, after `D p` in tangent
  -- coordinates, after the trivialization at `z`, which undoes its inverse there.
  have h := (((A.contMDiffOn_inCoordinates (b p₀).1 q₀).contMDiffAt
    (prod_mem_nhds (chart_source_mem_nhds _ _) ((chartAt H q₀).open_source.mem_nhds hq))).comp
      p₀ hb).clm_comp (hD.clm_comp
        (contMDiffAt_const (M' := EQ →L[ℝ] EQ) (c := Tz.continuousLinearMapAt ℝ z)))
  refine h.congr_of_eventuallyEq ?_
  have hb₁ : ContinuousAt (fun p ↦ (b p).1) p₀ := continuousAt_fst.comp hb.continuousAt
  filter_upwards [hb₁.preimage_mem_nhds (chart_source_mem_nhds HP (b p₀).1)] with p hp
  ext v
  have hx : (b p).1 ∈ Tx.baseSet := by rwa [TangentBundle.trivializationAt_baseSet]
  have hT : Tx.symmL ℝ (b p).1 (Tx.continuousLinearMapAt ℝ (b p).1
      (D p (Tz.symmL ℝ z (Tz.continuousLinearMapAt ℝ z v)))) = D p v := by
    rw [Tz.symmL_continuousLinearMapAt (R := ℝ) (FiberBundle.mem_baseSet_trivializationAt' z) v,
      Tx.symmL_continuousLinearMapAt (R := ℝ) hx (D p v)]
  -- Both sides are the trivialization at `q₀` applied to `A (b p) (D p v)`; the right side is
  -- that by the definitions of `inCoordinates` and `inTangentCoordinates`.
  exact congrArg _ ((tangentHom_apply A (b p) _).trans (congrArg (A (b p)) hT.symm))

/-- A `Cⁿ` section `A` over `P × M` of the bundle of linear maps `T_x P → T_y M`, at a fixed
point `x` of `P` and read in the trivialization of the tangent bundle of `M` at `y₀`, is `Cⁿ` on
the chart source at `y₀`. On that set the trivialization is the derivative of the extended chart
at `y₀` (`TangentBundle.continuousLinearMapAt_trivializationAt`). It is the case `b = (x, ·)`,
`D = id` of `contMDiffAt_continuousLinearMapAt_comp_tangentHom_comp`. -/
theorem contMDiffOn_continuousLinearMapAt_comp_tangentHom
    (A : DomainDependentHomSection I M IP P n) (x : P) (y₀ : M) :
    ContMDiffOn (M' := EP →L[ℝ] E) I 𝓘(ℝ, EP →L[ℝ] E) n
      (fun y : M ↦ ((trivializationAt E (TangentSpace I) y₀).continuousLinearMapAt ℝ y).comp
        (A.tangentHom (x, y)))
      (chartAt H y₀).source := fun y hy ↦ by
  -- With `D` constant at a fixed point, its reading in tangent coordinates is constant.
  have hD : ContMDiffAt I 𝓘(ℝ, EP →L[ℝ] EP) n (inTangentCoordinates IP IP (fun _ ↦ x)
      (fun y : M ↦ (x, y).1) (fun _ ↦ ContinuousLinearMap.id ℝ (TangentSpace IP x)) y) y := by
    simp +unfoldPartialApp only [inTangentCoordinates]
    exact contMDiffAt_const
  -- The composite with the identity of `T_x P`, whose instances come through `TangentSpace`.
  exact (A.contMDiffAt_continuousLinearMapAt_comp_tangentHom_comp
    (contMDiffAt_const.prodMk contMDiffAt_id) hD hy).contMDiffWithinAt.congr
      (fun y' _ ↦ congrArg _ (A.tangentHom (x, y')).comp_id.symm)
      (congrArg _ (A.tangentHom (x, y)).comp_id.symm)

end TauCeti.DomainDependentHomSection

end
