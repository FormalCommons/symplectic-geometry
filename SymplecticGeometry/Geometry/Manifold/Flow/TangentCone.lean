/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Dynamics.Flow
public import TauCeti.Geometry.Manifold.Distribution.Diffeomorph
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import SymplecticGeometry.Dynamics.Flow.Invariant
import SymplecticGeometry.Geometry.Manifold.TangentCone.Diffeomorph
import TauCeti.Dynamics.Flow.Diffeomorph
import TauCeti.Geometry.Manifold.TangentCone.Diffeomorph
import TauCeti.LinearAlgebra.Dimension.RankNullity

/-!
# Tangent cones of invariant sets of a flow

Let `Φ` be a flow on a manifold `M` whose orbits are integral curves of a vector field `X`, and
`S` a set invariant under `Φ`. This file shows that `X` is tangent to `S`, and draws the
consequence for the levels of a function `f` whose differential does not vanish on `X`. It also
shows that when the time maps of `Φ` are `C^n`, `n ≠ 0`, their differentials carry the tangent
space of `S` at a point onto its tangent space at the image of that point, so that two invariant
sets are transverse at a point exactly when they are transverse at its image.

## Main results

In the namespace `Flow`:

* `mem_mtangentConeAt_of_isInvariant`: at a point `y ∈ S`, the vector `X y` lies in the tangent
  cone of `S` at `y`, since the orbit of `y` stays in `S`;
* `span_mtangentConeAt_sup_ker_eq_top_of_isInvariant`: if `df_y (X y) ≠ 0`, then the tangent
  space of `S` at `y` and the kernel of `df_y` span the tangent space of `M`;
* `finrank_span_mtangentConeAt_inf_ker_add_one_of_isInvariant`: if `df_y (X y) ≠ 0`, cutting the
  tangent space of `S` at `y` by the kernel of `df_y` drops one dimension;
* `span_mtangentConeAt_apply`: if the time maps of `Φ` are `C^n`, `n ≠ 0`, the differential of
  `Φ t` at `y` carries the tangent space of `S` at `y` onto its tangent space at `Φ t y`;
* `isLocalDiffeomorph_apply`: if the time maps of `Φ` are `C^n`, each is a `C^n` local
  diffeomorphism;
* `spanMTangentConeAtEquiv`: under the same hypothesis, that differential as a linear isomorphism
  between the two tangent spaces, with its value (`spanMTangentConeAtEquiv_apply`), its value at
  time `0` (`spanMTangentConeAtEquiv_zero_apply`) and the chain rule
  (`spanMTangentConeAtEquiv_add_apply`);
* `span_mtangentConeAt_sup_span_mtangentConeAt_apply_eq_top_iff`: under the same hypothesis, two
  invariant sets are transverse at `Φ t y` if and only if they are transverse at `y`.

## Implementation notes

The first three are the statements, for any flow whose orbits are integral curves of `X`, of
Tau Ceti's
`TauCeti.IsBottAdaptedPseudoGradient.mem_mtangentConeAt_of_isInvariant`,
`TauCeti.IsBottAdaptedPseudoGradient.span_mtangentConeAt_sup_ker_eq_top_of_isInvariant` and
`TauCeti.IsBottAdaptedPseudoGradient.finrank_span_mtangentConeAt_inf_ker_add_one_of_isInvariant`
(`TauCeti.Geometry.Manifold.Morse.Bott.LevelCrossing`), which are stated for the flow of an
adapted Morse–Bott pseudo-gradient; the proofs are theirs. The first is also
`TauCeti.IsAdaptedPseudoGradient.mem_mtangentConeAt_of_isInvariant`
(`TauCeti.Geometry.Manifold.Morse.Stable.Transversality`), for an adapted pseudo-gradient.

`span_mtangentConeAt_apply` and the transversality statement are the manifold forms of Tau Ceti's
`Flow.span_tangentConeAt_apply` and
`Flow.span_tangentConeAt_sup_span_tangentConeAt_apply_eq_top_iff`
(`TauCeti.Dynamics.Flow.TangentCone`), which are stated on a normed space. Their proofs apply
Tau Ceti's `Diffeomorph.map_span_mtangentConeAt_preimage` and the library's
`Diffeomorph.span_mtangentConeAt_sup_span_mtangentConeAt_apply_eq_top_iff` to the time
diffeomorphism `Flow.toDiffeomorph`, an invariant set being its own preimage under each time map
(`IsInvariant.preimage_flow_eq`). The isomorphism `spanMTangentConeAtEquiv` is Tau Ceti's
`IsLocalDiffeomorphAt.mfderivRestrictEquiv` (`TauCeti.Geometry.Manifold.Distribution.Diffeomorph`),
the differential of a local diffeomorphism restricted to fields of subspaces, applied to the time
map `Φ t`, a local diffeomorphism by `isLocalDiffeomorph_apply`, and to the spans of the tangent
cones of `S`, with `span_mtangentConeAt_apply` as its hypothesis.
-/

public section

open Filter TauCeti
open scoped Manifold

namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {Φ : Flow ℝ M} {X : (x : M) → TangentSpace I x} {S : Set M} {y : M}

/-- **The field is tangent to the invariant sets of its flow.** If the orbits of `Φ` are integral
curves of `X` and `S` is invariant under `Φ`, then at each point `y ∈ S` the vector `X y` lies in
the tangent cone of `S` at `y`. -/
theorem mem_mtangentConeAt_of_isInvariant (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) X)
    (hS : IsInvariant Φ S) (hy : y ∈ S) : X y ∈ mtangentConeAt I S y := by
  have h := ((hΦ y).isMIntegralCurveAt 0).mem_mtangentConeAt (s := S)
    (Eventually.of_forall fun t ↦ hS t hy)
  rwa [Flow.map_zero_apply] at h

/-- **Levels are transverse to invariant sets where the field crosses them.** If the orbits of `Φ`
are integral curves of `X`, `S` is invariant under `Φ`, `y ∈ S` and `df_y (X y) ≠ 0`, then the
tangent space of `S` at `y` and the kernel of `df_y`, the tangent space of the level of `f`
through `y`, span the tangent space of `M`. -/
theorem span_mtangentConeAt_sup_ker_eq_top_of_isInvariant
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) X) (hS : IsInvariant Φ S) (hy : y ∈ S)
    {f : M → ℝ} (hf : mvfderiv I f y (X y) ≠ 0) :
    Submodule.span ℝ (mtangentConeAt I S y) ⊔ (mvfderiv I f y).ker = ⊤ := by
  have hmem := Submodule.subset_span (R := ℝ) (mem_mtangentConeAt_of_isInvariant hΦ hS hy)
  exact top_unique ((LinearMap.span_singleton_sup_ker_eq_top _ hf).ge.trans
    (sup_le_sup_right ((Submodule.span_singleton_le_iff_mem _ _).2 hmem) _))

/-- **A level cuts an invariant set in one dimension less.** If the orbits of `Φ` are integral
curves of `X`, `S` is invariant under `Φ`, `y ∈ S` and `df_y (X y) ≠ 0`, then cutting the tangent
space of `S` at `y` by the hyperplane `ker df_y`, which misses `X y`, drops one dimension. -/
theorem finrank_span_mtangentConeAt_inf_ker_add_one_of_isInvariant [FiniteDimensional ℝ E]
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) X) (hS : IsInvariant Φ S) (hy : y ∈ S)
    {f : M → ℝ} (hf : mvfderiv I f y (X y) ≠ 0) :
    Module.finrank ℝ ↥(Submodule.span ℝ (mtangentConeAt I S y) ⊓ (mvfderiv I f y).ker) + 1 =
      Module.finrank ℝ (Submodule.span ℝ (mtangentConeAt I S y)) :=
  LinearMap.finrank_inf_ker_add_one_of_apply_ne_zero _
    (Submodule.subset_span (R := ℝ) (mem_mtangentConeAt_of_isInvariant hΦ hS hy)) hf

omit [IsManifold I 1 M] in
/-- **The time maps carry the tangent spaces of an invariant set along the flow.** If the time
maps of `Φ` are `C^n` with `n ≠ 0` and `S` is invariant under `Φ`, then the differential of `Φ t`
at `y` carries the span of the tangent cone of `S` at `y` onto the span of the tangent cone of `S`
at `Φ t y`. -/
theorem span_mtangentConeAt_apply {n : WithTop ℕ∞} (hΦd : ∀ t, ContMDiff I I n (Φ t))
    (hn : n ≠ 0) (hS : IsInvariant Φ S) (t : ℝ) (y : M) :
    Submodule.span ℝ (mtangentConeAt I S (Φ t y)) =
      (Submodule.span ℝ (mtangentConeAt I S y)).map
        ((mfderiv I I (Φ t) y).toLinearMap : E →ₗ[ℝ] E) := by
  have h := (Φ.toDiffeomorph hΦd t).map_span_mtangentConeAt_preimage hn S y
  rw [Flow.coe_toDiffeomorph, hS.preimage_flow_eq t] at h
  exact h.symm

omit [IsManifold I 1 M] in
/-- If the time maps of `Φ` are `C^n`, each of them is a `C^n` local diffeomorphism. -/
theorem isLocalDiffeomorph_apply {n : WithTop ℕ∞} (hΦd : ∀ t, ContMDiff I I n (Φ t)) (t : ℝ) :
    IsLocalDiffeomorph I I n (Φ t) := by
  rw [← Flow.coe_toDiffeomorph hΦd t]
  exact (Φ.toDiffeomorph hΦd t).isLocalDiffeomorph

omit [IsManifold I 1 M] in
/-- **The differential of a time map between tangent spaces of an invariant set.** If the time
maps of `Φ` are `C^n` with `n ≠ 0` and `S` is invariant under `Φ`, the differential of `Φ t` at
`y` restricts to a linear isomorphism from the span of the tangent cone of `S` at `y` onto the span
of the tangent cone of `S` at `Φ t y` (`span_mtangentConeAt_apply`). -/
noncomputable def spanMTangentConeAtEquiv {n : WithTop ℕ∞} (hΦd : ∀ t, ContMDiff I I n (Φ t))
    (hn : n ≠ 0) (hS : IsInvariant Φ S) (t : ℝ) (y : M) :
    Submodule.span ℝ (mtangentConeAt I S y) ≃ₗ[ℝ]
      Submodule.span ℝ (mtangentConeAt I S (Φ t y)) :=
  IsLocalDiffeomorphAt.mfderivRestrictEquiv
    (D := fun y ↦ (Submodule.span ℝ (mtangentConeAt I S y) : Submodule ℝ E))
    (D' := fun y ↦ (Submodule.span ℝ (mtangentConeAt I S y) : Submodule ℝ E))
    (isLocalDiffeomorph_apply hΦd t y) hn
    ((isLocalDiffeomorph_apply hΦd t y).eq_comap_mfderiv_of_map_mfderiv_eq
      (D := fun y ↦ (Submodule.span ℝ (mtangentConeAt I S y) : Submodule ℝ E))
      (D' := fun y ↦ (Submodule.span ℝ (mtangentConeAt I S y) : Submodule ℝ E)) hn
      (span_mtangentConeAt_apply hΦd hn hS t y).symm)

omit [IsManifold I 1 M] in
/-- The defining formula of `Flow.spanMTangentConeAtEquiv`: Tau Ceti's restricted differential
`IsLocalDiffeomorphAt.mfderivRestrictEquiv` of the time map `Φ t`. -/
theorem spanMTangentConeAtEquiv_def {n : WithTop ℕ∞} (hΦd : ∀ t, ContMDiff I I n (Φ t))
    (hn : n ≠ 0) (hS : IsInvariant Φ S) (t : ℝ) (y : M) :
    spanMTangentConeAtEquiv hΦd hn hS t y =
      IsLocalDiffeomorphAt.mfderivRestrictEquiv
        (D := fun y ↦ (Submodule.span ℝ (mtangentConeAt I S y) : Submodule ℝ E))
        (D' := fun y ↦ (Submodule.span ℝ (mtangentConeAt I S y) : Submodule ℝ E))
        (isLocalDiffeomorph_apply hΦd t y) hn
        ((isLocalDiffeomorph_apply hΦd t y).eq_comap_mfderiv_of_map_mfderiv_eq
          (D := fun y ↦ (Submodule.span ℝ (mtangentConeAt I S y) : Submodule ℝ E))
          (D' := fun y ↦ (Submodule.span ℝ (mtangentConeAt I S y) : Submodule ℝ E)) hn
          (span_mtangentConeAt_apply hΦd hn hS t y).symm) :=
  (rfl)

omit [IsManifold I 1 M] in
/-- The isomorphism `spanMTangentConeAtEquiv` is the differential of the time map `Φ t` at `y`. -/
@[simp]
theorem spanMTangentConeAtEquiv_apply {n : WithTop ℕ∞} (hΦd : ∀ t, ContMDiff I I n (Φ t))
    (hn : n ≠ 0) (hS : IsInvariant Φ S) (t : ℝ) (y : M)
    (v : Submodule.span ℝ (mtangentConeAt I S y)) :
    (spanMTangentConeAtEquiv hΦd hn hS t y v : E) = mfderiv I I (Φ t) y (v : E) := by
  rw [spanMTangentConeAtEquiv_def]
  -- Tau Ceti's lemma is stated on the tangent spaces, which `rw` does not see as `E`.
  exact IsLocalDiffeomorphAt.coe_mfderivRestrictEquiv_apply
    (D := fun y ↦ (Submodule.span ℝ (mtangentConeAt I S y) : Submodule ℝ E))
    (D' := fun y ↦ (Submodule.span ℝ (mtangentConeAt I S y) : Submodule ℝ E))
    (isLocalDiffeomorph_apply hΦd t y) hn _ v

omit [IsManifold I 1 M] in
/-- At time `0`, the isomorphism `spanMTangentConeAtEquiv` is the identity, `Φ 0 y` being `y`. -/
theorem spanMTangentConeAtEquiv_zero_apply {n : WithTop ℕ∞} (hΦd : ∀ t, ContMDiff I I n (Φ t))
    (hn : n ≠ 0) (hS : IsInvariant Φ S) (y : M) (v : Submodule.span ℝ (mtangentConeAt I S y)) :
    (spanMTangentConeAtEquiv hΦd hn hS 0 y v : E) = v := by
  rw [spanMTangentConeAtEquiv_apply, Flow.map_zero, mfderiv_id]
  -- `ContinuousLinearMap.id_apply` is stated on `TangentSpace I y`, which `rw` does not see as `E`.
  rfl

omit [IsManifold I 1 M] in
/-- **The chain rule for `spanMTangentConeAtEquiv`.** The isomorphism at time `s + t` is the one at
time `t`, followed by the one at time `s` at the point `Φ t y`. -/
theorem spanMTangentConeAtEquiv_add_apply {n : WithTop ℕ∞} (hΦd : ∀ t, ContMDiff I I n (Φ t))
    (hn : n ≠ 0) (hS : IsInvariant Φ S) (s t : ℝ) (y : M)
    (v : Submodule.span ℝ (mtangentConeAt I S y)) :
    (spanMTangentConeAtEquiv hΦd hn hS (s + t) y v : E) =
      spanMTangentConeAtEquiv hΦd hn hS s (Φ t y) (spanMTangentConeAtEquiv hΦd hn hS t y v) := by
  have h : Φ (s + t) = Φ s ∘ Φ t := funext (Φ.map_add s t)
  rw [spanMTangentConeAtEquiv_apply, spanMTangentConeAtEquiv_apply,
    spanMTangentConeAtEquiv_apply, h, mfderiv_comp y ((hΦd s).mdifferentiableAt hn)
      ((hΦd t).mdifferentiableAt hn)]
  -- `ContinuousLinearMap.comp_apply` is stated on tangent spaces, which `rw` does not see as `E`.
  rfl

omit [IsManifold I 1 M] in
/-- **Transversality of invariant sets propagates along the flow.** If the time maps of `Φ` are
`C^n` with `n ≠ 0` and `S`, `S'` are invariant under `Φ`, then the tangent spaces of `S` and `S'`
span the tangent space of `M` at `Φ t y` if and only if they span it at `y`. -/
theorem span_mtangentConeAt_sup_span_mtangentConeAt_apply_eq_top_iff {n : WithTop ℕ∞}
    (hΦd : ∀ t, ContMDiff I I n (Φ t)) (hn : n ≠ 0) {S' : Set M} (hS : IsInvariant Φ S)
    (hS' : IsInvariant Φ S') (t : ℝ) (y : M) :
    Submodule.span ℝ (mtangentConeAt I S (Φ t y)) ⊔
        Submodule.span ℝ (mtangentConeAt I S' (Φ t y)) = ⊤ ↔
      Submodule.span ℝ (mtangentConeAt I S y) ⊔ Submodule.span ℝ (mtangentConeAt I S' y) = ⊤ := by
  have h := (Φ.toDiffeomorph hΦd t).span_mtangentConeAt_sup_span_mtangentConeAt_apply_eq_top_iff
    hn S S' y
  rwa [Flow.coe_toDiffeomorph, hS.preimage_flow_eq t, hS'.preimage_flow_eq t] at h

end Flow

end
