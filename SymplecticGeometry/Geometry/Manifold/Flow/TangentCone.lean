/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Orientation
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.LinearAlgebra.Quotient.Defs
public import SymplecticGeometry.Dynamics.Flow.Diffeomorph
public import TauCeti.Geometry.Manifold.Distribution.Diffeomorph
public import TauCeti.Geometry.Manifold.LocallyFlat.Basic
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import SymplecticGeometry.Dynamics.Flow.Invariant
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Regularity
import SymplecticGeometry.Geometry.Manifold.TangentCone.Diffeomorph
import SymplecticGeometry.Topology.Algebra.Module.ContinuousLinearMap.MapQ
import TauCeti.Dynamics.Flow.Diffeomorph
import TauCeti.Geometry.Manifold.TangentCone.Diffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.LinearAlgebra.Dimension.RankNullity

/-!
# Tangent cones of invariant sets of a flow

Let `Φ` be a flow on a manifold `M` whose orbits are integral curves of a vector field `X`, and
`S` a set invariant under `Φ`. This file shows that `X` is tangent to `S`, and draws the
consequence for the levels of a function `f` whose differential does not vanish on `X`. It also
shows that when the time maps of `Φ` are `C^n`, `n ≠ 0`, their differentials carry the tangent
space of `S` at a point onto its tangent space at the image of that point, so that two invariant
sets are transverse at a point exactly when they are transverse at its image, and that these
differentials induce linear equivalences between the normal spaces of `S`, the quotients of the
tangent spaces of `M` by those of `S`, which compose along the flow.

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
* `spanMTangentConeAtEquiv`: under the same hypothesis, that differential as a linear isomorphism
  between the two tangent spaces, with its value (`spanMTangentConeAtEquiv_apply`), its value at
  time `0` (`spanMTangentConeAtEquiv_zero_apply`) and the chain rule
  (`spanMTangentConeAtEquiv_add_apply`);
* `span_mtangentConeAt_sup_span_mtangentConeAt_apply_eq_top_iff`: under the same hypothesis, two
  invariant sets are transverse at `Φ t y` if and only if they are transverse at `y`;
* `mfderivQuotientEquiv`: under the same hypothesis, for `S` invariant, the linear equivalence
  `[v] ↦ [dΦ_t v]` from the quotient of the tangent space of `M` at `y` by the tangent space of
  `S` there onto the corresponding quotient at `Φ t y`. `mfderivQuotientEquiv_zero` says that it
  is the identity at time `0`, and `mfderivQuotientEquiv_add` that the map at time `s + t` is the
  map at time `t` followed by the map at time `s`;
* `le_comap_mfderiv_comp_inverse_of_isSliceChart`: on a manifold modelled on `E`, if a chart `e`
  of the maximal `C¹` atlas flattens `S` onto a closed subspace `L`, the differential of `Φ u` at
  `y`, read in `e` at `y` and at `Φ u y`, maps `L` into itself;
* `det_mapQ_mfderiv_comp_inverse_pos`: if moreover `Φ` is jointly `C¹`, `E` is
  finite-dimensional and the orbit of `y` stays in the source of `e` between the times `0` and
  `s`, the endomorphism of `E ⧸ L` induced by that reading of the differential of `Φ s` has
  positive determinant, so that it preserves every orientation of `E ⧸ L`;
* `orientation_map_mfderivQuotientEquiv_isSliceChart`: the same, stated with orientations, for the
  map that `Φ s` induces on the normal spaces of `S`, read in `e` at both ends.

In the namespace `TauCeti.IsSliceChart`:
* `mfderivQuotientEquiv`: for a chart `e` of the maximal `C¹` atlas flattening `S` onto a closed
  subspace `L`, the linear equivalence `[v] ↦ [de_y v]` from the normal space of `S` at a point
  `y` of the source onto `E ⧸ L`, with its values on classes (`mfderivQuotientEquiv_mk`,
  `mfderivQuotientEquiv_symm_mk`). It is Tau Ceti's `IsLocalDiffeomorphAt.mfderivQuotientEquiv` for
  the chart, a local diffeomorphism by
  `OpenPartialHomeomorph.isLocalDiffeomorphAt_of_mem_maximalAtlas`.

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
map `Φ t`, a local diffeomorphism by `Flow.isLocalDiffeomorphAt`
(`SymplecticGeometry.Dynamics.Flow.Diffeomorph`), and to the spans of the tangent cones of `S`,
with `span_mtangentConeAt_apply` as its hypothesis.

`mfderivQuotientEquiv` is Tau Ceti's `IsLocalDiffeomorphAt.mfderivQuotientEquiv`
(`TauCeti.Geometry.Manifold.Distribution.Diffeomorph`) applied to the time map `Φ t`, a local
diffeomorphism by `Flow.isLocalDiffeomorphAt`, with the spans of the tangent cones of `S` as the
subspaces, which correspond under the differential by `span_mtangentConeAt_apply`. What it adds
are the variable target point and the flow laws `mfderivQuotientEquiv_zero` and
`mfderivQuotientEquiv_add`; the proof of the latter follows that of Tau Ceti's
`IsLocalDiffeomorphAt.mfderivQuotientEquiv_trans`. The subspaces are typed as submodules of the
model space `E`, as `span_mtangentConeAt_apply` types them, rather than of the tangent spaces,
which are `E` by definition; typed the other way, the module instances of the two quotients do
not match. Its target point is
any `z` with `Φ t y = z`, as in Tau Ceti's `IsLocalDiffeomorphAt.injective_of_mkQ_mfderiv_eq`:
the identity law is then stated at `z = y` and the composition law through a point `w = Φ t y`,
so that no tangent space is transported along an equality of points.

`det_mapQ_mfderiv_comp_inverse_pos` follows Tau Ceti's
`TauCeti.Manifold.Orientation.isOrientationPreservingAt_of_family_eq_id`
(`TauCeti.Geometry.Manifold.Orientation.Family`), which shows that a jointly `C¹` family of maps
starting at the identity preserves orientations: the readings of the differentials of `Φ u` for
`u` between `0` and `s` form a continuous family of invertible maps starting at the identity, and
`IsPreconnected.det_mapQ_pos` gives the sign of their determinants on `E ⧸ L`.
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
    (Φ.isLocalDiffeomorphAt hΦd t y) hn
    ((Φ.isLocalDiffeomorphAt hΦd t y).eq_comap_mfderiv_of_map_mfderiv_eq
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
        (Φ.isLocalDiffeomorphAt hΦd t y) hn
        ((Φ.isLocalDiffeomorphAt hΦd t y).eq_comap_mfderiv_of_map_mfderiv_eq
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
    (Φ.isLocalDiffeomorphAt hΦd t y) hn _ v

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

section Quotient

omit [IsManifold I 1 M]

variable {n : WithTop ℕ∞} {z : M}

variable (S) in
/-- **The maps that a flow induces on the normal spaces of an invariant set.** If the time maps
of `Φ` are `C^n` with `n ≠ 0` and `S` is invariant under `Φ`, the differential of `Φ t` at `y`
induces a linear equivalence, `[v] ↦ [dΦ_t v]`, from the quotient of the tangent space of `M` at
`y` by the span of the tangent cone of `S` at `y` onto the quotient of the tangent space at
`z = Φ t y` by the span of the tangent cone of `S` at `z`. The target point is any `z` equal to
`Φ t y`, so that maps at different times compose without transporting tangent spaces along
equalities of points. -/
noncomputable def mfderivQuotientEquiv (hΦd : ∀ t, ContMDiff I I n (Φ t)) (hn : n ≠ 0)
    (hS : IsInvariant Φ S) (t : ℝ) (h : Φ t y = z) :
    (TangentSpace I y ⧸ Submodule.span ℝ (mtangentConeAt I S y)) ≃ₗ[ℝ]
      TangentSpace I z ⧸ Submodule.span ℝ (mtangentConeAt I S z) := by
  subst h
  exact (Φ.isLocalDiffeomorphAt hΦd t y).mfderivQuotientEquiv
    (D := fun x ↦ (Submodule.span ℝ (mtangentConeAt I S x) : Submodule ℝ E))
    (D' := fun x ↦ (Submodule.span ℝ (mtangentConeAt I S x) : Submodule ℝ E)) hn
    ((Φ.isLocalDiffeomorphAt hΦd t y).eq_comap_mfderiv_of_map_mfderiv_eq
      (D := fun x ↦ (Submodule.span ℝ (mtangentConeAt I S x) : Submodule ℝ E))
      (D' := fun x ↦ (Submodule.span ℝ (mtangentConeAt I S x) : Submodule ℝ E)) hn
      (span_mtangentConeAt_apply hΦd hn hS t y).symm)

/-- At the target point `Φ t y` itself, `mfderivQuotientEquiv` is Tau Ceti's
`IsLocalDiffeomorphAt.mfderivQuotientEquiv` for the time map `Φ t`. -/
theorem mfderivQuotientEquiv_def (hΦd : ∀ t, ContMDiff I I n (Φ t)) (hn : n ≠ 0)
    (hS : IsInvariant Φ S) (t : ℝ) :
    mfderivQuotientEquiv S hΦd hn hS t (y := y) rfl =
      (Φ.isLocalDiffeomorphAt hΦd t y).mfderivQuotientEquiv
        (D := fun x ↦ (Submodule.span ℝ (mtangentConeAt I S x) : Submodule ℝ E))
        (D' := fun x ↦ (Submodule.span ℝ (mtangentConeAt I S x) : Submodule ℝ E)) hn
        ((Φ.isLocalDiffeomorphAt hΦd t y).eq_comap_mfderiv_of_map_mfderiv_eq
          (D := fun x ↦ (Submodule.span ℝ (mtangentConeAt I S x) : Submodule ℝ E))
          (D' := fun x ↦ (Submodule.span ℝ (mtangentConeAt I S x) : Submodule ℝ E)) hn
          (span_mtangentConeAt_apply hΦd hn hS t y).symm) :=
  (rfl)

/-- The map that `Φ t` induces on the normal spaces of `S` sends the class of `v` to the class of
`dΦ_t v`. -/
@[simp]
theorem mfderivQuotientEquiv_mk (hΦd : ∀ t, ContMDiff I I n (Φ t)) (hn : n ≠ 0)
    (hS : IsInvariant Φ S) (t : ℝ) (h : Φ t y = z) (v : TangentSpace I y) :
    mfderivQuotientEquiv S hΦd hn hS t h (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (mfderiv I I (Φ t) y v) := by
  subst h
  rw [mfderivQuotientEquiv_def]
  -- Tau Ceti's lemma states the quotient as one of `TangentSpace I (Φ t y)`, this goal as one
  -- of `E`; the two are the same type by definition, so `rw` fails where `exact` succeeds.
  exact (Φ.isLocalDiffeomorphAt hΦd t y).mfderivQuotientEquiv_mk hn _ v

/-- **The time-zero map of normal spaces is the identity.** -/
@[simp]
theorem mfderivQuotientEquiv_zero (hΦd : ∀ t, ContMDiff I I n (Φ t)) (hn : n ≠ 0)
    (hS : IsInvariant Φ S) (h : Φ 0 y = y) :
    mfderivQuotientEquiv S hΦd hn hS 0 h = LinearEquiv.refl ℝ _ := by
  ext a
  induction a using Submodule.Quotient.induction_on with
  | H v =>
    refine Eq.trans ?_ (LinearEquiv.refl_apply _).symm
    rw [mfderivQuotientEquiv_mk, Flow.map_zero, mfderiv_id, ContinuousLinearMap.id_apply]

/-- **The maps of normal spaces compose along the flow.** The map that `Φ (s + t)` induces on
the normal spaces of `S` from `y` to `z` is the map that `Φ t` induces from `y` to `w = Φ t y`,
followed by the map that `Φ s` induces from `w` to `z = Φ s w`. -/
theorem mfderivQuotientEquiv_add (hΦd : ∀ t, ContMDiff I I n (Φ t)) (hn : n ≠ 0)
    (hS : IsInvariant Φ S) {s t : ℝ} {w : M} (ht : Φ t y = w) (hs : Φ s w = z)
    (h : Φ (s + t) y = z) :
    mfderivQuotientEquiv S hΦd hn hS (s + t) h =
      (mfderivQuotientEquiv S hΦd hn hS t ht).trans
        (mfderivQuotientEquiv S hΦd hn hS s hs) := by
  subst ht hs
  ext a
  induction a using Submodule.Quotient.induction_on with
  | H v =>
    refine Eq.trans ?_ (LinearEquiv.trans_apply _).symm
    rw [mfderivQuotientEquiv_mk, mfderivQuotientEquiv_mk, mfderivQuotientEquiv_mk,
      show Φ (s + t) = Φ s ∘ Φ t from funext (Φ.map_add s t),
      mfderiv_comp_apply y ((hΦd s).mdifferentiableAt hn) ((hΦd t).mdifferentiableAt hn)]

end Quotient

section SliceChart

/-! ### The time maps, read in a slice chart, preserve its slice -/

variable [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {e : OpenPartialHomeomorph M E}
  {L : Submodule ℝ E}

omit [IsManifold I 1 M]

/-- **The time maps, read in a slice chart of an invariant set, preserve its slice.** Let `S` be
invariant under `Φ`, whose time maps are `C¹`, and `e` a chart of the maximal `C¹` atlas that
flattens `S` onto a closed subspace `L`. If `y ∈ S` and `Φ u y` both lie in the source of `e`, then
the differential of `Φ u` at `y`, read in `e` at both ends, maps `L` into itself. -/
theorem le_comap_mfderiv_comp_inverse_of_isSliceChart
    (hΦd : ∀ t, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (Φ t)) (hS : IsInvariant Φ S)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (hslice : IsSliceChart e (L : Set E) S)
    (hL : IsClosed (L : Set E)) (hy : y ∈ S) (hye : y ∈ e.source) {u : ℝ}
    (hue : Φ u y ∈ e.source) :
    L ≤ L.comap ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (Φ u y) ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ u) y ∘L
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y).inverse : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
  intro v hv
  have hinv := isInvertible_mfderiv_chart he hye
  have hw : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y).inverse v ∈
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S y) := by
    rw [hslice.span_mtangentConeAt_eq_comap one_ne_zero he hL hye hy]
    -- `erw`: the vector is typed in the tangent space at `y`, the lemma in the model space.
    exact (Submodule.mem_comap (p := L) (f := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y).toLinearMap)).2
      (by rw [ContinuousLinearMap.coe_coe]; erw [hinv.self_apply_inverse v]; exact hv)
  have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ u) y ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y).inverse v) ∈
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S (Φ u y)) := by
    rw [span_mtangentConeAt_apply hΦd one_ne_zero hS u y]
    exact Submodule.mem_map_of_mem hw
  exact hslice.mfderiv_mem_of_mem_span one_ne_zero he hL hue (hS u hy) h2

/-- **The flow preserves the coorientation of an invariant set read in a slice chart.** Let `Φ` be
a jointly `C¹` flow on a manifold modelled on a finite-dimensional real space `E`, `S` a set
invariant under `Φ`, and `e` a chart of the maximal `C¹` atlas that flattens `S` onto a subspace
`L`. Let `y ∈ S` and `s` be such that `Φ u y` lies in the source of `e` for every `u` between `0`
and `s`. Then the differential of `Φ s` at `y`, read in `e` at both ends, induces on `E ⧸ L` an
endomorphism of positive determinant; it preserves every orientation of `E ⧸ L`
(`Orientation.map_eq_iff_det_pos`). That it maps `L` into itself is
`le_comap_mfderiv_comp_inverse_of_isSliceChart`. -/
theorem det_mapQ_mfderiv_comp_inverse_pos [FiniteDimensional ℝ E]
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (fun p : ℝ × M ↦ Φ p.1 p.2))
    (hS : IsInvariant Φ S) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hslice : IsSliceChart e (L : Set E) S) (hy : y ∈ S) {s : ℝ}
    (hsrc : ∀ u ∈ Set.uIcc 0 s, Φ u y ∈ e.source)
    (hL : L ≤ L.comap ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (Φ s y) ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ s) y ∘L
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y).inverse : E →L[ℝ] E) : E →ₗ[ℝ] E)) :
    0 < LinearMap.det (L.mapQ L _ hL) := by
  have hΦd (t : ℝ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (Φ t) :=
    hΦ.comp (contMDiff_const.prodMk contMDiff_id)
  have hye : y ∈ e.source := by simpa using hsrc 0 Set.left_mem_uIcc
  have hinv := isInvertible_mfderiv_chart he hye
  -- the readings in `e` of the differentials of `Φ u` depend continuously on `u`
  have hc : ContinuousOn (fun u ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (Φ u y) ∘L
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ u) y ∘L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y).inverse :
        E →L[ℝ] E)) (Set.uIcc 0 s) := fun u hu ↦ by
    convert (((hΦ (u, y)).continuousAt_mfderiv_comp_mfderiv_of_mem_maximalAtlas (G := ⇑Φ) he
      (hsrc u hu)).clm_comp continuousAt_const).continuousWithinAt using 1
    exact funext fun u' ↦ (ContinuousLinearMap.comp_assoc _ _ _).symm
  refine isPreconnected_uIcc.det_mapQ_pos hc
    (fun u hu ↦ (isInvertible_mfderiv_chart he (hsrc u hu)).comp
      (((Φ.isLocalDiffeomorphAt hΦd u y).isInvertible_mfderiv one_ne_zero).comp hinv.inverse))
    (fun u hu ↦ le_comap_mfderiv_comp_inverse_of_isSliceChart hΦd hS he hslice
      L.isClosed_of_finiteDimensional hy hye (hsrc u hu)) Set.left_mem_uIcc ?_ Set.right_mem_uIcc
  rw [Φ.map_zero, mfderiv_id]
  ext v
  exact hinv.self_apply_inverse v

/-- **The normal space of a set read in a slice chart.** If a chart `e` of the maximal `C¹` atlas
flattens `S` onto a closed subspace `L` and `y ∈ S` lies in its source, the differential of `e` at
`y` induces a linear equivalence, `[v] ↦ [de_y v]`, from the quotient of the tangent space at `y`
by the span of the tangent cone of `S` at `y` onto `E ⧸ L`. -/
noncomputable def _root_.TauCeti.IsSliceChart.mfderivQuotientEquiv
    (hslice : IsSliceChart e (L : Set E) S) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hL : IsClosed (L : Set E)) (hye : y ∈ e.source) (hy : y ∈ S) :
    (TangentSpace 𝓘(ℝ, E) y ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S y)) ≃ₗ[ℝ] E ⧸ L :=
  (e.isLocalDiffeomorphAt_of_mem_maximalAtlas he hye).mfderivQuotientEquiv
    (D := fun x ↦ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S x) : Submodule ℝ E))
    (D' := fun _ ↦ L) one_ne_zero
    (hslice.span_mtangentConeAt_eq_comap one_ne_zero he hL hye hy)

/-- The equivalence `IsSliceChart.mfderivQuotientEquiv` sends the class of `v` to the class of
`de_y v`. -/
@[simp]
theorem _root_.TauCeti.IsSliceChart.mfderivQuotientEquiv_mk
    (hslice : IsSliceChart e (L : Set E) S) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hL : IsClosed (L : Set E)) (hye : y ∈ e.source) (hy : y ∈ S) (v : TangentSpace 𝓘(ℝ, E) y) :
    hslice.mfderivQuotientEquiv he hL hye hy (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y v) := by
  rw [TauCeti.IsSliceChart.mfderivQuotientEquiv]
  -- Tau Ceti's lemma states the target as a quotient of `TangentSpace 𝓘(ℝ, E) (e y)`, this goal
  -- as one of `E`; the two are the same type by definition, so `rw` fails where `exact` succeeds.
  exact (e.isLocalDiffeomorphAt_of_mem_maximalAtlas he hye).mfderivQuotientEquiv_mk one_ne_zero _ v

/-- The inverse of `IsSliceChart.mfderivQuotientEquiv` sends the class of `v` to the class of
the image of `v` under the inverse of `de_y`. -/
theorem _root_.TauCeti.IsSliceChart.mfderivQuotientEquiv_symm_mk
    (hslice : IsSliceChart e (L : Set E) S) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hL : IsClosed (L : Set E)) (hye : y ∈ e.source) (hy : y ∈ S) (v : E) :
    (hslice.mfderivQuotientEquiv he hL hye hy).symm (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (M := TangentSpace 𝓘(ℝ, E) y)
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y).inverse v) := by
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  rw [TauCeti.IsSliceChart.mfderivQuotientEquiv_mk]
  exact congrArg _ ((isInvertible_mfderiv_chart he hye).self_apply_inverse v).symm

/-- **The flow preserves the coorientation of an invariant set read in a slice chart**, stated
with orientations. Under the hypotheses of `det_mapQ_mfderiv_comp_inverse_pos`, the map that `Φ s`
induces from the normal space of `S` at `y` to the one at `Φ s y`, read in `e` at both ends through
`IsSliceChart.mfderivQuotientEquiv`, carries to itself every orientation of `E ⧸ L` indexed by a
type whose cardinality is the dimension of `E ⧸ L`. The image point is any `z` equal to `Φ s y`, as
in `mfderivQuotientEquiv`. -/
theorem orientation_map_mfderivQuotientEquiv_isSliceChart [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι]
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (fun p : ℝ × M ↦ Φ p.1 p.2))
    (hΦd : ∀ t, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (Φ t)) (hS : IsInvariant Φ S)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (hslice : IsSliceChart e (L : Set E) S)
    (hy : y ∈ S) {s : ℝ} (hsrc : ∀ u ∈ Set.uIcc 0 s, Φ u y ∈ e.source) {z : M} (hz : Φ s y = z)
    (hι : Fintype.card ι = Module.finrank ℝ (E ⧸ L)) (ω : Orientation ℝ (E ⧸ L) ι) :
    ω.map ι ((hslice.mfderivQuotientEquiv he L.isClosed_of_finiteDimensional
        (by simpa using hsrc 0 Set.left_mem_uIcc) hy).symm.trans
      ((mfderivQuotientEquiv S hΦd one_ne_zero hS s hz).trans
        (hslice.mfderivQuotientEquiv he L.isClosed_of_finiteDimensional
          (hz ▸ hsrc s Set.right_mem_uIcc) (hz ▸ hS s hy)))) = ω := by
  subst hz
  have hye : y ∈ e.source := by simpa using hsrc 0 Set.left_mem_uIcc
  have hL := le_comap_mfderiv_comp_inverse_of_isSliceChart hΦd hS he hslice
    L.isClosed_of_finiteDimensional hy hye (hsrc s Set.right_mem_uIcc)
  have hpos := det_mapQ_mfderiv_comp_inverse_pos hΦ hS he hslice hy hsrc hL
  rw [Orientation.map_eq_iff_det_pos _ _ hι]
  refine lt_of_lt_of_eq hpos (congrArg LinearMap.det ?_)
  ext v
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    Submodule.mkQ_apply, Submodule.mapQ_apply, LinearEquiv.trans_apply,
    TauCeti.IsSliceChart.mfderivQuotientEquiv_symm_mk]
  exact ((congrArg (hslice.mfderivQuotientEquiv he L.isClosed_of_finiteDimensional
      (hsrc s Set.right_mem_uIcc) (hS s hy))
    (mfderivQuotientEquiv_mk hΦd one_ne_zero hS s rfl _)).trans
      (hslice.mfderivQuotientEquiv_mk he L.isClosed_of_finiteDimensional
        (hsrc s Set.right_mem_uIcc) (hS s hy) _)).symm

end SliceChart

end Flow

end
