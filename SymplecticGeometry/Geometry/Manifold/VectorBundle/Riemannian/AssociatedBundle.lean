/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import SymplecticGeometry.Topology.VectorBundle.Core.Basic
public import TauCeti.Topology.Covering.AssociatedBundle
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Core.Metric

/-!
# The fibre metric of a bundle associated with a covering by isometries

Let `hp : IsQuotientCoveringMap p G` be a quotient covering map and `ρ` a representation of `G`
on a real inner product space `F`. The coordinate changes of the associated bundle
`hp.associatedCore ρ` are values of `ρ`, and each of its fibres is `F` by definition. Here each
fibre is given the norm and the inner product of `F`, with Tau Ceti's
`Topology/VectorBundle/Moebius.lean` as a model, which does this by `inferInstanceAs` for the
Möbius line bundle. The metric space structure is that of `F` with its topology replaced
(`MetricSpace.replaceTopology`) by the fibre topology of the core, as Tau Ceti's
`TauCeti.AssociatedBundle.instNormedAddCommGroup` does for bundles associated with a principal
bundle: the two topologies are equal, but not at instance reducibility, and without the
replacement the fibre bundle instance of the core would not be found for the topology of the
norm. Read in `F` through `VectorBundleCore.fiberEquiv`, a fibre keeps its norm and its inner
product (`IsQuotientCoveringMap.norm_associatedCore_fiberEquiv`,
`IsQuotientCoveringMap.inner_associatedCore_fiberEquiv`). For a representation by isometries,
the charts of the bundle then preserve the norms of the fibres
(`IsQuotientCoveringMap.norm_localTriv_associatedCore_snd`,
`IsQuotientCoveringMap.norm_trivializationAt_associatedCore_snd`).

## Main results

* `IsQuotientCoveringMap.isContMDiffRiemannianBundle_associatedCore`: the bundle associated with
  a representation by isometries is a `C^n` Riemannian bundle with the inner product of `F`, for
  every model of the base and every `n`. It is an application of
  `VectorBundleCore.contMDiff_innerSL_fiberEquiv`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §6.2
  (the flat sphere bundles of its exercises, whose fibre metric this is)
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, volume I, Chapter I, §5.
-/

public section

open Bundle
open scoped Manifold ContDiff InnerProductSpace

namespace IsQuotientCoveringMap

variable {EB HB E X G F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace E] [TopologicalSpace X] [ChartedSpace HB X]
  [Group G] [MulAction G E] {p : E → X} (hp : IsQuotientCoveringMap p G)
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] (ρ : G →* (F →L[ℝ] F)ˣ) {n : ℕ∞ω}

/-- The fibres of the bundle associated with `ρ` carry the norm of the model fibre `F`. The metric
space structure is that of `F` with its topology replaced by the fibre topology of the core, which
is equal to it but not reducibly so; this makes the topology of the norm agree, at instance
reducibility, with the one that `VectorBundleCore.fiberBundle` uses. -/
noncomputable instance (x : X) : NormedAddCommGroup ((hp.associatedCore ρ).Fiber x) where
  toNorm := inferInstanceAs (Norm F)
  toAddCommGroup := (hp.associatedCore ρ).addCommGroupFiber x
  toMetricSpace :=
    (inferInstanceAs (MetricSpace F) : MetricSpace ((hp.associatedCore ρ).Fiber x)).replaceTopology
      rfl
  dist_eq := dist_eq_norm_neg_add (E := F)

/-- The fibres of the bundle associated with `ρ` carry the inner product of the model fibre
`F`. -/
noncomputable instance (x : X) : InnerProductSpace ℝ ((hp.associatedCore ρ).Fiber x) :=
  inferInstanceAs (InnerProductSpace ℝ F)

/-- Read in `F` through `VectorBundleCore.fiberEquiv`, a vector of a fibre of the bundle
associated with `ρ` has the same norm. -/
@[simp]
theorem norm_associatedCore_fiberEquiv {x : X} (v : (hp.associatedCore ρ).Fiber x) :
    ‖(hp.associatedCore ρ).fiberEquiv x v‖ = ‖v‖ := by
  rw [VectorBundleCore.fiberEquiv_def]
  rfl

/-- Read in `F` through `VectorBundleCore.fiberEquiv`, two vectors of a fibre of the bundle
associated with `ρ` have the same inner product. -/
@[simp]
theorem inner_associatedCore_fiberEquiv {x : X} (v w : (hp.associatedCore ρ).Fiber x) :
    ⟪(hp.associatedCore ρ).fiberEquiv x v, (hp.associatedCore ρ).fiberEquiv x w⟫_ℝ = ⟪v, w⟫_ℝ := by
  rw [VectorBundleCore.fiberEquiv_def]
  rfl

/-- If the values of `ρ` preserve the norm of `F`, the chart `localTriv e` of the bundle
associated with `ρ` preserves the norms of the fibres: the fibre component of the image of `q` has
the norm of `q.snd`. -/
theorem norm_localTriv_associatedCore_snd (hρ : ∀ g v, ‖(ρ g : F →L[ℝ] F) v‖ = ‖v‖) (e : E)
    (q : TotalSpace F (hp.associatedCore ρ).Fiber) :
    ‖((hp.associatedCore ρ).localTriv e q).2‖ = ‖q.snd‖ := by
  have h := hp.norm_associatedCore_fiberEquiv ρ q.snd
  rw [VectorBundleCore.fiberEquiv_def] at h
  rw [VectorBundleCore.localTriv_apply, associatedCore_coordChange]
  -- `localTriv_apply` reads `q.snd` in `F`, as the identity `fiberEquiv` does.
  exact (hρ _ _).trans h

/-- If the values of `ρ` preserve the norm of `F`, the trivialization `trivializationAt F _ x` of
the bundle associated with `ρ` preserves the norms of the fibres. -/
theorem norm_trivializationAt_associatedCore_snd (hρ : ∀ g v, ‖(ρ g : F →L[ℝ] F) v‖ = ‖v‖)
    (x : X) (q : TotalSpace F (hp.associatedCore ρ).Fiber) :
    ‖(trivializationAt F (hp.associatedCore ρ).Fiber x q).2‖ = ‖q.snd‖ := by
  rw [VectorBundleCore.trivializationAt]
  exact hp.norm_localTriv_associatedCore_snd ρ hρ _ q

/-- If the values of `ρ` preserve the norm of `F`, then the inner products of `F` on the fibres
of the associated bundle vary smoothly: it is a `C^n` Riemannian bundle, for every model of the
base and every `n`. -/
theorem isContMDiffRiemannianBundle_associatedCore
    (hρ : ∀ g v, ‖(ρ g : F →L[ℝ] F) v‖ = ‖v‖) :
    IsContMDiffRiemannianBundle IB n F (hp.associatedCore ρ).Fiber where
  exists_contMDiff := ⟨_, (hp.associatedCore ρ).contMDiff_innerSL_fiberEquiv
    (fun _ _ _ _ _ v ↦ by rw [associatedCore_coordChange]; exact hρ _ v),
    fun _ v w ↦ (hp.inner_associatedCore_fiberEquiv ρ v w).symm⟩

end IsQuotientCoveringMap
