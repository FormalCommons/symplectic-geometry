/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.Topology.Homeomorph.Closure

/-!
# Continuous injections of a corner cube times a compact set

Gluing broken trajectories through `k` critical points gives a family of trajectories
parametrized by `[b, a] ^ k × T`, where coordinate `j` is the gluing parameter at the `j`-th
critical point, equal to `b` exactly for the trajectories broken there, and `T` is a compact set
of further parameters. This file proves the topological part of the statement that such a family
is a chart near the broken trajectories: a continuous injection `F` of `[b, a] ^ ι × T`, for
`b < a` and a compact closed set `T`, with values in a Hausdorff space, is a homeomorphism onto
the closure of the image of `(b, a] ^ ι × T`, the part where no coordinate is at a face.

## Main results

* `SymplecticGeometry.closure_univ_pi_Ioc_prod`: the closure of `(b, a] ^ ι × T` is
  `[b, a] ^ ι × T` when `T` is closed.
* `SymplecticGeometry.exists_homeomorph_closure_image_univ_pi_Ioc_prod`: a continuous injection
  of `[b, a] ^ ι × T` is a homeomorphism onto the closure of the image of `(b, a] ^ ι × T`.

The second is the topological form, for any number of gluing parameters, of the conclusion of
Tau Ceti's `TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs_corner`
(`TauCeti/Analysis/Calculus/Morse/Gluing/Corner.lean`). Its proof is not that of Tau Ceti's
theorem, which gives the inverse from the strict derivative of an explicit passage map: here the
inverse comes from compactness, through Tau Ceti's
`Continuous.exists_homeomorph_closure_of_injective`.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Set

namespace SymplecticGeometry

variable {ι α X Y : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
  [DenselyOrdered α] [TopologicalSpace X] [TopologicalSpace Y] {a b : α} {T : Set X}

/-- For `b < a` and a closed set `T`, the closure of `(b, a] ^ ι × T` is `[b, a] ^ ι × T`. -/
theorem closure_univ_pi_Ioc_prod (hab : b < a) (hT : IsClosed T) :
    closure ((univ.pi fun _ : ι ↦ Ioc b a) ×ˢ T) = (univ.pi fun _ : ι ↦ Icc b a) ×ˢ T := by
  rw [closure_prod_eq, closure_pi_set, closure_Ioc hab.ne, hT.closure_eq]

/-- **A continuous injection of a corner cube times a compact set.** Let `b < a`, let `T` be a
compact closed set, and let `F` be continuous and injective on `[b, a] ^ ι × T`, with values in
a Hausdorff space. Then `F` is a homeomorphism `e` from `[b, a] ^ ι × T` onto the closure of the
image of `(b, a] ^ ι × T`. -/
theorem exists_homeomorph_closure_image_univ_pi_Ioc_prod [CompactIccSpace α] [T2Space Y]
    (hab : b < a) (hT : IsCompact T) (hTc : IsClosed T) {F : (ι → α) × X → Y}
    (hFc : ContinuousOn F ((univ.pi fun _ ↦ Icc b a) ×ˢ T))
    (hFi : InjOn F ((univ.pi fun _ ↦ Icc b a) ×ˢ T)) :
    ∃ e : ((univ.pi fun _ ↦ Icc b a) ×ˢ T : Set ((ι → α) × X)) ≃ₜ
        closure (F '' ((univ.pi fun _ ↦ Ioc b a) ×ˢ T)),
      ∀ q, (e q : Y) = F q := by
  have hcl := closure_univ_pi_Ioc_prod (ι := ι) hab hTc
  have : CompactSpace ((univ.pi fun _ ↦ Icc b a) ×ˢ T : Set ((ι → α) × X)) :=
    isCompact_iff_compactSpace.1 ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod hT)
  refine Continuous.exists_homeomorph_closure_of_injective hFc.domRestrict hFi.injective
    (fun q ↦ (hcl ▸ hFc).image_closure
      ⟨q, hcl.symm ▸ q.property, (domRestrict_apply _ _ _).symm⟩) ?_
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨⟨q, hcl ▸ subset_closure hq⟩, domRestrict_apply _ _ _⟩

end SymplecticGeometry

end
