/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.FiberBundle.Principal.LocalSection
public import TauCeti.Topology.FiberBundle.Associated.Basic
public import SymplecticGeometry.Topology.FiberBundle.Pullback
import TauCeti.Topology.FiberBundle.Associated.FiberInclusion

/-!
# The preferred trivializations of an associated bundle on the preferred local section

Let `P` be a principal `G`-bundle and `F` a space with a continuous action of `G`. For points `b'`
and `b` of the base, with `b` in the base set of the preferred trivialization of `P` at `b'`, let
`σ b = TauCeti.PrincipalBundle.localSection G P b' b` be the value at `b` of the preferred local
section of `P` at `b'`, the point of `P b` with coordinate `1` in that trivialization. This file
shows that the preferred trivialization of `P ×_G F` at `b'` gives the class `[σ b, v]` the
coordinate `v`, so that its inverse sends `v` to `[σ b, v]`, and every point over `b` is the class
of `σ b` and its coordinate. These follow from Tau Ceti's
`TauCeti.AssociatedBundle.trivializationAt_mk_symm_one_snd`, which gives the coordinate, and, for
the inverse,
`TauCeti.AssociatedBundle.trivializationAt_symm_eq_fiberInclusion`, which states it on total
spaces; `TauCeti.AssociatedBundle.trivializationAt_symm_eq_mk` is its form in the fibre over `b`.

## Main results

* `TauCeti.AssociatedBundle.trivializationAt_mk_localSection`,
  `TauCeti.AssociatedBundle.trivializationAt_symm_eq_mk`: the preferred trivialization of
  `P ×_G F` at `b'` and its inverse identify `[σ b, v]` with `v`.
* `TauCeti.AssociatedBundle.mk_localSection_trivializationAt`,
  `TauCeti.AssociatedBundle.eventually_eq_mk_localSection_trivializationAt`: a point, and a section
  near the point where `σ` is centred, is the class of `σ` and its coordinate in the preferred
  trivialization there.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, volume I, Chapter I, §5
  (associated bundles).
-/

public section

noncomputable section

open Bundle TauCeti.PrincipalBundle
open scoped Topology

namespace TauCeti.AssociatedBundle

variable {B G F : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] [∀ b, Nonempty (P b)]

/-- In the preferred trivialization of `P ×_G F` at `b'`, the class `[σ b, v]` has coordinate `v`,
where `σ = localSection G P b'` is the preferred local section of `P` at `b'`. -/
theorem trivializationAt_mk_localSection {b' b : B}
    (hb : b ∈ (trivializationAt G P b').baseSet) (v : F) :
    trivializationAt F (AssociatedBundle G P F) b' ⟨b, mk G (localSection G P b' b) v⟩ =
      (b, v) := by
  refine Prod.ext ((trivializationAt F (AssociatedBundle G P F) b').coe_fst' ?_) ?_
  · rwa [baseSet_trivializationAt]
  · rw [localSection_def]
    exact trivializationAt_mk_symm_one_snd hb v

/-- The inverse of the preferred trivialization of `P ×_G F` at `b'` sends `v` over `b` to the
class `[σ b, v]`, where `σ = localSection G P b'` is the preferred local section of `P` at
`b'`. -/
theorem trivializationAt_symm_eq_mk [Nonempty F] {b' b : B}
    (hb : b ∈ (trivializationAt G P b').baseSet) (v : F) :
    (trivializationAt F (AssociatedBundle G P F) b').symm b v =
      mk G (localSection G P b' b) v := by
  have hb' : b ∈ (trivializationAt F (AssociatedBundle G P F) b').baseSet := by
    rwa [baseSet_trivializationAt]
  have h := (trivializationAt F (AssociatedBundle G P F) b').mk_symm hb' v
  rw [trivializationAt_symm_eq_fiberInclusion hb, ← mk_localSection hb, fiberInclusion_apply] at h
  exact TotalSpace.mk_inj.1 h

/-- A point `v` over `b` is the class `[σ b, w]` of its coordinate `w` in the preferred
trivialization of `P ×_G F` at `b'`, where `σ = localSection G P b'` is the preferred local
section of `P` at `b'`. -/
theorem mk_localSection_trivializationAt [Nonempty F] {b' b : B}
    (hb : b ∈ (trivializationAt G P b').baseSet) (v : AssociatedBundle G P F b) :
    mk G (localSection G P b' b) (trivializationAt F (AssociatedBundle G P F) b' ⟨b, v⟩).2 = v := by
  rw [← trivializationAt_symm_eq_mk hb, Trivialization.symm_apply_apply_mk]
  rwa [baseSet_trivializationAt]

/-- Near `b`, a section `s` of `P ×_G F` reads `[σ, f]`, where `σ = localSection G P b` is the
preferred local section of `P` at `b` and `f` is the coordinate of `s` in the preferred
trivialization of `P ×_G F` at `b`. -/
theorem eventually_eq_mk_localSection_trivializationAt [Nonempty F]
    (s : Π b, AssociatedBundle G P F b) (b : B) :
    ∀ᶠ y in 𝓝 b, s y = mk G (localSection G P b y)
      (trivializationAt F (AssociatedBundle G P F) b ⟨y, s y⟩).2 := by
  filter_upwards [FiberBundle.eventually_mem_baseSet_trivializationAt G P b] with y hy
  exact (mk_localSection_trivializationAt hy (s y)).symm

end TauCeti.AssociatedBundle

end
