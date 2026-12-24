/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.FiberBundle.Associated.Basic
public import TauCeti.Topology.FiberBundle.MapFiber
public import SymplecticGeometry.Topology.FiberBundle.Pullback

/-!
# Classes of the bundle associated with the fibres of a map

When a principal `G`-bundle is given as the family of fibres `TauCeti.MapFiber proj` of a map
`proj : E → B`, a point of `E` lies in exactly one fibre, but as a term of a fibre it carries the
base point in its type. This file shows that the class `[p, v]` in the total space of the
associated bundle `TauCeti.AssociatedBundle G (MapFiber proj) F` depends only on the point `p` of
`E` and on `v`, not on the fibre in which `p` is read
(`TauCeti.AssociatedBundle.totalSpaceMk_mk_eq_of_coe_eq`).

## Main results

* `TauCeti.AssociatedBundle.totalSpaceMk_mk_eq_of_coe_eq`: classes `[p₁, v]` over `b₁` and
  `[p₂, v]` over `b₂` are the same point of the total space when `p₁` and `p₂` are the same point
  of `E`.

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4.
-/

public section

open Bundle

namespace TauCeti.AssociatedBundle

variable {B E G F : Type*} [TopologicalSpace B] [TopologicalSpace E] [Group G]
  [TopologicalSpace G] {proj : E → B} [∀ b, TopologicalSpace (MapFiber proj b)]
  [FiberBundle G (MapFiber proj)] [∀ b, MulAction Gᵐᵒᵖ (MapFiber proj b)]
  [PrincipalBundle G (MapFiber proj)] [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]

/-- Classes `[p₁, v]` over `b₁` and `[p₂, v]` over `b₂` of the bundle associated with the fibres
of `proj : E → B` are the same point of its total space when `p₁` and `p₂` are the same point
of `E`. -/
theorem totalSpaceMk_mk_eq_of_coe_eq {b₁ b₂ : B} {p₁ : MapFiber proj b₁}
    {p₂ : MapFiber proj b₂} (h : (p₁ : E) = p₂) (v : F) :
    (⟨b₁, mk G p₁ v⟩ : TotalSpace F (AssociatedBundle G (MapFiber proj) F)) =
      ⟨b₂, mk G p₂ v⟩ := by
  obtain ⟨x, rfl⟩ := p₁
  obtain ⟨y, rfl⟩ := p₂
  obtain rfl : x = y := h
  rfl

end TauCeti.AssociatedBundle

end
