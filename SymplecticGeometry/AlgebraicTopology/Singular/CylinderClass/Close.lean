/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Basic
public import SymplecticGeometry.Topology.Homotopy.Equiconnecting
import SymplecticGeometry.Topology.UniformSpace.Compact
import TauCeti.Topology.Homotopy.Homotopic.Rel

/-!
# Close cylinders have one class

Two cylinders `w w'` from a loop `x` to a loop `y` agree on the ends `{0, 1} × AddCircle 1`. If
their values are close, in the sense of an equiconnecting map `l` of `X` (Tau Ceti's
`TauCeti.IsEquiconnecting`) defined at every pair `(w p, w' p)`, then the homotopy
`TauCeti.IsEquiconnecting.homotopyRel` along the connecting paths fixes the points where they
agree, so the ends in particular: the cylinders are homotopic relative to their ends, and have
one class by `SymplecticGeometry.CylinderClass.mk_eq_mk_of_homotopic`.

In a compact locally equiconnected space, such as a compact Hausdorff boundaryless smooth
manifold (Tau Ceti's `Manifold.locallyEquiconnectedSpace`), closeness can be measured by the
distance read through a continuous injective map `e` into a metric space: there is `ε > 0` such
that cylinders whose values are `ε`-close have one class, and so have cylinders that agree on
some set, such as a neighbourhood of the ends, and are `ε`-close off it.

## Main results

* `SymplecticGeometry.CylinderClass.mk_eq_mk_of_isEquiconnecting`: cylinders whose pairs of
  values lie in the domain of an equiconnecting map have one class.
* `SymplecticGeometry.CylinderClass.exists_pos_mk_eq_mk_of_dist_lt`: in a compact locally
  equiconnected space, `ε`-close cylinders have one class.
* `SymplecticGeometry.CylinderClass.exists_pos_mk_eq_mk_of_eqOn_of_dist_lt`: the same for
  cylinders that agree on a set and are `ε`-close off it.
-/

public section

open Set Function unitInterval

namespace SymplecticGeometry

namespace CylinderClass

variable {X : Type} [TopologicalSpace X] {x y : C(AddCircle (1 : ℝ), X)}

/-- Two cylinders from `x` to `y` whose pairs of values `(w p, w' p)` all lie in the domain `W` of
an equiconnecting map have one class: the connecting paths give a homotopy between them that is
fixed on their common ends. -/
theorem mk_eq_mk_of_isEquiconnecting {W : Set (X × X)} {l : X × X → I → X}
    (h : TauCeti.IsEquiconnecting W l) {w w' : ContinuousMap.Homotopy x y}
    (hww' : ∀ p, (w p, w' p) ∈ W) : mk w = mk w' := by
  refine mk_eq_mk_of_homotopic <| ContinuousMap.Homotopy.homotopic_def.2 <|
    (h.homotopicRel hww').mono ?_
  rintro ⟨t, z⟩ ⟨ht, -⟩
  rcases ht with rfl | rfl <;> simp

variable [CompactSpace X] [TauCeti.LocallyEquiconnectedSpace X] {F : Type*} [MetricSpace F]
  {e : X → F}

/-- **Close cylinders have one class.** For a continuous injective map `e` of a compact locally
equiconnected space `X` into a metric space, there is `ε > 0` such that any two cylinders `w w'`
from a loop `x` to a loop `y` with `dist (e (w p)) (e (w' p)) < ε` for every `p` have one class.

Compact Hausdorff boundaryless smooth manifolds are locally equiconnected by Tau Ceti's
`Manifold.locallyEquiconnectedSpace`. -/
theorem exists_pos_mk_eq_mk_of_dist_lt (he : Continuous e) (he' : Injective e) :
    ∃ ε > 0, ∀ {x y : C(AddCircle (1 : ℝ), X)} (w w' : ContinuousMap.Homotopy x y),
      (∀ p, dist (e (w p)) (e (w' p)) < ε) → mk w = mk w' := by
  obtain ⟨W, l, h⟩ := TauCeti.LocallyEquiconnectedSpace.exists_isEquiconnecting (X := X)
  obtain ⟨ε, hε, hεW⟩ := exists_pos_forall_dist_lt_imp_mem_of_mem_nhdsSet
    (h.isOpen.mem_nhdsSet.2 h.diagonal_subset) he he'
  exact ⟨ε, hε, fun w w' hww' ↦ mk_eq_mk_of_isEquiconnecting h fun p ↦ hεW _ _ (hww' p)⟩

/-- **Cylinders that agree on a set and are close off it have one class.** For a continuous
injective map `e` of a compact locally equiconnected space `X` into a metric space, there is
`ε > 0` such that any two cylinders `w w'` from a loop `x` to a loop `y` that agree on a set `S`,
such as a neighbourhood of the ends, and satisfy `dist (e (w p)) (e (w' p)) < ε` off `S`, have one
class. -/
theorem exists_pos_mk_eq_mk_of_eqOn_of_dist_lt (he : Continuous e) (he' : Injective e) :
    ∃ ε > 0, ∀ {x y : C(AddCircle (1 : ℝ), X)} (w w' : ContinuousMap.Homotopy x y)
      (S : Set (I × AddCircle (1 : ℝ))), EqOn w w' S →
      (∀ p ∉ S, dist (e (w p)) (e (w' p)) < ε) → mk w = mk w' := by
  obtain ⟨ε, hε, hclose⟩ := exists_pos_mk_eq_mk_of_dist_lt he he'
  refine ⟨ε, hε, fun w w' S hS hoff ↦ hclose w w' fun p ↦ ?_⟩
  by_cases hp : p ∈ S
  · simpa [hS hp] using hε
  · exact hoff p hp

end CylinderClass

end SymplecticGeometry

end
