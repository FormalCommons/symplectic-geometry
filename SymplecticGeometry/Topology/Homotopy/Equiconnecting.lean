/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.MetricSpace.Defs
public import TauCeti.Topology.Homotopy.LocallyEquiconnected.Basic
import Mathlib.Topology.Order.Compact

/-!
# Close maps into a locally equiconnected space are homotopic

Let `l` be an equiconnecting map of `X` on the neighbourhood `W` of the diagonal, in the sense of
Tau Ceti's `TauCeti.IsEquiconnecting`. If two continuous maps `f g : Y → X` are `W`-close, that
is `(f y, g y) ∈ W` for every `y`, then `(t, y) ↦ l (f y, g y) t` is a homotopy from `f` to `g`.
Since `l (x, x)` is the constant path, it fixes every point where `f` and `g` agree.

On a compact space, closeness in the sense of `W` follows from closeness in any metric read
through a continuous injective map `e : X → F`: the distance `dist (e a) (e b)` has a positive
minimum on the compact set of pairs outside `W`. So a compact locally equiconnected space has an
`ε > 0` such that maps `f g` with `dist (e (f y)) (e (g y)) < ε` for every `y` are homotopic
relative to the set where they agree. By Tau Ceti's `Manifold.locallyEquiconnectedSpace`, this
applies to every compact Hausdorff boundaryless smooth manifold.

The homotopy is the one of Tau Ceti's private `TauCeti.Floer.equiconnectingHomotopy` (in
`TauCeti/Geometry/Symplectic/Floer/Cap/CloseHomotopy.lean`), there for free homotopies of loops,
here for any two close maps.

## Main results

* `TauCeti.IsEquiconnecting.homotopyRel`: the homotopy along the connecting paths between two
  `W`-close maps, relative to the set where they agree.
* `TauCeti.LocallyEquiconnectedSpace.exists_homotopicRel`: a locally equiconnected space has an
  open neighbourhood `W` of the diagonal such that `W`-close maps are homotopic relative to the
  set where they agree.
* `IsOpen.exists_pos_forall_dist_lt_imp_mem`: on a compact space, every open neighbourhood of the
  diagonal contains the pairs whose images under a continuous injective map into a metric space
  are `ε`-close, for some `ε > 0`.
* `TauCeti.LocallyEquiconnectedSpace.exists_pos_homotopicRel_of_dist_lt`: the same with an `ε` in
  place of `W`, on a compact locally equiconnected space.

## References

* R. H. Fox, *On fibre spaces. II*, Bull. Amer. Math. Soc. 49 (1943), 733–735.
* J. Dugundji, *Locally equiconnected spaces and absolute neighborhood retracts*, Fund. Math. 57
  (1965), 187–193.
-/

public section

universe u

open Set Function unitInterval

variable {X F : Type*} [TopologicalSpace X]

/-- On a compact space `X`, every open neighbourhood `W` of the diagonal of `X × X` contains, for
some `ε > 0`, every pair `(a, b)` whose images under a continuous injective map `e` into a metric
space are at distance less than `ε`. -/
theorem IsOpen.exists_pos_forall_dist_lt_imp_mem [CompactSpace X] [MetricSpace F] {W : Set (X × X)}
    (hW : IsOpen W) (hdiag : diagonal X ⊆ W) {e : X → F} (he : Continuous e) (he' : Injective e) :
    ∃ ε > 0, ∀ a b, dist (e a) (e b) < ε → (a, b) ∈ W := by
  rcases (Wᶜ).eq_empty_or_nonempty with hK | hK
  · exact ⟨1, one_pos, fun a b _ ↦ by simpa using congrArg ((a, b) ∈ ·) hK⟩
  have hd : Continuous fun p : X × X ↦ dist (e p.1) (e p.2) := by fun_prop
  obtain ⟨p, hpK, hp⟩ := hW.isClosed_compl.isCompact.exists_isMinOn hK hd.continuousOn
  have hpos : 0 < dist (e p.1) (e p.2) :=
    dist_pos.2 fun h ↦ hpK (hdiag (he' h))
  refine ⟨_, hpos, fun a b hab ↦ ?_⟩
  by_contra hmem
  exact (hp hmem).not_gt hab

namespace TauCeti

variable {Y : Type*} [TopologicalSpace Y]

namespace IsEquiconnecting

variable {W : Set (X × X)} {l : X × X → I → X}

/-- The homotopy `(t, y) ↦ l (f y, g y) t` from `f` to `g` along the connecting paths of an
equiconnecting map `l` defined at every pair `(f y, g y)`. It is relative to the set where `f` and
`g` agree, since the connecting path from a point to itself is constant. -/
def homotopyRel (h : IsEquiconnecting W l) (f g : C(Y, X)) (hfg : ∀ y, (f y, g y) ∈ W) :
    f.HomotopyRel g {y | f y = g y} where
  toFun p := l (f p.2, g p.2) p.1
  continuous_toFun := h.continuous_comp (by fun_prop) (by fun_prop) (by fun_prop) fun p ↦ hfg p.2
  map_zero_left y := h.apply_zero _ (hfg y)
  map_one_left y := h.apply_one _ (hfg y)
  -- membership in `{y | f y = g y}` is the equation itself
  prop' t y (hy : f y = g y) := by simp [hy, h.apply_self]

/-- The homotopy `h.homotopyRel f g hfg` takes the value `l (f y, g y) t` at `(t, y)`. -/
@[simp]
theorem homotopyRel_apply (h : IsEquiconnecting W l) (f g : C(Y, X)) (hfg : ∀ y, (f y, g y) ∈ W)
    (p : I × Y) : h.homotopyRel f g hfg p = l (f p.2, g p.2) p.1 :=
  (rfl)

/-- Two maps whose pairs of values lie in the domain `W` of an equiconnecting map are homotopic
relative to the set where they agree. -/
theorem homotopicRel (h : IsEquiconnecting W l) {f g : C(Y, X)} (hfg : ∀ y, (f y, g y) ∈ W) :
    f.HomotopicRel g {y | f y = g y} :=
  ⟨h.homotopyRel f g hfg⟩

end IsEquiconnecting

namespace LocallyEquiconnectedSpace

variable [LocallyEquiconnectedSpace X]

/-- **Close maps are homotopic.** A locally equiconnected space `X` has an open neighbourhood `W`
of the diagonal of `X × X` such that any two continuous maps `f g : Y → X` with `(f y, g y) ∈ W`
for every `y` are homotopic relative to the set where they agree. -/
theorem exists_homotopicRel :
    ∃ W : Set (X × X), IsOpen W ∧ diagonal X ⊆ W ∧ ∀ {Y : Type u} [TopologicalSpace Y]
      (f g : C(Y, X)), (∀ y, (f y, g y) ∈ W) → f.HomotopicRel g {y | f y = g y} := by
  obtain ⟨W, l, h⟩ := exists_isEquiconnecting (X := X)
  exact ⟨W, h.isOpen, h.diagonal_subset, fun _ _ ↦ h.homotopicRel⟩

/-- **Uniformly close maps into a compact locally equiconnected space are homotopic.** For a
continuous injective map `e` of a compact locally equiconnected space `X` into a metric space,
there is `ε > 0` such that any two continuous maps `f g : Y → X` with
`dist (e (f y)) (e (g y)) < ε` for every `y` are homotopic relative to the set where they agree.

Compact Hausdorff boundaryless smooth manifolds are locally equiconnected by Tau Ceti's
`Manifold.locallyEquiconnectedSpace`. -/
theorem exists_pos_homotopicRel_of_dist_lt [CompactSpace X] [MetricSpace F] {e : X → F}
    (he : Continuous e) (he' : Injective e) :
    ∃ ε > 0, ∀ {Y : Type u} [TopologicalSpace Y] (f g : C(Y, X)),
      (∀ y, dist (e (f y)) (e (g y)) < ε) → f.HomotopicRel g {y | f y = g y} := by
  obtain ⟨W, hW, hdiag, hclose⟩ := exists_homotopicRel (X := X)
  obtain ⟨ε, hε, hεW⟩ := hW.exists_pos_forall_dist_lt_imp_mem hdiag he he'
  exact ⟨ε, hε, fun f g hfg ↦ hclose f g fun y ↦ hεW _ _ (hfg y)⟩

end LocallyEquiconnectedSpace

end TauCeti

end
