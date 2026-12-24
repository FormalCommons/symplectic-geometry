/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
import TauCeti.Topology.PathComponent
import TauCeti.Topology.Homotopy.Homotopic.With

/-!
# Path components of a mapping space that contain a constant map

For spaces `Y` and `X`, a path component `c` of the mapping space `C(Y, X)` *contains a constant
map* when `c` is the class of `ContinuousMap.const Y x` for some point `x` of `X`. For
`Y = AddCircle T` the path components of `C(Y, X)` are the free homotopy classes of loops in `X`,
and the predicate picks the classes of constant loops.

When `C(Y, X)` has path components equal to homotopy classes, which holds under
`LocallyCompactPair Y X` by Tau Ceti's `ContinuousMap.homotopic_iff_joined`, the class of `f`
contains a constant map exactly when `f` is null-homotopic in the sense of Mathlib's
`ContinuousMap.Nullhomotopic`. On a path-connected `X` all constant maps lie in one path component,
so exactly one class contains a constant map.

## Main definitions

* `ZerothHomotopy.ContainsConst c`: the path component `c` of `C(Y, X)` contains a constant map.

## Main results

* `ZerothHomotopy.containsConst_mk_iff`: the class of `f` contains a constant map exactly when `f`
  is null-homotopic.
* `ZerothHomotopy.mk_const_eq_mk_const_iff`: for a nonempty `Y`, the constant maps at `x` and `y`
  lie in one path component of `C(Y, X)` exactly when `x` and `y` are joined by a path in `X`.
* `ZerothHomotopy.ContainsConst.eq`, `ZerothHomotopy.containsConst_iff_eq_mk_const`,
  `ZerothHomotopy.existsUnique_containsConst`: on a path-connected space, the classes of the
  constant maps are one class, and it is the only one that contains a constant map.
-/

public section

namespace ZerothHomotopy

open ContinuousMap

variable {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]

/-- A path component `c` of the mapping space `C(Y, X)` **contains a constant map**: `c` is the
class of the constant map at some point of `X`. For `Y = AddCircle T`, a free homotopy class of
loops in `X` that contains a constant loop. -/
def ContainsConst (c : ZerothHomotopy C(Y, X)) : Prop :=
  ∃ x : X, mk (const Y x) = c

theorem containsConst_iff {c : ZerothHomotopy C(Y, X)} :
    c.ContainsConst ↔ ∃ x : X, mk (const Y x) = c :=
  Iff.rfl

/-- The class of a constant map contains a constant map. -/
@[simp]
theorem containsConst_mk_const (x : X) : (mk (const Y x)).ContainsConst :=
  ⟨x, rfl⟩

/-- **The class of a map contains a constant map exactly when the map is null-homotopic**, for
`LocallyCompactPair Y X` (for instance, for a locally compact `Y`). -/
theorem containsConst_mk_iff [LocallyCompactPair Y X] {f : C(Y, X)} :
    (mk f).ContainsConst ↔ f.Nullhomotopic := by
  simp only [containsConst_iff, mk_eq_mk_iff, ← homotopic_iff_joined, Nullhomotopic]
  exact exists_congr fun _ ↦ ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- For a nonempty `Y`, the constant maps at `x` and `y` lie in one path component of `C(Y, X)`
exactly when `x` and `y` are joined by a path in `X`. -/
theorem mk_const_eq_mk_const_iff [Nonempty Y] {x y : X} :
    mk (const Y x) = mk (const Y y) ↔ Joined x y := by
  rw [mk_eq_mk_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h.map continuous_const'⟩
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  simpa using h.map (continuous_eval_const y₀)

/-- **On a path-connected space, the constant maps form one class**: two path components of
`C(Y, X)` that contain a constant map are equal. -/
theorem ContainsConst.eq [PathConnectedSpace X] {c c' : ZerothHomotopy C(Y, X)}
    (hc : c.ContainsConst) (hc' : c'.ContainsConst) : c = c' := by
  obtain ⟨x, rfl⟩ := hc
  obtain ⟨x', rfl⟩ := hc'
  exact mk_eq_mk_iff.2 ((PathConnectedSpace.joined x x').map continuous_const')

/-- On a path-connected space, a path component of `C(Y, X)` contains a constant map exactly
when it is the class of the constant map at any given point. -/
theorem containsConst_iff_eq_mk_const [PathConnectedSpace X] (x : X)
    {c : ZerothHomotopy C(Y, X)} : c.ContainsConst ↔ c = mk (const Y x) :=
  ⟨fun hc ↦ hc.eq (containsConst_mk_const x), fun hc ↦ hc ▸ containsConst_mk_const x⟩

/-- **On a path-connected space, exactly one path component of `C(Y, X)` contains a constant
map.** -/
theorem existsUnique_containsConst [PathConnectedSpace X] :
    ∃! c : ZerothHomotopy C(Y, X), c.ContainsConst :=
  let x : X := PathConnectedSpace.nonempty.some
  ⟨_, containsConst_mk_const x, fun _ hc ↦ hc.eq (containsConst_mk_const x)⟩

end ZerothHomotopy

end
