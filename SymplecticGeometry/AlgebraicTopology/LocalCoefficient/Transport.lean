/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Subpath
public import TauCeti.AlgebraicTopology.LocalCoefficient
public import TauCeti.Topology.Homotopy.Path
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Transport in a local coefficient system along paths

Lemmas on transport in a local coefficient system `L` on a space `Y` (Tau Ceti's
`TauCeti.LocalCoefficientSystem` and `TauCeti.LocalCoefficientSystem.transport`) that use
paths but nothing else of the topology of `Y`.

* `TauCeti.LocalCoefficientSystem.transport_subpath_eq_of_eventually`: if, near each time `t₀`,
  transport along the part of a path `δ` between `t₀` and `t` relates the vectors `f t₀` and
  `f t`, then transport along the part of `δ` from `0` to `t` sends `f 0` to `f t`. The set of
  times at which this holds is open and closed in the unit interval, and contains `0`.
* `TauCeti.LocalCoefficientSystem.transport_mk_transport_refl_cast`: transport along two paths
  with the same values, whose ends are written differently, agree up to the moves along constant
  classes between the ends.
* `TauCeti.LocalCoefficientSystem.pullback_obj_map_mk_apply`: the class of a path acts on the
  pullback of `L` along a map `f` by transport in `L` along the image of the path.
* `TauCeti.LocalCoefficientSystem.transport_mk_eq_of_isPathHomotopyTrivial` and
  `TauCeti.LocalCoefficientSystem.transport_mk_eq_refl_of_isPathHomotopyTrivial`: in a set in
  which paths with the same ends are homotopic in `Y` (Tau Ceti's `IsPathHomotopyTrivial`),
  transport along a path in the set depends only on its ends, and is the identity along a loop.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.H, for local coefficient
  systems.
-/

public section

open Topology
open scoped unitInterval

universe u v w w'

namespace TauCeti.LocalCoefficientSystem

variable {k : Type u} [Ring k] {Y : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, w} k Y)

/-- **Flatness along a path is local in time.** Let `f t` be a vector in the fibre of `L` over
`δ t` for each time `t`. If near each time `t₀` transport along the subpath of `δ` from `t₀` to
`t` sends `f t₀` to `f t`, then transport along the subpath from `0` to `t` sends `f 0` to `f t`,
for every `t`. -/
theorem transport_subpath_eq_of_eventually {a b : Y} (δ : Path a b)
    (f : ∀ t : I, L.obj (FundamentalGroupoid.mk (δ t)))
    (h : ∀ t₀, ∀ᶠ t in 𝓝 t₀,
      transport L (Path.Homotopic.Quotient.mk (δ.subpath t₀ t)) (f t₀) = f t) (t : I) :
    transport L (Path.Homotopic.Quotient.mk (δ.subpath 0 t)) (f 0) = f t := by
  -- Near each time `t₀`, the equation holds at a time exactly when it holds at `t₀`.
  have hP : IsLocallyConstant fun t ↦
      transport L (Path.Homotopic.Quotient.mk (δ.subpath 0 t)) (f 0) = f t := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun t₀ ↦ ?_
    filter_upwards [h t₀] with t ht
    simp only [← Path.Homotopic.mk_subpath_trans_mk_subpath δ 0 t₀ t, transport_trans,
      LinearEquiv.trans_apply, ← ht]
    exact propext (transport L _).injective.eq_iff
  refine (hP.apply_eq_of_preconnectedSpace 0 t).mp ?_
  rw [Path.subpath_self]
  simp

/-- **Transport along pointwise equal paths.** Let `P` and `Q` be paths with the same values,
whose ends are equal points, `a = a'` and `b = b'`. Moving a vector from `a` to `a'` along the
constant class and then transporting it along `Q` is transporting it along `P` and then moving
it from `b` to `b'`. -/
theorem transport_mk_transport_refl_cast {a b a' b' : Y} (P : Path a b) (Q : Path a' b')
    (ha : a = a') (hb : b = b') (hPQ : ∀ t, P t = Q t) (m : L.obj (FundamentalGroupoid.mk a)) :
    transport L (Path.Homotopic.Quotient.mk Q)
        (transport L ((Path.Homotopic.Quotient.refl a).cast rfl ha.symm) m) =
      transport L ((Path.Homotopic.Quotient.refl b).cast rfl hb.symm)
        (transport L (Path.Homotopic.Quotient.mk P) m) := by
  subst ha hb
  obtain rfl : P = Q := Path.ext (funext hPQ)
  simp

/-- The action of the class of a path `γ` on the pullback of `L` along a continuous map `f` is
transport in `L` along the image path `f ∘ γ`. -/
theorem pullback_obj_map_mk_apply {X : TopCat.{w'}} (f : C(X, Y)) {x y : X} (γ : Path x y)
    (a : L.obj (FundamentalGroupoid.mk (f x))) :
    ((pullback f).obj L).map (Path.Homotopic.Quotient.mk γ) a =
      transport L (Path.Homotopic.Quotient.mk (γ.map f.continuous)) a := by
  have h := transport_apply ((pullback f).obj L) (Path.Homotopic.Quotient.mk γ) a
  rw [pullback_transport] at h
  -- The image of the class of `γ` under `f` is the class of `γ.map f.continuous`, by definition
  -- of the map of path classes.
  exact h.symm

variable {L} {U : Set Y}

/-- In a set `U` in which any two paths with the same ends are homotopic in `Y`, transport along
two paths in `U` with the same ends is the same. -/
theorem transport_mk_eq_of_isPathHomotopyTrivial (hU : IsPathHomotopyTrivial U) {a b : Y}
    {p q : Path a b} (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U) :
    transport L (Path.Homotopic.Quotient.mk p) = transport L (Path.Homotopic.Quotient.mk q) :=
  congrArg _ <| Path.Homotopic.Quotient.eq.2 <|
    isPathHomotopyTrivial_def.1 hU p q (Set.range_subset_iff.2 hp) (Set.range_subset_iff.2 hq)

/-- In a set `U` in which any two paths with the same ends are homotopic in `Y`, transport along
a loop in `U` is the identity. -/
theorem transport_mk_eq_refl_of_isPathHomotopyTrivial (hU : IsPathHomotopyTrivial U) {a : Y}
    {p : Path a a} (hp : ∀ t, p t ∈ U) :
    transport L (Path.Homotopic.Quotient.mk p) = LinearEquiv.refl k _ := by
  rw [Path.Homotopic.Quotient.eq.2 (hU.nullhomotopic p (Set.range_subset_iff.2 hp)),
    Path.Homotopic.Quotient.mk_refl, transport_refl]

end TauCeti.LocalCoefficientSystem

end
