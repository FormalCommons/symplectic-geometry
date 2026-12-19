/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FreeLoop.Basic
public import TauCeti.Topology.Circle.Lift

/-!
# The degree of a composite of circle maps

The degree of a composite of self-maps of the circle is the product of their degrees (Tau Ceti's
`ContinuousMap.circleDegree_comp`). So the degree of the image of a loop `γ` in the circle under
a map `g : S¹ → S¹` is the degree of `g` times the degree of `γ` (`Circle.degree_map`).

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), §1.1 (the fundamental group of the
  circle) and §2.2 (degree of a map of spheres).
-/

public section

open scoped unitInterval

namespace Circle

/-- The degree of the image of a loop `γ` in the circle under a map `g : S¹ → S¹` is the degree
of `g` times the degree of `γ`. -/
theorem degree_map {x : Circle} (γ : Path x x) (g : C(Circle, Circle)) :
    degree (γ.map g.continuous) = g.circleDegree * degree γ := by
  have h : (γ.map g.continuous).toCircle = g.comp γ.toCircle := by
    ext z
    obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
    simp [Path.toCircle_unitToCircle]
  rw [← ContinuousMap.circleDegree_toCircle, h, ContinuousMap.circleDegree_comp,
    ContinuousMap.circleDegree_toCircle]

end Circle

end
