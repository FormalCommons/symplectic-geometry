/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.RiemannSphere
public import SymplecticGeometry.Topology.Homotopy.Equiconnecting

/-!
# Spheres that stay near a point

The cutting lemma `SymplecticGeometry.sphericalClass_eq_sphereCutOuterFinset_add_sum` needs a
sphere that is constant on a circle. This file collects what makes a sphere constant on a circle,
or trivial, when it only stays close to a point, closeness being read through an equiconnecting
map `l` of `X` on a neighbourhood `W` of the diagonal (Tau Ceti's `TauCeti.IsEquiconnecting`).

## Main results

* `SymplecticGeometry.sphericalClass_eq_zero_of_isEquiconnecting`: a sphere `w` with
  `(w p, c) ∈ W` at every point `p` of the Riemann sphere has spherical class `0`. The connecting
  paths of `l` give a homotopy from `w` to the constant map `c`
  (`TauCeti.IsEquiconnecting.homotopicRel`), and the spherical class is homotopy invariant.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 4.2 (the Hurewicz map).
-/

public section

namespace SymplecticGeometry

variable {X : Type} [TopologicalSpace X]

/-- **A sphere that stays near one point has spherical class `0`.** Let `l` be an equiconnecting
map of `X` on `W`. If a map `w` from the Riemann sphere and a point `c` have `(w p, c) ∈ W` for
every `p`, then the spherical class of `w` is `0`. -/
theorem sphericalClass_eq_zero_of_isEquiconnecting {W : Set (X × X)}
    {l : X × X → unitInterval → X} (h : TauCeti.IsEquiconnecting W l) {w : C(OnePoint ℂ, X)}
    {c : X} (hw : ∀ p, (w p, c) ∈ W) : sphericalClass w = 0 :=
  (sphericalClass_eq_of_homotopic
    (h.homotopicRel (g := ContinuousMap.const (OnePoint ℂ) c) hw).homotopic).trans
    (sphericalClass_const c)

end SymplecticGeometry

end
