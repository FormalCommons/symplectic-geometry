/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import SymplecticGeometry.Topology.Homotopy.Extension.Nullhomotopic

/-!
# Extending maps into a star-convex set from a closed cofibration

Let `A ⊆ X` be a closed subset with the homotopy extension property
(`TauCeti.HasHomotopyExtensionProperty`), and let `C` be a set of a real topological vector
space that is star-convex about a point `c ∈ C`. Every map `f` that is continuous on `A` and
sends it into `C` agrees on `A` with a continuous map `X → V` with values in `C`.

Since `C` is star-convex and nonempty, it is contractible (`StarConvex.contractibleSpace`), so
the lemma is the case of a contractible subset
(`TauCeti.HasHomotopyExtensionProperty.exists_continuousMap_eqOn_mapsTo_of_contractibleSpace`).
Mathlib states the contractibility for an additive group; a real module is one
(`Module.addCommMonoidToAddCommGroup`), so the lemma keeps the hypothesis `AddCommMonoid V`.

## Main results

* `StarConvex.exists_continuousMap_eqOn_of_hasHomotopyExtensionProperty`: for `C` star-convex
  about `c ∈ C` and a closed subset `A` with the homotopy extension property, every map that is
  continuous on `A` and sends it into `C` agrees there with a continuous map `X → V` with range
  in `C`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Chapter 0, the section "The
  Homotopy Extension Property".
-/

public section

open Set TauCeti

namespace StarConvex

variable {X : Type*} [TopologicalSpace X] {A : Set X} {V : Type*} [AddCommMonoid V] [Module ℝ V]
  [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V] {C : Set V} {c : V} {f : X → V}

/-- Let `A ⊆ X` be a closed subset with the homotopy extension property and `C` a set that is
star-convex about a point `c ∈ C`. A map `f` that is continuous on `A` and sends `A` into `C`
agrees on `A` with a continuous map `g : X → V` whose range lies in `C`. -/
theorem exists_continuousMap_eqOn_of_hasHomotopyExtensionProperty (hC : StarConvex ℝ c C)
    (hc : c ∈ C) (hA : IsClosed A) (hAX : HasHomotopyExtensionProperty A)
    (hf : ContinuousOn f A) (hfC : MapsTo f A C) :
    ∃ g : C(X, V), EqOn g f A ∧ range g ⊆ C := by
  -- Mathlib's contractibility of star-convex sets asks for a group; a real module is one.
  let := Module.addCommMonoidToAddCommGroup ℝ (M := V)
  have := hC.contractibleSpace ⟨c, hc⟩
  exact hAX.exists_continuousMap_eqOn_mapsTo_of_contractibleSpace hA hf hfC

end StarConvex

end
