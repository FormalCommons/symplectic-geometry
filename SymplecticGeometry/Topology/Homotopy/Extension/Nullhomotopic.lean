/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Topology.Homotopy.Extension.Basic

/-!
# Extending null-homotopic maps from a closed cofibration

Let `A ⊆ X` be a closed subset with the homotopy extension property
(`TauCeti.HasHomotopyExtensionProperty`). A null-homotopic map `g : A → Y` extends to a
continuous map `X → Y`: a homotopy from a constant map to `g` starts at the restriction of a
constant map on `X`, so it extends to a homotopy on `X`
(`TauCeti.HasHomotopyExtensionProperty.exists_homotopy_of_restrict`), whose end extends `g`. Into
a contractible space every map is null-homotopic, so every map out of `A` extends.

## Main results

* `TauCeti.HasHomotopyExtensionProperty.exists_extension_of_nullhomotopic`: a null-homotopic map
  out of a closed subset with the homotopy extension property extends to the whole space.
* `TauCeti.HasHomotopyExtensionProperty.exists_extension_of_contractibleSpace`: every continuous
  map out of such a subset into a contractible space extends.
* `TauCeti.HasHomotopyExtensionProperty.exists_continuousMap_eqOn_of_contractibleSpace`: the same
  for a map that is only continuous on the subset.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Chapter 0, the section "The
  Homotopy Extension Property".
-/

public section

open Set ContinuousMap

namespace TauCeti.HasHomotopyExtensionProperty

variable {X : Type*} [TopologicalSpace X] {A : Set X} {Y : Type*} [TopologicalSpace Y]

/-- Let `A ⊆ X` be a closed subset with the homotopy extension property. A null-homotopic map
`g : A → Y` is the restriction of a continuous map `X → Y`. -/
theorem exists_extension_of_nullhomotopic (hA : IsClosed A) (h : HasHomotopyExtensionProperty A)
    {g : C(A, Y)} (hg : g.Nullhomotopic) : ∃ G : C(X, Y), ∀ a : A, G a = g a := by
  obtain ⟨y, ⟨H⟩⟩ := hg
  -- `H.symm` starts at `const A y`, which is the restriction of `const X y` by definition.
  obtain ⟨G, K, hK⟩ := h.exists_homotopy_of_restrict hA (const X y) (g := g) H.symm
  exact ⟨G, fun a => (K.apply_one a).symm.trans ((hK 1 a).trans (H.symm.apply_one a))⟩

/-- Let `A ⊆ X` be a closed subset with the homotopy extension property. Every continuous map
from `A` to a contractible space is the restriction of a continuous map from `X`. -/
theorem exists_extension_of_contractibleSpace [ContractibleSpace Y] (hA : IsClosed A)
    (h : HasHomotopyExtensionProperty A) (g : C(A, Y)) : ∃ G : C(X, Y), ∀ a : A, G a = g a :=
  h.exists_extension_of_nullhomotopic hA ((id_nullhomotopic Y).comp_left g)

/-- Let `A ⊆ X` be a closed subset with the homotopy extension property. A map into a
contractible space that is continuous on `A` agrees on `A` with a continuous map from `X`. -/
theorem exists_continuousMap_eqOn_of_contractibleSpace [ContractibleSpace Y] (hA : IsClosed A)
    (h : HasHomotopyExtensionProperty A) {f : X → Y} (hf : ContinuousOn f A) :
    ∃ G : C(X, Y), EqOn G f A := by
  obtain ⟨G, hG⟩ := h.exists_extension_of_contractibleSpace hA ⟨_, hf.domRestrict⟩
  exact ⟨G, fun a ha => hG ⟨a, ha⟩⟩

end TauCeti.HasHomotopyExtensionProperty

end
