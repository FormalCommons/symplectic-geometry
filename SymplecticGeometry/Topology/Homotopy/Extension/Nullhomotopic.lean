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
* `TauCeti.HasHomotopyExtensionProperty.exists_continuousMap_eqOn_mapsTo_of_contractibleSpace`: a
  map that is continuous on the subset and sends it into a contractible subset `C ⊆ Y` agrees
  there with a continuous map `X → Y` with range in `C`.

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

/-- Let `A ⊆ X` be a closed subset with the homotopy extension property and `C ⊆ Y` a
contractible subset. A map `f` that is continuous on `A` and sends `A` into `C` agrees on `A` with
a continuous map `g : X → Y` whose range lies in `C`. -/
theorem exists_continuousMap_eqOn_mapsTo_of_contractibleSpace {C : Set Y} [ContractibleSpace C]
    (hA : IsClosed A) (h : HasHomotopyExtensionProperty A) {f : X → Y} (hf : ContinuousOn f A)
    (hfC : MapsTo f A C) : ∃ g : C(X, Y), EqOn g f A ∧ range g ⊆ C := by
  obtain ⟨G, hG⟩ := h.exists_extension_of_contractibleSpace hA ⟨_, hf.mapsToRestrict hfC⟩
  refine ⟨(ContinuousMap.subtypeVal C).comp G, fun x hx ↦ ?_,
    range_subset_iff.2 fun x ↦ (G x).property⟩
  exact (congrArg Subtype.val (hG ⟨x, hx⟩)).trans (hfC.val_restrict_apply _)

end TauCeti.HasHomotopyExtensionProperty

end
