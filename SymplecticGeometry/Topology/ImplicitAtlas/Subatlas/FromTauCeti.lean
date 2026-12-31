/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.Subatlas

/-!
# Casting thickenings along equal sets of indices is equivariant

This file is a part of Tau Ceti's file `TauCeti/Topology/ImplicitAtlas/Subatlas.lean`, as of the
commit `cfcbe3fbcc2f79cbc65825f61a23f7f969c61212` of Tau Ceti, the version that this library is
pinned to. It contains one step of the proofs of Tau Ceti's `TauCeti.ImplicitAtlas.relabelReflIso`
and `TauCeti.ImplicitAtlas.relabelRelabelIso`, and not those definitions, which the library takes
from Tau Ceti:

* `TauCeti.ImplicitAtlas.cast_act`: the homeomorphism `Homeomorph.cast T h : T I ≃ₜ T I'` along
  an equality `h : I = I'` of finite sets of indices intertwines the actions of two families of
  group elements with the same coordinates.

It is stated under its Tau Ceti name and namespace, with Tau Ceti's statement, proof and
docstring. The changes are these: it is public, where Tau Ceti's is `private`, since
`SymplecticGeometry/Topology/ImplicitAtlas/Subatlas.lean` and
`SymplecticGeometry/Topology/ImplicitAtlas/RelabelProd.lean` use it; the variables of Tau Ceti's
file that it does not use, and with them the `omit` line before it, are left out; and this file
imports Tau Ceti's file in place of the imports of that file. Because of the first change, a move
of Tau Ceti past this commit keeps this file: it can be deleted only once Tau Ceti makes this
declaration public.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 3.1.1,
  Remark 3.1.5 and Section 5.2.
-/

public section

namespace TauCeti.ImplicitAtlas

variable {A : Type*} {Γ : A → Type*} [∀ α, Group (Γ α)]
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}

/-- `X_I ≃ₜ X_I'` is equivariant for families of group elements with the same coordinates. -/
theorem cast_act {I I' : Finset A} (h : I = I') (g : (α : I) → Γ α)
    (g' : (α : I') → Γ α) (hg : ∀ a (ha : a ∈ I) (ha' : a ∈ I'), g ⟨a, ha⟩ = g' ⟨a, ha'⟩)
    (x : T I) : Homeomorph.cast T h (act I g x) = act I' g' (Homeomorph.cast T h x) := by
  subst h
  obtain rfl : g = g' := funext fun α ↦ hg α α.property α.property
  simp only [Homeomorph.cast_refl, Homeomorph.refl_apply, id_eq]

end TauCeti.ImplicitAtlas

end
