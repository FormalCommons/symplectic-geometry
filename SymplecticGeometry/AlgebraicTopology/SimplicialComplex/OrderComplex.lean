/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
import SymplecticGeometry.Data.Finset.Image

/-!
# Order complexes under order isomorphisms

Supplements to Tau Ceti's `TauCeti/AlgebraicTopology/SimplicialComplex/OrderComplex.lean`: an
order isomorphism `f : P ≃o Q` carries the nonempty finite chains of `P` onto those of `Q`, so the
image of the order complex of `P` under `f` is the order complex of `Q`. Tau Ceti's barycentric
subdivision is the order complex of the face poset, so this also relabels barycentric
subdivisions along an order isomorphism of face posets.

## Main results

* `TauCeti.AbstractSimplicialComplex.map_orderIso_orderComplex`: the image of the order complex
  of `P` under an order isomorphism `P ≃o Q` is the order complex of `Q`.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
-/

public section

namespace TauCeti.AbstractSimplicialComplex

variable {P Q : Type*} [Preorder P] [Preorder Q] [DecidableEq Q]

/-- The image of the order complex of `P` under an order isomorphism `f : P ≃o Q` is the order
complex of `Q`. -/
theorem map_orderIso_orderComplex (f : P ≃o Q) :
    (orderComplex P).toPreAbstractSimplicialComplex.map f =
      (orderComplex Q).toPreAbstractSimplicialComplex := by
  classical
  ext ρ
  rw [PreAbstractSimplicialComplex.mem_faces, PreAbstractSimplicialComplex.mem_faces,
    PreAbstractSimplicialComplex.mem_map_iff]
  simp only [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    mem_orderComplex_iff]
  constructor
  · rintro ⟨ρ, ⟨hne, hch⟩, rfl⟩
    refine ⟨hne.image _, ?_⟩
    rw [Finset.coe_image]
    exact hch.image f
  · rintro ⟨hne, hch⟩
    refine ⟨ρ.image f.symm, ⟨hne.image _, ?_⟩, ?_⟩
    · rw [Finset.coe_image]
      exact hch.image f.symm
    · exact Function.LeftInverse.finset_image_image f.apply_symm_apply ρ

end TauCeti.AbstractSimplicialComplex
