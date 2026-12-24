/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Saturated
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Extension
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Sigma

/-!
# A morphism from the standard simplicial MF-set into a saturated MF-set

A saturated MF-set `Y` receives a morphism from the standard simplicial MF-set
`SymplecticGeometry.MFSet.simplicial`
(`SymplecticGeometry.MFSet.IsSaturated.nonempty_simplicial_hom`), as in Pardon's proof of his
Lemma 8.7.7 [Pardon2016, §8.7]. Such a morphism is an index of `Y` for each `n`, with an
isomorphism from the standard `n`-simplex to its cell, compatible with the face identifications
(`SymplecticGeometry.MFSet.simplicialHomMk`).

It is a case of the extension of morphisms into a saturated MF-set along morphisms injective on
indices (`SymplecticGeometry.MFSet.IsSaturated.exists_comp_eq_of_injective`): the inclusion of
the sub-MF-set of `SymplecticGeometry.MFSet.simplicial` on no index is injective on indices, and
the morphism from that sub-MF-set to `Y` (`SymplecticGeometry.MFSet.homOfIsEmpty`) extends along
it.

## Main results

* `SymplecticGeometry.MFSet.IsSaturated.nonempty_simplicial_hom`: a saturated MF-set receives a
  morphism from the standard simplicial MF-set.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

namespace MFSet

universe u

variable {Y : MFSet.{u}}

/-- **A saturated MF-set receives a morphism from the standard simplicial MF-set**: there are
indices of `Y`, one for each `n`, with isomorphisms from the standard `n`-simplices to their
cells, compatible with the face identifications. This is the morphism of Pardon's proof of his
Lemma 8.7.7 [Pardon2016, §8.7], here for the saturation `SymplecticGeometry.MFSet.IsSaturated`
of this library, which is not Pardon's. -/
theorem IsSaturated.nonempty_simplicial_hom (hY : Y.IsSaturated) :
    Nonempty (simplicial.{u} ⟶ Y) :=
  let hS : ∀ i ∈ (∅ : Set simplicial.{u}.ι), ∀ s, simplicial.faceIdx i s ∈ (∅ : Set _) :=
    fun _ hi => hi.elim
  ⟨(hY.exists_comp_eq_of_injective (simplicial.restrictι ∅ hS) (restrictι_injective _ _ _)
    (homOfIsEmpty _ Y)).choose⟩

end MFSet

end SymplecticGeometry

end
