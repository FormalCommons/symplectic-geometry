/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Cech.Singular.Pullback
public import SymplecticGeometry.Topology.Homotopy.LocallyContractible
import TauCeti.Topology.Sheaves.Cech.ClosedEmbedding

/-!
# From singular cohomology to the Čech cohomology of a subspace

Let `Y` be a paracompact normal (for instance paracompact Hausdorff), locally contractible space,
`L` a local system of `k`-modules on `Y` and `K` a subset of `Y`. This file defines the map
`H^n(Y; L) ⟶ Ȟ^n(K; L|K)` from singular cohomology with coefficients in `L` to the Čech cohomology
of `K` with coefficients in the sheaf of flat sections of the restriction of `L` to `K`: the
inverse of the comparison isomorphism `TauCeti.LocalCoefficientSystem.cechSingularIso`, followed
by Tau Ceti's pullback of Čech cohomology `TopCat.Hom.cechCohomologyPullback` along the inclusion
of `K`, for the morphism of sheaves of flat sections
`TauCeti.LocalCoefficientSystem.flatSectionsPullbackMap`. It is used for compact `K`, but neither
the definition nor its naturality needs a hypothesis on `K`.

## Main definitions

* `TauCeti.LocalCoefficientSystem.singularToCech L hY K n`: the map above.

## Main results

* `TauCeti.LocalCoefficientSystem.singularToCech_comp`: `singularToCech` is natural in maps of
  pairs `(Y, K) ⟶ (Y', K')`. It follows from the naturality of `cechSingularIso` in the space,
  `cechCohomologyPullback_comp_cechSingularIso_hom`, and Tau Ceti's
  `TopCat.Hom.cechCohomologyPullback_comp`, for the morphism of sheaves of flat sections
  `TauCeti.LocalCoefficientSystem.flatSectionsRestrictMap` along the restriction `K → K'`.
* `TauCeti.LocalCoefficientSystem.singularToCech_eq_cohomologyPullback_comp`: when `K` is itself
  paracompact normal and locally contractible, the map is the pullback of singular cohomology
  along the inclusion of `K` followed by the inverse of `cechSingularIso` for `K`.
* `TauCeti.LocalCoefficientSystem.singularToCech_univ_eq`: the case `K = Set.univ` of the above,
  where the hypotheses on the subspace follow from those on `Y` through `Homeomorph.Set.univ`.
* `TauCeti.LocalCoefficientSystem.isIso_singularToCech_univ`: for `K = Set.univ` the map is an
  isomorphism, by Tau Ceti's
  `TopCat.Hom.isIso_cechCohomologyPullback_of_isInducing_of_isClosed_range` when `Y` is nonempty;
  when `Y` is empty both sides vanish, as in Tau Ceti's
  `TauCeti.Topology.cechCohomologyPushforwardIsoOfSheaf`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.H (cohomology with
  local coefficients).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], whose virtual fundamental
  class is a functional on Čech cohomology; this map lets it act on singular classes.
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace TauCeti.LocalCoefficientSystem

variable {k : Type u} [CommRing k] {Y : TopCat.{u}} (L : LocalCoefficientSystem.{u, u, u} k Y)

variable [ParacompactSpace Y] [NormalSpace Y]

/-- **From singular cohomology to the Čech cohomology of a subspace.** For a paracompact normal,
locally contractible space `Y`, a local system `L` of `k`-modules on `Y` and a subset `K` of `Y`,
the map from the singular cohomology `H^n(Y; L)` to the Čech cohomology of `K` with coefficients in
the sheaf of flat sections of the restriction of `L` to `K`: the inverse of `cechSingularIso`,
followed by pullback of Čech cohomology along the inclusion of `K`. -/
def singularToCech (hY : LocallyContractibleSpace Y) (K : Set Y) (n : ℕ) :
    cohomology L n ⟶ (Topology.cechCohomology (TopCat.of K) (ModuleCat.{u} k) n).obj
      ((pullback (TopCat.ofHom (ContinuousMap.subtypeVal K)).hom).obj
        L).flatSectionsSheaf.presheaf :=
  (cechSingularIso L hY n).inv ≫ (TopCat.ofHom (ContinuousMap.subtypeVal K)).cechCohomologyPullback
    n (L.flatSectionsPullbackMap (TopCat.ofHom (ContinuousMap.subtypeVal K))).hom

lemma singularToCech_def (hY : LocallyContractibleSpace Y) (K : Set Y) (n : ℕ) :
    singularToCech L hY K n = (cechSingularIso L hY n).inv ≫
      (TopCat.ofHom (ContinuousMap.subtypeVal K)).cechCohomologyPullback n
        (L.flatSectionsPullbackMap (TopCat.ofHom (ContinuousMap.subtypeVal K))).hom :=
  (rfl)

/-- **`singularToCech` for a locally contractible subspace.** If the subspace `K` is itself
paracompact normal and locally contractible, then `singularToCech L hY K n` is the pullback of
singular cohomology along the inclusion of `K`, followed by the inverse of `cechSingularIso` for
the restriction of `L` to `K`. For `K = Set.univ` it is thus `cechSingularIso`'s inverse, up to
the pullback along the homeomorphism `Set.univ ≃ₜ Y`. -/
theorem singularToCech_eq_cohomologyPullback_comp (hY : LocallyContractibleSpace Y) {K : Set Y}
    [ParacompactSpace K] [NormalSpace K] (hK : LocallyContractibleSpace K) (n : ℕ) :
    singularToCech L hY K n = cohomologyPullback (TopCat.ofHom (ContinuousMap.subtypeVal K)) L n ≫
      (cechSingularIso ((pullback (TopCat.ofHom (ContinuousMap.subtypeVal K)).hom).obj L) hK
        n).inv := by
  rw [singularToCech_def, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact cechCohomologyPullback_comp_cechSingularIso_hom L _ hK hY n

/-- **`singularToCech` on the whole space.** For `K = Set.univ`, `singularToCech L hY Set.univ n`
is the pullback of singular cohomology along the inclusion of `Set.univ`, followed by the inverse
of `cechSingularIso` for the restriction of `L` to `Set.univ`. The subspace `Set.univ` is
paracompact, normal and locally contractible because it is homeomorphic to `Y`
(`Homeomorph.Set.univ`), so no hypothesis beyond those on `Y` is needed. -/
theorem singularToCech_univ_eq (hY : LocallyContractibleSpace Y) (n : ℕ) :
    haveI : ParacompactSpace (Set.univ : Set Y) :=
      (Homeomorph.Set.univ Y).paracompactSpace_iff.2 inferInstance
    haveI : NormalSpace (Set.univ : Set Y) := (Homeomorph.Set.univ Y).isClosedEmbedding.normalSpace
    singularToCech L hY Set.univ n =
      cohomologyPullback (TopCat.ofHom (ContinuousMap.subtypeVal Set.univ)) L n ≫
        (cechSingularIso ((pullback (TopCat.ofHom (ContinuousMap.subtypeVal Set.univ)).hom).obj L)
          ((Homeomorph.Set.univ Y).locallyContractibleSpace_iff.2 hY) n).inv := by
  have := (Homeomorph.Set.univ Y).paracompactSpace_iff.2 ‹ParacompactSpace Y›
  have := (Homeomorph.Set.univ Y).isClosedEmbedding.normalSpace
  exact singularToCech_eq_cohomologyPullback_comp L hY _ n

/-- **`singularToCech` on the whole space is an isomorphism.** For `K = Set.univ`, the map
`singularToCech` is an isomorphism: it is the inverse of `cechSingularIso` followed by the
isomorphism from the Čech cohomology of `Y` to that of the subspace `Set.univ`. -/
instance isIso_singularToCech_univ (hY : LocallyContractibleSpace Y) (n : ℕ) :
    IsIso (singularToCech L hY Set.univ n) := by
  cases isEmpty_or_nonempty Y with
  | inl _ =>
    -- over the empty space both Čech cohomologies vanish, and with them singular cohomology
    have : IsEmpty (TopCat.of (Set.univ : Set Y)) := ⟨fun x ↦ isEmptyElim x.val⟩
    exact Limits.IsZero.isIso ((Topology.isZero_cechCohomology_obj_of_isEmpty Y _ n _).of_iso
      (cechSingularIso L hY n).symm) (Topology.isZero_cechCohomology_obj_of_isEmpty _ _ n _) _
  | inr _ =>
    have : Nonempty (TopCat.of (Set.univ : Set Y)) := ⟨⟨Classical.arbitrary Y, trivial⟩⟩
    -- the instance is stated for the pushforward of sheaves, the closed-embedding theorem for the
    -- pushforward of presheaves
    have : IsIso (X := L.flatSectionsSheaf.presheaf) (Y := (TopCat.Presheaf.pushforward _
        (TopCat.ofHom (ContinuousMap.subtypeVal Set.univ))).obj
          ((pullback (TopCat.ofHom (ContinuousMap.subtypeVal Set.univ)).hom).obj
            L).flatSectionsSheaf.presheaf)
        (L.flatSectionsPullbackMap (TopCat.ofHom (ContinuousMap.subtypeVal Set.univ))).hom :=
      inferInstanceAs (IsIso (L.flatSectionsPullbackMap _).hom)
    have := TopCat.Hom.isIso_cechCohomologyPullback_of_isInducing_of_isClosed_range n
      (L.flatSectionsPullbackMap (TopCat.ofHom (ContinuousMap.subtypeVal Set.univ))).hom
      Topology.IsInducing.subtypeVal
      (by rw [Set.range_eq_univ.2 fun y ↦ ⟨⟨y, trivial⟩, rfl⟩]; exact isClosed_univ)
    rw [singularToCech_def]
    infer_instance

section Naturality

variable {Y' : TopCat.{u}} [ParacompactSpace Y'] [NormalSpace Y']
  (L' : LocalCoefficientSystem.{u, u, u} k Y') (f : Y ⟶ Y') {K : Set Y} {K' : Set Y'}
  (hf : Set.MapsTo f K K')

/-- **`singularToCech` is natural in maps of pairs.** Let `f : Y ⟶ Y'` be a continuous map of
paracompact normal, locally contractible spaces that takes `K ⊆ Y` into `K' ⊆ Y'`, and `L'` a local
system of `k`-modules on `Y'`. Then pulling a singular class back along `f` and mapping it to the
Čech cohomology of `K` agrees with mapping it to the Čech cohomology of `K'` and pulling it back
along the restriction `K → K'` of `f` (`ContinuousMap.restrictMapsTo`), for the morphism of flat
sections
`flatSectionsRestrictMap`. -/
@[reassoc]
theorem singularToCech_comp (hY : LocallyContractibleSpace Y) (hY' : LocallyContractibleSpace Y')
    (n : ℕ) :
    cohomologyPullback f L' n ≫ singularToCech ((pullback f.hom).obj L') hY K n =
      singularToCech L' hY' K' n ≫
        (TopCat.ofHom (f.hom.restrictMapsTo hf)).cechCohomologyPullback n
          (flatSectionsRestrictMap L' f hf).hom := by
  have h : cohomologyPullback f L' n ≫ (cechSingularIso ((pullback f.hom).obj L') hY n).inv =
      (cechSingularIso L' hY' n).inv ≫
        f.cechCohomologyPullback n (L'.flatSectionsPullbackMap f).hom := by
    rw [Iso.comp_inv_eq, Category.assoc,
      cechCohomologyPullback_comp_cechSingularIso_hom L' f hY hY' n, Iso.inv_hom_id_assoc]
  rw [singularToCech_def, singularToCech_def, reassoc_of% h]
  refine _ ≫= ((TopCat.Hom.cechCohomologyPullback_comp _ n _ f _).symm.trans
    (Eq.trans ?_ (TopCat.Hom.cechCohomologyPullback_comp _ n _ _ _)))
  -- the two maps `K ⟶ Y'` are `x ↦ f x` by definition, so only the coefficients remain
  congr 1
  exact (flatSectionsPullbackMap_comp L' _ f).trans
    (flatSectionsPullbackMap_comp_flatSectionsRestrictMap L' f hf).symm

end Naturality

end TauCeti.LocalCoefficientSystem
