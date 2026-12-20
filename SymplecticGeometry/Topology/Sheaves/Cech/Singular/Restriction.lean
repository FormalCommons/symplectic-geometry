/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Cech.Singular.Pullback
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
* `TauCeti.LocalCoefficientSystem.flatSectionsRestrictMap L f hf`: for a continuous map
  `f : Y ⟶ Y'` that takes `K` into `K'` and a local system `L` on `Y'`, the morphism of sheaves
  of flat sections that pulls a flat section of `L|K'` back along the restriction `K → K'` of `f`
  to a flat section of the restriction to `K` of the pullback of `L` along `f`.

## Main results

* `TauCeti.LocalCoefficientSystem.singularToCech_comp`: `singularToCech` is natural in maps of
  pairs `(Y, K) ⟶ (Y', K')`. It follows from the naturality of `cechSingularIso` in the space,
  `cechCohomologyPullback_comp_cechSingularIso_hom`, and Tau Ceti's
  `TopCat.Hom.cechCohomologyPullback_comp`.
* `TauCeti.LocalCoefficientSystem.isIso_singularToCech_univ`: for `K = Set.univ` and nonempty `Y`,
  the map is an isomorphism, by Tau Ceti's
  `TopCat.Hom.isIso_cechCohomologyPullback_of_isInducing_of_isClosed_range`.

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

section Restrict

variable {Y' : TopCat.{u}} (L' : LocalCoefficientSystem.{u, u, u} k Y') (f : Y ⟶ Y') {K : Set Y}
  {K' : Set Y'} (hf : Set.MapsTo f K K')

/-- For a continuous map `f : Y ⟶ Y'` that takes `K` into `K'` and a local system `L'` on `Y'`,
the morphism of sheaves of flat sections that sends a flat section `s` of the restriction of `L'`
to `K'` over `V` to the flat section `x ↦ s (f x)` over the preimage of `V` in `K` of the
restriction to `K` of the pullback of `L'` along `f`. It is `flatSectionsPullbackMap` along the
restriction `K → K'` of `f`, followed by the identification of the two pullbacks of `L'` to `K`
by `pullbackCompIso`. -/
def flatSectionsRestrictMap :
    ((pullback (TopCat.ofHom (ContinuousMap.subtypeVal K')).hom).obj L').flatSectionsSheaf ⟶
      (TopCat.Sheaf.pushforward _
          (TopCat.ofHom ⟨hf.restrict f K K', f.hom.continuous.restrict hf⟩)).obj
        ((pullback (TopCat.ofHom (ContinuousMap.subtypeVal K)).hom).obj
          ((pullback f.hom).obj L')).flatSectionsSheaf :=
  ((pullback (TopCat.ofHom (ContinuousMap.subtypeVal K')).hom).obj L').flatSectionsPullbackMap
      (TopCat.ofHom ⟨hf.restrict f K K', f.hom.continuous.restrict hf⟩) ≫
    (TopCat.Sheaf.pushforward _ _).map (flatSectionsMap
      ((pullbackCompIso _ (TopCat.ofHom (ContinuousMap.subtypeVal K')).hom).inv.app L' ≫
        (pullbackCompIso (TopCat.ofHom (ContinuousMap.subtypeVal K)).hom f.hom).hom.app L'))

/-- The morphism `flatSectionsRestrictMap L' f hf` sends a flat section `s` over `V` to
`x ↦ s (f x)` over the preimage of `V` in `K`. -/
-- A pre-simp lemma, as `flatSectionsPullbackMap_hom_app_apply_coe`.
@[simp↓]
theorem flatSectionsRestrictMap_hom_app_apply_coe (V : (Opens (TopCat.of K'))ᵒᵖ)
    (s : ((pullback (TopCat.ofHom (ContinuousMap.subtypeVal K')).hom).obj L').flatSubmodule
      (V.unop : Set K'))
    (x : hf.restrict f K K' ⁻¹' V.unop) :
    ((flatSectionsRestrictMap L' f hf).hom.app V s).val x =
      s.val ⟨hf.restrict f K K' x, x.property⟩ := by
  -- the composite is one of morphisms of presheaves, read through the pushforward of sheaves,
  -- so its components are reached only up to unfolding
  erw [NatTrans.comp_app, ConcreteCategory.comp_apply,
    TopCat.Presheaf.pushforward_map_app', flatSectionsMap_hom_app_apply, flatSubmoduleMap_apply,
    flatSectionsPullbackMap_hom_app_apply_coe, NatTrans.comp_app, pullbackCompIso_inv_app_app,
    pullbackCompIso_hom_app_app, Category.comp_id, ModuleCat.id_apply]
  rfl

end Restrict

variable [ParacompactSpace Y] [NormalSpace Y]

/-- **From singular cohomology to the Čech cohomology of a subspace.** For a paracompact normal,
locally contractible space `Y`, a local system `L` of `k`-modules on `Y` and a subset `K` of `Y`,
the map from the singular cohomology `H^n(Y; L)` to the Čech cohomology of `K` with coefficients in
the sheaf of flat sections of the restriction of `L` to `K`: the inverse of `cechSingularIso`,
followed by pullback of Čech cohomology along the inclusion of `K`. -/
def singularToCech (hY : LocallyContractibleSpace Y) (K : Set Y) (n : ℕ) :
    cohomology L n ⟶ (Topology.cechCohomology (TopCat.of K) (ModuleCat.{u} k) n).obj
      ((pullback (ContinuousMap.subtypeVal K)).obj L).flatSectionsSheaf.presheaf :=
  (cechSingularIso L hY n).inv ≫ (TopCat.ofHom (ContinuousMap.subtypeVal K)).cechCohomologyPullback
    n (L.flatSectionsPullbackMap (TopCat.ofHom (ContinuousMap.subtypeVal K))).hom

lemma singularToCech_def (hY : LocallyContractibleSpace Y) (K : Set Y) (n : ℕ) :
    singularToCech L hY K n = (cechSingularIso L hY n).inv ≫
      (TopCat.ofHom (ContinuousMap.subtypeVal K)).cechCohomologyPullback n
        (L.flatSectionsPullbackMap (TopCat.ofHom (ContinuousMap.subtypeVal K))).hom :=
  (rfl)

/-- **`singularToCech` on the whole space is an isomorphism.** For nonempty `Y` and
`K = Set.univ`, the map `singularToCech` is an isomorphism: it is the inverse of `cechSingularIso`
followed by the isomorphism from the Čech cohomology of `Y` to that of the subspace
`Set.univ`. -/
instance isIso_singularToCech_univ [Nonempty Y] (hY : LocallyContractibleSpace Y) (n : ℕ) :
    IsIso (singularToCech L hY Set.univ n) := by
  have : Nonempty (TopCat.of (Set.univ : Set Y)) := ⟨⟨Classical.arbitrary Y, trivial⟩⟩
  -- the instance is stated for the pushforward of sheaves, the closed-embedding theorem for the
  -- pushforward of presheaves
  have : IsIso (X := L.flatSectionsSheaf.presheaf) (Y := (TopCat.Presheaf.pushforward _
      (TopCat.ofHom (ContinuousMap.subtypeVal Set.univ))).obj
        ((pullback (TopCat.ofHom (ContinuousMap.subtypeVal Set.univ)).hom).obj
          L).flatSectionsSheaf.presheaf)
      (L.flatSectionsPullbackMap (TopCat.ofHom (ContinuousMap.subtypeVal Set.univ))).hom :=
    isIso_flatSectionsPullbackMap_univ L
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
along the restriction `K → K'` of `f`, for the morphism of flat sections
`flatSectionsRestrictMap`. -/
theorem singularToCech_comp (hY : LocallyContractibleSpace Y) (hY' : LocallyContractibleSpace Y')
    (n : ℕ) :
    cohomologyPullback f L' n ≫ singularToCech ((pullback f.hom).obj L') hY K n =
      singularToCech L' hY' K' n ≫
        (TopCat.ofHom ⟨hf.restrict f K K', f.hom.continuous.restrict hf⟩).cechCohomologyPullback n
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
  ext U : 3
  refine LinearMap.ext fun s ↦ Subtype.ext (funext fun x ↦ ?_)
  -- as in `flatSectionsRestrictMap_hom_app_apply_coe`, the components of these composites of
  -- morphisms of presheaves are reached only up to unfolding
  erw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
    Category.comp_id, Category.comp_id, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    TopCat.Presheaf.pushforward_map_app', TopCat.Presheaf.pushforward_map_app',
    flatSectionsRestrictMap_hom_app_apply_coe, flatSectionsPullbackMap_hom_app_apply_coe,
    flatSectionsPullbackMap_hom_app_apply_coe, flatSectionsPullbackMap_hom_app_apply_coe]
  -- both sides are the value of `s` at `f x`, read in the same fibre of `L'`
  rfl

end Naturality

end TauCeti.LocalCoefficientSystem
