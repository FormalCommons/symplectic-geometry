/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Quasi-isomorphisms and finite biproducts

A map of homological complexes is a quasi-isomorphism if and only if its maps on homology are
isomorphisms in every degree (`HomologicalComplex.quasiIso_iff_forall_isIso_homologyMap`); this
joins Mathlib's `quasiIso_iff` and `quasiIsoAt_iff_isIso_homologyMap`.

A finite biproduct of maps of homological complexes that are quasi-isomorphisms in a degree is
one in that degree (`HomologicalComplex.quasiIsoAt_biproduct_map`): homology is an additive
functor, so it preserves finite biproducts, and on homology the biproduct of the maps becomes the
biproduct of their maps on homology. Hence a finite biproduct of quasi-isomorphisms is a
quasi-isomorphism (`HomologicalComplex.quasiIso_biproduct_map`).
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

section

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex C c}

/-- A map of homological complexes is a quasi-isomorphism if and only if it induces isomorphisms
on homology in every degree. -/
theorem quasiIso_iff_forall_isIso_homologyMap (f : K ⟶ L) [∀ i, K.HasHomology i]
    [∀ i, L.HasHomology i] : QuasiIso f ↔ ∀ i, IsIso (homologyMap f i) :=
  (quasiIso_iff _).trans <| forall_congr' fun i ↦ quasiIsoAt_iff_isIso_homologyMap _ i

end

variable {C : Type*} [Category* C] [Preadditive C] [CategoryWithHomology C] {ι : Type*}
  {c : ComplexShape ι} {J : Type} [Finite J] {K L : J → HomologicalComplex C c}
  [HasBiproduct K] [HasBiproduct L]

/-- A finite biproduct of maps of homological complexes that are quasi-isomorphisms in degree `i`
is a quasi-isomorphism in degree `i`. -/
instance quasiIsoAt_biproduct_map (f : ∀ j, K j ⟶ L j) (i : ι) [∀ j, QuasiIsoAt (f j) i] :
    QuasiIsoAt (biproduct.map f) i := by
  have := Fintype.ofFinite J
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let F := homologyFunctor C c i
  have hfac : F.map (biproduct.map f) ≫ (F.mapBiproduct L).hom =
      (F.mapBiproduct K).hom ≫ biproduct.map fun j ↦ F.map (f j) := by
    have : biproduct.map f = biproduct.lift fun j ↦ biproduct.π K j ≫ f j := by ext; simp
    rw [this, biproduct.map_lift_mapBiprod, Functor.mapBiproduct_hom, biproduct.lift_map]
    simp only [Functor.map_comp]
  have (j : J) : IsIso (F.map (f j)) := (quasiIsoAt_iff_isIso_homologyMap (f j) i).1 inferInstance
  have : IsIso (F.map (biproduct.map f) ≫ (F.mapBiproduct L).hom) := by
    rw [hfac]
    exact IsIso.comp_isIso' inferInstance (biproduct.mapIso fun j ↦ asIso (F.map (f j))).isIso_hom
  exact IsIso.of_isIso_comp_right (F.map (biproduct.map f)) (F.mapBiproduct L).hom

/-- A finite biproduct of quasi-isomorphisms of homological complexes is a quasi-isomorphism. -/
instance quasiIso_biproduct_map (f : ∀ j, K j ⟶ L j) [∀ j, QuasiIso (f j)] :
    QuasiIso (biproduct.map f) :=
  (quasiIso_iff _).2 fun _ ↦ inferInstance

end HomologicalComplex
