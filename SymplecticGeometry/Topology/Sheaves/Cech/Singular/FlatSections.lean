/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Cohomology.Twisted.Direct.FlatSections
public import SymplecticGeometry.Topology.Sheaves.Cech.Hypercohomology.DegreeZero
public import SymplecticGeometry.Topology.Sheaves.Cech.LocallyContractible

/-!
# Čech cohomology of flat sections and Čech hypercohomology of twisted cochains

Let `L` be a local system of `k`-modules on a paracompact Hausdorff (more generally, paracompact
normal), locally contractible space `Y`. The presheaf of `ℤ`-indexed singular cochain complexes
`V ↦ C^•(V; L|V)` (`TauCeti.LocalCoefficientSystem.restrictIntCochainComplexPresheaf L`) vanishes
in negative degrees; its cohomology presheaf in degree `0` is the presheaf of flat sections of `L`
(`TauCeti.LocalCoefficientSystem.restrictCohomologyPresheafZeroIso`); and in positive degree its
cohomology presheaf `V ↦ H^q(V; L|V)` has zero Čech cohomology, since `Y` is locally
contractible
(`TauCeti.LocalCoefficientSystem.isZero_cechCohomology_restrictIntCochainComplexPresheaf_homology`).
So
`TauCeti.Topology.cechHypercohomologyIsoCechCohomologyHomologyZero` identifies the Čech
hypercohomology of the cochain presheaf in degree `n` with the Čech cohomology in degree `n` of
the sheaf of flat sections:
`TauCeti.LocalCoefficientSystem.cechHypercohomologyIsoCechCohomologyFlatSections`. It is natural
in `L`
(`TauCeti.LocalCoefficientSystem.cechHypercohomologyIsoCechCohomologyFlatSections_hom_naturality`),
by the naturality of the general comparison and that of
`TauCeti.LocalCoefficientSystem.restrictCohomologyPresheafZeroIso`.
The identification of the cohomology presheaf in degree `0` with the flat sections that it uses is
`TauCeti.LocalCoefficientSystem.restrictIntCochainComplexPresheafHomologyZeroIso`, and
`TauCeti.LocalCoefficientSystem.cechHypercohomologyIsoCechCohomologyFlatSections_hom` and
`TauCeti.LocalCoefficientSystem.cechHypercohomologyIsoCechCohomologyFlatSections_inv` unfold the
isomorphism through it.

Together with `TauCeti.LocalCoefficientSystem.cohomologyIsoCechHypercohomology`, which holds on
every space, this compares the Čech cohomology of the sheaf of flat sections with the singular
cohomology with values in `L`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.H (cohomology with
  local coefficients).
* The Stacks Project, Cohomology of Sheaves, §20.25 (total Čech complexes of complexes of
  presheaves).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace TauCeti.LocalCoefficientSystem

section HomologyZero

variable {k : Type u} [CommRing k] {Y : TopCat.{u}} (L : LocalCoefficientSystem.{u, u, u} k Y)

/-- The cohomology presheaf in degree `0` of the presheaf of `ℤ`-indexed cochain complexes
`V ↦ C^•(V; L|V)` is the presheaf of the sheaf of flat sections of `L`: the identification of the
cohomology of each extended complex with `H^0(V; L|V)`, followed by
`restrictCohomologyPresheafZeroIso L`. -/
def restrictIntCochainComplexPresheafHomologyZeroIso :
    restrictIntCochainComplexPresheaf L ⋙ HomologicalComplex.homologyFunctor _ _ 0 ≅
      L.flatSectionsSheaf.presheaf :=
  restrictIntCochainComplexPresheafHomologyIso L 0 ≪≫ restrictCohomologyPresheafZeroIso L

/-- The isomorphism `restrictIntCochainComplexPresheafHomologyZeroIso L` is the isomorphism
`restrictIntCochainComplexPresheafHomologyIso L 0` followed by
`restrictCohomologyPresheafZeroIso L`. -/
lemma restrictIntCochainComplexPresheafHomologyZeroIso_hom :
    (restrictIntCochainComplexPresheafHomologyZeroIso L).hom =
      (restrictIntCochainComplexPresheafHomologyIso L 0).hom ≫
        (restrictCohomologyPresheafZeroIso L).hom :=
  (rfl)

end HomologyZero

variable {k : Type u} [CommRing k] {Y : TopCat.{u}} (L : LocalCoefficientSystem.{u, u, u} k Y)
  [ParacompactSpace Y] [NormalSpace Y]

/-- **Čech cohomology of flat sections is Čech hypercohomology of the cochains.** On a
paracompact normal, locally contractible space `Y`, for instance a paracompact Hausdorff locally
contractible space, and for a local system `L` of `k`-modules, the Čech hypercohomology in degree
`n` of the presheaf of `ℤ`-indexed cochain complexes `V ↦ C^•(V; L|V)` is the Čech cohomology in
degree `n` of the sheaf of flat sections of `L`. -/
def cechHypercohomologyIsoCechCohomologyFlatSections (hY : LocallyContractibleSpace Y) (n : ℕ) :
    (Topology.cechHypercohomology Y (ModuleCat.{u} k) n).obj
        (restrictIntCochainComplexPresheaf L) ≅
      (Topology.cechCohomology Y (ModuleCat.{u} k) n).obj L.flatSectionsSheaf.presheaf :=
  Topology.cechHypercohomologyIsoCechCohomologyHomologyZero _
      (fun _ hq m ↦ isZero_cechCohomology_restrictIntCochainComplexPresheaf_homology hY L hq m) n ≪≫
    (Topology.cechCohomology Y (ModuleCat.{u} k) n).mapIso
      (restrictIntCochainComplexPresheafHomologyZeroIso L)

/-- The isomorphism `cechHypercohomologyIsoCechCohomologyFlatSections` is
`TauCeti.Topology.cechHypercohomologyIsoCechCohomologyHomologyZero` followed by the map of Čech
cohomology given by `restrictIntCochainComplexPresheafHomologyZeroIso L`. -/
lemma cechHypercohomologyIsoCechCohomologyFlatSections_hom (hY : LocallyContractibleSpace Y)
    (n : ℕ) :
    (cechHypercohomologyIsoCechCohomologyFlatSections L hY n).hom =
      (Topology.cechHypercohomologyIsoCechCohomologyHomologyZero _
          (fun _ hq m ↦ isZero_cechCohomology_restrictIntCochainComplexPresheaf_homology hY L hq m)
          n).hom ≫
        (Topology.cechCohomology Y (ModuleCat.{u} k) n).map
          (restrictIntCochainComplexPresheafHomologyZeroIso L).hom :=
  (rfl)

/-- The inverse of `cechHypercohomologyIsoCechCohomologyFlatSections` is the map of Čech
cohomology given by the inverse of `restrictIntCochainComplexPresheafHomologyZeroIso L`, followed
by the inverse of `TauCeti.Topology.cechHypercohomologyIsoCechCohomologyHomologyZero`. -/
lemma cechHypercohomologyIsoCechCohomologyFlatSections_inv (hY : LocallyContractibleSpace Y)
    (n : ℕ) :
    (cechHypercohomologyIsoCechCohomologyFlatSections L hY n).inv =
      (Topology.cechCohomology Y (ModuleCat.{u} k) n).map
          (restrictIntCochainComplexPresheafHomologyZeroIso L).inv ≫
        (Topology.cechHypercohomologyIsoCechCohomologyHomologyZero _
          (fun _ hq m ↦ isZero_cechCohomology_restrictIntCochainComplexPresheaf_homology hY L hq m)
          n).inv :=
  (rfl)

/-- The isomorphism `cechHypercohomologyIsoCechCohomologyFlatSections` is natural in the local
system: it takes the map of Čech hypercohomology given by a morphism `η : L ⟶ K` of local systems
to the map of Čech cohomology given by the morphism of sheaves of flat sections. -/
@[reassoc]
lemma cechHypercohomologyIsoCechCohomologyFlatSections_hom_naturality
    (hY : LocallyContractibleSpace Y) {K : LocalCoefficientSystem.{u, u, u} k Y} (η : L ⟶ K)
    (n : ℕ) :
    (Topology.cechHypercohomology Y (ModuleCat.{u} k) n).map
        (restrictIntCochainComplexPresheafMap η) ≫
        (cechHypercohomologyIsoCechCohomologyFlatSections K hY n).hom =
      (cechHypercohomologyIsoCechCohomologyFlatSections L hY n).hom ≫
        (Topology.cechCohomology Y (ModuleCat.{u} k) n).map (flatSectionsMap η).hom := by
  simp only [cechHypercohomologyIsoCechCohomologyFlatSections, Iso.trans_hom, Functor.mapIso_hom]
  rw [Topology.cechHypercohomologyIsoCechCohomologyHomologyZero_hom_naturality_assoc
      (hH := fun _ hq m ↦
        isZero_cechCohomology_restrictIntCochainComplexPresheaf_homology hY L hq m),
    Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  -- `(α ≪≫ β).hom` is `α.hom ≫ β.hom` by definition; `Iso.trans_hom` does not rewrite here, since
  -- the two isomorphisms meet at `restrictCohomologyPresheaf _ 0` in two universe forms
  exact (restrictIntCochainComplexPresheafHomologyIso_hom_naturality_assoc _ η 0 _).trans
    (congrArg _ (restrictCohomologyPresheafZeroIso_hom_naturality _ η))

end TauCeti.LocalCoefficientSystem
