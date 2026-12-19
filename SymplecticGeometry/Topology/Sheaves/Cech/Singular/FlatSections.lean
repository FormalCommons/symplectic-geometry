/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Cohomology.Twisted.Direct.FlatSections
public import SymplecticGeometry.Topology.Sheaves.Cech.Hypercohomology.DegreeZero

/-!
# Čech cohomology of flat sections and Čech hypercohomology of twisted cochains

Let `L` be a local system of `k`-modules on a paracompact Hausdorff (more generally, paracompact
normal), locally contractible space `Y`. The presheaf of `ℤ`-indexed singular cochain complexes
`V ↦ C^•(V; L|V)` (`TauCeti.LocalCoefficientSystem.restrictIntCochainComplexPresheaf L`) vanishes
in negative degrees; its cohomology presheaf in degree `0` is the presheaf of flat sections of `L`
(`TauCeti.LocalCoefficientSystem.restrictCohomologyPresheafZeroIso`); and in positive degree its
cohomology presheaf `V ↦ H^q(V; L|V)` is zero on the empty open and has every section vanishing
near each point (`TauCeti.LocalCoefficientSystem.exists_restrictCohomologyPresheaf_map_eq_zero`),
since `Y` is locally contractible. So
`TauCeti.Topology.cechHypercohomologyIsoCechCohomologyHomologyZero` identifies the Čech
hypercohomology of the cochain presheaf in degree `n` with the Čech cohomology in degree `n` of
the sheaf of flat sections:
`TauCeti.LocalCoefficientSystem.cechHypercohomologyIsoCechCohomologyFlatSections`. It is natural
in `L`
(`TauCeti.LocalCoefficientSystem.cechHypercohomologyIsoCechCohomologyFlatSections_hom_naturality`),
by the naturality of the general comparison and that of
`TauCeti.LocalCoefficientSystem.restrictCohomologyPresheafZeroIso`.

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

variable {k : Type u} [CommRing k] {Y : TopCat.{u}} (L : LocalCoefficientSystem.{u, u, u} k Y)

/-- In positive degree, the cohomology of the cochains on the empty open vanishes. -/
private lemma isZero_homology_restrictIntCochainComplexPresheaf_obj_bot (q : ℤ) (hq : 0 < q) :
    IsZero (((restrictIntCochainComplexPresheaf L).obj (op ⊥)).homology q) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hq.le
  exact (isZero_restrictCohomologyPresheaf_obj_bot L n).of_iso
    ((restrictIntCochainComplexPresheafHomologyIso L n).app (op ⊥))

/-- On a locally contractible space, in positive degree, every section of the cohomology presheaf
of the cochains vanishes near each point of its domain. -/
private lemma exists_restrictIntCochainComplexPresheaf_homology_map_eq_zero
    (hY : LocallyContractibleSpace Y) (q : ℤ) (hq : 0 < q) (W : Opens Y)
    (s : (restrictIntCochainComplexPresheaf L ⋙
      HomologicalComplex.homologyFunctor _ _ q).obj (op W)) (x : Y) (hx : x ∈ W) :
    ∃ (V : Opens Y) (hVW : V ≤ W), x ∈ V ∧
      (restrictIntCochainComplexPresheaf L ⋙
        HomologicalComplex.homologyFunctor _ _ q).map (homOfLE hVW).op s = 0 := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hq.le
  let e := restrictIntCochainComplexPresheafHomologyIso L n
  obtain ⟨V, hVW, hxV, h⟩ := exists_restrictCohomologyPresheaf_map_eq_zero L hY (by omega) W
    (e.hom.app (op W) s) x hx
  refine ⟨V, hVW, hxV, ?_⟩
  rw [← ModuleCat.comp_apply, ← e.hom.naturality, ModuleCat.comp_apply] at h
  exact (ModuleCat.mono_iff_injective (e.hom.app (op V))).1 inferInstance
    (h.trans (map_zero _).symm)

variable [ParacompactSpace Y] [NormalSpace Y]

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
      (isZero_homology_restrictIntCochainComplexPresheaf_obj_bot L)
      (exists_restrictIntCochainComplexPresheaf_homology_map_eq_zero L hY) n ≪≫
    (Topology.cechCohomology Y (ModuleCat.{u} k) n).mapIso
      (restrictIntCochainComplexPresheafHomologyIso L 0 ≪≫ restrictCohomologyPresheafZeroIso L)

/-- The isomorphism `cechHypercohomologyIsoCechCohomologyFlatSections` is natural in the local
system: it takes the map of Čech hypercohomology given by a morphism `η : L ⟶ K` of local systems
to the map of Čech cohomology given by the morphism of sheaves of flat sections. -/
lemma cechHypercohomologyIsoCechCohomologyFlatSections_hom_naturality
    (hY : LocallyContractibleSpace Y) {K : LocalCoefficientSystem.{u, u, u} k Y} (η : L ⟶ K)
    (n : ℕ) :
    (Topology.cechHypercohomology Y (ModuleCat.{u} k) n).map
        (restrictIntCochainComplexPresheafMap η) ≫
        (cechHypercohomologyIsoCechCohomologyFlatSections K hY n).hom =
      (cechHypercohomologyIsoCechCohomologyFlatSections L hY n).hom ≫
        (Topology.cechCohomology Y (ModuleCat.{u} k) n).map (flatSectionsMap η).hom := by
  simp only [cechHypercohomologyIsoCechCohomologyFlatSections, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, Topology.cechHypercohomologyIsoCechCohomologyHomologyZero_hom_naturality
      (h₀ := isZero_homology_restrictIntCochainComplexPresheaf_obj_bot L)
      (hQ := exists_restrictIntCochainComplexPresheaf_homology_map_eq_zero L hY),
    Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  -- `(α ≪≫ β).hom` is `α.hom ≫ β.hom` by definition; `Iso.trans_hom` does not rewrite here, since
  -- the two isomorphisms meet at `restrictCohomologyPresheaf _ 0` in two universe forms
  exact (restrictIntCochainComplexPresheafHomologyIso_hom_naturality_assoc _ η 0 _).trans
    (congrArg _ (restrictCohomologyPresheafZeroIso_hom_naturality _ η))

end TauCeti.LocalCoefficientSystem
