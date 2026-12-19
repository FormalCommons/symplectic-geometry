/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Cech.Singular.FlatSections
public import SymplecticGeometry.Topology.Sheaves.Cech.Singular.Hypercohomology

/-!
# Čech cohomology of flat sections and singular cohomology with local coefficients

Let `Y` be a paracompact normal (for instance paracompact Hausdorff), locally contractible space
and `L` a local system of `k`-modules on `Y`. This file defines the isomorphism
`TauCeti.LocalCoefficientSystem.cechSingularIso L hY n` from the Čech cohomology in degree `n` of
the sheaf of flat sections of `L` to the singular cohomology `H^n(Y; L)`. Both sides are the Čech
hypercohomology in degree `n` of the presheaf of cochain complexes `V ↦ C^•(V; L|V)`: the first by
`TauCeti.LocalCoefficientSystem.cechHypercohomologyIsoCechCohomologyFlatSections`, which uses that
`Y` is locally contractible, and the second by
`TauCeti.LocalCoefficientSystem.cohomologyIsoCechHypercohomology`, which holds on every space.

## Main definitions

* `TauCeti.LocalCoefficientSystem.cechSingularIso L hY n`: the composite of the inverses of these
  two isomorphisms.

## Main results

* `TauCeti.LocalCoefficientSystem.cechSingularIso_hom` and
  `TauCeti.LocalCoefficientSystem.cechSingularIso_inv`: the two directions as composites.
* `TauCeti.LocalCoefficientSystem.cechSingularIso_hom_naturality`: the isomorphism is natural in
  the local system; it takes the map of Čech cohomology given by the morphism of sheaves of flat
  sections `flatSectionsMap η` to the change of coefficients `cohomologyCoefficientMap η n`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.H (cohomology with
  local coefficients).
* [R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982], §8, for the
  analogous comparison of Čech and de Rham cohomology through a double complex.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti.LocalCoefficientSystem

variable {k : Type u} [CommRing k] {Y : TopCat.{u}} (L : LocalCoefficientSystem.{u, u, u} k Y)
  [ParacompactSpace Y] [NormalSpace Y]

/-- **Čech cohomology of flat sections is singular cohomology with local coefficients.** On a
paracompact normal, locally contractible space `Y`, for instance a paracompact Hausdorff locally
contractible space, and for a local system `L` of `k`-modules, the Čech cohomology in degree `n`
of the sheaf of flat sections of `L` is isomorphic to the singular cohomology `H^n(Y; L)`. -/
def cechSingularIso (hY : LocallyContractibleSpace Y) (n : ℕ) :
    (Topology.cechCohomology Y (ModuleCat.{u} k) n).obj L.flatSectionsSheaf.presheaf ≅
      cohomology L n :=
  (cechHypercohomologyIsoCechCohomologyFlatSections L hY n).symm ≪≫
    (cohomologyIsoCechHypercohomology L n).symm

lemma cechSingularIso_hom (hY : LocallyContractibleSpace Y) (n : ℕ) :
    (cechSingularIso L hY n).hom =
      (cechHypercohomologyIsoCechCohomologyFlatSections L hY n).inv ≫
        (cohomologyIsoCechHypercohomology L n).inv :=
  (rfl)

lemma cechSingularIso_inv (hY : LocallyContractibleSpace Y) (n : ℕ) :
    (cechSingularIso L hY n).inv =
      (cohomologyIsoCechHypercohomology L n).hom ≫
        (cechHypercohomologyIsoCechCohomologyFlatSections L hY n).hom :=
  (rfl)

/-- The isomorphism `cechSingularIso` is natural in the local system: for a morphism
`η : L ⟶ K` of local systems, it takes the map of Čech cohomology given by the morphism of
sheaves of flat sections to the change of coefficients `cohomologyCoefficientMap η n`. -/
@[reassoc]
lemma cechSingularIso_hom_naturality (hY : LocallyContractibleSpace Y)
    {K : LocalCoefficientSystem.{u, u, u} k Y} (η : L ⟶ K) (n : ℕ) :
    (Topology.cechCohomology Y (ModuleCat.{u} k) n).map (flatSectionsMap η).hom ≫
        (cechSingularIso K hY n).hom =
      (cechSingularIso L hY n).hom ≫ cohomologyCoefficientMap η n := by
  rw [← cancel_epi (cechSingularIso L hY n).inv, Iso.inv_hom_id_assoc, cechSingularIso_inv,
    cechSingularIso_hom, Category.assoc,
    ← cechHypercohomologyIsoCechCohomologyFlatSections_hom_naturality_assoc,
    ← cohomologyIsoCechHypercohomology_hom_naturality_assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id, Category.comp_id]

end TauCeti.LocalCoefficientSystem
