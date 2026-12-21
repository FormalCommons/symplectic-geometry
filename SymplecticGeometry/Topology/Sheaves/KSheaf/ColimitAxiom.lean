/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Sheaves.KSheaf.ShortExact

/-!
# The colimit axiom for homotopy K-sheaves and acyclic K-presheaves

The third axiom of a homotopy K-sheaf (Pardon, Definition A.2.5,
`TopCat.KPresheaf.IsHomotopyKSheaf`) asks that, for every compact set `K`, the map to `F(K)` from
a colimit of the `F(K')` over the compact neighbourhoods `K'` of `K` be a quasi-isomorphism. Tau
Ceti isolates that axiom as the property `TopCat.KPresheaf.colimitAxiomProperty` of K-presheaves
of cochain complexes, and shows that it is closed under isomorphisms, extensions and shifts, and
passes to finite total complexes (`TopCat.KPresheaf.colimitAxiomProperty_totalComplex`). This file
records that homotopy K-sheaves, and so K-presheaves of acyclic complexes, have this property.

## Main results

* `TopCat.KPresheaf.IsHomotopyKSheaf.colimitAxiomProperty`: a homotopy K-sheaf satisfies the
  colimit axiom.
* `TopCat.KPresheaf.colimitAxiomProperty_of_acyclic`: so does a K-presheaf of acyclic complexes.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.2, Definition A.2.5.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex

universe w v u

namespace TopCat.KPresheaf

variable {X : TopCat.{w}} {C : Type u} [Category.{v} C] [Abelian C]

/-- A homotopy K-sheaf satisfies the colimit axiom. -/
theorem IsHomotopyKSheaf.colimitAxiomProperty [T2Space X] {F : KPresheaf (CochainComplex C ℤ) X}
    (hF : F.IsHomotopyKSheaf) : colimitAxiomProperty X C F :=
  (colimitAxiomProperty_iff F).2 hF.exists_isColimit_quasiIso_desc

variable [T2Space X] [HasFilteredColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C]
  [WeaklyLocallyCompactSpace X]

/-- A K-presheaf of acyclic cochain complexes satisfies the colimit axiom. -/
theorem colimitAxiomProperty_of_acyclic {F : KPresheaf (CochainComplex C ℤ) X}
    (hF : ∀ K : Compacts X, (F.obj (op K)).Acyclic) : colimitAxiomProperty X C F :=
  (isHomotopyKSheaf_of_acyclic hF).colimitAxiomProperty

end TopCat.KPresheaf

end
