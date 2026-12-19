/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Sheaves.Cech.LocallyZero
public import SymplecticGeometry.AlgebraicTopology.Cohomology.Twisted.Direct.Presheaf

/-!
# Čech cohomology of local singular cohomology on a locally contractible space

For a local system `L` of `k`-modules on a space `Y`, the presheaf
`TauCeti.LocalCoefficientSystem.restrictCohomologyPresheaf L q`, `V ↦ H^q(V; L|V)`, is zero on
the empty set, and in positive degree `q` each of its sections vanishes near every point of its
domain when `Y` is locally contractible
(`TauCeti.LocalCoefficientSystem.exists_restrictCohomologyPresheaf_map_eq_zero`). These are the
hypotheses of Tau Ceti's `TauCeti.Topology.isZero_cechCohomology_obj_of_locally_eq_zero`, so on
a paracompact normal (for instance a paracompact Hausdorff) locally contractible space the Čech
cohomology of this presheaf vanishes in every degree when `q > 0`:
`TauCeti.LocalCoefficientSystem.isZero_cechCohomology_restrictCohomologyPresheaf`. Through
`TauCeti.LocalCoefficientSystem.restrictIntCochainComplexPresheafHomologyIso`, the same holds for
the cohomology presheaves of the `ℤ`-indexed cochain presheaf in positive degrees:
`TauCeti.LocalCoefficientSystem.isZero_cechCohomology_restrictIntCochainComplexPresheaf_homology`.

This is the vanishing of the higher rows of the Čech–singular double complex of
`SymplecticGeometry.Topology.Sheaves.Cech.Singular.Basic` after refinement, which underlies the
comparison of Čech and singular cohomology with values in `L`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Cambridge University Press, 2002, Section 3.H (cohomology with local coefficients).
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace TauCeti.LocalCoefficientSystem

/-- On a paracompact normal, locally contractible space `Y`, the presheaf `V ↦ H^q(V; L|V)` of
singular cohomology with values in a local system `L` has zero Čech cohomology in every degree
`n`, for every positive degree `q`. -/
theorem isZero_cechCohomology_restrictCohomologyPresheaf {k : Type u} [CommRing k]
    {Y : TopCat.{u}} [ParacompactSpace Y] [NormalSpace Y] (hY : LocallyContractibleSpace Y)
    (L : LocalCoefficientSystem.{u, u, u} k Y) {q : ℕ} (hq : q ≠ 0) (n : ℕ) :
    IsZero ((TauCeti.Topology.cechCohomology Y (ModuleCat.{u} k) n).obj
      (restrictCohomologyPresheaf L q)) :=
  TauCeti.Topology.isZero_cechCohomology_obj_of_locally_eq_zero _
    (isZero_restrictCohomologyPresheaf_obj_bot L q)
    (exists_restrictCohomologyPresheaf_map_eq_zero L hY hq) n

/-- On a paracompact normal, locally contractible space `Y`, the cohomology presheaves of the
`ℤ`-indexed cochain presheaf `restrictIntCochainComplexPresheaf L` in positive degrees have
zero Čech cohomology in every degree. -/
theorem isZero_cechCohomology_restrictIntCochainComplexPresheaf_homology {k : Type u}
    [CommRing k] {Y : TopCat.{u}} [ParacompactSpace Y] [NormalSpace Y]
    (hY : LocallyContractibleSpace Y) (L : LocalCoefficientSystem.{u, u, u} k Y) {q : ℤ}
    (hq : 0 < q) (n : ℕ) :
    IsZero ((TauCeti.Topology.cechCohomology Y (ModuleCat.{u} k) n).obj
      (restrictIntCochainComplexPresheaf L ⋙ HomologicalComplex.homologyFunctor _ _ q)) := by
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hq.le
  exact (isZero_cechCohomology_restrictCohomologyPresheaf hY L (by omega) n).of_iso
    ((TauCeti.Topology.cechCohomology Y _ n).mapIso
      (restrictIntCochainComplexPresheafHomologyIso L q))

end TauCeti.LocalCoefficientSystem

end
