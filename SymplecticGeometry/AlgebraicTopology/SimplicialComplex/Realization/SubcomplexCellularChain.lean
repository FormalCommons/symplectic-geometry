/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Cellular.Subcomplex
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.CWSubcomplex
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.SubcomplexMap
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.RelativeChain
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Naturality

/-!
# Cellular chains of the polyhedron of a subcomplex

Let `K` be an abstract simplicial complex on a linearly ordered vertex type, and `M` a family of
finite vertex sets closed under nonempty subsets. The polyhedron of `M` in `|K|` is a CW
subcomplex of `|K|` (`AbstractSimplicialComplex.realizationSubcomplex K M`), whose `n`-cells are
the faces of `K` with `n + 1` vertices that lie in `M`. This file identifies its cellular chain
complex with the complex `TauCeti.orderedSimplicialChainComplexOn K R M` of ordered simplicial
chains of `K` supported on `M`, compatibly with Tau Ceti's identification
`TauCeti.cellularChainComplexRealizationIso` of the cellular chains of `|K|` with the ordered
chains of `K`.

In each degree the identification sends the cellular basis vector of a cell to that ordered
simplex with the coefficient `sₙ = TauCeti.realizationChainScale R n`, exactly as Tau Ceti's
absolute `TauCeti.cellularChainRealizationLinearEquiv` does. So, followed by the inclusion of the
chains supported on `M` into all chains, it is the cellular chain map of the inclusion of the
subcomplex followed by the absolute identification. Since that inclusion of chains is injective,
this square forces the identification to commute with the differentials.

## Main definitions and results

* `TauCeti.cellularChainRealizationSubcomplexLinearEquiv K R M n`: the cellular chain group of
  the polyhedron of `M` in degree `n` is the module of `n`-chains of `K` supported on `M`; on the
  cellular basis it is given by
  `TauCeti.coe_cellularChainRealizationSubcomplexLinearEquiv_cellularChainBasis`.
* `TauCeti.cellularChainRealizationSubcomplexLinearEquiv_apply_realizationCellEquiv`: the
  coefficient of a cell in the image of a cellular chain is its cellular coordinate times `sₙ`.
* `TauCeti.coe_cellularChainRealizationSubcomplexLinearEquiv`: as a chain of `K`, the image of a
  cellular chain of the polyhedron of `M` is the image under Tau Ceti's
  `TauCeti.cellularChainRealizationLinearEquiv` of its pushforward to `|K|`.
* `TauCeti.cellularChainComplexRealizationSubcomplexIso K R M`: the isomorphism of chain
  complexes between the cellular chains of the polyhedron of `M` and
  `TauCeti.orderedSimplicialChainComplexOn K R M`.
* `TauCeti.cellularChainComplexRealizationSubcomplexIso_hom_comp_ι`: composed with
  `TauCeti.orderedSimplicialChainComplexOnι`, it is the cellular chain map of the inclusion of the
  subcomplex followed by `TauCeti.cellularChainComplexRealizationIso K R`.
* `TauCeti.cellularChainComplexRealizationSubcomplexIso_hom_naturality`: the identification is
  natural in simplicial maps `f : K → K'` with `M.map f ≤ M'`: it carries the cellular chain map
  of the restriction of `|f|` to the polyhedra
  (`AbstractSimplicialComplex.realizationSubcomplexMap`) to
  `TauCeti.orderedSimplicialChainComplexOnMap`.

The construction of the chain isomorphism from its components follows Tau Ceti's
`TauCeti.cellularChainComplexRealizationIso`; its compatibility with the differentials is deduced
from the absolute one rather than recomputed from incidence numbers. Its naturality is deduced
in the same way from Tau Ceti's
`PreAbstractSimplicialComplex.SimplicialMap.cellularChainComplexRealizationIso_hom_naturality`,
since both composites of the restricted map with the inclusions into `|K'|` agree.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 2.1 (simplicial chains, relative
  groups) and Section 2.2 (cellular chains and the cellular boundary formula; Theorem 2.35).
-/

public section

noncomputable section

open CategoryTheory Set Topology Topology.RelCWComplex Finsupp

universe u

namespace TauCeti

open _root_.AbstractSimplicialComplex OrderedSimplicialChain

variable {ι : Type u} [LinearOrder ι] (K : _root_.AbstractSimplicialComplex ι)
  (R : Type u) [Ring R] (M : PreAbstractSimplicialComplex ι)

/-- The cellular chain group in degree `n` of the polyhedron of `M` in `|K|` is the module of
ordered simplicial `n`-chains of `K` supported on `M`: the cellular basis vector of a cell goes to
that cell with coefficient `sₙ = TauCeti.realizationChainScale R n`. -/
def cellularChainRealizationSubcomplexLinearEquiv (n : ℕ) :
    letI := realizationCWComplex K
    (cellularChainGroup (realizationSubcomplex K M : Set (Realization K)) (ModuleCat.of R R) n :
        ModuleCat R) ≃ₗ[R] supportedOn K R M n :=
  letI := realizationCWComplex K
  (cellularChainBasis (realizationSubcomplex K M : Set (Realization K)) R n).equiv
    ((Module.Basis.ofRepr ((LinearEquiv.ofEq _ _ (supportedOn_def M n)).trans
        (supportedEquivFinsupp (M := R) (R := R)
          {c : RealizationCell K n | c.val.val ∈ M}))).unitsSMul
      fun _ ↦ realizationChainScale R n)
    ((realizationCellEquiv K n).subtypeEquiv
      (q := (· ∈ {c : RealizationCell K n | c.val.val ∈ M})) mem_realizationSubcomplex_I_iff)

variable {K R M}

/-- As a chain of `K`, the image of the cellular basis vector of an `n`-cell of the polyhedron
of `M` is that cell, read through `realizationCellEquiv`, with coefficient
`sₙ = TauCeti.realizationChainScale R n`. -/
theorem coe_cellularChainRealizationSubcomplexLinearEquiv_cellularChainBasis {n : ℕ}
    (i : letI := realizationCWComplex K; (realizationSubcomplex K M).I n) :
    letI := realizationCWComplex K
    (cellularChainRealizationSubcomplexLinearEquiv K R M n
        (cellularChainBasis (realizationSubcomplex K M : Set (Realization K)) R n i) :
        OrderedSimplicialChain K R n) =
      single (realizationCellEquiv K n i.val) (realizationChainScale R n : R) := by
  let := realizationCWComplex K
  simp only [cellularChainRealizationSubcomplexLinearEquiv, Module.Basis.equiv_apply,
    Module.Basis.unitsSMul_apply, Module.Basis.coe_ofRepr, Units.smul_def, Submodule.coe_smul,
    LinearEquiv.symm_trans_apply, LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply,
    supportedEquivFinsupp_symm_single, smul_single, smul_eq_mul, mul_one]
  rw [Equiv.subtypeEquiv_apply]

/-- The coefficient of the cell of `|K|` given by an `n`-cell `j` of the polyhedron of `M`, in the
image of a cellular chain `x` under `TauCeti.cellularChainRealizationSubcomplexLinearEquiv`, is
the coordinate of `x` at `j` times `sₙ = TauCeti.realizationChainScale R n`. -/
theorem cellularChainRealizationSubcomplexLinearEquiv_apply_realizationCellEquiv {n : ℕ}
    (x : letI := realizationCWComplex K
      (cellularChainGroup (realizationSubcomplex K M : Set (Realization K)) (ModuleCat.of R R) n :
        ModuleCat R))
    (j : letI := realizationCWComplex K; (realizationSubcomplex K M).I n) :
    letI := realizationCWComplex K
    (cellularChainRealizationSubcomplexLinearEquiv K R M n x : OrderedSimplicialChain K R n)
        (realizationCellEquiv K n j.val) =
      (cellularChainBasis (realizationSubcomplex K M : Set (Realization K)) R n).repr x j *
        realizationChainScale R n := by
  let := realizationCWComplex K
  refine LinearMap.congr_fun ((cellularChainBasis _ R n).ext
    (f₁ := FunLike.evalLinearMap R (OrderedSimplicialChain K R n)
        (realizationCellEquiv K n j.val) ∘ₗ
      (supportedOn K R M n).subtype ∘ₗ
      (cellularChainRealizationSubcomplexLinearEquiv K R M n).toLinearMap)
    (f₂ := LinearMap.smulRight (FunLike.evalLinearMap R (_ →₀ R) j ∘ₗ
      (cellularChainBasis (realizationSubcomplex K M : Set (Realization K)) R n).repr.toLinearMap)
      (realizationChainScale R n : R)) fun i ↦ ?_) x
  simp only [LinearMap.comp_apply, LinearMap.smulRight_apply, LinearEquiv.coe_toLinearMap,
    Submodule.subtype_apply, FunLike.evalLinearMap_apply,
    coe_cellularChainRealizationSubcomplexLinearEquiv_cellularChainBasis, Module.Basis.repr_self,
    smul_eq_mul]
  classical
  simp only [Finsupp.single_apply, (realizationCellEquiv K n).injective.eq_iff, Subtype.ext_iff]
  split_ifs <;> simp

/-- As a chain of `K`, the image of a cellular chain of the polyhedron of `M` is the image under
`TauCeti.cellularChainRealizationLinearEquiv` of its pushforward along the inclusion of the
polyhedron of `M` into `|K|`. -/
theorem coe_cellularChainRealizationSubcomplexLinearEquiv (n : ℕ)
    (x : letI := realizationCWComplex K
      (cellularChainGroup (realizationSubcomplex K M : Set (Realization K)) (ModuleCat.of R R) n :
        ModuleCat R)) :
    letI := realizationCWComplex K
    (cellularChainRealizationSubcomplexLinearEquiv K R M n x : OrderedSimplicialChain K R n) =
      cellularChainRealizationLinearEquiv K R n
        (cellularChainGroupMap (realizationSubcomplex K M : Set (Realization K))
          (univ : Set (Realization K)) (realizationSubcomplex K M).isCellular_inclusion
          (ModuleCat.of R R) n x) := by
  let := realizationCWComplex K
  have h : (supportedOn K R M n).subtype ∘ₗ
        (cellularChainRealizationSubcomplexLinearEquiv K R M n).toLinearMap =
      (cellularChainRealizationLinearEquiv K R n).toLinearMap ∘ₗ
        (cellularChainGroupMap (realizationSubcomplex K M : Set (Realization K))
          (univ : Set (Realization K)) (realizationSubcomplex K M).isCellular_inclusion
          (ModuleCat.of R R) n).hom := by
    refine (cellularChainBasis _ R n).ext fun i ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.subtype_apply]
    rw [coe_cellularChainRealizationSubcomplexLinearEquiv_cellularChainBasis,
      RelCWComplex.Subcomplex.cellularChainGroupMap_inclusion_cellularChainBasis,
      ← (realizationCellEquiv K n).symm_apply_apply i.val,
      cellularChainRealizationLinearEquiv_cellularChainBasis, Equiv.apply_symm_apply]
  exact LinearMap.congr_fun h x

variable (K R M)

/-- In each degree, `TauCeti.cellularChainRealizationSubcomplexLinearEquiv` followed by the
inclusion of the chains supported on `M` into all chains is the cellular chain map of the
inclusion of the polyhedron of `M` into `|K|` followed by
`TauCeti.cellularChainComplexRealizationIso`. -/
@[reassoc]
private theorem cellularChainRealizationSubcomplexLinearEquiv_comp_ι_f (n : ℕ) :
    letI := realizationCWComplex K
    eqToHom (cellularChainComplex_X _ _ n) ≫
        (cellularChainRealizationSubcomplexLinearEquiv K R M n).toModuleIso.hom ≫
          eqToHom (orderedSimplicialChainComplexOn_X R M n).symm ≫
            (orderedSimplicialChainComplexOnι R M).f n =
      (cellularChainComplexMap (realizationSubcomplex K M : Set (Realization K))
          (univ : Set (Realization K)) (realizationSubcomplex K M).isCellular_inclusion
          (ModuleCat.of R R)).f n ≫
        (cellularChainComplexRealizationIso K R).hom.f n := by
  let := realizationCWComplex K
  simp only [orderedSimplicialChainComplexOnι_f, cellularChainComplexMap_f,
    cellularChainComplexRealizationIso_hom_f, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  congr 1
  simp only [← Category.assoc]
  congr 1
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦
    coe_cellularChainRealizationSubcomplexLinearEquiv n x)

/-- **The cellular chain complex of the polyhedron of a subcomplex is the complex of ordered
simplicial chains supported on it.** In degree `n` the cellular basis vector of a cell goes to that
cell with coefficient `sₙ = TauCeti.realizationChainScale R n`
(`TauCeti.coe_cellularChainRealizationSubcomplexLinearEquiv_cellularChainBasis`). -/
def cellularChainComplexRealizationSubcomplexIso :
    letI := realizationCWComplex K
    cellularChainComplex (realizationSubcomplex K M : Set (Realization K)) (ModuleCat.of R R) ≅
      orderedSimplicialChainComplexOn K R M :=
  letI := realizationCWComplex K
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ eqToIso (cellularChainComplex_X _ _ n) ≪≫
      (cellularChainRealizationSubcomplexLinearEquiv K R M n).toModuleIso ≪≫
        eqToIso (orderedSimplicialChainComplexOn_X R M n).symm) (by
      rintro _ n rfl
      -- The inclusion of the chains supported on `M` is a monomorphism, and after it both sides
      -- become the corresponding sides of the commuting square of the absolute isomorphism.
      rw [← cancel_mono ((orderedSimplicialChainComplexOnι R M).f n)]
      simp only [Iso.trans_hom, eqToIso.hom, Category.assoc]
      rw [← (orderedSimplicialChainComplexOnι R M).comm,
        cellularChainRealizationSubcomplexLinearEquiv_comp_ι_f_assoc,
        (cellularChainComplexRealizationIso K R).hom.comm, HomologicalComplex.Hom.comm_assoc,
        cellularChainRealizationSubcomplexLinearEquiv_comp_ι_f])

/-- In degree `n`, the isomorphism `TauCeti.cellularChainComplexRealizationSubcomplexIso` is
`TauCeti.cellularChainRealizationSubcomplexLinearEquiv`, up to the identifications of the chain
groups. -/
theorem cellularChainComplexRealizationSubcomplexIso_hom_f (n : ℕ) :
    letI := realizationCWComplex K
    (cellularChainComplexRealizationSubcomplexIso K R M).hom.f n =
      eqToHom (cellularChainComplex_X _ _ n) ≫
        (cellularChainRealizationSubcomplexLinearEquiv K R M n).toModuleIso.hom ≫
          eqToHom (orderedSimplicialChainComplexOn_X R M n).symm :=
  (rfl)

/-- In degree `n`, the inverse of `TauCeti.cellularChainComplexRealizationSubcomplexIso` is the
inverse of `TauCeti.cellularChainRealizationSubcomplexLinearEquiv`, up to the identifications of
the chain groups. -/
theorem cellularChainComplexRealizationSubcomplexIso_inv_f (n : ℕ) :
    letI := realizationCWComplex K
    (cellularChainComplexRealizationSubcomplexIso K R M).inv.f n =
      eqToHom (orderedSimplicialChainComplexOn_X R M n) ≫
        (cellularChainRealizationSubcomplexLinearEquiv K R M n).toModuleIso.inv ≫
          eqToHom (cellularChainComplex_X _ _ n).symm :=
  (rfl)

/-- The identification of the cellular chains of the polyhedron of `M` with the ordered chains
supported on `M`, followed by the inclusion of these into all ordered chains of `K`, is the
cellular chain map of the inclusion of the polyhedron of `M` into `|K|` followed by Tau Ceti's
identification `TauCeti.cellularChainComplexRealizationIso` of the cellular chains of `|K|` with
the ordered chains of `K`. -/
@[reassoc]
theorem cellularChainComplexRealizationSubcomplexIso_hom_comp_ι :
    letI := realizationCWComplex K
    (cellularChainComplexRealizationSubcomplexIso K R M).hom ≫
        orderedSimplicialChainComplexOnι R M =
      cellularChainComplexMap (realizationSubcomplex K M : Set (Realization K))
          (univ : Set (Realization K)) (realizationSubcomplex K M).isCellular_inclusion
          (ModuleCat.of R R) ≫
        (cellularChainComplexRealizationIso K R).hom := by
  let := realizationCWComplex K
  ext n : 1
  simp only [HomologicalComplex.comp_f, cellularChainComplexRealizationSubcomplexIso_hom_f,
    Category.assoc]
  exact cellularChainRealizationSubcomplexLinearEquiv_comp_ι_f K R M n
section Naturality

variable {K R M} {κ : Type u} [LinearOrder κ] {K' : _root_.AbstractSimplicialComplex κ}
  (f : PreAbstractSimplicialComplex.SimplicialMap
    K.toPreAbstractSimplicialComplex K'.toPreAbstractSimplicialComplex)
  {M' : PreAbstractSimplicialComplex κ}

/-- **The identification of the cellular chains of the polyhedron of a subcomplex is natural.**
For a simplicial map `f : K → K'` with `M.map f ≤ M'`, the cellular chain map of the restriction
of `|f|` to the polyhedra of `M` and `M'` (`AbstractSimplicialComplex.realizationSubcomplexMap`)
corresponds, under `TauCeti.cellularChainComplexRealizationSubcomplexIso`, to the chain map
`TauCeti.orderedSimplicialChainComplexOnMap` of `f` on chains supported on `M`. -/
@[reassoc]
theorem cellularChainComplexRealizationSubcomplexIso_hom_naturality (hM : M.map f ≤ M') :
    letI := realizationCWComplex K
    letI := realizationCWComplex K'
    cellularChainComplexMap (realizationSubcomplex K M : Set (Realization K))
        (realizationSubcomplex K' M' : Set (Realization K'))
        (isCellular_realizationSubcomplexMap f hM) (ModuleCat.of R R) ≫
        (cellularChainComplexRealizationSubcomplexIso K' R M').hom =
      (cellularChainComplexRealizationSubcomplexIso K R M).hom ≫
        orderedSimplicialChainComplexOnMap R f hM := by
  let := realizationCWComplex K
  let := realizationCWComplex K'
  -- Both composites of the restriction of `|f|` with the inclusions into `|K'|` are the
  -- restriction of `|f|` to the polyhedron of `M`.
  have hmap : realizationSubcomplexMap f hM ≫
        TopCat.ofHom (ContinuousMap.inclusion (realizationSubcomplex K' M').subset_complex) =
      TopCat.ofHom (ContinuousMap.inclusion (realizationSubcomplex K M).subset_complex) ≫
        TopCat.ofHom (f.realizationMap.restrictPreimage univ) := by
    refine TopCat.hom_ext (ContinuousMap.ext fun x ↦ Subtype.ext ?_)
    exact coe_realizationSubcomplexMap_apply f hM x
  have hcongr : ∀ {g₁ g₂ : TopCat.of (realizationSubcomplex K M : Set (Realization K)) ⟶
      TopCat.of (univ : Set (Realization K'))} (h₁ : IsCellular _ _ g₁) (h₂ : IsCellular _ _ g₂),
      g₁ = g₂ → cellularChainComplexMap _ _ h₁ (ModuleCat.of R R) =
        cellularChainComplexMap _ _ h₂ (ModuleCat.of R R) := by
    rintro _ _ _ _ rfl
    rfl
  rw [← cancel_mono (orderedSimplicialChainComplexOnι R M'), Category.assoc,
    cellularChainComplexRealizationSubcomplexIso_hom_comp_ι, Category.assoc,
    orderedSimplicialChainComplexOnMap_comp_ι,
    cellularChainComplexRealizationSubcomplexIso_hom_comp_ι_assoc,
    ← cellularChainComplexMap_comp_assoc,
    ← f.cellularChainComplexRealizationIso_hom_naturality R,
    ← cellularChainComplexMap_comp_assoc, hcongr _ _ hmap]

end Naturality

end TauCeti
