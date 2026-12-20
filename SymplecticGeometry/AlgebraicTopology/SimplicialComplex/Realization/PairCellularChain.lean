/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Cellular.RelativeSubcomplex
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.SubcomplexCellularChain

/-!
# Relative cellular chains of a pair of polyhedra

Let `K` be an abstract simplicial complex on a linearly ordered vertex type, and `L ≤ M` two
families of finite vertex sets closed under nonempty subsets. The polyhedron of `M` in `|K|` is a
CW complex relative to the polyhedron of `L`
(`AbstractSimplicialComplex.realizationSubcomplexRelCWComplex K h`), whose `n`-cells are the faces
of `K` with `n + 1` vertices that lie in `M` and not in `L`. This file identifies its cellular
chain complex with the relative ordered chain complex
`TauCeti.relativeOrderedSimplicialChainComplex K R M L`, the chains of `K` supported on `M` modulo
those supported on `L`.

In each degree the identification sends the cellular basis vector of a relative cell to the class
of that ordered simplex with the coefficient `sₙ = TauCeti.realizationChainScale R n`, as Tau
Ceti's absolute `TauCeti.cellularChainComplexRealizationIso` does. It is built from the absolute
identification `TauCeti.cellularChainComplexRealizationSubcomplexIso K R M` for the polyhedron of
`M`: the cellular chain map of the identity from the absolute structure to the relative one is
surjective, and its kernel in each degree is spanned by the cells of the polyhedron of `L`
(`Topology.RelCWComplex.Subcomplex.ker_cellularChainGroupMap`), which the absolute identification
carries onto the chains supported on `L`. So both quotient maps have the same kernel, and the
relative identification is the induced isomorphism of quotients. It commutes with the
differentials because the absolute one does and the cellular quotient map is an epimorphism.

## Main definitions and results

* `TauCeti.cellularChainRealizationPairLinearEquiv K R h n`: the relative cellular chain group in
  degree `n` is the module of relative ordered `n`-chains of `(M, L)`; on the cellular basis it is
  given by `TauCeti.cellularChainRealizationPairLinearEquiv_cellularChainBasis`.
* `TauCeti.cellularChainComplexRealizationPairIso K R h`: the isomorphism of chain complexes
  between the relative cellular chains of the pair of polyhedra and
  `TauCeti.relativeOrderedSimplicialChainComplex K R M L`.
* `TauCeti.cellularChainComplexMap_comp_cellularChainComplexRealizationPairIso_hom`: it agrees
  with the absolute identification through the two quotient maps.
* `TauCeti.cellularChainComplexRealizationPairIso_hom_naturality`: the identification is natural
  in simplicial maps `f : K → K'` with `M.map f ≤ M'` and `L.map f ≤ L'`: it carries the
  relative cellular chain map of the restriction of `|f|` to the polyhedra to
  `TauCeti.relativeOrderedSimplicialChainComplexSimplicialMap`. It follows from the naturality of
  the absolute identification, since the cellular quotient map is an epimorphism.

The construction of the chain isomorphism from its components follows Tau Ceti's
`TauCeti.cellularChainComplexRealizationIso`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1 (relative simplicial
  chains) and Section 2.2 (cellular chains of a CW pair and the cellular boundary formula;
  Theorem 2.35).
-/

public section

noncomputable section

open CategoryTheory Set Topology Topology.RelCWComplex Finsupp

universe u

namespace TauCeti

open _root_.AbstractSimplicialComplex OrderedSimplicialChain

variable {ι : Type u} [LinearOrder ι] {K : _root_.AbstractSimplicialComplex ι}
  {R : Type u} [Ring R] {L M : PreAbstractSimplicialComplex ι} (h : L ≤ M)

variable (K) in
/-- The identity of the polyhedron of `M` is cellular from its absolute CW structure to its CW
structure relative to the polyhedron of `L`. This is
`Topology.RelCWComplex.Subcomplex.isCellular_id_relCWComplex`, stated with the relative structure
`AbstractSimplicialComplex.realizationSubcomplexRelCWComplex K h`. -/
theorem isCellular_id_realizationSubcomplexRelCWComplex :
    letI := realizationCWComplex K
    @IsCellular _ _ _ _ _ _ _ (realizationSubcomplex K L : Set (Realization K)) _ _ _
      (realizationSubcomplexRelCWComplex K h)
      (𝟙 (TopCat.of (realizationSubcomplex K M : Set (Realization K)))) :=
  letI := realizationCWComplex K
  (realizationSubcomplexOfLE K h).isCellular_id_relCWComplex

/-- A cellular chain of the polyhedron of `M` goes to a chain supported on `L` under
`TauCeti.cellularChainRealizationSubcomplexLinearEquiv` exactly when it maps to zero in the
cellular chains of the polyhedron of `M` relative to the polyhedron of `L`. -/
theorem cellularChainRealizationSubcomplexLinearEquiv_mem_comap_iff {n : ℕ}
    (x : letI := realizationCWComplex K
      (cellularChainGroup (realizationSubcomplex K M : Set (Realization K)) (ModuleCat.of R R) n :
        ModuleCat R)) :
    letI := realizationCWComplex K
    cellularChainRealizationSubcomplexLinearEquiv K R M n x ∈
        (supportedOn K R L n).comap (supportedOn K R M n).subtype ↔
      (@cellularChainGroupMap _ _ _ _ _ _ _ _ _ _ _ (realizationSubcomplexRelCWComplex K h) _
        (isCellular_id_realizationSubcomplexRelCWComplex K h) _ _ _ _
          (ModuleCat.of R R) n).hom x = 0 := by
  let := realizationCWComplex K
  have hk : LinearMap.ker (@cellularChainGroupMap _ _ _ _ _ _ _ _ _ _ _
        (realizationSubcomplexRelCWComplex K h) _
        (isCellular_id_realizationSubcomplexRelCWComplex K h)
        _ _ _ _ (ModuleCat.of R R) n).hom =
      Submodule.span R (cellularChainBasis (realizationSubcomplex K M : Set (Realization K)) R n ''
        (realizationSubcomplexOfLE K h).I n) :=
    (realizationSubcomplexOfLE K h).ker_cellularChainGroupMap R n
  rw [← LinearMap.mem_ker, hk,
    Module.Basis.mem_span_image, Submodule.mem_comap, Submodule.subtype_apply,
    mem_supportedOn_iff]
  constructor
  · intro hL j hj
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hj
    have hc := hL (realizationCellEquiv K n j.val) (by
      rw [Finsupp.mem_support_iff,
        cellularChainRealizationSubcomplexLinearEquiv_apply_realizationCellEquiv]
      exact (Units.mul_left_eq_zero _).not.mpr hj)
    rw [realizationSubcomplexOfLE_I, mem_preimage, mem_realizationSubcomplex_I_iff]
    exact hc
  · intro hE c hc
    have hcM : c.val.val ∈ M := mem_supportedOn_iff.mp
      (cellularChainRealizationSubcomplexLinearEquiv K R M n x).property c hc
    let j : (realizationSubcomplex K M).I n :=
      ⟨(realizationCellEquiv K n).symm c,
        (mem_realizationSubcomplex_I_iff _).mpr (by rwa [Equiv.apply_symm_apply])⟩
    have hcj : c = realizationCellEquiv K n j.val :=
      ((realizationCellEquiv K n).apply_symm_apply c).symm
    rw [hcj, Finsupp.mem_support_iff,
      cellularChainRealizationSubcomplexLinearEquiv_apply_realizationCellEquiv,
      Ne, Units.mul_left_eq_zero] at hc
    have hj := hE (Finsupp.mem_support_iff.mpr hc)
    rw [realizationSubcomplexOfLE_I, mem_preimage, mem_realizationSubcomplex_I_iff] at hj
    rw [hcj]
    exact hj

variable (K R)

/-- The relative cellular chain group in degree `n` of the polyhedron of `M` over the polyhedron
of `L` is the module of relative ordered simplicial `n`-chains of `(M, L)`. It is the isomorphism
induced on quotients by `TauCeti.cellularChainRealizationSubcomplexLinearEquiv`; the cellular
basis vector of a relative cell goes to the class of that cell with coefficient
`sₙ = TauCeti.realizationChainScale R n`
(`TauCeti.cellularChainRealizationPairLinearEquiv_cellularChainBasis`). -/
def cellularChainRealizationPairLinearEquiv (n : ℕ) :
    letI := realizationCWComplex K
    (@cellularChainGroup _ _ _ _ _ (realizationSubcomplexRelCWComplex K h) _ _ _ _
        (ModuleCat.of R R) n : ModuleCat R) ≃ₗ[R] RelativeOrderedSimplicialChain K R M L n :=
  letI := realizationCWComplex K
  (LinearMap.quotKerEquivOfSurjective
      (@cellularChainGroupMap _ _ _ _ _ _ _ _ _ _ _ (realizationSubcomplexRelCWComplex K h) _
        (isCellular_id_realizationSubcomplexRelCWComplex K h) _ _ _ _ (ModuleCat.of R R) n).hom
      ((realizationSubcomplexOfLE K h).surjective_cellularChainGroupMap R n)).symm
    ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (by
      ext x
      rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, LinearEquiv.coe_toLinearMap,
        cellularChainRealizationSubcomplexLinearEquiv_mem_comap_iff h]) ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective
      ((Submodule.mkQ _) ∘ₗ (cellularChainRealizationSubcomplexLinearEquiv K R M n).toLinearMap)
      ((Submodule.mkQ_surjective _).comp (LinearEquiv.surjective _))

variable {K R}

/-- `TauCeti.cellularChainRealizationPairLinearEquiv` sends the image of a cellular chain of the
polyhedron of `M` in the relative cellular chains to the class of its image under
`TauCeti.cellularChainRealizationSubcomplexLinearEquiv`. -/
theorem cellularChainRealizationPairLinearEquiv_cellularChainGroupMap {n : ℕ}
    (x : letI := realizationCWComplex K
      (cellularChainGroup (realizationSubcomplex K M : Set (Realization K)) (ModuleCat.of R R) n :
        ModuleCat R)) :
    letI := realizationCWComplex K
    cellularChainRealizationPairLinearEquiv K R h n
        ((@cellularChainGroupMap _ _ _ _ _ _ _ _ _ _ _ (realizationSubcomplexRelCWComplex K h) _
          (isCellular_id_realizationSubcomplexRelCWComplex K h) _ _ _ _
            (ModuleCat.of R R) n).hom x) =
      Submodule.Quotient.mk (cellularChainRealizationSubcomplexLinearEquiv K R M n x) := by
  let := realizationCWComplex K
  have hx : (LinearMap.quotKerEquivOfSurjective
      (@cellularChainGroupMap _ _ _ _ _ _ _ _ _ _ _ (realizationSubcomplexRelCWComplex K h) _
        (isCellular_id_realizationSubcomplexRelCWComplex K h) _ _ _ _ (ModuleCat.of R R) n).hom
      ((realizationSubcomplexOfLE K h).surjective_cellularChainGroupMap R n)).symm
        ((@cellularChainGroupMap _ _ _ _ _ _ _ _ _ _ _ (realizationSubcomplexRelCWComplex K h) _
          (isCellular_id_realizationSubcomplexRelCWComplex K h) _ _ _ _
            (ModuleCat.of R R) n).hom x) = Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq]
    exact (LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _).symm
  rw [cellularChainRealizationPairLinearEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    hx, Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk,
    LinearMap.comp_apply, Submodule.mkQ_apply, LinearEquiv.coe_toLinearMap]

/-- `TauCeti.cellularChainRealizationPairLinearEquiv` sends the cellular basis vector of a
relative `n`-cell to the class of that cell, read through
`AbstractSimplicialComplex.realizationSubcomplexRelCWComplexCellEquiv`, with coefficient
`sₙ = TauCeti.realizationChainScale R n`. -/
theorem cellularChainRealizationPairLinearEquiv_cellularChainBasis {n : ℕ}
    (i : @RelCWComplex.cell _ _ _ _ (realizationSubcomplexRelCWComplex K h) n) :
    cellularChainRealizationPairLinearEquiv K R h n
        (@cellularChainBasis _ _ _ _ _ (realizationSubcomplexRelCWComplex K h) R _ n i) =
      Submodule.Quotient.mk
        ⟨single (realizationSubcomplexRelCWComplexCellEquiv K h n i).val
            (realizationChainScale R n : R),
          single_mem_supportedOn
            (realizationSubcomplexRelCWComplexCellEquiv K h n i).property.1 _⟩ := by
  let := realizationCWComplex K
  let E := realizationSubcomplexOfLE K h
  have hb : (@cellularChainGroupMap _ _ _ _ _ _ _ _ _ _ _ (realizationSubcomplexRelCWComplex K h) _
      (isCellular_id_realizationSubcomplexRelCWComplex K h) _ _ _ _ (ModuleCat.of R R) n).hom
        (cellularChainBasis (realizationSubcomplex K M : Set (Realization K)) R n
          (E.relCWComplexCellEquiv n i)) =
      @cellularChainBasis _ _ _ _ _ (realizationSubcomplexRelCWComplex K h) R _ n i := by
    refine (E.cellularChainGroupMap_cellularChainBasis_of_notMem R
      (E.relCWComplexCellEquiv n i).property).trans ?_
    rw [Subtype.coe_eta]
    exact congrArg _ ((E.relCWComplexCellEquiv n).symm_apply_apply i)
  rw [← hb, cellularChainRealizationPairLinearEquiv_cellularChainGroupMap]
  congr 1
  ext1
  rw [coe_cellularChainRealizationSubcomplexLinearEquiv_cellularChainBasis]
  exact congrArg (single · _) (realizationSubcomplexRelCWComplexCellEquiv_apply K h i).symm

/-- In each degree, the cellular chain map of the identity from the absolute CW structure on the
polyhedron of `M` to the one relative to the polyhedron of `L`, followed by
`TauCeti.cellularChainRealizationPairLinearEquiv`, is the absolute identification followed by the
quotient map onto relative chains. -/
@[reassoc]
private theorem cellularChainComplexMap_comp_cellularChainRealizationPairLinearEquiv_f (n : ℕ) :
    letI := realizationCWComplex K
    (@cellularChainComplexMap _ _ _ _ _ _ _ _ _ _ _ (realizationSubcomplexRelCWComplex K h) _
        (isCellular_id_realizationSubcomplexRelCWComplex K h) _ _ _ _
          (ModuleCat.of R R)).f n ≫
        eqToHom (@cellularChainComplex_X _ _ _ _ _ (realizationSubcomplexRelCWComplex K h) _ _ _ _
          (ModuleCat.of R R) n) ≫
          (cellularChainRealizationPairLinearEquiv K R h n).toModuleIso.hom ≫
            eqToHom (relativeOrderedSimplicialChainComplex_X R M L n).symm =
      (cellularChainComplexRealizationSubcomplexIso K R M).hom.f n ≫
        (relativeOrderedSimplicialChainComplexπ R M L).f n := by
  let := realizationCWComplex K
  rw [cellularChainComplexMap_f, cellularChainComplexRealizationSubcomplexIso_hom_f]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [cancel_epi]
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, relativeOrderedSimplicialChainComplexπ_f]
  -- The remaining `eqToHom`s are identities between definitionally equal modules.
  exact cellularChainRealizationPairLinearEquiv_cellularChainGroupMap h x

variable (K R)

/-- **The relative cellular chain complex of a pair of polyhedra is the relative ordered
simplicial chain complex.** For `L ≤ M`, the cellular chain complex of the polyhedron of `M` in
`|K|` relative to the polyhedron of `L` is isomorphic to
`TauCeti.relativeOrderedSimplicialChainComplex K R M L`. In degree `n` the cellular basis vector
of a relative cell goes to the class of that cell with coefficient
`sₙ = TauCeti.realizationChainScale R n`
(`TauCeti.cellularChainRealizationPairLinearEquiv_cellularChainBasis`). -/
def cellularChainComplexRealizationPairIso :
    letI := realizationCWComplex K
    @cellularChainComplex _ _ _ _ _ (realizationSubcomplexRelCWComplex K h) _ _ _ _
        (ModuleCat.of R R) ≅
      relativeOrderedSimplicialChainComplex K R M L :=
  letI := realizationCWComplex K
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ eqToIso (@cellularChainComplex_X _ _ _ _ _ (realizationSubcomplexRelCWComplex K h)
      _ _ _ _
      (ModuleCat.of R R) n) ≪≫
      (cellularChainRealizationPairLinearEquiv K R h n).toModuleIso ≪≫
        eqToIso (relativeOrderedSimplicialChainComplex_X R M L n).symm) (by
      rintro _ n rfl
      -- The cellular quotient map is an epimorphism, and after it both sides become the
      -- corresponding sides of the commuting square of the absolute isomorphism.
      have : Epi ((@cellularChainComplexMap _ _ _ _ _ _ _ _ _ _ _
          (realizationSubcomplexRelCWComplex K h) _
          (isCellular_id_realizationSubcomplexRelCWComplex K h) _ _ _ _
            (ModuleCat.of R R)).f (n + 1)) :=
        (realizationSubcomplexOfLE K h).epi_cellularChainComplexMap_f R (n + 1)
      rw [← cancel_epi ((@cellularChainComplexMap _ _ _ _ _ _ _ _ _ _ _
        (realizationSubcomplexRelCWComplex K h) _
        (isCellular_id_realizationSubcomplexRelCWComplex K h) _ _ _ _
          (ModuleCat.of R R)).f (n + 1))]
      simp only [Iso.trans_hom, eqToIso.hom, Category.assoc]
      rw [HomologicalComplex.Hom.comm_assoc,
        cellularChainComplexMap_comp_cellularChainRealizationPairLinearEquiv_f,
        ← (cellularChainComplexRealizationSubcomplexIso K R M).hom.comm_assoc,
        ← (relativeOrderedSimplicialChainComplexπ R M L).comm,
        ← cellularChainComplexMap_comp_cellularChainRealizationPairLinearEquiv_f_assoc])

/-- In degree `n`, the isomorphism `TauCeti.cellularChainComplexRealizationPairIso` is
`TauCeti.cellularChainRealizationPairLinearEquiv`, up to the identifications of the chain
groups. -/
theorem cellularChainComplexRealizationPairIso_hom_f (n : ℕ) :
    letI := realizationCWComplex K
    (cellularChainComplexRealizationPairIso K R h).hom.f n =
      eqToHom (@cellularChainComplex_X _ _ _ _ _ (realizationSubcomplexRelCWComplex K h) _ _ _ _
          (ModuleCat.of R R) n) ≫
        (cellularChainRealizationPairLinearEquiv K R h n).toModuleIso.hom ≫
          eqToHom (relativeOrderedSimplicialChainComplex_X R M L n).symm :=
  (rfl)

/-- In degree `n`, the inverse of `TauCeti.cellularChainComplexRealizationPairIso` is the inverse
of `TauCeti.cellularChainRealizationPairLinearEquiv`, up to the identifications of the chain
groups. -/
theorem cellularChainComplexRealizationPairIso_inv_f (n : ℕ) :
    letI := realizationCWComplex K
    (cellularChainComplexRealizationPairIso K R h).inv.f n =
      eqToHom (relativeOrderedSimplicialChainComplex_X R M L n) ≫
        (cellularChainRealizationPairLinearEquiv K R h n).toModuleIso.inv ≫
          eqToHom (@cellularChainComplex_X _ _ _ _ _ (realizationSubcomplexRelCWComplex K h) _ _ _ _
          (ModuleCat.of R R) n).symm :=
  (rfl)

/-- The cellular chain map of the identity from the absolute CW structure on the polyhedron of
`M` to the one relative to the polyhedron of `L`, followed by
`TauCeti.cellularChainComplexRealizationPairIso`, is the identification
`TauCeti.cellularChainComplexRealizationSubcomplexIso` of the cellular chains of the polyhedron of
`M` with the chains supported on `M`, followed by the quotient map onto the relative chains. -/
@[reassoc]
theorem cellularChainComplexMap_comp_cellularChainComplexRealizationPairIso_hom :
    letI := realizationCWComplex K
    @cellularChainComplexMap _ _ _ _ _ _ _ _ _ _ _ (realizationSubcomplexRelCWComplex K h) _
        (isCellular_id_realizationSubcomplexRelCWComplex K h) _ _ _ _
          (ModuleCat.of R R) ≫ (cellularChainComplexRealizationPairIso K R h).hom =
      (cellularChainComplexRealizationSubcomplexIso K R M).hom ≫
        relativeOrderedSimplicialChainComplexπ R M L := by
  let := realizationCWComplex K
  ext n : 1
  simp only [HomologicalComplex.comp_f, cellularChainComplexRealizationPairIso_hom_f]
  exact cellularChainComplexMap_comp_cellularChainRealizationPairLinearEquiv_f h n
section Naturality

variable {K R} {κ : Type u} [LinearOrder κ] {K' : _root_.AbstractSimplicialComplex κ}
  (f : PreAbstractSimplicialComplex.SimplicialMap
    K.toPreAbstractSimplicialComplex K'.toPreAbstractSimplicialComplex)
  {L' M' : PreAbstractSimplicialComplex κ}

/-- **The identification of the relative cellular chains of a pair of polyhedra is natural.**
For a simplicial map `f : K → K'`, `L ≤ M` and `L' ≤ M'` with `M.map f ≤ M'` and `L.map f ≤ L'`,
the relative cellular chain map of the restriction of `|f|` to the polyhedra of `M` and `M'`
(`AbstractSimplicialComplex.realizationSubcomplexMap`) corresponds, under
`TauCeti.cellularChainComplexRealizationPairIso`, to the chain map
`TauCeti.relativeOrderedSimplicialChainComplexSimplicialMap` of `f` from the relative chains of
`(M, L)` to those of `(M', L')`. -/
@[reassoc]
theorem cellularChainComplexRealizationPairIso_hom_naturality (h' : L' ≤ M') (hM : M.map f ≤ M')
    (hL : L.map f ≤ L') :
    letI := realizationCWComplex K
    letI := realizationCWComplex K'
    @cellularChainComplexMap _ _ _ _ _ _ _ _ _ (realizationSubcomplexRelCWComplex K h) _
        (realizationSubcomplexRelCWComplex K' h') _
        (isCellular_realizationSubcomplexMap_relCWComplex f h h' hM hL) _ _ _ _
          (ModuleCat.of R R) ≫ (cellularChainComplexRealizationPairIso K' R h').hom =
      (cellularChainComplexRealizationPairIso K R h).hom ≫
        relativeOrderedSimplicialChainComplexSimplicialMap R f hM hL := by
  let := realizationCWComplex K
  let := realizationCWComplex K'
  have : Epi (@cellularChainComplexMap _ _ _ _ _ _ _ _ _ _ _
      (realizationSubcomplexRelCWComplex K h) _
      (isCellular_id_realizationSubcomplexRelCWComplex K h) _ _ _ _ (ModuleCat.of R R)) :=
    (realizationSubcomplexOfLE K h).epi_cellularChainComplexMap R
  -- The cellular chain maps from the absolute structure on the polyhedron of `M` to the relative
  -- structure on the polyhedron of `M'` depend only on the underlying map.
  have hcongr : ∀ {g₁ g₂ : TopCat.of (realizationSubcomplex K M : Set (Realization K)) ⟶
      TopCat.of (realizationSubcomplex K' M' : Set (Realization K'))}
      (h₁ : @IsCellular _ _ _ _ _ _ _ _ _ _ _ (realizationSubcomplexRelCWComplex K' h') g₁)
      (h₂ : @IsCellular _ _ _ _ _ _ _ _ _ _ _ (realizationSubcomplexRelCWComplex K' h') g₂),
      g₁ = g₂ →
        @cellularChainComplexMap _ _ _ _ _ _ _ _ _ _ _ (realizationSubcomplexRelCWComplex K' h') _
            h₁ _ _ _ _ (ModuleCat.of R R) =
          @cellularChainComplexMap _ _ _ _ _ _ _ _ _ _ _
            (realizationSubcomplexRelCWComplex K' h') _ h₂ _ _ _ _ (ModuleCat.of R R) := by
    rintro _ _ _ _ rfl
    rfl
  have e₁ := @cellularChainComplexMap_comp _ _ _ _ _ _ _ _ _ _ _
    (realizationSubcomplexRelCWComplex K h) _
    (isCellular_id_realizationSubcomplexRelCWComplex K h) _ _ _ _ _
    (realizationSubcomplexRelCWComplex K' h') _
    (isCellular_realizationSubcomplexMap_relCWComplex f h h' hM hL) _ _ _ _ (ModuleCat.of R R)
  have e₂ := @cellularChainComplexMap_comp _ _ _ _ _ _ _ _ _ _ _ _ _
    (isCellular_realizationSubcomplexMap f hM) _ _ _ _ _
    (realizationSubcomplexRelCWComplex K' h') _
    (isCellular_id_realizationSubcomplexRelCWComplex K' h') _ _ _ _ (ModuleCat.of R R)
  rw [← cancel_epi (@cellularChainComplexMap _ _ _ _ _ _ _ _ _ _ _
      (realizationSubcomplexRelCWComplex K h) _
      (isCellular_id_realizationSubcomplexRelCWComplex K h) _ _ _ _ (ModuleCat.of R R)),
    ← Category.assoc, ← e₁,
    hcongr _ _ ((Category.id_comp _).trans (Category.comp_id _).symm), e₂,
    Category.assoc, cellularChainComplexMap_comp_cellularChainComplexRealizationPairIso_hom,
    cellularChainComplexRealizationSubcomplexIso_hom_naturality_assoc,
    orderedSimplicialChainComplexOnMap_comp_π,
    cellularChainComplexMap_comp_cellularChainComplexRealizationPairIso_hom_assoc]
  -- The second cellularity proof that `hcongr` leaves open: the composite of the cellular maps
  -- of `e₂` is cellular.
  exact fun n _ hx ↦ isCellular_id_realizationSubcomplexRelCWComplex K' h' n
    (isCellular_realizationSubcomplexMap f hM n hx)

end Naturality

end TauCeti
