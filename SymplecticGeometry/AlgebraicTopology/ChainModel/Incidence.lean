/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedChainFinset
public import SymplecticGeometry.AlgebraicTopology.ChainModel.StratumDim

/-!
# The incidence maps of a cell

For strata `t < s` of a cell `X` (`SymplecticGeometry.PLCell`) with `X.dim s = X.dim t + 1`,
the **incidence map** `SymplecticGeometry.PLCell.incidence` is a `ℤ`-linear isomorphism from the
orientation module of `s` to that of `t` (`SymplecticGeometry.PLCell.orientation`). It sends a
relative top cycle `z` of the subcomplex of `s` to the part of its boundary `∂z` that lies on the
faces of the subcomplex of `t`.

The two orientation modules are chains of different complexes in degrees `X.dim s` and
`X.dim t`, so the map is computed on functions on finite sets of vertices
(`TauCeti.OrderedSimplicialChain.toFinsetFinsupp`), where the boundary is the face operator
`TauCeti.IntervalDiagram.flagFaceSum` and restricting to `t` is `Finsupp.filter`.

The restricted boundary is a relative top cycle of `t`. On a face `ρ` of `t` with `X.dim t`
vertices that is not in the boundary subcomplex of `t`, the faces with `X.dim s` vertices of `s`
that contain `ρ` and on which `∂z` does not vanish lie in a stratum of codimension one in `s`
that contains `ρ`, hence in `t` itself
(`SymplecticGeometry.PLCell.le_of_notMem_pseudomanifoldBoundary_of_mem_subcomplex`). So the
boundary of the restricted chain agrees at `ρ` with `∂∂z = 0`. A generator of the orientation
module of `s` has unit coefficients, and a top simplex of `t`, lying in the boundary subcomplex
of `s`, is a face of exactly one top simplex of `s`; so the restricted boundary of a generator
has a unit coefficient and is a generator. Both modules being free of rank one, the map is
bijective.

The inverse `(X.incidence hts hdim).symm`, from the lower stratum to the upper one, has the
direction of the coboundary maps of orientation data on cell-like stratifications.

If `X.dim s = X.dim r + 2`, the composites of the incidence maps from `s` to `r` through the
strata `t` strictly between them add up to zero. On functions on finite sets of vertices, their
sum is the face operator applied to the parts of `∂z` on those strata, restricted to `r`. Each
face of `∂z` lies on exactly one stratum of codimension one in `s`, and at a face of `r` with
`X.dim r + 1` vertices only the faces on strata above `r` contribute
(`SymplecticGeometry.PLCell.le_of_card_eq_of_mem_subcomplex`). So the sum agrees there with
`∂∂z = 0`.

## Main definitions

* `SymplecticGeometry.PLCell.incidence`: the incidence isomorphism between the orientation
  modules of a stratum and of a stratum of codimension one below it.

## Main results

* `SymplecticGeometry.PLCell.toFinsetFinsupp_incidence`,
  `SymplecticGeometry.PLCell.incidence_apply`: the incidence map is the restricted boundary.
* `SymplecticGeometry.PLCell.simplex_incidence`: for faces `V ⊂ W` of the standard simplex with
  `W = insert v V`, it sends the cell of `W` to `(-1) ^ #{j ∈ W | j < v}` times the cell of `V`.
* `SymplecticGeometry.PLCell.incidence_comp_incidence`: the composites of incidence maps through
  the strata between two strata whose dimensions differ by two add up to zero, and
  `SymplecticGeometry.PLCell.incidence_comp_incidence_eq_neg`: where exactly two strata lie
  between them, the two composites are opposite.
* `SymplecticGeometry.PLCell.simplex_mem_Ioo_iff`: in the standard simplex, the faces strictly
  between `V` and `insert a (insert b V)` are `insert a V` and `insert b V`; an example then
  derives the relation between the signs of `simplex_incidence` for these faces.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

noncomputable section

open Finset PreAbstractSimplicialComplex TauCeti TauCeti.OrderedSimplicialChain
  AbstractSimplicialComplex

namespace SymplecticGeometry

namespace PLCell

universe u

variable {X : PLCell.{u}} {s t : X.Idx}

open Classical in
/-- The part of the boundary of a chain of the subcomplex of `s` that lies on the faces of the
subcomplex of `t`, as a function on finite sets of vertices. -/
private def boundaryRestrict (s t : X.Idx) :
    OrderedSimplicialChain (addSingletons X.triangulation.ι (X.subcomplex s)) ℤ (X.dim s) →ₗ[ℤ]
      (Finset X.triangulation.ι →₀ ℤ) :=
  (Finsupp.filterAddHom (· ∈ X.subcomplex t)).toIntLinearMap ∘ₗ IntervalDiagram.flagFaceSum ∘ₗ
    toFinsetFinsupp ℤ (X.dim s)

open Classical in
private theorem boundaryRestrict_apply (z) :
    boundaryRestrict s t z =
      (IntervalDiagram.flagFaceSum (toFinsetFinsupp ℤ (X.dim s) z)).filter
        (· ∈ X.subcomplex t) :=
  (rfl)

/-- The restricted boundary comes from a chain of the subcomplex of `t` in degree `X.dim t`. -/
private theorem boundaryRestrict_mem_range (hdim : X.dim s = X.dim t + 1) (z) :
    boundaryRestrict s t z ∈ LinearMap.range
      (toFinsetFinsupp (K := addSingletons X.triangulation.ι (X.subcomplex t)) ℤ (X.dim t)) := by
  classical
  refine mem_range_toFinsetFinsupp_iff.mpr fun ρ hρ => ?_
  rw [boundaryRestrict_apply, Finsupp.support_filter, mem_filter] at hρ
  exact ⟨(mem_addSingletons _).mpr (Or.inl hρ.2),
    (mem_and_card_of_mem_support_flagFaceSum z hρ.1).2.trans hdim⟩

/-- The restricted boundary, as a linear map from the orientation module of `s` to the chains of
the subcomplex of `t`. -/
private def incidenceChain (hdim : X.dim s = X.dim t + 1) :
    X.orientation s →ₗ[ℤ]
      OrderedSimplicialChain (addSingletons X.triangulation.ι (X.subcomplex t)) ℤ (X.dim t) :=
  LinearMap.codRestrictOfInjective (boundaryRestrict s t ∘ₗ (X.orientation s).subtype) _
    toFinsetFinsupp_injective fun z =>
      -- Stated through the composite, so that `codRestrictOfInjective_comp_apply` rewrites.
      show (boundaryRestrict s t ∘ₗ (X.orientation s).subtype) z ∈ _ from
        boundaryRestrict_mem_range hdim z

/-- The restricted boundary of a relative top cycle of `s` is a relative top cycle of `t`. -/
private theorem incidenceChain_mem (hdim : X.dim s = X.dim t + 1) (z : X.orientation s) :
    incidenceChain hdim z ∈ X.orientation t := by
  classical
  have hz := mem_relativeTopCycles_iff_toFinsetFinsupp.mp ((orientation_def s).le z.property)
  rw [orientation_def, mem_relativeTopCycles_iff_toFinsetFinsupp]
  refine ⟨fun σ hσ => ?_, fun ρ hρ => ?_⟩
  · rw [incidenceChain, LinearMap.codRestrictOfInjective_comp_apply, LinearMap.comp_apply,
      Submodule.subtype_apply, boundaryRestrict_apply, Finsupp.support_filter, mem_filter] at hσ
    exact hσ.2
  have hρne : ρ.Nonempty := by
    rcases (mem_and_card_of_mem_support_flagFaceSum _ hρ).1 with h | ⟨v, rfl⟩
    · exact ((X.subcomplex t).isRelLowerSet_faces h).1
    · exact singleton_nonempty v
  rw [incidenceChain, LinearMap.codRestrictOfInjective_comp_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, boundaryRestrict_apply] at hρ
  set F := IntervalDiagram.flagFaceSum (toFinsetFinsupp ℤ (X.dim s) z.val)
  -- `ρ` is a face of `t`, since it lies in a face of `t`.
  have hρt : ρ ∈ X.subcomplex t := by
    by_contra hρt
    refine Finsupp.mem_support_iff.mp hρ
      (IntervalDiagram.flagFaceSum_apply_eq_zero fun σ hσ hρσ => hρt ?_)
    rw [Finsupp.support_filter, mem_filter] at hσ
    exact ((X.subcomplex t).isRelLowerSet_faces hσ.2).2 hρσ hρne
  by_contra hρb
  -- The part of `F` off `t` does not contribute at `ρ`.
  have h0 : IntervalDiagram.flagFaceSum (F.filter (· ∉ X.subcomplex t)) ρ = 0 := by
    refine IntervalDiagram.flagFaceSum_apply_eq_zero fun σ hσ hρσ => ?_
    rw [Finsupp.support_filter, mem_filter] at hσ
    obtain ⟨t', ⟨hts', hσt'⟩, -⟩ := X.existsUnique_lt_mem_subcomplex (hz.2 σ hσ.1)
      (mem_and_card_of_mem_support_flagFaceSum _ hσ.1).2
    have hdim' := X.dim_add_one_eq_of_lt_of_mem_subcomplex hts' hσt'
      (mem_and_card_of_mem_support_flagFaceSum _ hσ.1).2
    have hle := X.le_of_notMem_pseudomanifoldBoundary_of_mem_subcomplex hρt hρb
      (((X.subcomplex t').isRelLowerSet_faces hσt').2 hρσ hρne)
    obtain rfl : t = t' := hle.eq_or_lt.resolve_right fun hlt => by
      have := X.dim_strictMono hlt
      omega
    exact hσ.2 hσt'
  have h1 := congrArg (· ρ) (congrArg IntervalDiagram.flagFaceSum
    (Finsupp.filter_add_filter_not F (· ∈ X.subcomplex t)))
  simp only [map_add, add_apply, h0, add_zero, F,
    flagFaceSum_flagFaceSum_toFinsetFinsupp, zero_apply] at h1
  exact Finsupp.mem_support_iff.mp hρ h1

/-- The incidence map, as a linear map between the orientation modules. -/
private def incidenceHom (hdim : X.dim s = X.dim t + 1) :
    X.orientation s →ₗ[ℤ] X.orientation t :=
  (incidenceChain hdim).codRestrict _ (incidenceChain_mem hdim)

/-- The incidence map sends a generator of the orientation module of `s` with unit coefficients
to a generator of the orientation module of `t`. -/
private theorem span_incidenceChain (hts : t < s) (hdim : X.dim s = X.dim t + 1)
    {e : OrderedSimplicialChain (addSingletons X.triangulation.ι (X.subcomplex s)) ℤ (X.dim s)}
    (he : ∀ σ : RealizationCell (addSingletons X.triangulation.ι (X.subcomplex s)) (X.dim s),
      σ.val.val ∈ X.subcomplex s → IsUnit (e σ))
    (heo : e ∈ X.orientation s) :
    Submodule.span ℤ {incidenceChain hdim ⟨e, heo⟩} = X.orientation t := by
  classical
  refine (span_singleton_eq_orientation_iff (incidenceChain_mem hdim _)).mpr ?_
  obtain ⟨τ, hτ, hτc⟩ := (X.isPseudomanifold t).exists_facet
  refine ⟨⟨⟨τ, Or.inl hτ⟩, hτc⟩, hτ, ?_⟩
  rw [← toFinsetFinsupp_apply_val, incidenceChain, LinearMap.codRestrictOfInjective_comp_apply,
    LinearMap.comp_apply, Submodule.subtype_apply, boundaryRestrict_apply,
    Finsupp.filter_apply_pos _ _ hτ]
  -- `τ` lies in the boundary subcomplex of `s`, so in exactly one top simplex `ρ` of `s`.
  obtain ⟨-, σ, hσ, hσc, h1, hτσ⟩ := mem_pseudomanifoldBoundary.mp
    ((X.mem_pseudomanifoldBoundary_iff s τ).mpr ⟨t, hts, hτ⟩)
  obtain rfl : τ = σ := eq_of_subset_of_card_le hτσ (by omega)
  obtain ⟨ρ, hρ⟩ := Set.ncard_eq_one.mp h1
  have hρmem : ρ ∈ (X.subcomplex s).cofacets (X.dim s) τ := by rw [hρ]; exact Set.mem_singleton ρ
  obtain ⟨hρK, hρc, hτρ⟩ := mem_cofacets.mp hρmem
  obtain ⟨v, hvτ, rfl⟩ := exists_eq_insert_iff.mpr ⟨hτρ, by omega⟩
  set f := toFinsetFinsupp ℤ (X.dim s) e
  -- No other top simplex of `s` contains `τ`.
  have hf : IntervalDiagram.flagFaceSum (f.filter fun x => ¬insert v τ = x) τ = 0 := by
    refine IntervalDiagram.flagFaceSum_apply_eq_zero fun σ' hσ' hτσ' => ?_
    rw [Finsupp.support_filter, mem_filter] at hσ'
    obtain ⟨hσ'K, hσ'c⟩ :=
      mem_range_toFinsetFinsupp_iff.mp (LinearMap.mem_range_self _ e) σ' hσ'.1
    have hσ'mem : σ' ∈ (X.subcomplex s).cofacets (X.dim s) τ :=
      mem_cofacets.mpr ⟨mem_of_mem_addSingletons_of_one_lt_card hσ'K (by omega), hσ'c, hτσ'⟩
    rw [hρ, Set.mem_singleton_iff] at hσ'mem
    exact hσ'.2 hσ'mem.symm
  have h := congrArg (· τ) (congrArg IntervalDiagram.flagFaceSum
    (Finsupp.filter_add_filter_not f (insert v τ = ·)))
  have hface := IntervalDiagram.flagFaceSum_single_apply_erase (s := insert v τ) (by omega)
    (mem_insert_self v τ) (f (insert v τ))
  rw [erase_insert hvτ] at hface
  simp only [map_add, add_apply, Finsupp.filter_eq, hf, add_zero, hface] at h
  rw [← h, show f (insert v τ) = e ⟨⟨insert v τ, Or.inl hρK⟩, hρc⟩ from
    toFinsetFinsupp_apply_val e ⟨⟨insert v τ, Or.inl hρK⟩, hρc⟩]
  exact (isUnit_one.neg.pow _).mul (he _ hρK)

/-- The incidence map is bijective: it sends a generator to a generator, and both orientation
modules are free of rank one. -/
private theorem bijective_incidenceHom (hts : t < s) (hdim : X.dim s = X.dim t + 1) :
    Function.Bijective (incidenceHom hdim) := by
  obtain ⟨e, he, hspan⟩ :=
    (X.isPseudomanifold s).exists_isUnit_span_singleton_eq_relativeTopCycles
  rw [← orientation_def] at hspan
  have heo : e ∈ X.orientation s := hspan ▸ Submodule.mem_span_singleton_self e
  have hgen := span_incidenceChain hts hdim he heo
  refine OrzechProperty.bijective_of_surjective_of_finrank_le _ (fun y => ?_) (by simp)
  have hy : y.val ∈ Submodule.span ℤ {incidenceChain hdim ⟨e, heo⟩} := by
    rw [hgen]; exact y.property
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
  exact ⟨c • ⟨e, heo⟩, Subtype.ext (by rw [map_smul]; exact hc)⟩

variable (X) in
/-- The **incidence map** between the orientation modules of strata `t < s` of a cell with
`X.dim s = X.dim t + 1`: the `ℤ`-linear isomorphism that sends a relative top cycle `z` of the
subcomplex of `s` to the part of its boundary `∂z` on the faces of the subcomplex of `t`
(`PLCell.toFinsetFinsupp_incidence`). Its inverse goes from the lower stratum to the upper one. -/
def incidence (hts : t < s) (hdim : X.dim s = X.dim t + 1) :
    X.orientation s ≃ₗ[ℤ] X.orientation t :=
  LinearEquiv.ofBijective (incidenceHom hdim) (bijective_incidenceHom hts hdim)

open Classical in
/-- As a function on finite sets of vertices, the image of `z` under the incidence map is the
face operator applied to the function of `z`, restricted to the faces of the subcomplex of `t`. -/
theorem toFinsetFinsupp_incidence (hts : t < s) (hdim : X.dim s = X.dim t + 1)
    (z : X.orientation s) :
    toFinsetFinsupp ℤ (X.dim t) (X.incidence hts hdim z).val =
      (IntervalDiagram.flagFaceSum (toFinsetFinsupp ℤ (X.dim s) z.val)).filter
        (· ∈ X.subcomplex t) :=
  LinearMap.codRestrictOfInjective_comp_apply ..

open Classical in
/-- The coefficient of a cell `τ` in the image of `z` under the incidence map is the coefficient
of its vertex set in the boundary of `z`, computed by the face operator, if `τ` is a face of the
subcomplex of `t`, and `0` otherwise. -/
theorem incidence_apply (hts : t < s) (hdim : X.dim s = X.dim t + 1) (z : X.orientation s)
    (τ : RealizationCell (addSingletons X.triangulation.ι (X.subcomplex t)) (X.dim t)) :
    (X.incidence hts hdim z).val τ =
      if τ.val.val ∈ X.subcomplex t then
        IntervalDiagram.flagFaceSum (toFinsetFinsupp ℤ (X.dim s) z.val) τ.val.val
      else 0 := by
  rw [← toFinsetFinsupp_apply_val, toFinsetFinsupp_incidence, Finsupp.filter_apply]

/-! ### The relation in codimension two -/

open Classical in
/-- The key step of `PLCell.incidence_comp_incidence`, on functions on finite sets of vertices:
if `X.dim s = X.dim r + 2`, the sum over the strata `t` strictly between `r` and `s` of the face
operator applied to the part of `∂z` on `t` vanishes at each face of `r` with `X.dim r + 1`
vertices. -/
private theorem sum_flagFaceSum_filter_apply {r s : X.Idx} [Fintype (Set.Ioo r s)]
    (z : X.orientation s) {ρ : Finset X.triangulation.ι} (hρr : ρ ∈ X.subcomplex r)
    (hρc : #ρ = X.dim r + 1) (hdim : X.dim s = X.dim r + 2) :
    ∑ t : Set.Ioo r s, IntervalDiagram.flagFaceSum
      ((IntervalDiagram.flagFaceSum (toFinsetFinsupp ℤ (X.dim s) z.val)).filter
        (· ∈ X.subcomplex t.val)) ρ = 0 := by
  have hz := mem_relativeTopCycles_iff_toFinsetFinsupp.mp ((orientation_def s).le z.property)
  set F := IntervalDiagram.flagFaceSum (toFinsetFinsupp ℤ (X.dim s) z.val)
  have hρne : ρ.Nonempty := card_pos.mp (by omega)
  -- The faces that lie on a stratum strictly between `r` and `s`.
  let q : Finset X.triangulation.ι → Prop := fun σ => ∃ t : Set.Ioo r s, σ ∈ X.subcomplex t.val
  -- Each face of `∂z` lies on exactly one stratum of codimension one in `s`, so the parts of
  -- `∂z` on the strata strictly between `r` and `s` add up to its part on their union.
  have hsum : ∑ t : Set.Ioo r s, F.filter (· ∈ X.subcomplex t.val) = F.filter q := by
    ext σ
    rw [_root_.sum_apply, Finsupp.filter_apply]
    simp_rw [Finsupp.filter_apply]
    by_cases hσ : F σ = 0
    · simp [hσ]
    have hσF := Finsupp.mem_support_iff.mpr hσ
    obtain ⟨t', -, ht'⟩ := X.existsUnique_lt_mem_subcomplex (hz.2 σ hσF)
      (mem_and_card_of_mem_support_flagFaceSum _ hσF).2
    by_cases hq : q σ
    · obtain ⟨t, ht⟩ := hq
      rw [ite_eq_left ⟨t, ht⟩, Finset.sum_eq_single t (fun b _ hb => ite_eq_right fun hb' => hb
        (Subtype.ext ((ht' _ ⟨b.prop.2, hb'⟩).trans (ht' _ ⟨t.prop.2, ht⟩).symm)))
        (fun h => absurd (mem_univ t) h), ite_eq_left ht]
    · rw [ite_eq_right hq]
      exact sum_eq_zero fun t _ => ite_eq_right fun h => hq ⟨t, h⟩
  rw [← _root_.sum_apply, ← map_sum, hsum]
  -- A face of `∂z` on no stratum strictly between `r` and `s` does not contain `ρ`.
  have h0 : IntervalDiagram.flagFaceSum (F.filter fun σ => ¬q σ) ρ = 0 := by
    refine IntervalDiagram.flagFaceSum_apply_eq_zero fun σ hσ hρσ => ?_
    rw [Finsupp.support_filter, mem_filter] at hσ
    have hσc := (mem_and_card_of_mem_support_flagFaceSum _ hσ.1).2
    obtain ⟨t', ⟨hts', hσt'⟩, -⟩ := X.existsUnique_lt_mem_subcomplex (hz.2 σ hσ.1) hσc
    have hdim' := X.dim_add_one_eq_of_lt_of_mem_subcomplex hts' hσt' hσc
    have hle := X.le_of_card_eq_of_mem_subcomplex hρr hρc
      (((X.subcomplex t').isRelLowerSet_faces hσt').2 hρσ hρne)
    exact hσ.2 ⟨⟨t', hle.lt_of_ne (by rintro rfl; omega), hts'⟩, hσt'⟩
  have h1 := congrArg (· ρ) (congrArg IntervalDiagram.flagFaceSum
    (Finsupp.filter_add_filter_not F q))
  simpa only [map_add, add_apply, h0, add_zero, F, flagFaceSum_flagFaceSum_toFinsetFinsupp,
    zero_apply] using h1

/-- If the dimensions of two strata `r` and `s` of a cell differ by two, then for every `z` in
the orientation module of `s`, the sum over the strata `t` strictly between `r` and `s` of the
image of `z` under the incidence map from `s` to `t` followed by the one from `t` to `r` is
zero. This is the relation that makes the incidence maps square to zero: it is `∂∂z = 0`,
restricted to the faces of the subcomplex of `r`. -/
theorem incidence_comp_incidence {r s : X.Idx} (hdim : X.dim s = X.dim r + 2)
    (z : X.orientation s) :
    ∑ᶠ t : Set.Ioo r s,
      X.incidence t.prop.1 (X.dim_eq_add_one_of_lt_of_lt t.prop.1 t.prop.2 hdim)
        (X.incidence t.prop.2
          (by rw [hdim, X.dim_eq_add_one_of_lt_of_lt t.prop.1 t.prop.2 hdim]) z) = 0 := by
  classical
  let := Fintype.ofFinite (Set.Ioo r s)
  rw [finsum_eq_sum_of_fintype]
  refine Subtype.ext (toFinsetFinsupp_injective ?_)
  rw [Submodule.coe_sum, ZeroMemClass.coe_zero, map_sum, map_zero]
  ext ρ
  rw [_root_.sum_apply, zero_apply]
  by_cases hρc : #ρ = X.dim r + 1
  · simp_rw [toFinsetFinsupp_incidence, Finsupp.filter_apply]
    by_cases hρr : ρ ∈ X.subcomplex r
    · simp_rw [ite_eq_left hρr]
      exact sum_flagFaceSum_filter_apply z hρr hρc hdim
    · simp_rw [ite_eq_right hρr, sum_const_zero]
  · refine sum_eq_zero fun t _ => Finsupp.notMem_support_iff.mp fun h => hρc ?_
    exact (mem_range_toFinsetFinsupp_iff.mp (LinearMap.mem_range_self _ _) ρ h).2

/-- If exactly two strata `t₁ ≠ t₂` lie strictly between strata `r` and `s` of a cell whose
dimensions differ by two, then the composites of the incidence maps from `s` to `r` through `t₁`
and through `t₂` are opposite. -/
theorem incidence_comp_incidence_eq_neg {r s t₁ t₂ : X.Idx} (hdim : X.dim s = X.dim r + 2)
    (h₁ : t₁ ∈ Set.Ioo r s) (h₂ : t₂ ∈ Set.Ioo r s) (hne : t₁ ≠ t₂)
    (hS : ∀ t ∈ Set.Ioo r s, t = t₁ ∨ t = t₂) (z : X.orientation s) :
    X.incidence h₁.1 (X.dim_eq_add_one_of_lt_of_lt h₁.1 h₁.2 hdim)
        (X.incidence h₁.2 (by rw [hdim, X.dim_eq_add_one_of_lt_of_lt h₁.1 h₁.2 hdim]) z) =
      -X.incidence h₂.1 (X.dim_eq_add_one_of_lt_of_lt h₂.1 h₂.2 hdim)
        (X.incidence h₂.2 (by rw [hdim, X.dim_eq_add_one_of_lt_of_lt h₂.1 h₂.2 hdim]) z) := by
  classical
  have h := X.incidence_comp_incidence hdim z
  let := Fintype.ofFinite (Set.Ioo r s)
  have hu : (univ : Finset (Set.Ioo r s)) = {⟨t₁, h₁⟩, ⟨t₂, h₂⟩} := by
    ext t
    simp only [mem_univ, mem_insert, mem_singleton, true_iff, Subtype.ext_iff]
    exact hS t t.prop
  rw [finsum_eq_sum_of_fintype, hu, sum_pair (by simpa [Subtype.ext_iff] using hne)] at h
  exact eq_neg_of_add_eq_zero_left h

/-! ### Example: the standard simplex -/

/-- For faces `V ⊂ W` of the standard simplex with `W = insert v V`, the incidence map sends the
cell of `W` to `(-1) ^ #{j ∈ W | j < v}` times the cell of `V`. -/
theorem simplex_incidence {n : ℕ} {V W : (simplex n).Idx} (hVW : V < W)
    (hdim : (simplex n).dim W = (simplex n).dim V + 1) {v : Fin (n + 1)} (hv : v ∉ V.val)
    (hW : W.val = insert v V.val) :
    ((simplex n).incidence hVW hdim
        ⟨Finsupp.single (simplexTopCell (k := (simplex n).dim W)
          (Nat.sub_add_cancel W.property.card_pos).symm) 1,
          (simplex_orientation W).ge (Submodule.mem_span_singleton_self _)⟩).val =
      (-1 : ℤ) ^ #{j ∈ W.val | j < v} • Finsupp.single (simplexTopCell (k := (simplex n).dim V)
        (Nat.sub_add_cancel V.property.card_pos).symm) 1 := by
  classical
  refine toFinsetFinsupp_injective ?_
  rw [toFinsetFinsupp_incidence, map_zsmul, toFinsetFinsupp_single, toFinsetFinsupp_single,
    simplexTopCell_val_val, simplexTopCell_val_val]
  have hWcard : 2 ≤ #W.val := by
    rw [hW, card_insert_of_notMem hv]
    have := V.property.card_pos
    omega
  have hvW : v ∈ W.val := hW ▸ mem_insert_self v V.val
  have hVe : W.val.erase v = V.val := by rw [hW, erase_insert hv]
  ext ρ
  rw [Finsupp.filter_apply, smul_apply, Finsupp.single_apply]
  by_cases hρ : ρ = V.val
  · subst hρ
    rw [ite_eq_left (show V.val ∈ (simplex n).subcomplex V from
      self_mem_simplex.mpr V.property), ← hVe,
      IntervalDiagram.flagFaceSum_single_apply_erase hWcard hvW, hVe, ite_eq_left rfl]
    simp
  rw [ite_eq_right hρ, smul_zero]
  split_ifs with hρV
  · rw [IntervalDiagram.flagFaceSum_single_of_two_le hWcard, smul_apply, sum_apply,
      sum_eq_zero, smul_zero]
    intro w _
    rw [smul_apply, Finsupp.single_eq_of_ne, smul_zero]
    rintro rfl
    rcases eq_or_ne w v with rfl | hwv
    · exact hρ hVe
    · exact hv ((mem_simplex.mp hρV).2 (mem_erase.mpr ⟨hwv.symm, hvW⟩))
  · rfl

/-- In the standard simplex, if `W = insert a (insert b V)` with `a ≠ b` not in `V`, the faces
strictly between `V` and `W` are `insert a V` and `insert b V`. -/
theorem simplex_mem_Ioo_iff {n : ℕ} {V W t : (simplex n).Idx} {a b : Fin (n + 1)}
    (hab : a ≠ b) (ha : a ∉ V.val) (hb : b ∉ V.val) (hW : W.val = insert a (insert b V.val)) :
    t ∈ Set.Ioo V W ↔ t.val = insert a V.val ∨ t.val = insert b V.val := by
  rw [Set.mem_Ioo, ← Subtype.coe_lt_coe, ← Subtype.coe_lt_coe, hW]
  constructor
  · rintro ⟨hVt, htW⟩
    obtain ⟨c, hct, hc⟩ := exists_of_ssubset hVt
    have hcW := htW.subset hct
    obtain ⟨d, hd, hdt⟩ := exists_of_ssubset htW
    simp only [mem_insert] at hcW hd
    have key : ∀ x ∈ t.val, x = a ∨ x = b ∨ x ∈ V.val := fun x hx => by
      simpa only [mem_insert] using htW.subset hx
    rcases hcW with rfl | rfl | hcV
    · left
      refine Subset.antisymm (fun x hx => ?_) (insert_subset hct hVt.subset)
      rcases key x hx with rfl | rfl | hx'
      · exact mem_insert_self _ _
      · rcases hd with rfl | rfl | hdV
        · exact absurd hct hdt
        · exact absurd hx hdt
        · exact absurd (hVt.subset hdV) hdt
      · exact mem_insert_of_mem hx'
    · right
      refine Subset.antisymm (fun x hx => ?_) (insert_subset hct hVt.subset)
      rcases key x hx with rfl | rfl | hx'
      · rcases hd with rfl | rfl | hdV
        · exact absurd hx hdt
        · exact absurd hct hdt
        · exact absurd (hVt.subset hdV) hdt
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem hx'
    · exact absurd hcV hc
  · rintro (h | h) <;> rw [h]
    · refine ⟨ssubset_insert ha, ?_⟩
      rw [insert_comm]
      exact ssubset_insert (by simp [hab.symm, hb])
    · exact ⟨ssubset_insert hb, ssubset_insert (by simp [hab, ha])⟩

/-- The relation in codimension two on the standard simplex: for `W = insert a (insert b V)`, the
two ways of removing `a` and `b` from `W` give opposite signs. -/
example {n : ℕ} {V W : (simplex n).Idx} {a b : Fin (n + 1)} (hab : a ≠ b) (ha : a ∉ V.val)
    (hb : b ∉ V.val) (hW : W.val = insert a (insert b V.val)) :
    (-1 : ℤ) ^ #{j ∈ W.val | j < b} * (-1) ^ #{j ∈ insert a V.val | j < a} =
      -((-1) ^ #{j ∈ W.val | j < a} * (-1) ^ #{j ∈ insert b V.val | j < b}) := by
  let Va : (simplex n).Idx := ⟨insert a V.val, insert_nonempty a V.val⟩
  let Vb : (simplex n).Idx := ⟨insert b V.val, insert_nonempty b V.val⟩
  have hbVa : b ∉ Va.val := by simp [Va, hab.symm, hb]
  have haVb : a ∉ Vb.val := by simp [Vb, hab, ha]
  have hdim : (simplex n).dim W = (simplex n).dim V + 2 := by
    rw [simplex_dim, simplex_dim, hW, card_insert_of_notMem (by simp [hab, ha]),
      card_insert_of_notMem hb]
    have := V.property.card_pos
    omega
  have h₁ : Va ∈ Set.Ioo V W := (simplex_mem_Ioo_iff hab ha hb hW).mpr (Or.inl rfl)
  have h₂ : Vb ∈ Set.Ioo V W := (simplex_mem_Ioo_iff hab ha hb hW).mpr (Or.inr rfl)
  have hne : Va ≠ Vb := fun h => haVb (h ▸ mem_insert_self a V.val)
  -- The generator of the orientation module of a face, with coefficient `1` on its top cell.
  let g : ∀ U : (simplex n).Idx, (simplex n).orientation U := fun U =>
    ⟨_, (simplex_orientation U).ge (Submodule.mem_span_singleton_self _)⟩
  have e : ∀ {U U' : (simplex n).Idx} (hUU' : U < U') (hd) {v : Fin (n + 1)} (_ : v ∉ U.val)
      (_ : U'.val = insert v U.val),
      (simplex n).incidence hUU' hd (g U') = (-1 : ℤ) ^ #{j ∈ U'.val | j < v} • g U :=
    fun hUU' hd _ hv hU' => Subtype.ext (by
      rw [Submodule.coe_smul]
      exact simplex_incidence hUU' hd hv hU')
  have key := incidence_comp_incidence_eq_neg hdim h₁ h₂ hne
    (fun t ht => ((simplex_mem_Ioo_iff hab ha hb hW).mp ht).imp Subtype.ext Subtype.ext) (g W)
  rw [e h₁.2 _ hbVa (hW.trans (insert_comm a b V.val)), map_zsmul, e h₁.1 _ ha rfl,
    e h₂.2 _ haVb hW, map_zsmul, e h₂.1 _ hb rfl, smul_smul, smul_smul, ← neg_smul] at key
  refine smul_left_injective ℤ (fun h => ?_) key
  have := congrArg (fun x : (simplex n).orientation V => x.val) h
  simp [g] at this

end PLCell

end SymplecticGeometry

end
