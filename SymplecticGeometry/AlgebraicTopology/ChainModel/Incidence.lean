/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Basic
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedChainFinset
public import SymplecticGeometry.AlgebraicTopology.ChainModel.StratumDim
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.Orientation
import SymplecticGeometry.Data.Finset.Card
import TauCeti.Data.Finsupp.Filter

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
bijective
(`PreAbstractSimplicialComplex.IsPseudomanifold.bijective_of_span_singleton_eq_relativeTopCycles`).

The inverse `(X.incidence hts hdim).symm`, from the lower stratum to the upper one, has the
direction of the coboundary maps of orientation data on cell-like stratifications.

If `X.dim s = X.dim r + 2`, the composites of the incidence maps from `s` to `r` through the
strata `t` strictly between them add up to zero. On functions on finite sets of vertices, their
sum is the face operator applied to the parts of `∂z` on those strata, restricted to `r`. Each
face of `∂z` lies on exactly one stratum of codimension one in `s`, and at a face of `r` with
`X.dim r + 1` vertices only the faces on strata above `r` contribute
(`SymplecticGeometry.PLCell.le_of_card_eq_of_mem_subcomplex`). So the sum agrees there with
`∂∂z = 0`.

For strata of a product cell `X.prod Y`, the incidence maps are read through the isomorphisms
`SymplecticGeometry.PLCell.orientationProd` of orientation modules, which send `z ⊗ w` to the
shuffle product `f ⊠ g` of the functions of `z` and `w`. Its boundary is
`∂(f ⊠ g) = ∂f ⊠ g + (-1) ^ X.dim s • (f ⊠ ∂g)` (`SymplecticGeometry.flagFaceSum_staircaseProd`),
and restricting a shuffle product to the faces of the stratum `(u, t)` restricts its factors to
the faces of `u` and of `t`
(`PreAbstractSimplicialComplex.filter_mem_orderedProdLex_staircaseProd`). A relative top cycle of
`s` has no face on a stratum of smaller dimension, so towards `(u, t)` with `u < s` only the first
term remains, and towards `(s, v)` with `v < t` only the second, with its sign. This is the Koszul
sign convention for the boundary of a product; [Pardon2016], §8.7.1, uses the product of cells
and of their chains without fixing a sign.

## Main definitions

* `SymplecticGeometry.PLCell.incidence`: the incidence isomorphism between the orientation
  modules of a stratum and of a stratum of codimension one below it.

## Main results

* `SymplecticGeometry.PLCell.toFinsetFinsupp_incidence`,
  `SymplecticGeometry.PLCell.incidence_apply`: the incidence map is the restricted boundary.
* `SymplecticGeometry.PLCell.stdSimplex_incidence`: for faces `V ⊂ W` of a standard simplex with
  `W = insert v V`, it sends the cell of `W` to `(-1) ^ #{j ∈ W | j < v}` times the cell of `V`.
  `SymplecticGeometry.PLCell.stdSimplex_incidence_stdSimplexOrientation` states this with the
  standard generators `SymplecticGeometry.PLCell.stdSimplexOrientation`.
* `SymplecticGeometry.PLCell.sum_filter_flagFaceSum_toFinsetFinsupp`: for a family of strata
  below `s`, the parts of `∂z` on their subcomplexes add up to its part on their union, since
  each face of `∂z` lies on exactly one stratum of codimension one in `s`.
* `SymplecticGeometry.PLCell.incidence_comp_incidence`: the composites of incidence maps through
  the strata between two strata whose dimensions differ by two add up to zero, and
  `SymplecticGeometry.PLCell.incidence_comp_incidence_eq_neg`: where exactly two strata lie
  between them, the two composites are opposite.
* `SymplecticGeometry.PLCell.stdSimplex_mem_Ioo_iff`: in the standard simplex, the faces strictly
  between `V` and `insert a (insert b V)` are `insert a V` and `insert b V`; an example then
  derives the relation between the signs of `stdSimplex_incidence` for these faces.
* `SymplecticGeometry.PLCell.incidence_orientationProd_left`,
  `SymplecticGeometry.PLCell.incidence_orientationProd_right`: through the product isomorphisms,
  the incidence map of `X.prod Y` from `(s, t)` to `(u, t)` is `X.incidence ⊗ id`, and from
  `(s, t)` to `(s, v)` it is `(-1) ^ X.dim s • (id ⊗ Y.incidence)`; on pure tensors these are
  `SymplecticGeometry.PLCell.incidence_orientationProd_tmul_left` and
  `SymplecticGeometry.PLCell.incidence_orientationProd_tmul_right`, both derived from
  `SymplecticGeometry.PLCell.toFinsetFinsupp_incidence_orientationProd_tmul`, the restricted
  boundary formula of the shuffle product.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
* [S. Eilenberg, J. A. Zilber, *On products of complexes*, Amer. J. Math. 75 (1953),
  200–204][EilenbergZilber1953]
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
  rw [boundaryRestrict_apply, Finsupp.mem_support_filter] at hρ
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
      Submodule.subtype_apply, boundaryRestrict_apply, Finsupp.mem_support_filter] at hσ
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
    rw [Finsupp.mem_support_filter] at hσ
    exact ((X.subcomplex t).isRelLowerSet_faces hσ.2).2 hρσ hρne
  by_contra hρb
  -- The faces of `F` that contain `ρ` lie on `t`, so the part of `F` off `t` does not
  -- contribute at `ρ`.
  have h0 : ∀ σ ∈ F.support, ρ ⊆ σ → σ ∈ X.subcomplex t := fun σ hσ hρσ => by
    obtain ⟨t', ⟨hts', hσt'⟩, -⟩ := X.existsUnique_lt_mem_subcomplex (hz.2 σ hσ)
      (mem_and_card_of_mem_support_flagFaceSum _ hσ).2
    have hdim' := X.dim_add_one_eq_of_lt_of_mem_subcomplex hts' hσt'
      (mem_and_card_of_mem_support_flagFaceSum _ hσ).2
    have hle := X.le_of_notMem_pseudomanifoldBoundary_of_mem_subcomplex hρt hρb
      (((X.subcomplex t').isRelLowerSet_faces hσt').2 hρσ hρne)
    obtain rfl : t = t' := hle.eq_or_lt.resolve_right fun hlt => by
      have := X.dim_strictMono hlt
      omega
    exact hσt'
  refine Finsupp.mem_support_iff.mp hρ ?_
  rw [IntervalDiagram.flagFaceSum_filter_apply h0]
  simp only [F, IntervalDiagram.flagFaceSum_flagFaceSum, zero_apply]

/-- The incidence map, as a linear map between the orientation modules. -/
private def incidenceHom (hdim : X.dim s = X.dim t + 1) :
    X.orientation s →ₗ[ℤ] X.orientation t :=
  (incidenceChain hdim).codRestrict _ (incidenceChain_mem hdim)

/-- The incidence map sends a generator of the orientation module of `s` with unit coefficients
to a generator of the relative top cycles of the subcomplex of `t`. -/
private theorem span_incidenceChain (hts : t < s) (hdim : X.dim s = X.dim t + 1)
    {e : OrderedSimplicialChain (addSingletons X.triangulation.ι (X.subcomplex s)) ℤ (X.dim s)}
    (he : ∀ σ : RealizationCell (addSingletons X.triangulation.ι (X.subcomplex s)) (X.dim s),
      σ.val.val ∈ X.subcomplex s → IsUnit (e σ))
    (heo : e ∈ X.orientation s) :
    Submodule.span ℤ {incidenceChain hdim ⟨e, heo⟩} =
      (X.subcomplex t).relativeTopCycles ℤ (X.dim t) := by
  classical
  refine ((X.isPseudomanifold t).span_singleton_eq_relativeTopCycles_iff
    ((orientation_def t).le (incidenceChain_mem hdim _))).mpr ?_
  obtain ⟨τ, hτ, hτc⟩ := (X.isPseudomanifold t).exists_facet
  refine ⟨addSingletonsCell hτ hτc, by rwa [addSingletonsCell_val_val], ?_⟩
  rw [← toFinsetFinsupp_apply_val, addSingletonsCell_val_val, incidenceChain,
    LinearMap.codRestrictOfInjective_comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    boundaryRestrict_apply, Finsupp.filter_apply_pos _ _ hτ]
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
  have hf : ∀ σ' ∈ f.support, τ ⊆ σ' → insert v τ = σ' := fun σ' hσ' hτσ' => by
    obtain ⟨hσ'K, hσ'c⟩ :=
      mem_range_toFinsetFinsupp_iff.mp (LinearMap.mem_range_self _ e) σ' hσ'
    have hσ'mem : σ' ∈ (X.subcomplex s).cofacets (X.dim s) τ :=
      mem_cofacets.mpr ⟨mem_of_mem_addSingletons_of_one_lt_card hσ'K (by omega), hσ'c, hτσ'⟩
    rw [hρ, Set.mem_singleton_iff] at hσ'mem
    exact hσ'mem.symm
  have h := IntervalDiagram.flagFaceSum_filter_apply hf
  have hface := IntervalDiagram.flagFaceSum_single_apply_erase (s := insert v τ) (by omega)
    (mem_insert_self v τ) (f (insert v τ))
  rw [erase_insert hvτ] at hface
  rw [Finsupp.filter_eq, hface] at h
  rw [← h, show f (insert v τ) = e (addSingletonsCell hρK hρc) by
    rw [← toFinsetFinsupp_apply_val, addSingletonsCell_val_val]]
  exact (isUnit_one.neg.pow _).mul (he _ (by rwa [addSingletonsCell_val_val]))

/-- The incidence map is bijective: it sends a generator to a generator, and both orientation
modules are free of rank one. -/
private theorem bijective_incidenceHom (hts : t < s) (hdim : X.dim s = X.dim t + 1) :
    Function.Bijective (incidenceHom hdim) := by
  obtain ⟨e, he, hspan⟩ :=
    (X.isPseudomanifold s).exists_isUnit_span_singleton_eq_relativeTopCycles
  rw [← orientation_def] at hspan
  have heo : e ∈ X.orientation s := hspan ▸ Submodule.mem_span_singleton_self e
  -- The rank-one lemma is stated for maps into the relative top cycles, which are the
  -- orientation module of `t` up to `orientation_def`.
  let g := (LinearEquiv.ofEq _ _ (orientation_def t)).toLinearMap ∘ₗ incidenceHom hdim
  have hm : Submodule.span ℤ {(g ⟨e, heo⟩ : OrderedSimplicialChain _ ℤ _)} =
      (X.subcomplex t).relativeTopCycles ℤ (X.dim t) := by
    simpa only [g, incidenceHom, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_ofEq_apply, LinearMap.codRestrict_apply] using
      span_incidenceChain hts hdim he heo
  have hg : Function.Bijective g :=
    (X.isPseudomanifold t).bijective_of_span_singleton_eq_relativeTopCycles (by simp) g hm
  rw [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap] at hg
  exact (EquivLike.comp_bijective _ _).mp hg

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

/-! ### The parts of the boundary on the strata of codimension one -/

open Classical in
/-- For `z` in the orientation module of `s` and a family of strata below `s`, the parts of the
boundary `∂z`, computed by the face operator, on the subcomplexes of the strata of the family add
up to its part on their union: each face of `∂z` lies on exactly one stratum of codimension one in
`s` (`PLCell.existsUnique_lt_mem_subcomplex`). -/
theorem sum_filter_flagFaceSum_toFinsetFinsupp {p : X.Idx → Prop} [Fintype {t // p t}]
    (hp : ∀ t, p t → t < s) (z : X.orientation s) :
    ∑ t : {t // p t}, (IntervalDiagram.flagFaceSum (toFinsetFinsupp ℤ (X.dim s) z.val)).filter
        (· ∈ X.subcomplex t.val) =
      (IntervalDiagram.flagFaceSum (toFinsetFinsupp ℤ (X.dim s) z.val)).filter
        (fun σ => ∃ t : {t // p t}, σ ∈ X.subcomplex t.val) := by
  have hz := mem_relativeTopCycles_iff_toFinsetFinsupp.mp ((orientation_def s).le z.property)
  set F := IntervalDiagram.flagFaceSum (toFinsetFinsupp ℤ (X.dim s) z.val)
  ext σ
  rw [_root_.sum_apply, Finsupp.filter_apply]
  simp_rw [Finsupp.filter_apply]
  by_cases hσ : F σ = 0
  · simp [hσ]
  have hσF := Finsupp.mem_support_iff.mpr hσ
  obtain ⟨t', -, ht'⟩ := X.existsUnique_lt_mem_subcomplex (hz.2 σ hσF)
    (mem_and_card_of_mem_support_flagFaceSum _ hσF).2
  by_cases hq : ∃ t : {t // p t}, σ ∈ X.subcomplex t.val
  · obtain ⟨t, ht⟩ := hq
    rw [ite_eq_left ⟨t, ht⟩, Finset.sum_eq_single t (fun b _ hb => ite_eq_right fun hb' => hb
      (Subtype.ext ((ht' _ ⟨hp _ b.prop, hb'⟩).trans (ht' _ ⟨hp _ t.prop, ht⟩).symm)))
      (fun h => absurd (mem_univ t) h), ite_eq_left ht]
  · rw [ite_eq_right hq]
    exact sum_eq_zero fun t _ => ite_eq_right fun h => hq ⟨t, h⟩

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
  have hρne : ρ.Nonempty := card_pos.mp (by omega)
  -- The parts of `∂z` on the strata strictly between `r` and `s` add up to its part on their
  -- union.
  rw [← _root_.sum_apply, ← map_sum,
    sum_filter_flagFaceSum_toFinsetFinsupp (p := (· ∈ Set.Ioo r s)) (fun _ ht => ht.2)]
  set F := IntervalDiagram.flagFaceSum (toFinsetFinsupp ℤ (X.dim s) z.val)
  -- The faces that lie on a stratum strictly between `r` and `s`.
  let q : Finset X.triangulation.ι → Prop := fun σ => ∃ t : Set.Ioo r s, σ ∈ X.subcomplex t.val
  -- Every face of `∂z` that contains `ρ` lies on a stratum strictly between `r` and `s`.
  have h0 : ∀ σ ∈ F.support, ρ ⊆ σ → q σ := fun σ hσ hρσ => by
    have hσc := (mem_and_card_of_mem_support_flagFaceSum _ hσ).2
    obtain ⟨t', ⟨hts', hσt'⟩, -⟩ := X.existsUnique_lt_mem_subcomplex (hz.2 σ hσ) hσc
    have hdim' := X.dim_add_one_eq_of_lt_of_mem_subcomplex hts' hσt' hσc
    have hle := X.le_of_card_eq_of_mem_subcomplex hρr hρc
      (((X.subcomplex t').isRelLowerSet_faces hσt').2 hρσ hρne)
    exact ⟨⟨t', hle.lt_of_ne (by rintro rfl; omega), hts'⟩, hσt'⟩
  rw [IntervalDiagram.flagFaceSum_filter_apply h0]
  simp only [F, IntervalDiagram.flagFaceSum_flagFaceSum, zero_apply]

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

/-- The double sum of the composites of incidence maps vanishes: for a stratum `s` of a cell, a
family `F` of linear maps out of the orientation modules of the strata of codimension two in `s`,
and `z` in the orientation module of `s`, the sum over the strata `r < s` of codimension one in
`s`, and then over the strata `t < r` of codimension one in `r`, of `F t` applied to the image of
`z` under the incidence maps from `s` to `r` and from `r` to `t`, is zero. It follows from
`PLCell.incidence_comp_incidence` by summing over `t` first. -/
theorem finsum_finsum_incidence_comp_incidence {M : Type*} [AddCommGroup M] {s : X.Idx}
    (F : ∀ t : X.Idx, X.dim s = X.dim t + 2 → X.orientation t →ₗ[ℤ] M) (z : X.orientation s) :
    ∑ᶠ r : {r : X.Idx // r < s ∧ X.dim s = X.dim r + 1},
      ∑ᶠ t : {t : X.Idx // t < r.val ∧ X.dim r.val = X.dim t + 1},
        F t.val (by have := r.prop.2; have := t.prop.2; omega)
          (X.incidence t.prop.1 t.prop.2 (X.incidence r.prop.1 r.prop.2 z)) = 0 := by
  classical
  -- Reindex the pairs of strata `t < r < s` of codimension one by the strata `t` of codimension
  -- two in `s`, and the strata `r` strictly between `t` and `s`.
  let E : (Σ r : {r : X.Idx // r < s ∧ X.dim s = X.dim r + 1},
      {t : X.Idx // t < r.val ∧ X.dim r.val = X.dim t + 1}) ≃
      Σ t : {t : X.Idx // X.dim s = X.dim t + 2}, Set.Ioo t.val s :=
    { toFun p := ⟨⟨p.2.val, by have := p.1.prop.2; have := p.2.prop.2; omega⟩,
        ⟨p.1.val, p.2.prop.1, p.1.prop.1⟩⟩
      invFun q := ⟨⟨q.2.val, q.2.prop.2, by
          have := X.dim_eq_add_one_of_lt_of_lt q.2.prop.1 q.2.prop.2 q.1.prop
          have := q.1.prop
          omega⟩,
        ⟨q.1.val, q.2.prop.1, X.dim_eq_add_one_of_lt_of_lt q.2.prop.1 q.2.prop.2 q.1.prop⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let := Fintype.ofFinite {r : X.Idx // r < s ∧ X.dim s = X.dim r + 1}
  let := Fintype.ofFinite {t : X.Idx // X.dim s = X.dim t + 2}
  let (r : X.Idx) := Fintype.ofFinite {t : X.Idx // t < r ∧ X.dim r = X.dim t + 1}
  let (t : X.Idx) := Fintype.ofFinite (Set.Ioo t s)
  refine (finsum_eq_sum_of_fintype _).trans <|
    (sum_congr rfl fun r _ => finsum_eq_sum_of_fintype _).trans <|
    (Fintype.sum_sigma fun p : Σ r : {r : X.Idx // r < s ∧ X.dim s = X.dim r + 1},
        {t : X.Idx // t < r.val ∧ X.dim r.val = X.dim t + 1} =>
      F p.2.val (by have := p.1.prop.2; have := p.2.prop.2; omega)
        (X.incidence p.2.prop.1 p.2.prop.2 (X.incidence p.1.prop.1 p.1.prop.2 z))).symm.trans <|
    (Fintype.sum_equiv E _ (fun q => F q.1.val q.1.prop
      (X.incidence q.2.prop.1 (X.dim_eq_add_one_of_lt_of_lt q.2.prop.1 q.2.prop.2 q.1.prop)
        (X.incidence q.2.prop.2 (by
          have := X.dim_eq_add_one_of_lt_of_lt q.2.prop.1 q.2.prop.2 q.1.prop
          have := q.1.prop
          omega) z))) fun _ => rfl).trans <|
    (Fintype.sum_sigma _).trans <| sum_eq_zero fun t _ => ?_
  exact (map_sum (F t.val t.prop) _ _).symm.trans <|
    (congrArg _ ((finsum_eq_sum_of_fintype _).symm.trans
      (X.incidence_comp_incidence t.prop z))).trans (map_zero _)

/-! ### Product strata -/

section Prod

open TensorProduct

variable {Y : PLCell.{u}}

open Classical in
/-- As a function on finite sets of vertices, the image of `z ⊗ w` (`PLCell.orientationProd`)
under the incidence map of `X.prod Y` from `(s, t)` to a stratum `(u, v)` below it is the
restriction to the faces of `(u, v)` of the boundary formula
`∂(f ⊠ g) = ∂f ⊠ g + (-1) ^ X.dim s • (f ⊠ ∂g)` of the shuffle product
(`SymplecticGeometry.flagFaceSum_staircaseProd`), with `f` and `g` the functions of `z` and `w`.
Restricting a shuffle product to the faces of `(u, v)` is restricting its factors to the faces of
`u` and of `v` (`PreAbstractSimplicialComplex.filter_mem_orderedProdLex_staircaseProd`). -/
theorem toFinsetFinsupp_incidence_orientationProd_tmul {s u : X.Idx} {t v : Y.Idx}
    (h : ((u, v) : (X.prod Y).Idx) < (s, t))
    (hdim : (X.prod Y).dim (s, t) = (X.prod Y).dim (u, v) + 1) (z : X.orientation s)
    (w : Y.orientation t) :
    toFinsetFinsupp ℤ ((X.prod Y).dim (u, v))
        ((X.prod Y).incidence h hdim (X.orientationProd Y s t (z ⊗ₜ w))).val =
      staircaseProd
          ((IntervalDiagram.flagFaceSum (toFinsetFinsupp ℤ (X.dim s) z.val)).filter
            (· ∈ X.subcomplex u))
          ((toFinsetFinsupp ℤ (Y.dim t) w.val).filter (· ∈ Y.subcomplex v)) +
        (-1 : ℤ) ^ X.dim s • staircaseProd
          ((toFinsetFinsupp ℤ (X.dim s) z.val).filter (· ∈ X.subcomplex u))
          ((IntervalDiagram.flagFaceSum (toFinsetFinsupp ℤ (Y.dim t) w.val)).filter
            (· ∈ Y.subcomplex v)) := by
  rw [toFinsetFinsupp_incidence, toFinsetFinsupp_orientationProd_tmul,
    flagFaceSum_staircaseProd fun σ hσ ↦
      (mem_and_card_of_mem_support_toFinsetFinsupp_orientation z hσ).2,
    Finsupp.filter_add, Finsupp.filter_smul, prod_subcomplex_mk]
  -- The vertex type of `X.prod Y` is `X.triangulation.ι ×ₗ Y.triangulation.ι` by definition
  -- (`PLCell.prod` is exposed), but not syntactically.
  erw [filter_mem_orderedProdLex_staircaseProd, filter_mem_orderedProdLex_staircaseProd]

/-- The incidence map of the product cell `X.prod Y` from `(s, t)` to `(u, t)`, for strata
`u < s` of `X` with `X.dim s = X.dim u + 1`, sends the product `z ⊗ w` of orientations
(`PLCell.orientationProd`) to the product of the image of `z` under the incidence map of `X` and
of `w`. With `f` and `g` the functions of `z` and `w`, this is the first term of the boundary
formula `∂(f ⊠ g) = ∂f ⊠ g + (-1) ^ X.dim s • (f ⊠ ∂g)` of the shuffle product
(`SymplecticGeometry.flagFaceSum_staircaseProd`), restricted to the faces of `(u, t)`
(`PLCell.toFinsetFinsupp_incidence_orientationProd_tmul`): `f` has no face on `u`. -/
theorem incidence_orientationProd_tmul_left {s u : X.Idx} (hus : u < s)
    (hdim : X.dim s = X.dim u + 1) (t : Y.Idx) (z : X.orientation s) (w : Y.orientation t) :
    (X.prod Y).incidence (s := ((s, t) : (X.prod Y).Idx)) (t := ((u, t) : (X.prod Y).Idx))
        (Prod.mk_lt_mk_iff_left.mpr hus) (by simp only [prod_dim]; omega)
        (X.orientationProd Y s t (z ⊗ₜ w)) =
      X.orientationProd Y u t (X.incidence hus hdim z ⊗ₜ w) := by
  classical
  refine Subtype.ext (toFinsetFinsupp_injective ?_)
  rw [toFinsetFinsupp_incidence_orientationProd_tmul, toFinsetFinsupp_orientationProd_tmul,
    filter_toFinsetFinsupp_orientation_eq_zero (t := u) (by omega) z,
    filter_toFinsetFinsupp_orientation w, map_zero, LinearMap.zero_apply, smul_zero, add_zero,
    toFinsetFinsupp_incidence]

/-- The incidence map of the product cell `X.prod Y` from `(s, t)` to `(s, v)`, for strata
`v < t` of `Y` with `Y.dim t = Y.dim v + 1`, sends the product `z ⊗ w` of orientations
(`PLCell.orientationProd`) to `(-1) ^ X.dim s` times the product of `z` and of the image of `w`
under the incidence map of `Y`. With `f` and `g` the functions of `z` and `w`, this is
the second term of the boundary formula `∂(f ⊠ g) = ∂f ⊠ g + (-1) ^ X.dim s • (f ⊠ ∂g)` of
the shuffle product (`SymplecticGeometry.flagFaceSum_staircaseProd`), with the Koszul sign of
moving the boundary past the first factor, restricted to the faces of `(s, v)`
(`PLCell.toFinsetFinsupp_incidence_orientationProd_tmul`): `g` has no face on `v`. -/
theorem incidence_orientationProd_tmul_right (s : X.Idx) {t v : Y.Idx} (hvt : v < t)
    (hdim : Y.dim t = Y.dim v + 1) (z : X.orientation s) (w : Y.orientation t) :
    (X.prod Y).incidence (s := ((s, t) : (X.prod Y).Idx)) (t := ((s, v) : (X.prod Y).Idx))
        (Prod.mk_lt_mk_iff_right.mpr hvt) (by simp only [prod_dim]; omega)
        (X.orientationProd Y s t (z ⊗ₜ w)) =
      (-1 : ℤ) ^ X.dim s • X.orientationProd Y s v (z ⊗ₜ Y.incidence hvt hdim w) := by
  classical
  refine Subtype.ext (toFinsetFinsupp_injective ?_)
  rw [Submodule.coe_smul, map_zsmul, toFinsetFinsupp_incidence_orientationProd_tmul,
    toFinsetFinsupp_orientationProd_tmul,
    filter_toFinsetFinsupp_orientation_eq_zero (t := v) (by omega) w,
    filter_toFinsetFinsupp_orientation z, map_zero, zero_add, toFinsetFinsupp_incidence]

/-- Read through the product isomorphisms `PLCell.orientationProd`, the incidence map of
`X.prod Y` from `(s, t)` to `(u, t)` is the incidence map of `X` from `s` to `u` tensored with
the identity of the orientation module of `t`. -/
theorem incidence_orientationProd_left {s u : X.Idx} (hus : u < s)
    (hdim : X.dim s = X.dim u + 1) (t : Y.Idx) (x : X.orientation s ⊗[ℤ] Y.orientation t) :
    (X.prod Y).incidence (s := ((s, t) : (X.prod Y).Idx)) (t := ((u, t) : (X.prod Y).Idx))
        (Prod.mk_lt_mk_iff_left.mpr hus) (by simp only [prod_dim]; omega)
        (X.orientationProd Y s t x) =
      X.orientationProd Y u t ((X.incidence hus hdim).rTensor (Y.orientation t) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z w => rw [LinearEquiv.rTensor_tmul, incidence_orientationProd_tmul_left]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- Read through the product isomorphisms `PLCell.orientationProd`, the incidence map of
`X.prod Y` from `(s, t)` to `(s, v)` is `(-1) ^ X.dim s` times the identity of the orientation
module of `s` tensored with the incidence map of `Y` from `t` to `v`. -/
theorem incidence_orientationProd_right (s : X.Idx) {t v : Y.Idx} (hvt : v < t)
    (hdim : Y.dim t = Y.dim v + 1) (x : X.orientation s ⊗[ℤ] Y.orientation t) :
    (X.prod Y).incidence (s := ((s, t) : (X.prod Y).Idx)) (t := ((s, v) : (X.prod Y).Idx))
        (Prod.mk_lt_mk_iff_right.mpr hvt) (by simp only [prod_dim]; omega)
        (X.orientationProd Y s t x) =
      (-1 : ℤ) ^ X.dim s • X.orientationProd Y s v ((Y.incidence hvt hdim).lTensor _ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z w => rw [LinearEquiv.lTensor_tmul, incidence_orientationProd_tmul_right]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, smul_add]

end Prod

/-! ### Example: the standard simplex -/

section StdSimplex

variable {ι : Type u} [LinearOrder ι] [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- For faces `V ⊂ W` of the standard simplex with `W = insert v V`, the incidence map sends the
cell of `W` to `(-1) ^ #{j ∈ W | j < v}` times the cell of `V`. -/
theorem stdSimplex_incidence {V W : (stdSimplex ι).Idx} (hVW : V < W)
    (hdim : (stdSimplex ι).dim W = (stdSimplex ι).dim V + 1) {v : ι} (hv : v ∉ V.val)
    (hW : W.val = insert v V.val) :
    ((stdSimplex ι).incidence hVW hdim
        ⟨Finsupp.single (simplexTopCell (k := (stdSimplex ι).dim W)
          (Nat.sub_add_cancel W.property.card_pos).symm) 1,
          (stdSimplex_orientation W).ge (Submodule.mem_span_singleton_self _)⟩).val =
      (-1 : ℤ) ^ #{j ∈ W.val | j < v} • Finsupp.single (simplexTopCell (k := (stdSimplex ι).dim V)
        (Nat.sub_add_cancel V.property.card_pos).symm) 1 := by
  -- The lemmas on `IntervalDiagram.flagFaceSum` use the order's `DecidableEq`.
  obtain rfl := Subsingleton.elim ‹DecidableEq ι› (fun a b => LinearOrder.toDecidableEq a b)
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
    rw [ite_eq_left (show V.val ∈ (stdSimplex ι).subcomplex V from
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

/-- For faces `V ⊂ W` of the standard simplex with `W = insert v V`, the incidence map sends the
standard generator of the orientation module of `W` to `(-1) ^ #{j ∈ W | j < v}` times that of
`V`. -/
theorem stdSimplex_incidence_stdSimplexOrientation {V W : (stdSimplex ι).Idx} (hVW : V < W)
    (hdim : (stdSimplex ι).dim W = (stdSimplex ι).dim V + 1) {v : ι} (hv : v ∉ V.val)
    (hW : W.val = insert v V.val) :
    (stdSimplex ι).incidence hVW hdim (stdSimplexOrientation W) =
      (-1 : ℤ) ^ #{j ∈ W.val | j < v} • stdSimplexOrientation V := by
  have hW' : stdSimplexOrientation W = ⟨_, (stdSimplex_orientation W).ge
      (Submodule.mem_span_singleton_self _)⟩ := Subtype.ext (coe_stdSimplexOrientation W)
  refine Subtype.ext ?_
  rw [hW', Submodule.coe_smul, coe_stdSimplexOrientation]
  exact stdSimplex_incidence hVW hdim hv hW

/-- In the standard simplex, if `W = insert a (insert b V)` with `a ≠ b` not in `V`, the faces
strictly between `V` and `W` are `insert a V` and `insert b V`. -/
theorem stdSimplex_mem_Ioo_iff {V W t : (stdSimplex ι).Idx} {a b : ι}
    (hab : a ≠ b) (ha : a ∉ V.val) (hb : b ∉ V.val) (hW : W.val = insert a (insert b V.val)) :
    t ∈ Set.Ioo V W ↔ t.val = insert a V.val ∨ t.val = insert b V.val := by
  rw [Set.mem_Ioo, ← Subtype.coe_lt_coe, ← Subtype.coe_lt_coe, hW]
  exact ssubset_and_ssubset_insert_insert_iff hab ha hb

/-- The relation in codimension two on the standard simplex: for `W = insert a (insert b V)`, the
two ways of removing `a` and `b` from `W` give opposite signs. -/
example {V W : (stdSimplex ι).Idx} {a b : ι} (hab : a ≠ b) (ha : a ∉ V.val)
    (hb : b ∉ V.val) (hW : W.val = insert a (insert b V.val)) :
    (-1 : ℤ) ^ #{j ∈ W.val | j < b} * (-1) ^ #{j ∈ insert a V.val | j < a} =
      -((-1) ^ #{j ∈ W.val | j < a} * (-1) ^ #{j ∈ insert b V.val | j < b}) := by
  let Va : (stdSimplex ι).Idx := ⟨insert a V.val, insert_nonempty a V.val⟩
  let Vb : (stdSimplex ι).Idx := ⟨insert b V.val, insert_nonempty b V.val⟩
  have hbVa : b ∉ Va.val := by simp [Va, hab.symm, hb]
  have haVb : a ∉ Vb.val := by simp [Vb, hab, ha]
  have hdim : (stdSimplex ι).dim W = (stdSimplex ι).dim V + 2 := by
    rw [stdSimplex_dim, stdSimplex_dim, hW, card_insert_of_notMem (by simp [hab, ha]),
      card_insert_of_notMem hb]
    have := V.property.card_pos
    omega
  have h₁ : Va ∈ Set.Ioo V W := (stdSimplex_mem_Ioo_iff hab ha hb hW).mpr (Or.inl rfl)
  have h₂ : Vb ∈ Set.Ioo V W := (stdSimplex_mem_Ioo_iff hab ha hb hW).mpr (Or.inr rfl)
  have hne : Va ≠ Vb := fun h => haVb (h ▸ mem_insert_self a V.val)
  have key := incidence_comp_incidence_eq_neg hdim h₁ h₂ hne
    (fun t ht => ((stdSimplex_mem_Ioo_iff hab ha hb hW).mp ht).imp Subtype.ext Subtype.ext)
    (stdSimplexOrientation W)
  rw [stdSimplex_incidence_stdSimplexOrientation h₁.2 _ hbVa (hW.trans (insert_comm a b V.val)),
    map_zsmul, stdSimplex_incidence_stdSimplexOrientation h₁.1 _ ha rfl,
    stdSimplex_incidence_stdSimplexOrientation h₂.2 _ haVb hW, map_zsmul,
    stdSimplex_incidence_stdSimplexOrientation h₂.1 _ hb rfl, smul_smul, smul_smul,
    ← neg_smul] at key
  have hne0 : stdSimplexOrientation V ≠ 0 := fun h =>
    one_ne_zero (zsmul_stdSimplexOrientation_eq_zero_iff.mp ((one_smul ℤ _).trans h))
  exact smul_left_injective ℤ hne0 key

end StdSimplex

end PLCell

end SymplecticGeometry

end
