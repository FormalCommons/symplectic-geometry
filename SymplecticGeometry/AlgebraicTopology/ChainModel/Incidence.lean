/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedChainFinset
import SymplecticGeometry.AlgebraicTopology.ChainModel.StratumDim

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

## Main definitions

* `SymplecticGeometry.PLCell.incidence`: the incidence isomorphism between the orientation
  modules of a stratum and of a stratum of codimension one below it.

## Main results

* `SymplecticGeometry.PLCell.toFinsetFinsupp_incidence`,
  `SymplecticGeometry.PLCell.incidence_apply`: the incidence map is the restricted boundary.
* `SymplecticGeometry.PLCell.simplex_incidence`: for faces `V ⊂ W` of the standard simplex with
  `W = insert v V`, it sends the cell of `W` to `(-1) ^ #{j ∈ W | j < v}` times the cell of `V`.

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
  (LinearEquiv.ofInjective _ toFinsetFinsupp_injective).symm.toLinearMap ∘ₗ
    (boundaryRestrict s t ∘ₗ (X.orientation s).subtype).codRestrict _
      fun z => boundaryRestrict_mem_range hdim z

private theorem toFinsetFinsupp_incidenceChain (hdim : X.dim s = X.dim t + 1)
    (z : X.orientation s) :
    toFinsetFinsupp ℤ (X.dim t) (incidenceChain hdim z) = boundaryRestrict s t z := by
  rw [incidenceChain, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.ofInjective_symm_apply]
  exact LinearMap.codRestrict_apply _ _ _

/-- The restricted boundary of a relative top cycle of `s` is a relative top cycle of `t`. -/
private theorem incidenceChain_mem (hdim : X.dim s = X.dim t + 1) (z : X.orientation s) :
    incidenceChain hdim z ∈ X.orientation t := by
  classical
  have hz := mem_relativeTopCycles_iff_toFinsetFinsupp.mp ((orientation_def s).le z.property)
  rw [orientation_def, mem_relativeTopCycles_iff_toFinsetFinsupp]
  refine ⟨fun σ hσ => ?_, fun ρ hρ => ?_⟩
  · rw [toFinsetFinsupp_incidenceChain, boundaryRestrict_apply, Finsupp.support_filter,
      mem_filter] at hσ
    exact hσ.2
  have hρne : ρ.Nonempty := by
    rcases (mem_and_card_of_mem_support_flagFaceSum _ hρ).1 with h | ⟨v, rfl⟩
    · exact ((X.subcomplex t).isRelLowerSet_faces h).1
    · exact singleton_nonempty v
  rw [toFinsetFinsupp_incidenceChain, boundaryRestrict_apply] at hρ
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
  rw [← toFinsetFinsupp_apply_val, toFinsetFinsupp_incidenceChain, boundaryRestrict_apply,
    Finsupp.filter_apply_pos _ _ hτ]
  -- `τ` lies in the boundary subcomplex of `s`, so in exactly one top simplex `σ` of `s`.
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
  have hne : incidenceChain hdim ⟨e, heo⟩ ≠ 0 := by
    intro h0
    have := finrank_orientation t
    rw [← hgen, h0, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot] at this
    exact zero_ne_one this
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx => ?_, fun y => ?_⟩
  · have hx' : x.val ∈ Submodule.span ℤ {e} := by rw [hspan]; exact x.property
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx'
    obtain rfl : x = c • ⟨e, heo⟩ := Subtype.ext hc.symm
    have hc0 : c • incidenceChain hdim ⟨e, heo⟩ = 0 := by
      rw [← map_smul]
      exact congrArg Subtype.val hx
    rw [(smul_eq_zero.mp hc0).resolve_right hne, zero_smul]
  · have hy : y.val ∈ Submodule.span ℤ {incidenceChain hdim ⟨e, heo⟩} := by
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
  toFinsetFinsupp_incidenceChain hdim z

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

end PLCell

end SymplecticGeometry

end
