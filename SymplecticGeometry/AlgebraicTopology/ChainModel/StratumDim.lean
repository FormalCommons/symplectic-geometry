/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Basic

/-!
# Dimensions of the strata of a cell

The pseudomanifold conditions in the definition of a cell (`SymplecticGeometry.PLCell`) control
the dimensions of its strata. The subcomplex of a stratum `t` below `s` lies in the boundary
subcomplex of `s`, whose faces have at most `X.dim s` vertices, while it has a face with
`X.dim t + 1` vertices; so the dimension is strictly monotone. A face with `X.dim s` vertices of
the boundary subcomplex of `s` therefore lies in the subcomplex of a stratum `t < s` of dimension
`X.dim s - 1`, and the points whose barycentric coordinates are supported exactly on it all lie
in the open stratum of `t`; so that stratum is unique. Between two strata whose dimensions differ
by two, every stratum has the dimension in between.

These are the facts about dimensions on which the incidence signs between a stratum and its
codimension-one strata, and the relation between them in codimension two, are built. They hold
for every cell and are part of the general chain-model infrastructure. The strata strictly
between `r` and `s` form the finite set `Set.Ioo r s` (`Set.toFinite`), since a cell has finitely
many strata.

## Main results

* `SymplecticGeometry.PLCell.dim_strictMono`: the dimension of the strata is strictly monotone.
* `SymplecticGeometry.PLCell.stratum_eq_of_card_eq`: a point whose barycentric coordinates are
  supported on a face with `X.dim t + 1` vertices of the subcomplex of `t` lies in the open
  stratum of `t`.
* `SymplecticGeometry.PLCell.existsUnique_lt_mem_subcomplex`: a face with `X.dim s` vertices of
  the boundary subcomplex of `s` lies in the subcomplex of exactly one stratum `t < s`, and
  `SymplecticGeometry.PLCell.dim_add_one_eq_of_lt_of_mem_subcomplex`: such a stratum has
  dimension `X.dim s - 1`.
* `SymplecticGeometry.PLCell.dim_eq_add_one_of_lt_of_lt`: if `X.dim s = X.dim r + 2`, every
  stratum `t` with `r < t < s` has dimension `X.dim r + 1`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

open Set

namespace SymplecticGeometry

namespace PLCell

universe u

variable (X : PLCell.{u})

/-- The dimension of the strata of a cell is strictly monotone. -/
theorem dim_strictMono : StrictMono X.dim := fun t s hts => by
  obtain ⟨σ, hσ, hcard⟩ := (X.isPseudomanifold t).exists_facet
  have := PreAbstractSimplicialComplex.card_le_of_mem_pseudomanifoldBoundary
    ((X.mem_pseudomanifoldBoundary_iff s σ).mpr ⟨t, hts, hσ⟩)
  omega

/-- A point of a cell whose barycentric coordinates are supported on a face with `X.dim t + 1`
vertices of the subcomplex of a stratum `t` lies in the open stratum of `t`. -/
theorem stratum_eq_of_card_eq {x : X} {t : X.Idx}
    (ht : X.triangulation.e.symm x ∈
      AbstractSimplicialComplex.realizationPolyhedron X.triangulation.K (X.subcomplex t))
    (hcard : (X.triangulation.e.symm x).val.support.card = X.dim t + 1) :
    X.stratum x = t := by
  refine ((X.stratum_le_iff x t).mpr
    (AbstractSimplicialComplex.mem_realizationPolyhedron.mp ht)).lt_or_eq.resolve_left
    fun hlt => ?_
  have h₁ := (X.isPseudomanifold _).isPure.card_le ((X.stratum_le_iff x _).mp le_rfl)
  have h₂ := X.dim_strictMono hlt
  omega

/-- A face of the subcomplex of a stratum `t` of a cell that is not in its boundary subcomplex
lies in the subcomplex of a stratum `t'` only if `t ≤ t'`: the points whose barycentric
coordinates are supported exactly on it lie in the open stratum of `t`. -/
theorem le_of_notMem_pseudomanifoldBoundary_of_mem_subcomplex {σ : Finset X.triangulation.ι}
    {t t' : X.Idx} (ht : σ ∈ X.subcomplex t)
    (hσ : σ ∉ (X.subcomplex t).pseudomanifoldBoundary (X.dim t)) (ht' : σ ∈ X.subcomplex t') :
    t ≤ t' := by
  obtain ⟨x, -, hx⟩ := X.exists_support_eq (X.subcomplex_le t ht)
  have hxt : X.stratum x = t := ((hx t).mpr ht).lt_or_eq.resolve_left fun hlt =>
    hσ ((X.mem_pseudomanifoldBoundary_iff t σ).mpr ⟨_, hlt, (hx _).mp le_rfl⟩)
  exact hxt ▸ (hx t').mpr ht'

/-- A face with `X.dim t + 1` vertices of the subcomplex of a stratum `t` of a cell lies in the
subcomplex of a stratum `t'` only if `t ≤ t'`. -/
theorem le_of_card_eq_of_mem_subcomplex {σ : Finset X.triangulation.ι} {t t' : X.Idx}
    (ht : σ ∈ X.subcomplex t) (hcard : σ.card = X.dim t + 1) (ht' : σ ∈ X.subcomplex t') :
    t ≤ t' :=
  X.le_of_notMem_pseudomanifoldBoundary_of_mem_subcomplex ht (fun h => by
    have := PreAbstractSimplicialComplex.card_le_of_mem_pseudomanifoldBoundary h; omega) ht'

/-- A face with `X.dim t + 1` vertices of the subcomplex of a stratum `t` of a cell lies in the
subcomplex of a stratum `t'` exactly when `t ≤ t'`. -/
theorem mem_subcomplex_iff_le_of_card_eq {σ : Finset X.triangulation.ι} {t t' : X.Idx}
    (ht : σ ∈ X.subcomplex t) (hcard : σ.card = X.dim t + 1) :
    σ ∈ X.subcomplex t' ↔ t ≤ t' :=
  ⟨X.le_of_card_eq_of_mem_subcomplex ht hcard, fun h => X.subcomplex_mono h ht⟩

/-- If a face with `X.dim s` vertices lies in the subcomplex of a stratum `t < s` of a cell,
then `t` has dimension `X.dim s - 1`. -/
theorem dim_add_one_eq_of_lt_of_mem_subcomplex {σ : Finset X.triangulation.ι} {s t : X.Idx}
    (hts : t < s) (ht : σ ∈ X.subcomplex t) (hcard : σ.card = X.dim s) :
    X.dim t + 1 = X.dim s := by
  have h₁ := (X.isPseudomanifold _).isPure.card_le ht
  have h₂ := X.dim_strictMono hts
  omega

/-- A face with `X.dim s` vertices of the boundary subcomplex of a stratum `s` of a cell lies in
the subcomplex of exactly one stratum `t < s`: the stratum of the points whose barycentric
coordinates are supported exactly on it. That stratum has dimension `X.dim s - 1`
(`PLCell.dim_add_one_eq_of_lt_of_mem_subcomplex`). -/
theorem existsUnique_lt_mem_subcomplex {s : X.Idx} {σ : Finset X.triangulation.ι}
    (hσ : σ ∈ (X.subcomplex s).pseudomanifoldBoundary (X.dim s)) (hcard : σ.card = X.dim s) :
    ∃! t, t < s ∧ σ ∈ X.subcomplex t := by
  obtain ⟨t, hts, ht⟩ := (X.mem_pseudomanifoldBoundary_iff s σ).mp hσ
  have hcard' : σ.card = X.dim t + 1 :=
    hcard.trans (X.dim_add_one_eq_of_lt_of_mem_subcomplex hts ht hcard).symm
  refine ⟨t, ⟨hts, ht⟩, fun t' ⟨hts', ht'⟩ => le_antisymm ?_ ?_⟩
  · have hcard'' : σ.card = X.dim t' + 1 :=
      hcard.trans (X.dim_add_one_eq_of_lt_of_mem_subcomplex hts' ht' hcard).symm
    exact X.le_of_card_eq_of_mem_subcomplex ht' hcard'' ht
  · exact X.le_of_card_eq_of_mem_subcomplex ht hcard' ht'

/-- If the dimensions of two strata `r < s` of a cell differ by two, every stratum strictly
between them has the dimension in between. -/
theorem dim_eq_add_one_of_lt_of_lt {r s t : X.Idx} (hrt : r < t) (hts : t < s)
    (hdim : X.dim s = X.dim r + 2) : X.dim t = X.dim r + 1 := by
  have h₁ := X.dim_strictMono hrt
  have h₂ := X.dim_strictMono hts
  omega

end PLCell

end SymplecticGeometry

end
