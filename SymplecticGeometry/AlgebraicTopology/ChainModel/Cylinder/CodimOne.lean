/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Cell
import SymplecticGeometry.AlgebraicTopology.ChainModel.StratumDim

/-!
# The strata of codimension one of the cylinder on a cell

The greatest stratum of the cylinder `X × Δ¹` on a cell `X` is `⊤ × Δ¹`, of dimension
`X.dim ⊤ + 1`. Its strata of codimension one are of three kinds:

* the end `⊤ × {0}`, and no other stratum `s × {0}`, since the dimension of the strata of `X` is
  strictly monotone (`SymplecticGeometry.PLCell.dim_strictMono`);
* the strata `σ × {1}` for the faces `σ` of the triangulation of `X` with `X.dim ⊤ + 1`
  vertices;
* the strata `s × Δ¹` for the strata `s` of codimension one of `X`.

So a sum over the strata of codimension one of the cylinder splits into a term for the end
`⊤ × {0}`, a sum over the top faces at the end `1`, and a sum over the strata of codimension one
of `X`. This is the decomposition of the boundary of a prism `∂(z × I) = ∂z × I ± (z × 1 - z × 0)`
used by Pardon in the proof of [Pardon2016, Lemma 8.7.7]. The splitting of the sum follows that
of `SymplecticGeometry.PLCell.finsum_codimOne_prod` for products of cells.

## Main definitions

* `SymplecticGeometry.PLCell.codimOneCylinderEquiv`: the strata of codimension one of the cylinder,
  as the end `⊤ × {0}`, the strata at the end `1` and the strata of codimension one of the cell.
* `SymplecticGeometry.PLCell.codimOneAtOneCylinderEquiv`: the strata of codimension one of the
  cylinder at the end `1`, as the cells of dimension `X.dim ⊤` of the triangulating complex.

## Main results

* `SymplecticGeometry.PLCell.cylinder_dim_top_eq_dim_atZero_add_one_iff`,
  `SymplecticGeometry.PLCell.cylinder_dim_top_eq_dim_atOne_add_one_iff`,
  `SymplecticGeometry.PLCell.cylinder_dim_top_eq_dim_interval_add_one_iff`: the strata of
  codimension one of the cylinder at the end `0`, at the end `1` and along the interval.
* `SymplecticGeometry.PLCell.finsum_codimOne_cylinder`: a sum over the strata of codimension one of
  the cylinder is the term of `⊤ × {0}`, plus a sum over the strata at the end `1`, plus a sum over
  the strata of codimension one of the cell.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
-/

public section

namespace SymplecticGeometry

namespace PLCell

universe u

open CylinderIdx TauCeti.SetLike

variable (X : PLCell.{u})

/-- The greatest stratum `⊤ × Δ¹` of the cylinder has dimension `X.dim ⊤ + 1`. -/
theorem cylinder_dim_top : X.cylinder.dim ⊤ = X.dim ⊤ + 1 := by
  rw [cylinder_top, cylinder_dim_interval]

/-- The stratum `s × {0}` of the cylinder has codimension one exactly when `s` is the greatest
stratum of the cell. -/
theorem cylinder_dim_top_eq_dim_atZero_add_one_iff (s : X.Idx) :
    X.cylinder.dim ⊤ = X.cylinder.dim (atZero s : X.CylinderIdx) + 1 ↔ s = ⊤ := by
  rw [cylinder_dim_top, cylinder_dim_atZero, Nat.add_right_cancel_iff, eq_comm]
  refine ⟨fun h => (eq_top_or_lt_top s).resolve_right fun hs => ?_, fun h => h ▸ rfl⟩
  exact (X.dim_strictMono hs).ne h

/-- The stratum `s × Δ¹` of the cylinder has codimension one exactly when `s` has codimension one
in the cell. -/
theorem cylinder_dim_top_eq_dim_interval_add_one_iff (s : X.Idx) :
    X.cylinder.dim ⊤ = X.cylinder.dim (interval s : X.CylinderIdx) + 1 ↔
      X.dim ⊤ = X.dim s + 1 := by
  rw [cylinder_dim_top, cylinder_dim_interval, Nat.add_right_cancel_iff]

/-- The stratum `σ × {1}` of the cylinder has codimension one exactly when the face `σ` of the
triangulation has `X.dim ⊤ + 1` vertices. -/
theorem cylinder_dim_top_eq_dim_atOne_add_one_iff (σ : Face X.triangulation.K) :
    X.cylinder.dim ⊤ = X.cylinder.dim (atOne σ : X.CylinderIdx) + 1 ↔
      σ.val.card = X.dim ⊤ + 1 := by
  rw [cylinder_dim_top, cylinder_dim_atOne]
  have := (X.triangulation.K.isRelLowerSet_faces.prop_of_mem σ.property).card_pos
  omega

/-- The strata of codimension one of the cylinder on a cell: the end `⊤ × {0}`, in the summand
`Unit`; the strata `σ × {1}` of codimension one; and the strata `s × Δ¹`, for `s` of codimension
one in the cell. -/
def codimOneCylinderEquiv :
    {c : X.cylinder.Idx // X.cylinder.dim ⊤ = X.cylinder.dim c + 1} ≃
      Unit ⊕ {σ : Face X.triangulation.K //
          X.cylinder.dim ⊤ = X.cylinder.dim (atOne σ : X.CylinderIdx) + 1} ⊕
        {s : X.Idx // X.dim ⊤ = X.dim s + 1} where
  toFun c := match (c.val : X.CylinderIdx), c.property with
    | atZero _, _ => Sum.inl ()
    | atOne σ, h => Sum.inr (Sum.inl ⟨σ, h⟩)
    | interval s, h =>
      Sum.inr (Sum.inr ⟨s, (X.cylinder_dim_top_eq_dim_interval_add_one_iff s).mp h⟩)
  invFun := Sum.elim (fun _ => ⟨(atZero ⊤ : X.CylinderIdx),
      (X.cylinder_dim_top_eq_dim_atZero_add_one_iff ⊤).mpr rfl⟩)
    (Sum.elim (fun σ => ⟨(atOne σ.val : X.CylinderIdx), σ.property⟩)
      (fun s => ⟨(interval s.val : X.CylinderIdx),
        (X.cylinder_dim_top_eq_dim_interval_add_one_iff s.val).mpr s.property⟩))
  left_inv := by
    rintro ⟨c, hc⟩
    cases c with
    | atZero s =>
      obtain rfl := (X.cylinder_dim_top_eq_dim_atZero_add_one_iff s).mp hc
      rfl
    | atOne σ => rfl
    | interval s => rfl
  right_inv := by
    rintro (_ | σ | s) <;> rfl

/-- The summand `Unit` corresponds to the end `⊤ × {0}`. -/
@[simp]
theorem codimOneCylinderEquiv_symm_inl (u : Unit) :
    (codimOneCylinderEquiv X).symm (Sum.inl u) =
      ⟨(atZero ⊤ : X.CylinderIdx), (X.cylinder_dim_top_eq_dim_atZero_add_one_iff ⊤).mpr rfl⟩ :=
  (rfl)

/-- A face `σ` such that `σ × {1}` has codimension one corresponds to the stratum `σ × {1}`. -/
@[simp]
theorem codimOneCylinderEquiv_symm_inr_inl
    (σ : {σ : Face X.triangulation.K //
      X.cylinder.dim ⊤ = X.cylinder.dim (atOne σ : X.CylinderIdx) + 1}) :
    (codimOneCylinderEquiv X).symm (Sum.inr (Sum.inl σ)) =
      ⟨(atOne σ.val : X.CylinderIdx), σ.property⟩ :=
  (rfl)

/-- A stratum `s` of codimension one of the cell corresponds to the stratum `s × Δ¹`. -/
@[simp]
theorem codimOneCylinderEquiv_symm_inr_inr (s : {s : X.Idx // X.dim ⊤ = X.dim s + 1}) :
    (codimOneCylinderEquiv X).symm (Sum.inr (Sum.inr s)) =
      ⟨(interval s.val : X.CylinderIdx),
        (X.cylinder_dim_top_eq_dim_interval_add_one_iff s.val).mpr s.property⟩ :=
  (rfl)

/-- The end `⊤ × {0}` goes to the summand `Unit`. -/
@[simp]
theorem codimOneCylinderEquiv_apply_atZero
    (h : X.cylinder.dim ⊤ = X.cylinder.dim (atZero ⊤ : X.CylinderIdx) + 1) :
    codimOneCylinderEquiv X ⟨(atZero ⊤ : X.CylinderIdx), h⟩ = Sum.inl () :=
  (rfl)

/-- A stratum `σ × {1}` of codimension one goes to the face `σ`. -/
@[simp]
theorem codimOneCylinderEquiv_apply_atOne (σ : Face X.triangulation.K)
    (h : X.cylinder.dim ⊤ = X.cylinder.dim (atOne σ : X.CylinderIdx) + 1) :
    codimOneCylinderEquiv X ⟨(atOne σ : X.CylinderIdx), h⟩ = Sum.inr (Sum.inl ⟨σ, h⟩) :=
  (rfl)

/-- A stratum `s × Δ¹` of codimension one goes to the stratum `s` of the cell. -/
@[simp]
theorem codimOneCylinderEquiv_apply_interval (s : X.Idx)
    (h : X.cylinder.dim ⊤ = X.cylinder.dim (interval s : X.CylinderIdx) + 1) :
    codimOneCylinderEquiv X ⟨(interval s : X.CylinderIdx), h⟩ =
      Sum.inr (Sum.inr ⟨s, (X.cylinder_dim_top_eq_dim_interval_add_one_iff s).mp h⟩) :=
  (rfl)

/-- **The strata of codimension one of a cylinder.** A sum over the strata of codimension one of
the cylinder on a cell is the term of the end `⊤ × {0}`, plus the sum over the strata `σ × {1}` of
codimension one, plus the sum over the strata `s × Δ¹` for `s` of codimension one in the cell. -/
theorem finsum_codimOne_cylinder {M : Type*} [AddCommMonoid M]
    (f : {c : X.cylinder.Idx // X.cylinder.dim ⊤ = X.cylinder.dim c + 1} → M) :
    ∑ᶠ c, f c =
      f ⟨(atZero ⊤ : X.CylinderIdx), (X.cylinder_dim_top_eq_dim_atZero_add_one_iff ⊤).mpr rfl⟩ +
        ∑ᶠ σ : {σ : Face X.triangulation.K //
            X.cylinder.dim ⊤ = X.cylinder.dim (atOne σ : X.CylinderIdx) + 1},
          f ⟨(atOne σ.val : X.CylinderIdx), σ.property⟩ +
        ∑ᶠ s : {s : X.Idx // X.dim ⊤ = X.dim s + 1},
          f ⟨(interval s.val : X.CylinderIdx),
            (X.cylinder_dim_top_eq_dim_interval_add_one_iff s.val).mpr s.property⟩ := by
  let := X.fintypeCodimOne
  let := X.cylinder.fintypeCodimOne
  let : Fintype {σ : Face X.triangulation.K //
      X.cylinder.dim ⊤ = X.cylinder.dim (atOne σ : X.CylinderIdx) + 1} := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← (codimOneCylinderEquiv X).symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_unique, add_assoc]
  simp only [codimOneCylinderEquiv_symm_inl, codimOneCylinderEquiv_symm_inr_inl,
    codimOneCylinderEquiv_symm_inr_inr]

/-- The strata `σ × {1}` of codimension one of the cylinder are the cells of dimension `X.dim ⊤`
of the triangulating complex: the faces `σ` with `X.dim ⊤ + 1` vertices. Both sides are subtypes
of the faces of the triangulation, and the equivalence keeps the face. Its body is exposed so that
the face of its value is `σ` by definition, as the uses of `σ.property` at that face need. -/
@[expose]
def codimOneAtOneCylinderEquiv :
    {σ : Face X.triangulation.K //
        X.cylinder.dim ⊤ = X.cylinder.dim (atOne σ : X.CylinderIdx) + 1} ≃
      AbstractSimplicialComplex.RealizationCell X.triangulation.K (X.dim ⊤) :=
  Equiv.subtypeEquivRight X.cylinder_dim_top_eq_dim_atOne_add_one_iff

/-- The face of the cell given by `codimOneAtOneCylinderEquiv` is that of the stratum. -/
@[simp]
theorem coe_codimOneAtOneCylinderEquiv_apply
    (σ : {σ : Face X.triangulation.K //
      X.cylinder.dim ⊤ = X.cylinder.dim (atOne σ : X.CylinderIdx) + 1}) :
    (X.codimOneAtOneCylinderEquiv σ).val = σ.val :=
  (rfl)

/-- The face of the stratum given by the inverse of `codimOneAtOneCylinderEquiv` is that of the
cell. -/
@[simp]
theorem coe_codimOneAtOneCylinderEquiv_symm_apply
    (c : AbstractSimplicialComplex.RealizationCell X.triangulation.K (X.dim ⊤)) :
    (X.codimOneAtOneCylinderEquiv.symm c).val = c.val :=
  (rfl)

end PLCell

end SymplecticGeometry

end
