/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Basic
public import SymplecticGeometry.Topology.PL.Triangulation.Prod
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.IsPseudomanifold
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.Pseudomanifold
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Support
import SymplecticGeometry.Geometry.Convex.ConvexSpace.Topology
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.OpenSimplex.Closure

/-!
# The cylinder of a cell

The cylinder of a cell `X` is `X × Δ¹`, with `Δ¹` the standard `1`-simplex, stratified so that
the end at `0` keeps the strata of `X` while the end at `1` is stratified by the simplices of the
triangulating complex of `X`. This file defines the poset `SymplecticGeometry.PLCell.CylinderIdx X`
that indexes these strata, the dimension of each stratum, and the cylinder itself as a cell,
`SymplecticGeometry.PLCell.cylinder X`. The elements of the poset are of three kinds:

* `CylinderIdx.interval s`, the stratum `s × Δ¹` for a stratum `s` of `X`, of dimension
  `X.dim s + 1`;
* `CylinderIdx.atZero s`, the stratum `s × {0}` for a stratum `s` of `X`, of dimension `X.dim s`;
* `CylinderIdx.atOne σ`, the stratum `σ × {1}` for a face `σ` of the triangulating complex of
  `X`, bundled as a `TauCeti.SetLike.Face` (faces are nonempty), of dimension `σ.card - 1`.

They are ordered as their closed strata are included in one another: `s × Δ¹ ≤ t × Δ¹`,
`s × {0} ≤ t × Δ¹` and `s × {0} ≤ t × {0}` when `s ≤ t`, `σ × {1} ≤ t × Δ¹` when `σ` is a face of
the subcomplex of `t`, and `σ × {1} ≤ τ × {1}` when `σ ⊆ τ`. The poset is finite and its greatest
element is `⊤ × Δ¹`.

The cylinder `X.cylinder` is triangulated by the product of the triangulations of `X` and of
`Δ¹` (`SymplecticGeometry.OrderedTriangulation.prod`). A point `(x, t)` lies in `s × Δ¹`, for the
stratum `s` of `x`, when both weights of `t` are nonzero, in `s × {0}` when `t` is the vertex `0`,
and in `σ × {1}` when `t` is the vertex `1`, where `σ` is the support of the barycentric
coordinates of `x` (`SymplecticGeometry.PLCell.cylinderStratum`). The subcomplex of `s × Δ¹` is
the staircase product of the subcomplex of `s` with the full complex on `Fin 2`, and those of
`s × {0}` and of `σ × {1}` are the copies `a ↦ (a, 0)` of the subcomplex of `s` and `a ↦ (a, 1)`
of the simplex `σ` (`SymplecticGeometry.PLCell.cylinderSubcomplex`). Their pseudomanifold
conditions are those of staircase products with simplices
(`PreAbstractSimplicialComplex.IsPseudomanifold.orderedProdLex`,
`PreAbstractSimplicialComplex.pseudomanifoldBoundary_orderedProdLex_simplex`), and each
closed stratum is the closure of its open one by
`Convexity.StdSimplex.closure_setOfPred_support_eq`, and by Tau Ceti's
`AbstractSimplicialComplex.closure_setOf_support_eq` and
`AbstractSimplicialComplex.mem_range_faceInclusion_iff`. A closed stratum is the
set of points whose barycentric coordinates are supported on its subcomplex by
`SymplecticGeometry.OrderedTriangulation.prod_e_symm_mem_realizationPolyhedron_orderedProdLex_iff`.

The two ends of the cylinder are the maps `x ↦ (x, 0)` and `x ↦ (x, 1)` from `X`, where `0` and
`1` are the vertices of `Δ¹`. Each pairs the identity with a constant map, so both are piecewise
linear by `SymplecticGeometry.OrderedTriangulation.IsPLMap.prodMk`. The end at `0` maps the stratum
`s` into `s × {0}`, and the end at `1` maps a point `x` into `σ × {1}` for the support `σ` of the
barycentric coordinates of `x`.

## Main definitions

* `SymplecticGeometry.PLCell.CylinderIdx`: the poset of strata of the cylinder.
* `SymplecticGeometry.PLCell.cylinderStratum`, `SymplecticGeometry.PLCell.cylinderSubcomplex`:
  the stratum of each point of `X × Δ¹`, and the subcomplex of each stratum.
* `SymplecticGeometry.PLCell.cylinder`: the cylinder of a cell, as a cell.
* `SymplecticGeometry.PLCell.cylinderAtZero`, `SymplecticGeometry.PLCell.cylinderAtOne`: the
  inclusions of the two ends of the cylinder.

## Main results

* `SymplecticGeometry.PLCell.mem_vertices_cylinderSubcomplex_atOne_iff`: the vertices of the
  subcomplex of `σ × {1}` are the pairs `(a, 1)` with `a ∈ σ`.
* `SymplecticGeometry.PLCell.isPLMap_cylinderAtZero`,
  `SymplecticGeometry.PLCell.isPLMap_cylinderAtOne`: the two ends are piecewise linear.
* `SymplecticGeometry.PLCell.isPLMap_cylinder_fst`: the projection onto the cell is piecewise
  linear.
* `SymplecticGeometry.PLCell.continuous_cylinderAtZero`,
  `SymplecticGeometry.PLCell.continuous_cylinderAtOne`: the two ends are continuous.
* `SymplecticGeometry.PLCell.cylinder_stratum_cylinderAtZero`,
  `SymplecticGeometry.PLCell.cylinder_stratum_cylinderAtOne`: the strata that the two ends meet.
* `SymplecticGeometry.PLCell.fst_eqToHom_cylinder_apply`,
  `SymplecticGeometry.PLCell.snd_eqToHom_cylinder_apply`: the isomorphism `eqToHom` between the
  cylinders on equal cells, on points.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

universe u

open TauCeti.SetLike

namespace SymplecticGeometry

namespace PLCell

variable (X : PLCell.{u})

/-- The poset that indexes the strata of the cylinder `X × Δ¹` of a cell `X`: the strata
`s × Δ¹` and `s × {0}` for the strata `s` of `X`, and the strata `σ × {1}` for the faces `σ` of the
triangulating complex of `X`. -/
inductive CylinderIdx : Type u
  /-- The stratum `s × Δ¹`. -/
  | interval (s : X.Idx)
  /-- The stratum `s × {0}`. -/
  | atZero (s : X.Idx)
  /-- The stratum `σ × {1}`, for a face `σ` of the triangulating complex. -/
  | atOne (σ : Face X.triangulation.K)

namespace CylinderIdx

variable {X}

/-- The order of the strata of the cylinder: inclusion of closed strata. -/
protected def Le : X.CylinderIdx → X.CylinderIdx → Prop
  | interval s, interval t => s ≤ t
  | atZero s, interval t => s ≤ t
  | atZero s, atZero t => s ≤ t
  | atOne σ, interval t => σ.val ∈ X.subcomplex t
  | atOne σ, atOne τ => σ ≤ τ
  | _, _ => False

instance : LE X.CylinderIdx :=
  ⟨CylinderIdx.Le⟩

@[simp]
theorem interval_le_interval_iff {s t : X.Idx} : interval s ≤ interval t ↔ s ≤ t :=
  Iff.rfl

@[simp]
theorem atZero_le_interval_iff {s t : X.Idx} : atZero s ≤ interval t ↔ s ≤ t :=
  Iff.rfl

@[simp]
theorem atZero_le_atZero_iff {s t : X.Idx} : atZero s ≤ atZero t ↔ s ≤ t :=
  Iff.rfl

@[simp]
theorem atOne_le_interval_iff {σ : Face X.triangulation.K} {t : X.Idx} :
    atOne σ ≤ interval t ↔ σ.val ∈ X.subcomplex t :=
  Iff.rfl

@[simp]
theorem atOne_le_atOne_iff {σ τ : Face X.triangulation.K} : atOne σ ≤ atOne τ ↔ σ ≤ τ :=
  Iff.rfl

@[simp]
theorem not_interval_le_atZero {s t : X.Idx} : ¬interval s ≤ atZero t :=
  id

@[simp]
theorem not_interval_le_atOne {s : X.Idx} {τ : Face X.triangulation.K} :
    ¬interval s ≤ atOne τ :=
  id

@[simp]
theorem not_atZero_le_atOne {s : X.Idx} {τ : Face X.triangulation.K} : ¬atZero s ≤ atOne τ :=
  id

@[simp]
theorem not_atOne_le_atZero {σ : Face X.triangulation.K} {t : X.Idx} : ¬atOne σ ≤ atZero t :=
  id

instance : PartialOrder X.CylinderIdx where
  le_refl a := by
    cases a <;> simp
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;>
      simp_all only [interval_le_interval_iff, atZero_le_interval_iff, atZero_le_atZero_iff,
        atOne_le_interval_iff, atOne_le_atOne_iff, not_interval_le_atZero, not_interval_le_atOne,
        not_atZero_le_atOne, not_atOne_le_atZero]
    case atOne.interval.interval => exact X.subcomplex_mono hbc hab
    case atOne.atOne.interval σ τ _ =>
      -- A nonempty subset of a face of a subcomplex is a face of it.
      exact ((X.subcomplex _).isRelLowerSet_faces hbc).2 hab
        (X.triangulation.K.isRelLowerSet_faces σ.property).1
    all_goals exact le_trans hab hbc
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> simp_all [le_antisymm_iff]

@[simp]
theorem interval_lt_interval_iff {s t : X.Idx} : interval s < interval t ↔ s < t := by
  simp [lt_iff_le_not_ge]

@[simp]
theorem atZero_lt_interval_iff {s t : X.Idx} : atZero s < interval t ↔ s ≤ t := by
  simp [lt_iff_le_not_ge]

@[simp]
theorem atZero_lt_atZero_iff {s t : X.Idx} : atZero s < atZero t ↔ s < t := by
  simp [lt_iff_le_not_ge]

@[simp]
theorem atOne_lt_interval_iff {σ : Face X.triangulation.K} {t : X.Idx} :
    atOne σ < interval t ↔ σ.val ∈ X.subcomplex t := by
  simp [lt_iff_le_not_ge]

@[simp]
theorem atOne_lt_atOne_iff {σ τ : Face X.triangulation.K} : atOne σ < atOne τ ↔ σ < τ := by
  simp [lt_iff_le_not_ge]

@[simp]
theorem not_interval_lt_atZero {s t : X.Idx} : ¬interval s < atZero t :=
  fun h => not_interval_le_atZero h.le

@[simp]
theorem not_interval_lt_atOne {s : X.Idx} {τ : Face X.triangulation.K} :
    ¬interval s < atOne τ :=
  fun h => not_interval_le_atOne h.le

@[simp]
theorem not_atZero_lt_atOne {s : X.Idx} {τ : Face X.triangulation.K} : ¬atZero s < atOne τ :=
  fun h => not_atZero_le_atOne h.le

@[simp]
theorem not_atOne_lt_atZero {σ : Face X.triangulation.K} {t : X.Idx} : ¬atOne σ < atZero t :=
  fun h => not_atOne_le_atZero h.le

instance : OrderTop X.CylinderIdx where
  top := interval ⊤
  le_top a := by
    cases a with
    | interval s => exact interval_le_interval_iff.mpr le_top
    | atZero s => exact atZero_le_interval_iff.mpr le_top
    | atOne σ => exact atOne_le_interval_iff.mpr (X.subcomplex_top ▸ σ.property)

@[simp]
theorem top_eq_interval : (⊤ : X.CylinderIdx) = interval ⊤ :=
  (rfl)

/-- Every stratum of the cylinder lies in `⊤ × Δ¹`: `le_top` in the form that `simp` reaches
after `top_eq_interval`. -/
@[simp]
theorem le_interval_top {a : X.CylinderIdx} : a ≤ interval ⊤ :=
  le_top

/-- No stratum of the cylinder is strictly greater than `⊤ × Δ¹`: `not_top_lt` in the form that
`simp` reaches after `top_eq_interval`. -/
@[simp]
theorem not_interval_top_lt {a : X.CylinderIdx} : ¬interval ⊤ < a :=
  not_top_lt

/-- A stratum of the cylinder is not strictly below `⊤ × Δ¹` exactly when it is `⊤ × Δ¹`:
`not_lt_top_iff` in the form that `simp` reaches after `top_eq_interval`. -/
@[simp]
theorem not_lt_interval_top_iff {a : X.CylinderIdx} : ¬a < interval ⊤ ↔ a = interval ⊤ :=
  not_lt_top_iff

/-- A stratum of the cylinder contains `⊤ × Δ¹` exactly when it is `⊤ × Δ¹`: `top_le_iff` in the
form that `simp` reaches after `top_eq_interval`. -/
@[simp]
theorem interval_top_le_iff {a : X.CylinderIdx} : interval ⊤ ≤ a ↔ a = interval ⊤ :=
  top_le_iff

example (a : X.CylinderIdx) : a ≤ ⊤ := by simp

example (a : X.CylinderIdx) : ¬⊤ < a := by simp

example (a : X.CylinderIdx) : ¬a < ⊤ ↔ a = ⊤ := by simp

example (a : X.CylinderIdx) : ⊤ ≤ a ↔ a = ⊤ := by simp

/-- The strata of the cylinder are those of `X`, twice, and the faces of its triangulating
complex: `s × Δ¹` goes to the first summand, `s × {0}` to the second and `σ × {1}` to the
third. -/
def equivSum : X.CylinderIdx ≃ X.Idx ⊕ X.Idx ⊕ Face X.triangulation.K where
  toFun
    | interval s => .inl s
    | atZero s => .inr (.inl s)
    | atOne σ => .inr (.inr σ)
  invFun
    | .inl s => interval s
    | .inr (.inl s) => atZero s
    | .inr (.inr σ) => atOne σ
  left_inv a := by cases a <;> rfl
  right_inv a := by rcases a with _ | _ | _ <;> rfl

instance : Finite X.CylinderIdx :=
  Finite.of_equiv _ equivSum.symm

/-- The dimension of each stratum of the cylinder: `X.dim s + 1` for `s × Δ¹`, `X.dim s` for
`s × {0}`, and `σ.card - 1` for `σ × {1}`. -/
def dim : X.CylinderIdx → ℕ
  | interval s => X.dim s + 1
  | atZero s => X.dim s
  | atOne σ => σ.val.card - 1

@[simp]
theorem dim_interval (s : X.Idx) : dim (interval s) = X.dim s + 1 :=
  (rfl)

@[simp]
theorem dim_atZero (s : X.Idx) : dim (atZero s) = X.dim s :=
  (rfl)

@[simp]
theorem dim_atOne (σ : Face X.triangulation.K) : dim (atOne σ) = σ.val.card - 1 :=
  (rfl)

end CylinderIdx

section Cylinder

open CylinderIdx PreAbstractSimplicialComplex Set

variable (X : PLCell.{u})

/-- The stratum of a point `(x, t)` of the cylinder `X × Δ¹`: `s × {0}` for the stratum `s` of
`x` when the weight of `t` at `1` vanishes, `σ × {1}` for the support `σ` of the barycentric
coordinates of `x` when the weight of `t` at `0` vanishes, and `s × Δ¹` otherwise. -/
noncomputable def cylinderStratum (p : X × Convexity.StdSimplex ℝ (Fin 2)) : X.CylinderIdx :=
  if p.2.weights 1 = 0 then atZero (X.stratum p.1)
  else if p.2.weights 0 = 0 then
    atOne (AbstractSimplicialComplex.carrier _ (X.triangulation.e.symm p.1))
  else interval (X.stratum p.1)

variable {X}

section CylinderStratum

variable {p : X × Convexity.StdSimplex ℝ (Fin 2)}

/-- A point lies in the closed stratum of `s × Δ¹` exactly when its first coordinate lies in the
closed stratum of `s`. -/
@[simp]
theorem cylinderStratum_le_interval_iff {s : X.Idx} :
    X.cylinderStratum p ≤ interval s ↔ X.stratum p.1 ≤ s := by
  unfold cylinderStratum
  split_ifs <;> simp [X.stratum_le_iff]

/-- A point lies in the closed stratum of `s × {0}` exactly when the weight of its second
coordinate at `1` vanishes and its first coordinate lies in the closed stratum of `s`. -/
@[simp]
theorem cylinderStratum_le_atZero_iff {s : X.Idx} :
    X.cylinderStratum p ≤ atZero s ↔ p.2.weights 1 = 0 ∧ X.stratum p.1 ≤ s := by
  unfold cylinderStratum
  split_ifs <;> simp_all

/-- A point lies in the closed stratum of `σ × {1}` exactly when the weight of its second
coordinate at `0` vanishes and the barycentric coordinates of its first coordinate are supported
in `σ`. -/
@[simp]
theorem cylinderStratum_le_atOne_iff {σ : Face X.triangulation.K} :
    X.cylinderStratum p ≤ atOne σ ↔
      p.2.weights 0 = 0 ∧ (X.triangulation.e.symm p.1).val.support ⊆ σ.val := by
  have h01 := p.2.weights_zero_ne_zero_or_weights_one_ne_zero
  unfold cylinderStratum
  split_ifs <;> simp_all [face_le_iff]

/-- A point lies in the open stratum of `s × Δ¹` exactly when both weights of its second
coordinate are nonzero and its first coordinate lies in the open stratum of `s`. -/
@[simp]
theorem cylinderStratum_eq_interval_iff {s : X.Idx} :
    X.cylinderStratum p = interval s ↔
      p.2.weights 0 ≠ 0 ∧ p.2.weights 1 ≠ 0 ∧ X.stratum p.1 = s := by
  unfold cylinderStratum
  split_ifs <;> simp_all

/-- A point lies in the open stratum of `s × {0}` exactly when the weight of its second
coordinate at `1` vanishes and its first coordinate lies in the open stratum of `s`. -/
@[simp]
theorem cylinderStratum_eq_atZero_iff {s : X.Idx} :
    X.cylinderStratum p = atZero s ↔ p.2.weights 1 = 0 ∧ X.stratum p.1 = s := by
  unfold cylinderStratum
  split_ifs <;> simp_all

/-- A point lies in the open stratum of `σ × {1}` exactly when the weight of its second
coordinate at `0` vanishes and the barycentric coordinates of its first coordinate have support
`σ`. -/
@[simp]
theorem cylinderStratum_eq_atOne_iff {σ : Face X.triangulation.K} :
    X.cylinderStratum p = atOne σ ↔
      p.2.weights 0 = 0 ∧ (X.triangulation.e.symm p.1).val.support = σ.val := by
  have h01 := p.2.weights_zero_ne_zero_or_weights_one_ne_zero
  unfold cylinderStratum
  split_ifs <;> simp_all [Subtype.ext_iff]

end CylinderStratum

variable (X)

/-- The subcomplexes of the strata of the cylinder `X × Δ¹` of a cell, on the vertex type
`X.triangulation.ι ×ₗ Fin 2` of its triangulation: for `s × Δ¹`, the staircase product of the
subcomplex of `s` with the full complex on `Fin 2`; for `s × {0}` and `σ × {1}`, the staircase
products of the subcomplex of `s` and of the simplex `σ` with the simplices on `{0}` and on
`{1}`. The body is exposed so that the face of `X.cylinder` at `s × Δ¹` is, by definition,
the restriction of the product triangulation to the staircase product of the subcomplex of `s`
with the full complex on `Fin 2`. -/
@[expose]
def cylinderSubcomplex :
    X.CylinderIdx → PreAbstractSimplicialComplex (X.triangulation.ι ×ₗ Fin 2)
  | interval s => (X.subcomplex s).orderedProdLex ⊤
  | atZero s => (X.subcomplex s).orderedProdLex (PreAbstractSimplicialComplex.simplex {0})
  | atOne σ => (PreAbstractSimplicialComplex.simplex σ.val).orderedProdLex
      (PreAbstractSimplicialComplex.simplex {1})

variable {X}

/-- The subcomplex of `s × Δ¹` in the cylinder. -/
@[simp]
theorem cylinderSubcomplex_interval (s : X.Idx) :
    X.cylinderSubcomplex (interval s) = (X.subcomplex s).orderedProdLex ⊤ :=
  (rfl)

/-- The subcomplex of `s × {0}` in the cylinder is the copy `a ↦ (a, 0)` of the subcomplex
of `s`. -/
@[simp]
theorem cylinderSubcomplex_atZero (s : X.Idx) :
    X.cylinderSubcomplex (atZero s) = (X.subcomplex s).map fun a => toLex (a, (0 : Fin 2)) :=
  orderedProdLex_simplex_singleton (K := X.subcomplex s) (0 : Fin 2)

/-- The subcomplex of `σ × {1}` in the cylinder is the copy `a ↦ (a, 1)` of the simplex `σ`. -/
@[simp]
theorem cylinderSubcomplex_atOne (σ : Face X.triangulation.K) :
    X.cylinderSubcomplex (atOne σ) =
      (PreAbstractSimplicialComplex.simplex σ.val).map fun a => toLex (a, (1 : Fin 2)) :=
  orderedProdLex_simplex_singleton (K := PreAbstractSimplicialComplex.simplex σ.val) (1 : Fin 2)

/-- The vertices of the subcomplex of the stratum `σ × {1}` of the cylinder are the pairs
`(a, 1)` with `a ∈ σ`. -/
theorem mem_vertices_cylinderSubcomplex_atOne_iff {σ : Face X.triangulation.K}
    {v : X.triangulation.ι ×ₗ Fin 2} :
    v ∈ (X.cylinderSubcomplex (atOne σ)).vertices ↔ (ofLex v).1 ∈ σ.val ∧ (ofLex v).2 = 1 := by
  rw [cylinderSubcomplex_atOne, PreAbstractSimplicialComplex.mem_vertices_map_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [ofLex_toLex]
    exact ⟨PreAbstractSimplicialComplex.mem_vertices_simplex_iff.mp ha, rfl⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨(ofLex v).1, PreAbstractSimplicialComplex.mem_vertices_simplex_iff.mpr h₁, ?_⟩
    rw [← h₂, Prod.mk.eta, toLex_ofLex]

/-- The boundary subcomplex of the subcomplex of `s × Δ¹`: the case `interval s` of
`mem_pseudomanifoldBoundary_cylinderSubcomplex_iff`. -/
private theorem mem_pseudomanifoldBoundary_cylinderSubcomplex_interval_iff (s : X.Idx)
    (τ : Finset (X.triangulation.ι ×ₗ Fin 2)) :
    τ ∈ (X.cylinderSubcomplex (interval s)).pseudomanifoldBoundary (interval s).dim ↔
      ∃ d < interval s, τ ∈ X.cylinderSubcomplex d := by
  rw [cylinderSubcomplex_interval, dim_interval,
    mem_pseudomanifoldBoundary_orderedProdLex_top_iff (X.isPseudomanifold s).isPure]
  constructor
  · rintro (hτ | hτ | hτ)
    · have h := (mem_orderedProdLex_iff_of_mem hτ).mp hτ
      obtain ⟨t, ht, hτt⟩ := (X.mem_pseudomanifoldBoundary_iff s _).mp h.1
      exact ⟨interval t, interval_lt_interval_iff.mpr ht,
        (mem_orderedProdLex_iff_of_mem hτ).mpr ⟨hτt, h.2⟩⟩
    · exact ⟨atZero s, atZero_lt_interval_iff.mpr le_rfl, by rwa [cylinderSubcomplex_atZero]⟩
    · rw [← orderedProdLex_simplex_singleton] at hτ
      have h := (mem_orderedProdLex_iff_of_mem hτ).mp hτ
      have hne : ((τ.image ofLex).image Prod.fst).Nonempty :=
        (Finset.image_nonempty.mp (mem_simplex.mp h.2).1).image _
      refine ⟨atOne ⟨_, X.subcomplex_le s h.1⟩, atOne_lt_interval_iff.mpr h.1, ?_⟩
      rw [cylinderSubcomplex_atOne, ← orderedProdLex_simplex_singleton]
      exact (mem_orderedProdLex_iff_of_mem hτ).mpr ⟨self_mem_simplex.mpr hne, h.2⟩
  · rintro ⟨c, hc, hτ⟩
    cases c with
    | interval t =>
      have h := (mem_orderedProdLex_iff_of_mem hτ).mp hτ
      exact Or.inl ((mem_orderedProdLex_iff_of_mem hτ).mpr
        ⟨(X.mem_pseudomanifoldBoundary_iff s _).mpr ⟨t, interval_lt_interval_iff.mp hc, h.1⟩,
          h.2⟩)
    | atZero t =>
      rw [cylinderSubcomplex_atZero, ← orderedProdLex_simplex_singleton] at hτ
      have h := (mem_orderedProdLex_iff_of_mem hτ).mp hτ
      refine Or.inr (Or.inl ?_)
      rw [← orderedProdLex_simplex_singleton]
      exact (mem_orderedProdLex_iff_of_mem hτ).mpr
        ⟨X.subcomplex_mono (atZero_lt_interval_iff.mp hc) h.1, h.2⟩
    | atOne ρ =>
      rw [cylinderSubcomplex_atOne, ← orderedProdLex_simplex_singleton] at hτ
      have h := (mem_orderedProdLex_iff_of_mem hτ).mp hτ
      obtain ⟨hne, hsub⟩ := mem_simplex.mp h.1
      refine Or.inr (Or.inr ?_)
      rw [← orderedProdLex_simplex_singleton]
      exact (mem_orderedProdLex_iff_of_mem hτ).mpr
        ⟨(PreAbstractSimplicialComplex.isRelLowerSet_faces _
          (atOne_lt_interval_iff.mp hc)).2 hsub hne, h.2⟩

/-- The boundary subcomplex of the subcomplex of each stratum `c` of the cylinder, as a
pseudomanifold of dimension `c.dim`, is the union of the subcomplexes of the strata below `c`. -/
theorem mem_pseudomanifoldBoundary_cylinderSubcomplex_iff (c : X.CylinderIdx)
    (τ : Finset (X.triangulation.ι ×ₗ Fin 2)) :
    τ ∈ (X.cylinderSubcomplex c).pseudomanifoldBoundary c.dim ↔
      ∃ d < c, τ ∈ X.cylinderSubcomplex d := by
  cases c with
  | interval s => exact mem_pseudomanifoldBoundary_cylinderSubcomplex_interval_iff s τ
  | atZero s =>
    refine ((SetLike.ext_iff.mp (pseudomanifoldBoundary_orderedProdLex_simplex
      (X.isPseudomanifold s).isPure (V := {(0 : Fin 2)}) (l := 0) rfl) τ).trans mem_sup).trans
      ⟨?_, ?_⟩
    · rintro (hτ | hτ)
      · have h := (mem_orderedProdLex_iff_of_mem hτ).mp hτ
        obtain ⟨t, ht, hτt⟩ := (X.mem_pseudomanifoldBoundary_iff s _).mp h.1
        exact ⟨atZero t, atZero_lt_atZero_iff.mpr ht,
          (mem_orderedProdLex_iff_of_mem hτ).mpr ⟨hτt, h.2⟩⟩
      · have h := (mem_orderedProdLex_iff_of_mem hτ).mp hτ
        obtain ⟨hne, hsub⟩ := mem_simplexBoundary.mp h.2
        exact absurd hsub (by simpa [Finset.ssubset_singleton_iff] using hne.ne_empty)
    · rintro ⟨c, hc, hτ⟩
      cases c with
      | interval t => exact absurd hc.le not_interval_le_atZero
      | atZero t =>
        have h := (mem_orderedProdLex_iff_of_mem hτ).mp hτ
        exact Or.inl ((mem_orderedProdLex_iff_of_mem hτ).mpr
          ⟨(X.mem_pseudomanifoldBoundary_iff s _).mpr ⟨t, atZero_lt_atZero_iff.mp hc, h.1⟩,
            h.2⟩)
      | atOne ρ => exact absurd hc.le not_atOne_le_atZero
  | atOne ρ =>
    have hρ : ρ.val.card = ρ.val.card - 1 + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr
      (X.triangulation.K.isRelLowerSet_faces.prop_of_mem ρ.property))).symm
    refine ((SetLike.ext_iff.mp (pseudomanifoldBoundary_orderedProdLex_simplex (isPure_simplex hρ)
      (V := {(1 : Fin 2)}) (l := 0) rfl) τ).trans mem_sup).trans ⟨?_, ?_⟩
    · rintro (hτ | hτ)
      · have h := (mem_orderedProdLex_iff_of_mem hτ).mp hτ
        rw [pseudomanifoldBoundary_simplex hρ, mem_simplexBoundary] at h
        refine ⟨atOne ⟨_, X.triangulation.K.isRelLowerSet_faces ρ.property |>.2
          h.1.2.subset h.1.1⟩, atOne_lt_atOne_iff.mpr (face_lt_iff.mpr h.1.2),
          (mem_orderedProdLex_iff_of_mem hτ).mpr ⟨self_mem_simplex.mpr h.1.1, h.2⟩⟩
      · have h := (mem_orderedProdLex_iff_of_mem hτ).mp hτ
        obtain ⟨hne, hsub⟩ := mem_simplexBoundary.mp h.2
        exact absurd hsub (by simpa [Finset.ssubset_singleton_iff] using hne.ne_empty)
    · rintro ⟨c, hc, hτ⟩
      cases c with
      | interval t => exact absurd hc.le not_interval_le_atOne
      | atZero t => exact absurd hc.le not_atZero_le_atOne
      | atOne ρ' =>
        have h := (mem_orderedProdLex_iff_of_mem hτ).mp hτ
        obtain ⟨hne, hsub⟩ := mem_simplex.mp h.1
        refine Or.inl ((mem_orderedProdLex_iff_of_mem hτ).mpr ⟨?_, h.2⟩)
        rw [pseudomanifoldBoundary_simplex hρ, mem_simplexBoundary]
        exact ⟨hne, hsub.trans_ssubset (face_lt_iff.mp (atOne_lt_atOne_iff.mp hc))⟩

variable (X)

/-- The **cylinder** of a cell `X`: the space `X × Δ¹`, triangulated by the product of the
triangulations of `X` and of the standard `1`-simplex, with strata indexed by `X.CylinderIdx`
and the stratum map `X.cylinderStratum`. The subcomplex of `s × Δ¹` is the staircase product of
the subcomplex of `s` with the full complex on `Fin 2`; those of `s × {0}` and of `σ × {1}` are
the staircase products of the subcomplex of `s` and of the simplex `σ` with the simplices on
`{0}` and on `{1}`, which are copies of them (`cylinder_subcomplex_atZero`,
`cylinder_subcomplex_atOne`). The body is exposed so that the underlying space and the index
poset are those by definition. The definition is `implicit_reducible` rather than reducible:
`simp` indexes its lemmas without reducing projections, so the projections of a reducible
`X.cylinder` would be indexed unreduced in a lemma about a map out of the cylinder, and reduced in
the goal, and the lemma would never apply. The `simp` lemmas `cylinder_stratum`,
`cylinder_subcomplex`, `cylinder_dim` and `cylinder_top` bring `simp` from the fields of
`X.cylinder` to `X.cylinderStratum`, `X.cylinderSubcomplex`, `CylinderIdx.dim` and the top
element of `X.CylinderIdx`, and the comparison lemmas `cylinder_idx_eq_iff`,
`cylinder_idx_le_iff` and `cylinder_idx_lt_iff` bring it to the order of `X.CylinderIdx`. -/
@[expose, implicit_reducible]
noncomputable def cylinder : PLCell.{u} where
  carrier := X × Convexity.StdSimplex ℝ (Fin 2)
  triangulation := X.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))
  Idx := X.CylinderIdx
  stratum := X.cylinderStratum
  subcomplex := X.cylinderSubcomplex
  subcomplex_le c := by
    refine le_of_le_of_eq ?_
      (AbstractSimplicialComplex.orderedProdLex_toPreAbstractSimplicialComplex
        (K := X.triangulation.K) (L := (OrderedTriangulation.stdSimplex (Fin 2)).K)).symm
    cases c with
    | interval s => exact orderedProdLex_mono (X.subcomplex_le s) fun _ h => h
    | atZero s => exact orderedProdLex_mono (X.subcomplex_le s) fun _ h => (mem_simplex.mp h).1
    | atOne σ =>
      exact orderedProdLex_mono (simplex_le_iff.mpr fun _ => σ.property)
        fun _ h => (mem_simplex.mp h).1
  stratum_le_iff p c := by
    have hw :
        ((OrderedTriangulation.stdSimplex (Fin 2)).e.symm p.2).val.support = p.2.weights.support :=
      congrArg Finsupp.support (OrderedTriangulation.coe_stdSimplex_e_symm_apply p.2)
    have key : ∀ (A : PreAbstractSimplicialComplex X.triangulation.ι)
        (B : PreAbstractSimplicialComplex (Fin 2)),
        (X.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).e.symm p ∈
            AbstractSimplicialComplex.realizationPolyhedron _ (A.orderedProdLex B) ↔
          X.triangulation.e.symm p.1 ∈ AbstractSimplicialComplex.realizationPolyhedron _ A ∧
            p.2.weights.support ∈ B :=
      fun A B =>
        (OrderedTriangulation.prod_e_symm_mem_realizationPolyhedron_orderedProdLex_iff _ _ p).trans
          (by rw [AbstractSimplicialComplex.mem_realizationPolyhedron
              (x := (OrderedTriangulation.stdSimplex (Fin 2)).e.symm p.2), hw])
    have hne := p.2.support_weights_nonempty
    have hx := AbstractSimplicialComplex.support_nonempty _ (X.triangulation.e.symm p.1)
    cases c with
    | interval s =>
      refine Iff.trans ?_ (key _ _).symm
      rw [← simplex_univ, mem_simplex]
      simp [hne, X.stratum_le_iff]
    | atZero s =>
      refine Iff.trans ?_ (key _ (PreAbstractSimplicialComplex.simplex {(0 : Fin 2)})).symm
      rw [mem_simplex, p.2.support_weights_subset_singleton_zero_iff]
      simp [hne, X.stratum_le_iff, and_comm]
    | atOne σ =>
      refine Iff.trans ?_ (key _ (PreAbstractSimplicialComplex.simplex {(1 : Fin 2)})).symm
      rw [AbstractSimplicialComplex.mem_realizationPolyhedron, mem_simplex, mem_simplex,
        p.2.support_weights_subset_singleton_one_iff]
      simp [hne, hx, and_comm]
  closure_preimage_singleton c := by
    have hcl := Convexity.StdSimplex.closure_setOfPred_support_eq (ι := Fin 2)
    cases c with
    | interval s =>
      have e1 : X.cylinderStratum ⁻¹' {interval s} =
          (X.stratum ⁻¹' {s}) ×ˢ {t | t.weights.support = Finset.univ} := by
        ext p
        simp only [mem_preimage, mem_singleton_iff, mem_prod, mem_ofPred_eq,
          cylinderStratum_eq_interval_iff, Convexity.StdSimplex.support_weights_eq_univ_iff]
        tauto
      have e2 : X.cylinderStratum ⁻¹' Iic (interval s) = (X.stratum ⁻¹' Iic s) ×ˢ univ := by
        ext p
        simp
      rw [e1, e2, closure_prod_eq, X.closure_preimage_singleton, hcl]
      simp
    | atZero s =>
      have e1 : X.cylinderStratum ⁻¹' {atZero s} =
          (X.stratum ⁻¹' {s}) ×ˢ {t | t.weights.support = {0}} := by
        ext p
        simp only [mem_preimage, mem_singleton_iff, mem_prod, mem_ofPred_eq,
          cylinderStratum_eq_atZero_iff,
          Convexity.StdSimplex.support_weights_eq_singleton_zero_iff, and_comm]
      have e2 : X.cylinderStratum ⁻¹' Iic (atZero s) =
          (X.stratum ⁻¹' Iic s) ×ˢ {t | t.weights.support ⊆ {0}} := by
        ext p
        simp only [mem_preimage, mem_Iic, mem_prod, mem_ofPred_eq, cylinderStratum_le_atZero_iff,
          Convexity.StdSimplex.support_weights_subset_singleton_zero_iff, and_comm]
      rw [e1, e2, closure_prod_eq, X.closure_preimage_singleton, hcl]
    | atOne σ =>
      have e1 : X.cylinderStratum ⁻¹' {atOne σ} =
          (X.triangulation.e.symm ⁻¹' {y | y.val.support = σ.val}) ×ˢ
            {t | t.weights.support = {1}} := by
        ext p
        simp only [mem_preimage, mem_singleton_iff, mem_prod, mem_ofPred_eq,
          cylinderStratum_eq_atOne_iff,
          Convexity.StdSimplex.support_weights_eq_singleton_one_iff, and_comm]
      have e2 : X.cylinderStratum ⁻¹' Iic (atOne σ) =
          (X.triangulation.e.symm ⁻¹' range (X.triangulation.K.faceInclusion σ)) ×ˢ
            {t | t.weights.support ⊆ {1}} := by
        ext p
        simp only [mem_preimage, mem_Iic, mem_prod, mem_ofPred_eq, cylinderStratum_le_atOne_iff,
          AbstractSimplicialComplex.mem_range_faceInclusion_iff,
          Convexity.StdSimplex.support_weights_subset_singleton_one_iff, and_comm]
      rw [e1, e2, closure_prod_eq, ← Homeomorph.preimage_closure,
        X.triangulation.K.closure_setOf_support_eq σ, hcl]
  dim := CylinderIdx.dim
  isPseudomanifold c := by
    cases c with
    | interval s =>
      exact (X.isPseudomanifold s).orderedProdLex (isPseudomanifold_top (Fintype.card_fin 2))
    | atZero s =>
      exact (X.isPseudomanifold s).orderedProdLex
        (isPseudomanifold_simplex (V := {(0 : Fin 2)}) rfl)
    | atOne σ =>
      exact (isPseudomanifold_simplex (Nat.sub_add_cancel (Finset.card_pos.mpr
          (X.triangulation.K.isRelLowerSet_faces.prop_of_mem σ.property))).symm).orderedProdLex
        (isPseudomanifold_simplex (V := {(1 : Fin 2)}) rfl)
  mem_pseudomanifoldBoundary_iff := X.mem_pseudomanifoldBoundary_cylinderSubcomplex_iff

variable {X}

/-! The fields of `X.cylinder`, stated on the cylinder. The general ones, `cylinder_stratum`,
`cylinder_subcomplex`, `cylinder_dim` and `cylinder_top`, and those that compare strata of the
cylinder as elements of `X.CylinderIdx`, `cylinder_idx_eq_iff`, `cylinder_idx_le_iff` and
`cylinder_idx_lt_iff`, are `simp` lemmas, after which `simp` uses the lemmas on
`X.cylinderStratum`, `X.cylinderSubcomplex`, `CylinderIdx.dim` and the order of `X.CylinderIdx`.
The restatements `cylinder_subcomplex_*`, `cylinder_dim_*` and `cylinder_stratum_cylinderAt*` are
there for `rw`. -/

/-- The cylinder of a cell `X` is triangulated by the product of the triangulations of `X` and of
the standard `1`-simplex. -/
theorem cylinder_triangulation :
    X.cylinder.triangulation = X.triangulation.prod (OrderedTriangulation.stdSimplex (Fin 2)) :=
  (rfl)

/-- The barycentric coordinates of the first coordinate of a point `p` of the cylinder of a cell
`X` are the first marginal of those of `p`: the form of
`OrderedTriangulation.prod_e_symm_fst_val` for the triangulation of the cylinder. -/
theorem cylinder_e_symm_fst_val (p : X.cylinder) :
    (X.triangulation.e.symm p.1).val =
      Finsupp.mapDomain (fun q => (ofLex q).1) (X.cylinder.triangulation.e.symm p).val :=
  OrderedTriangulation.prod_e_symm_fst_val _ _ p

/-- The stratum map of the cylinder of a cell is `cylinderStratum`. -/
theorem cylinder_stratum_eq :
    X.cylinder.stratum = (X.cylinderStratum : X.cylinder → X.cylinder.Idx) :=
  (rfl)

/-- The stratum of a point of the cylinder of a cell is given by `cylinderStratum`. -/
@[simp]
theorem cylinder_stratum (p : X.cylinder) :
    X.cylinder.stratum p = (X.cylinderStratum p : X.CylinderIdx) :=
  (rfl)

/-- The greatest stratum of the cylinder of a cell is `⊤ × Δ¹`. -/
@[simp]
theorem cylinder_top : (⊤ : X.cylinder.Idx) = (interval ⊤ : X.CylinderIdx) :=
  (rfl)

/-- Two strata of the cylinder of a cell are equal exactly when they are equal as elements of
`X.CylinderIdx`. -/
@[simp]
theorem cylinder_idx_eq_iff {c d : X.cylinder.Idx} : c = d ↔ @Eq X.CylinderIdx c d :=
  Iff.rfl

/-- The order of the strata of the cylinder of a cell is that of `X.CylinderIdx`. -/
@[simp]
theorem cylinder_idx_le_iff {c d : X.cylinder.Idx} : c ≤ d ↔ @LE.le X.CylinderIdx _ c d :=
  Iff.rfl

/-- The strict order of the strata of the cylinder of a cell is that of `X.CylinderIdx`. -/
@[simp]
theorem cylinder_idx_lt_iff {c d : X.cylinder.Idx} : c < d ↔ @LT.lt X.CylinderIdx _ c d :=
  Iff.rfl

example (c : X.cylinder.Idx) : c ≤ ⊤ := by simp

example (c : X.cylinder.Idx) : ¬⊤ < c := by simp

example (c : X.cylinder.Idx) : ¬c < ⊤ ↔ c = ⊤ := by simp

example (c : X.cylinder.Idx) : ⊤ ≤ c ↔ c = ⊤ := by simp

/-- The subcomplexes of the strata of the cylinder of a cell are given by `cylinderSubcomplex`. -/
@[simp]
theorem cylinder_subcomplex (c : X.cylinder.Idx) :
    X.cylinder.subcomplex c = X.cylinderSubcomplex (c : X.CylinderIdx) :=
  (rfl)

/-- The subcomplex of the stratum `s × Δ¹` of the cylinder is the staircase product of the
subcomplex of `s` with the full complex on `Fin 2`. -/
theorem cylinder_subcomplex_interval (s : X.Idx) :
    X.cylinder.subcomplex (interval s : X.CylinderIdx) =
      (X.subcomplex s).orderedProdLex (⊤ : PreAbstractSimplicialComplex (Fin 2)) :=
  (rfl)

/-- The subcomplex of the stratum `s × {0}` of the cylinder is the copy `a ↦ (a, 0)` of the
subcomplex of `s`. -/
theorem cylinder_subcomplex_atZero (s : X.Idx) :
    X.cylinder.subcomplex (atZero s : X.CylinderIdx) =
      (X.subcomplex s).map fun a => toLex (a, (0 : Fin 2)) :=
  cylinderSubcomplex_atZero s

/-- A vertex of `X × Δ¹` is a vertex of the subcomplex of the stratum `s × {0}` of the cylinder
exactly when its first coordinate is a vertex of the subcomplex of `s` and its second coordinate
is `0`. -/
theorem singleton_mem_cylinder_subcomplex_atZero_iff {s : X.Idx}
    {v : X.triangulation.ι ×ₗ Fin 2} :
    {v} ∈ X.cylinder.subcomplex (atZero s : X.CylinderIdx) ↔
      {(ofLex v).1} ∈ X.subcomplex s ∧ (ofLex v).2 = 0 := by
  rw [cylinder_subcomplex_atZero, ← orderedProdLex_simplex_singleton,
    singleton_mem_orderedProdLex_iff, mem_simplex, Finset.singleton_subset_singleton]
  simp

/-- The subcomplex of the stratum `σ × {1}` of the cylinder is the copy `a ↦ (a, 1)` of the
simplex `σ`. -/
theorem cylinder_subcomplex_atOne (σ : Face X.triangulation.K) :
    X.cylinder.subcomplex (atOne σ : X.CylinderIdx) =
      (PreAbstractSimplicialComplex.simplex σ.val).map fun a => toLex (a, (1 : Fin 2)) :=
  cylinderSubcomplex_atOne σ

/-- The dimensions of the strata of the cylinder are given by `CylinderIdx.dim`. -/
@[simp]
theorem cylinder_dim (c : X.cylinder.Idx) :
    X.cylinder.dim c = CylinderIdx.dim (c : X.CylinderIdx) :=
  (rfl)

/-- The stratum `s × Δ¹` of the cylinder has dimension `X.dim s + 1`. -/
theorem cylinder_dim_interval (s : X.Idx) :
    X.cylinder.dim (interval s : X.CylinderIdx) = X.dim s + 1 :=
  (rfl)

/-- The strata `s × Δ¹` and `t × Δ¹` of the cylinder differ in dimension by one when `s` and `t`
do. -/
theorem cylinder_dim_interval_eq_add_one {s t : X.Idx} (hdim : X.dim s = X.dim t + 1) :
    X.cylinder.dim (interval s : X.CylinderIdx) =
      X.cylinder.dim (interval t : X.CylinderIdx) + 1 := by
  rw [cylinder_dim_interval, cylinder_dim_interval, hdim]

/-- The stratum `s × {0}` of the cylinder has dimension `X.dim s`. -/
theorem cylinder_dim_atZero (s : X.Idx) : X.cylinder.dim (atZero s : X.CylinderIdx) = X.dim s :=
  (rfl)

/-- The stratum `s × {0}` of the cylinder has codimension one in the stratum `s × Δ¹`. -/
theorem cylinder_dim_interval_eq_dim_atZero_add_one (s : X.Idx) :
    X.cylinder.dim (interval s : X.CylinderIdx) = X.cylinder.dim (atZero s : X.CylinderIdx) + 1 :=
  (rfl)

/-- The stratum `σ × {1}` of the cylinder has dimension `σ.card - 1`. -/
theorem cylinder_dim_atOne (σ : Face X.triangulation.K) :
    X.cylinder.dim (atOne σ : X.CylinderIdx) = σ.val.card - 1 :=
  (rfl)

/-! `simp` computes the subcomplexes of the strata of the cylinder by `cylinder_subcomplex` and the
lemmas `cylinderSubcomplex_*`. -/

example (s : X.Idx) :
    X.cylinder.subcomplex (interval s : X.CylinderIdx) =
      (X.subcomplex s).orderedProdLex (⊤ : PreAbstractSimplicialComplex (Fin 2)) := by
  simp

example (s : X.Idx) :
    X.cylinder.subcomplex (atZero s : X.CylinderIdx) =
      (X.subcomplex s).map fun a => toLex (a, (0 : Fin 2)) := by
  simp

example (σ : Face X.triangulation.K) :
    X.cylinder.subcomplex (atOne σ : X.CylinderIdx) =
      (PreAbstractSimplicialComplex.simplex σ.val).map fun a => toLex (a, (1 : Fin 2)) := by
  simp

/-! ### Cylinders on equal cells -/

/-- The isomorphism `eqToHom` between the cylinders on equal cells acts on the first coordinate
as `eqToHom` between the cells. -/
theorem fst_eqToHom_cylinder_apply {Y : PLCell.{u}} (h : X = Y) (p : X.cylinder) :
    (CategoryTheory.eqToHom (congrArg cylinder h) p).1 = CategoryTheory.eqToHom h p.1 := by
  subst h
  rw [CategoryTheory.eqToHom_refl, CategoryTheory.eqToHom_refl, CategoryTheory.id_apply,
    CategoryTheory.id_apply]

/-- The isomorphism `eqToHom` between the cylinders on equal cells keeps the second coordinate. -/
theorem snd_eqToHom_cylinder_apply {Y : PLCell.{u}} (h : X = Y) (p : X.cylinder) :
    (CategoryTheory.eqToHom (congrArg cylinder h) p).2 = p.2 := by
  subst h
  rw [CategoryTheory.eqToHom_refl, CategoryTheory.id_apply]

/-! ### The inclusions of the two ends -/

variable (X)

/-- The inclusion `x ↦ (x, 0)` of a cell `X` into its cylinder, as the end at the vertex `0` of
`Δ¹`. -/
noncomputable def cylinderAtZero (x : X) : X.cylinder :=
  (x, Convexity.StdSimplex.single 0)

/-- The inclusion `x ↦ (x, 1)` of a cell `X` into its cylinder, as the end at the vertex `1` of
`Δ¹`. -/
noncomputable def cylinderAtOne (x : X) : X.cylinder :=
  (x, Convexity.StdSimplex.single 1)

variable {X}

/-- The end at `0` of the cylinder sends `x` to `(x, 0)`. -/
theorem cylinderAtZero_def (x : X) :
    X.cylinderAtZero x =
      ((x, Convexity.StdSimplex.single 0) : X × Convexity.StdSimplex ℝ (Fin 2)) :=
  (rfl)

/-- The end at `1` of the cylinder sends `x` to `(x, 1)`. -/
theorem cylinderAtOne_def (x : X) :
    X.cylinderAtOne x =
      ((x, Convexity.StdSimplex.single 1) : X × Convexity.StdSimplex ℝ (Fin 2)) :=
  (rfl)

/-- The first coordinate of the end at `0` is the identity. -/
@[simp]
theorem fst_cylinderAtZero (x : X) : (X.cylinderAtZero x).1 = x :=
  (rfl)

/-- The second coordinate of the end at `0` is the vertex `0` of `Δ¹`. -/
@[simp]
theorem snd_cylinderAtZero (x : X) : (X.cylinderAtZero x).2 = Convexity.StdSimplex.single 0 :=
  (rfl)

/-- The first coordinate of the end at `1` is the identity. -/
@[simp]
theorem fst_cylinderAtOne (x : X) : (X.cylinderAtOne x).1 = x :=
  (rfl)

/-- The second coordinate of the end at `1` is the vertex `1` of `Δ¹`. -/
@[simp]
theorem snd_cylinderAtOne (x : X) : (X.cylinderAtOne x).2 = Convexity.StdSimplex.single 1 :=
  (rfl)

/-- The inclusion of the end at `0` is injective. -/
theorem cylinderAtZero_injective : Function.Injective X.cylinderAtZero :=
  fun _ _ h => by simpa using congrArg Prod.fst h

/-- The inclusion of the end at `1` is injective. -/
theorem cylinderAtOne_injective : Function.Injective X.cylinderAtOne :=
  fun _ _ h => by simpa using congrArg Prod.fst h

variable (X)

/-- The inclusion of the end at `0` of the cylinder is piecewise linear. -/
theorem isPLMap_cylinderAtZero :
    X.triangulation.IsPLMap X.cylinder.triangulation X.cylinderAtZero := by
  rw [cylinder_triangulation]
  exact (OrderedTriangulation.isPLMap_id _).prodMk (OrderedTriangulation.isPLMap_const _ _ _)

/-- The inclusion of the end at `1` of the cylinder is piecewise linear. -/
theorem isPLMap_cylinderAtOne :
    X.triangulation.IsPLMap X.cylinder.triangulation X.cylinderAtOne := by
  rw [cylinder_triangulation]
  exact (OrderedTriangulation.isPLMap_id _).prodMk (OrderedTriangulation.isPLMap_const _ _ _)

/-- The projection of the cylinder onto the cell is piecewise linear. -/
theorem isPLMap_cylinder_fst : X.cylinder.triangulation.IsPLMap X.triangulation Prod.fst := by
  rw [cylinder_triangulation]
  exact OrderedTriangulation.isPLMap_fst _ _

/-- The inclusion of the end at `0` of the cylinder is continuous. -/
@[fun_prop]
theorem continuous_cylinderAtZero : Continuous X.cylinderAtZero :=
  (isPLMap_cylinderAtZero X).continuous

/-- The inclusion of the end at `1` of the cylinder is continuous. -/
@[fun_prop]
theorem continuous_cylinderAtOne : Continuous X.cylinderAtOne :=
  (isPLMap_cylinderAtOne X).continuous

variable {X}

/-- The end at `0` of the cylinder sends a point of the stratum `s` of `X` into the stratum
`s × {0}`: the form of `cylinder_stratum_cylinderAtZero` that `simp` uses, after it rewrites
`X.cylinder.stratum` to `X.cylinderStratum` by `cylinder_stratum`. -/
@[simp]
theorem cylinderStratum_cylinderAtZero (x : X) :
    X.cylinderStratum (X.cylinderAtZero x) = atZero (X.stratum x) :=
  cylinderStratum_eq_atZero_iff.mpr ⟨by simp, by simp⟩

/-- The end at `1` of the cylinder sends a point `x` of `X` to the stratum `σ × {1}`, where `σ` is
the support of the barycentric coordinates of `x`: the form of `cylinder_stratum_cylinderAtOne`
that `simp` uses, after it rewrites `X.cylinder.stratum` to `X.cylinderStratum` by
`cylinder_stratum`. -/
@[simp]
theorem cylinderStratum_cylinderAtOne (x : X) :
    X.cylinderStratum (X.cylinderAtOne x) =
      atOne (AbstractSimplicialComplex.carrier _ (X.triangulation.e.symm x)) :=
  cylinderStratum_eq_atOne_iff.mpr ⟨by simp, by simp⟩

/-- The end at `0` of the cylinder sends a point of the stratum `s` of `X` into the stratum
`s × {0}`. -/
theorem cylinder_stratum_cylinderAtZero (x : X) :
    X.cylinder.stratum (X.cylinderAtZero x) = (atZero (X.stratum x) : X.CylinderIdx) :=
  cylinderStratum_cylinderAtZero x

/-- The end at `1` of the cylinder sends a point `x` of `X` to the stratum `σ × {1}`, where `σ` is
the support of the barycentric coordinates of `x`. -/
theorem cylinder_stratum_cylinderAtOne (x : X) :
    X.cylinder.stratum (X.cylinderAtOne x) =
      (atOne (AbstractSimplicialComplex.carrier _ (X.triangulation.e.symm x)) : X.CylinderIdx) :=
  cylinderStratum_cylinderAtOne x

/-! `simp` goes on from the strata that the two ends give, by the lemmas of `CylinderIdx`, after
`cylinder_idx_eq_iff`, `cylinder_idx_le_iff` and `cylinder_idx_lt_iff` compare the strata of the
cylinder as elements of `X.CylinderIdx`. -/

example (x : X) (s : X.Idx) :
    X.cylinder.stratum (X.cylinderAtZero x) = (atZero s : X.CylinderIdx) ↔ X.stratum x = s := by
  simp

example (x : X) (s : X.Idx) :
    X.cylinder.stratum (X.cylinderAtZero x) ≤ (interval s : X.CylinderIdx) ↔ X.stratum x ≤ s := by
  simp

example (x : X) (s : X.Idx) :
    X.cylinder.stratum (X.cylinderAtZero x) ≤ (atZero s : X.CylinderIdx) ↔ X.stratum x ≤ s := by
  simp

example (x : X) (σ : Face X.triangulation.K) :
    X.cylinder.stratum (X.cylinderAtOne x) ≤ (atOne σ : X.CylinderIdx) ↔
      (X.triangulation.e.symm x).val.support ⊆ σ.val := by
  simp

example (x : X) (s : X.Idx) :
    X.cylinder.stratum (X.cylinderAtZero x) < (interval s : X.CylinderIdx) ↔ X.stratum x ≤ s := by
  simp

example (x : X) (s : X.Idx) :
    X.cylinder.stratum (X.cylinderAtZero x) < (atZero s : X.CylinderIdx) ↔ X.stratum x < s := by
  simp

example (x : X) (s : X.Idx) :
    ¬X.cylinder.stratum (X.cylinderAtOne x) = (atZero s : X.CylinderIdx) := by
  simp

example (x : X) (s : X.Idx) :
    X.cylinder.stratum (X.cylinderAtZero x) ≠ (interval s : X.CylinderIdx) := by
  simp

example (x : X) (σ : Face X.triangulation.K) :
    ¬X.cylinder.stratum (X.cylinderAtZero x) < (atOne σ : X.CylinderIdx) := by
  simp

example (x : X) (s : X.Idx) :
    ¬X.cylinder.stratum (X.cylinderAtOne x) < (atZero s : X.CylinderIdx) := by
  simp

end Cylinder

end PLCell

end SymplecticGeometry

end
