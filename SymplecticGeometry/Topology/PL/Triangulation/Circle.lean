/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.PL.Triangulation.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Basic
import TauCeti.Topology.Circle.AddCircle

/-!
# The triangulated circle

The circle `AddCircle 1` is triangulated by the boundary of the standard `2`-simplex
(`OrderedTriangulation.addCircle`), through the homeomorphism `addCircleHomeomorph`, which maps
the edge from the vertex `k mod 3` to the next one affinely onto the arc `[k/3, (k+1)/3]`. Near
a vertex `j`, the point of the circle is then an affine function `addCircleLift j` of the
barycentric coordinates, and the coordinates of the point `θ` are a piecewise-linear function
`addCircleCoord` of `θ ∈ ℝ`. So a map into the circle that lifts, locally in barycentric
coordinates, to a piecewise-linear map into `ℝ` is piecewise linear
(`OrderedTriangulation.isPLMap_addCircle_of_locally`, built on
`OrderedTriangulation.isPLMap_of_locally`); this gives the translations of the circle, and in
`SymplecticGeometry/Topology/PL/Triangulation/Prod.lean` its subtraction. Conversely, a continuous
real lift of a piecewise-linear map into the circle is, near each point, `addCircleLift j` of the
coordinates of its image plus a constant integer, hence piecewise linear in barycentric
coordinates (`OrderedTriangulation.exists_isPLOn_coord_of_isPLMap_addCircle`).

## Main definitions

* `OrderedTriangulation.addCircle`: the circle `AddCircle 1`, triangulated by the boundary of
  the standard `2`-simplex.

## Main results

* `OrderedTriangulation.isPLMap_addCircle_of_locally`: a map into the circle that lifts locally
  to piecewise-linear maps into `ℝ` is piecewise linear.
* `OrderedTriangulation.isPLMap_addCircle_of_isPLOn`: the image in the circle of a map into `ℝ`
  that is piecewise linear in barycentric coordinates is piecewise linear.
* `OrderedTriangulation.isPLMap_addCircle_stdSimplex_continuousAffineMap`: the image in the
  circle of a continuous affine function of the weights is piecewise linear on the triangulated
  standard simplex.
* `OrderedTriangulation.exists_isPLOn_coord_of_isPLMap_addCircle`: conversely, a continuous real
  lift of a piecewise-linear map into the circle is piecewise linear in barycentric coordinates.
* `OrderedTriangulation.isPLMap_addCircle_add_const`: the translations of the circle are
  piecewise linear.

## Implementation notes

Nothing in this file is taken from Tau Ceti.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapters 1–2
-/

public section

noncomputable section

open AbstractSimplicialComplex Set

namespace SymplecticGeometry

universe u

namespace OrderedTriangulation

variable {M : Type u} [TopologicalSpace M]

/-- The vertex of the boundary of the standard `2`-simplex at which the arc `[k/3, (k+1)/3]` of
the circle starts: the residue of `k` modulo `3`. -/
def addCircleVertex (k : ℤ) : Fin 3 :=
  ⟨(k % 3).toNat, by omega⟩

/-- The vertex of the next arc is the next vertex. -/
theorem addCircleVertex_add_one (k : ℤ) :
    addCircleVertex (k + 1) = addCircleVertex k + 1 := by
  ext; simp [addCircleVertex, Fin.val_add]; omega

/-- `addCircleVertex` has period `3`. -/
theorem addCircleVertex_add_three (k : ℤ) :
    addCircleVertex (k + 3) = addCircleVertex k := by
  ext; simp [addCircleVertex]

/-- The arc `[j/3, (j+1)/3]` starts at the vertex `j`. -/
theorem addCircleVertex_natCast_val (j : Fin 3) : addCircleVertex (j.val : ℤ) = j := by
  ext; simp [addCircleVertex]; omega

/-- The index of `addCircleVertex k` is the residue of `k` modulo `3`. -/
theorem natCast_val_addCircleVertex (k : ℤ) : ((addCircleVertex k).val : ℤ) = k % 3 := by
  simp [addCircleVertex]; omega

/-- The point of the edge from the vertex `a` to the vertex `a + 1` of the boundary of the
standard `2`-simplex with weight `u` on `a + 1`. -/
def addCircleEdgePoint (a : Fin 3) (u : ℝ) : Fin 3 → ℝ :=
  (1 - u) • Pi.single a 1 + u • Pi.single (a + 1) 1

theorem addCircleEdgePoint_def (a : Fin 3) (u : ℝ) :
    addCircleEdgePoint a u = (1 - u) • Pi.single a 1 + u • Pi.single (a + 1) 1 :=
  (rfl)

/-- The weight of `addCircleEdgePoint a u` on the starting vertex `a` is `1 - u`. -/
@[simp]
theorem addCircleEdgePoint_apply_self (a : Fin 3) (u : ℝ) :
    addCircleEdgePoint a u a = 1 - u := by
  fin_cases a <;> simp [addCircleEdgePoint]

/-- The weight of `addCircleEdgePoint a u` on the end vertex `a + 1` is `u`. -/
@[simp]
theorem addCircleEdgePoint_apply_add_one (a : Fin 3) (u : ℝ) :
    addCircleEdgePoint a u (a + 1) = u := by
  fin_cases a <;> simp [addCircleEdgePoint]

/-- The weight of `addCircleEdgePoint a u` on the third vertex `a + 2` is `0`. -/
@[simp]
theorem addCircleEdgePoint_apply_add_two (a : Fin 3) (u : ℝ) :
    addCircleEdgePoint a u (a + 2) = 0 := by
  fin_cases a <;> simp [addCircleEdgePoint]

/-- The barycentric coordinates, on the boundary of the standard `2`-simplex, of the point `θ`
of the circle: the arc `[k/3, (k+1)/3]` runs affinely along the edge from the vertex
`addCircleVertex k` to the next one. -/
def addCircleCoord (θ : ℝ) : Fin 3 → ℝ :=
  addCircleEdgePoint (addCircleVertex ⌊3 * θ⌋) (Int.fract (3 * θ))

theorem addCircleCoord_def (θ : ℝ) :
    addCircleCoord θ = addCircleEdgePoint (addCircleVertex ⌊3 * θ⌋) (Int.fract (3 * θ)) :=
  (rfl)

/-- On the arc `[k/3, (k+1)/3]`, `addCircleCoord` runs affinely along an edge. -/
theorem addCircleCoord_div_three (k : ℤ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    addCircleCoord ((k + u) / 3) = addCircleEdgePoint (addCircleVertex k) u := by
  have h3 : 3 * ((k + u) / 3) = k + u := by ring
  rcases hu.2.lt_or_eq with hu1 | rfl
  · have hfl : ⌊(k : ℝ) + u⌋ = k := by
      rw [Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr ⟨hu.1, hu1⟩, add_zero]
    rw [addCircleCoord_def, h3, hfl, Int.fract, hfl]
    simp
  · have hfl : ⌊(k : ℝ) + 1⌋ = k + 1 := by
      rw [← Int.cast_one, ← Int.cast_add, Int.floor_intCast]
    rw [addCircleCoord_def, h3, hfl, Int.fract, hfl, addCircleVertex_add_one]
    simp [addCircleEdgePoint]

/-- `addCircleCoord` has period `1`. -/
theorem addCircleCoord_add_one (θ : ℝ) : addCircleCoord (θ + 1) = addCircleCoord θ := by
  have h3 : 3 * (θ + 1) = 3 * θ + (3 : ℤ) := by push_cast; ring
  rw [addCircleCoord_def, addCircleCoord_def, h3, Int.floor_add_intCast,
    addCircleVertex_add_three, Int.fract_add_intCast]

/-- `addCircleCoord` is periodic of period `1`. -/
theorem addCircleCoord_periodic : Function.Periodic addCircleCoord 1 :=
  addCircleCoord_add_one

/-- For `0 ≤ u ≤ 1`, `addCircleEdgePoint a u` lies in the coordinate image of the realization of
the boundary of the standard `2`-simplex. -/
theorem addCircleEdgePoint_mem_range (a : Fin 3) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    addCircleEdgePoint a u ∈ range fun y : Realization (standardSuccSimplexBoundary 1) =>
      (y.val : Fin 3 → ℝ) := by
  obtain ⟨hu0, hu1⟩ := hu
  have hsum : ∑ i, addCircleEdgePoint a u i = 1 := by
    fin_cases a <;> simp [addCircleEdgePoint, Fin.sum_univ_three]
  rw [mem_range_realization_coe_iff, mem_standardSuccSimplexBoundary_iff]
  refine ⟨fun i => ?_, hsum, ?_, ?_⟩
  · fin_cases a <;> fin_cases i <;> simp [addCircleEdgePoint] <;> linarith
  · rw [Finsupp.support_nonempty_iff]
    rintro h
    have h' : ∀ i, addCircleEdgePoint a u i = 0 := fun i => by
      simpa using DFunLike.congr_fun h i
    simp [h'] at hsum
  · refine Finset.ssubset_univ_iff.mpr fun h => ?_
    have : a + 2 ∈ (Finsupp.equivFunOnFinite.symm (addCircleEdgePoint a u)).support :=
      h ▸ Finset.mem_univ _
    rw [Finsupp.mem_support_iff] at this
    apply this
    fin_cases a <;> simp [addCircleEdgePoint]
/-- The affine map of the line onto the line through the vertices `addCircleVertex k` and the
next one, that agrees with `addCircleCoord` on the arc `[k/3, (k+1)/3]`. -/
private def addCircleArc (k : ℤ) : ℝ →ᴬ[ℝ] (Fin 3 → ℝ) :=
  ContinuousAffineMap.const ℝ ℝ (addCircleEdgePoint (addCircleVertex k) (-k)) +
    ((ContinuousLinearMap.id ℝ ℝ).smulRight
      ((3 : ℝ) • (Pi.single (addCircleVertex k + 1) 1 - Pi.single (addCircleVertex k) 1 :
        Fin 3 → ℝ))).toContinuousAffineMap

private theorem addCircleArc_apply (k : ℤ) (θ : ℝ) :
    addCircleArc k θ = addCircleEdgePoint (addCircleVertex k) (3 * θ - k) := by
  ext i
  simp [addCircleArc, addCircleEdgePoint]
  ring

private theorem eqOn_addCircleCoord_addCircleArc (k : ℤ) :
    EqOn addCircleCoord (addCircleArc k) (Icc (k / 3) ((k + 1) / 3)) := by
  intro θ hθ
  have hu : 3 * θ - k ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨h1, h2⟩ := hθ
    constructor <;> linarith
  have hθ' : θ = (k + (3 * θ - k)) / 3 := by ring
  rw [addCircleArc_apply, hθ', addCircleCoord_div_three k hu, ← hθ']

/-- `addCircleCoord` is piecewise linear on the line. -/
theorem isPLOn_addCircleCoord (s : Set ℝ) : TauCeti.IsPLOn addCircleCoord s := by
  refine (TauCeti.isPLOn_of_locallyFinite (C := fun k : ℤ => Icc ((k : ℝ) / 3) ((k + 1) / 3))
    (A := addCircleArc) (s := univ) (fun x _ => ?_) (fun k => ?_) (fun θ _ => ?_)
    (fun k => (eqOn_addCircleCoord_addCircleArc k).mono inter_subset_right)).mono (subset_univ s)
  · refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
      (Set.finite_Icc (⌊3 * x⌋ - 3) (⌊3 * x⌋ + 3)).subset ?_⟩
    rintro k ⟨y, ⟨hy1, hy2⟩, hy3, hy4⟩
    have h1 := Int.floor_le (3 * x)
    have h2 := Int.lt_floor_add_one (3 * x)
    have hk1 : (k : ℝ) < ⌊3 * x⌋ + 4 := by linarith
    have hk2 : (⌊3 * x⌋ : ℝ) - 4 < k := by linarith
    constructor
    · have : ⌊3 * x⌋ - 4 < k := by exact_mod_cast hk2
      omega
    · have : k < ⌊3 * x⌋ + 4 := by exact_mod_cast hk1
      omega
  · have hset : Icc ((k : ℝ) / 3) ((k + 1) / 3) =
        {x | ContinuousAffineMap.const ℝ ℝ ((k : ℝ) / 3) x ≤ ContinuousAffineMap.id ℝ ℝ x} ∩
          {x | ContinuousAffineMap.id ℝ ℝ x ≤
            ContinuousAffineMap.const ℝ ℝ (((k : ℝ) + 1) / 3) x} := by
      ext x
      simp
    rw [hset]
    exact (TauCeti.isConvexPolyhedron_setOf_apply_le_apply _ _).inter
      (TauCeti.isConvexPolyhedron_setOf_apply_le_apply _ _)
  · refine mem_iUnion.mpr ⟨⌊3 * θ⌋, ?_, ?_⟩
    · have := Int.floor_le (3 * θ)
      linarith
    · have := Int.lt_floor_add_one (3 * θ)
      linarith

/-- On the open star of the vertex `j` of the boundary of the standard `2`-simplex, an affine
lift to `ℝ` of the point of the circle with barycentric coordinates `z`. -/
def addCircleLift (j : Fin 3) : (Fin 3 → ℝ) →ᴬ[ℝ] ℝ :=
  ContinuousAffineMap.const ℝ (Fin 3 → ℝ) ((j.val : ℝ) / 3) +
    ((1 / 3 : ℝ) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (j + 1) -
      ContinuousLinearMap.proj (j + 2))).toContinuousAffineMap

/-- The affine lift at the vertex `j` in coordinates. -/
theorem addCircleLift_apply (j : Fin 3) (z : Fin 3 → ℝ) :
    addCircleLift j z = (j.val + z (j + 1) - z (j + 2)) / 3 := by
  simp [addCircleLift]
  ring

/-- On the open star of the vertex `j`, the affine lift `addCircleLift j` is a right inverse of
`addCircleCoord`. -/
theorem addCircleCoord_addCircleLift {z : Fin 3 → ℝ}
    (hz : z ∈ range fun y : Realization (standardSuccSimplexBoundary 1) => (y.val : Fin 3 → ℝ))
    {j : Fin 3} (hj : 0 < z j) : addCircleCoord (addCircleLift j z) = z := by
  have hz' := hz
  rw [mem_range_realization_coe_iff] at hz
  rw [range_realization_coe_standardSuccSimplexBoundary] at hz'
  obtain ⟨hnn, hsum, -⟩ := hz
  obtain ⟨-, i, hi⟩ := hz'
  rw [Fin.sum_univ_three] at hsum
  obtain ⟨_, _, _⟩ : 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2 := ⟨hnn 0, hnn 1, hnn 2⟩
  have hij : i = j + 1 ∨ i = j + 2 := by
    fin_cases i <;> fin_cases j <;> simp_all
  rcases hij with rfl | rfl
  · have hv : addCircleVertex ((j.val : ℤ) - 1) = j + 2 := by
      fin_cases j <;> rfl
    have hL : addCircleLift j z = (((j.val : ℤ) - 1 : ℤ) + (1 - z (j + 2))) / 3 := by
      rw [addCircleLift_apply, hi]
      push_cast
      ring
    rw [hL, addCircleCoord_div_three _ ⟨?_, ?_⟩, hv]
    · ext i
      fin_cases j <;> fin_cases i <;> simp_all [addCircleEdgePoint] <;> linarith
    · fin_cases j <;> simp_all <;> linarith
    · fin_cases j <;> simp_all
  · have hL : addCircleLift j z = (((j.val : ℤ) : ℤ) + z (j + 1)) / 3 := by
      rw [addCircleLift_apply, hi]
      push_cast
      ring
    rw [hL, addCircleCoord_div_three _ ⟨?_, ?_⟩, addCircleVertex_natCast_val]
    · ext i
      fin_cases j <;> fin_cases i <;> simp_all [addCircleEdgePoint] <;> linarith
    · fin_cases j <;> simp_all
    · fin_cases j <;> simp_all <;> linarith
private theorem coe_addCircleLift_addCircleEdgePoint (k : ℤ) {u : ℝ} {j : Fin 3}
    (hj : 0 < addCircleEdgePoint (addCircleVertex k) u j) :
    ((addCircleLift j (addCircleEdgePoint (addCircleVertex k) u) : ℝ) : AddCircle (1 : ℝ)) =
      ((k + u) / 3 : ℝ) := by
  have ha : ((addCircleVertex k).val : ℤ) = k % 3 := natCast_val_addCircleVertex k
  have hb : ((addCircleVertex k + 1).val : ℤ) = (k + 1) % 3 := by
    rw [← addCircleVertex_add_one, natCast_val_addCircleVertex]
  generalize addCircleVertex k = a at ha hb hj ⊢
  have hja : j = a ∨ j = a + 1 ∨ j = a + 2 := by
    fin_cases a <;> fin_cases j <;> simp
  rcases hja with rfl | rfl | rfl
  · refine UnitAddCircle.coe_eq_coe_iff.2 ⟨-(k / 3), ?_⟩
    rw [addCircleLift_apply, addCircleEdgePoint_apply_add_one, addCircleEdgePoint_apply_add_two]
    have hdiv : ((k % 3 : ℤ) : ℝ) + 3 * ((k / 3 : ℤ) : ℝ) = k := by
      exact_mod_cast (by omega : k % 3 + 3 * (k / 3) = k)
    have : (j.val : ℝ) = ((k % 3 : ℤ) : ℝ) := by rw [← ha]; rfl
    push_cast
    linarith
  · have hdiv : (((k + 1) % 3 : ℤ) : ℝ) + 3 * (((k + 1) / 3 : ℤ) : ℝ) = k + 1 := by
      exact_mod_cast (by omega : (k + 1) % 3 + 3 * ((k + 1) / 3) = k + 1)
    refine UnitAddCircle.coe_eq_coe_iff.2 ⟨-((k + 1) / 3), ?_⟩
    have h2 : a + 1 + 1 = a + 2 := by rw [add_assoc]; rfl
    have h3 : a + 1 + 2 = a := by rw [add_assoc]; exact add_zero _
    have : ((a + 1).val : ℝ) = (((k + 1) % 3 : ℤ) : ℝ) := by rw [← hb]; rfl
    rw [addCircleLift_apply, h2, h3, addCircleEdgePoint_apply_add_two,
      addCircleEdgePoint_apply_self]
    push_cast
    linarith
  · simp at hj

/-- Where the coordinate `j` of `addCircleCoord θ` is positive, the affine lift `addCircleLift j`
recovers `θ` up to an integer. -/
theorem coe_addCircleLift_addCircleCoord (θ : ℝ) {j : Fin 3} (hj : 0 < addCircleCoord θ j) :
    ((addCircleLift j (addCircleCoord θ) : ℝ) : AddCircle (1 : ℝ)) = θ := by
  rw [addCircleCoord_def] at hj ⊢
  rw [coe_addCircleLift_addCircleEdgePoint _ hj, Int.fract]
  congr 1
  ring

/-- The barycentric coordinates of a point of the circle, on the boundary of the standard
`2`-simplex, lie in the coordinate image of its realization. -/
theorem addCircleCoord_mem_range (θ : ℝ) :
    addCircleCoord θ ∈ range fun y : Realization (standardSuccSimplexBoundary 1) =>
      (y.val : Fin 3 → ℝ) :=
  addCircleEdgePoint_mem_range _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- The coordinate image of the realization of the boundary of the standard `2`-simplex. -/
private abbrev addCircleRange : Set (Fin 3 → ℝ) :=
  range fun y : Realization (standardSuccSimplexBoundary 1) => (y.val : Fin 3 → ℝ)

/-- The map from the circle to the coordinate image of the boundary of the standard
`2`-simplex. -/
private def addCircleToRange : AddCircle (1 : ℝ) → addCircleRange :=
  (show Function.Periodic (fun θ => (⟨addCircleCoord θ, addCircleCoord_mem_range θ⟩ :
    addCircleRange)) 1 from fun θ => Subtype.ext (addCircleCoord_add_one θ)).lift

private theorem coe_addCircleToRange_coe (θ : ℝ) :
    (addCircleToRange θ : Fin 3 → ℝ) = addCircleCoord θ :=
  (rfl)

private theorem continuous_addCircleToRange : Continuous addCircleToRange :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr <|
    (continuousOn_univ.mp (isPLOn_addCircleCoord univ).continuousOn).subtype_mk _

private theorem bijective_addCircleToRange : Function.Bijective addCircleToRange := by
  constructor
  · intro a b hab
    induction a using QuotientAddGroup.induction_on with | H θ => ?_
    induction b using QuotientAddGroup.induction_on with | H θ' => ?_
    have h : addCircleCoord θ = addCircleCoord θ' := by
      rw [← coe_addCircleToRange_coe, ← coe_addCircleToRange_coe]
      exact congrArg Subtype.val hab
    obtain ⟨y, hy⟩ := addCircleCoord_mem_range θ
    obtain ⟨j, hj⟩ := (standardSuccSimplexBoundary 1).exists_mem_openStarRealization y
    replace hj : 0 < addCircleCoord θ j := hy ▸ (mem_openStarRealization _).mp hj
    rw [← coe_addCircleLift_addCircleCoord θ hj, ← coe_addCircleLift_addCircleCoord θ' (h ▸ hj),
      h]
  · rintro ⟨z, y, rfl⟩
    obtain ⟨j, hj⟩ := (standardSuccSimplexBoundary 1).exists_mem_openStarRealization y
    exact ⟨_, Subtype.ext ((coe_addCircleToRange_coe _).trans
      (addCircleCoord_addCircleLift (mem_range_self y) ((mem_openStarRealization _).mp hj)))⟩

/-- The realization of the boundary of the standard `2`-simplex is homeomorphic to the circle
`AddCircle 1`, by the map that sends the edge from the vertex `j` to the vertex `j + 1` affinely
onto the arc `[j/3, (j+1)/3]`. -/
def addCircleHomeomorph : Realization (standardSuccSimplexBoundary 1) ≃ₜ AddCircle (1 : ℝ) :=
  ((standardSuccSimplexBoundary 1).realizationHomeomorphRange (Set.toFinite _)).trans
    (continuous_addCircleToRange.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ bijective_addCircleToRange)).symm

/-- The barycentric coordinates of the point `θ` of the circle. -/
@[simp]
theorem coe_addCircleHomeomorph_symm_coe (θ : ℝ) :
    ((addCircleHomeomorph.symm θ).val : Fin 3 → ℝ) = addCircleCoord θ := by
  rw [addCircleHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.symm_symm,
    coe_realizationHomeomorphRange_symm_apply]
  exact coe_addCircleToRange_coe θ

/-- On the open star of a vertex `j`, the circle is read through the affine lift
`addCircleLift j`. -/
theorem addCircleHomeomorph_apply (y : Realization (standardSuccSimplexBoundary 1)) {j : Fin 3}
    (hj : 0 < (y.val : Fin 3 → ℝ) j) : addCircleHomeomorph y = (addCircleLift j y.val : ℝ) := by
  apply addCircleHomeomorph.symm.injective
  rw [Homeomorph.symm_apply_apply]
  refine injective_realization_coe _ ?_
  simp only [coe_addCircleHomeomorph_symm_coe, addCircleCoord_addCircleLift (mem_range_self y) hj]

/-- The point of the edge from the vertex `addCircleVertex k` to the next one with weight `u` on
the next vertex is the point `(k + u)/3` of the circle. -/
theorem addCircleHomeomorph_eq_of_coe_eq_addCircleEdgePoint
    {y : Realization (standardSuccSimplexBoundary 1)} {k : ℤ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h : (y.val : Fin 3 → ℝ) = addCircleEdgePoint (addCircleVertex k) u) :
    addCircleHomeomorph y = (((k + u) / 3 : ℝ) : AddCircle (1 : ℝ)) := by
  apply addCircleHomeomorph.symm.injective
  rw [Homeomorph.symm_apply_apply]
  refine injective_realization_coe _ ?_
  simp only [coe_addCircleHomeomorph_symm_coe, addCircleCoord_div_three k hu, h]

/-- The circle `AddCircle 1`, triangulated by the boundary of the standard `2`-simplex: the arc
`[k/3, (k+1)/3]` runs affinely along the edge from the vertex `k mod 3` to the next one. It is
`implicit_reducible`, so that its vertex type unfolds to `Fin (1 + 2)` when implicit arguments are
unified: then instances on `Fin (1 + 2)` apply to sets of vertices of `addCircle`. -/
@[expose, implicit_reducible] def addCircle : OrderedTriangulation (AddCircle (1 : ℝ)) :=
  (ofRealization (standardSuccSimplexBoundary 1)).map addCircleHomeomorph

/-- `OrderedTriangulation.addCircle` is the realization of the boundary of the standard
`2`-simplex, transported along `addCircleHomeomorph`. -/
theorem addCircle_eq_map :
    addCircle = (ofRealization (standardSuccSimplexBoundary 1)).map addCircleHomeomorph :=
  (rfl)

/-- The triangulation homeomorphism of `OrderedTriangulation.addCircle` is
`addCircleHomeomorph`. -/
theorem addCircle_e_apply (y : Realization addCircle.K) : addCircle.e y = addCircleHomeomorph y :=
  (rfl)

/-- The inverse of the triangulation homeomorphism of `OrderedTriangulation.addCircle`. -/
theorem addCircle_e_symm_apply (x : AddCircle (1 : ℝ)) :
    addCircle.e.symm x = addCircleHomeomorph.symm x :=
  (rfl)

/-- Where the barycentric coordinate `j` of a point `x` of the triangulated circle is positive,
the affine lift `addCircleLift j` of the barycentric coordinates of `x` recovers `x`. -/
theorem coe_addCircleLift_coord {x : AddCircle (1 : ℝ)} {j : Fin 3}
    (hj : 0 < addCircle.coord x j) :
    ((addCircleLift j (addCircle.coord x) : ℝ) : AddCircle (1 : ℝ)) = x := by
  rw [coord_apply] at hj ⊢
  conv_rhs => rw [← addCircle.e.apply_symm_apply x]
  rw [addCircle_e_apply]
  exact (addCircleHomeomorph_apply _ hj).symm

/-- A map into the triangulated circle is piecewise linear as soon as, near each point of the
barycentric coordinates of each point of the source, it lifts to `ℝ` through a map of the
barycentric coordinates that is piecewise linear there. -/
theorem isPLMap_addCircle_of_locally {s : OrderedTriangulation M} {f : M → AddCircle (1 : ℝ)}
    (h : ∀ x : M, ∃ V : Set (s.ι → ℝ), IsOpen V ∧ s.coord x ∈ V ∧
      ∃ F : (s.ι → ℝ) → ℝ, TauCeti.IsPLOn F (range s.coord ∩ V) ∧
        ∀ x', s.coord x' ∈ V → f x' = F (s.coord x')) :
    s.IsPLMap addCircle f := by
  refine isPLMap_of_locally fun x => ?_
  obtain ⟨V, hV, hxV, F, hF, hFf⟩ := h x
  refine ⟨V, hV, hxV, addCircleCoord ∘ F,
    (isPLOn_addCircleCoord univ).comp hF fun _ _ => mem_univ _, fun x' hx' => ?_⟩
  rw [hFf x' hx', coord_apply addCircle, addCircle_e_symm_apply]
  exact (coe_addCircleHomeomorph_symm_coe _).symm

/-- A map into the triangulated circle is piecewise linear when it is the image in the circle of
a map into `ℝ` that is read in barycentric coordinates by a map piecewise linear on them. -/
theorem isPLMap_addCircle_of_isPLOn {s : OrderedTriangulation M} {F : (s.ι → ℝ) → ℝ}
    (hF : TauCeti.IsPLOn F (range s.coord)) :
    s.IsPLMap addCircle fun x => (F (s.coord x) : AddCircle (1 : ℝ)) :=
  isPLMap_addCircle_of_locally fun _ =>
    ⟨univ, isOpen_univ, mem_univ _, F, by rwa [inter_univ], fun _ _ => rfl⟩

/-- The image in the circle `AddCircle 1` of a continuous affine function `K` of the weights is
a piecewise-linear map from the triangulated standard simplex on `ι` to the triangulated circle
`OrderedTriangulation.addCircle`. -/
theorem isPLMap_addCircle_stdSimplex_continuousAffineMap {ι : Type u} [LinearOrder ι]
    [Fintype ι] [Nonempty ι] (K : (ι → ℝ) →ᴬ[ℝ] ℝ) :
    (stdSimplex ι).IsPLMap addCircle
      fun y => (K (Convexity.StdSimplex.weights y) : AddCircle (1 : ℝ)) := by
  simpa using isPLMap_addCircle_of_isPLOn (s := stdSimplex ι)
    (TauCeti.isPLOn_continuousAffineMap K _)

/-- **Real lifts of piecewise-linear maps into the circle.** A continuous map `g : M → ℝ` whose
image in the circle is a piecewise-linear map into the triangulated circle is piecewise linear in
barycentric coordinates: it is `F ∘ s.coord` for some `F` that is piecewise linear on the image
of the barycentric coordinates. Near a point where the coordinate `j` of the image in the circle
is positive, `g` differs from `addCircleLift j` of those coordinates by a constant integer. -/
theorem exists_isPLOn_coord_of_isPLMap_addCircle {s : OrderedTriangulation M} {g : M → ℝ}
    (hg : Continuous g) (hgPL : s.IsPLMap addCircle fun x => (g x : AddCircle (1 : ℝ))) :
    ∃ F : (s.ι → ℝ) → ℝ, TauCeti.IsPLOn F (range s.coord) ∧ ∀ x, F (s.coord x) = g x := by
  -- The vertices of `addCircle` are `Fin 3` by definition; stating the witness with `Fin 3`
  -- lets it be composed with `addCircleLift`.
  obtain ⟨Φ, hΦ, hΦg⟩ : ∃ Φ : (s.ι → ℝ) → (Fin 3 → ℝ), TauCeti.IsPLOn Φ (range s.coord) ∧
      ∀ x, Φ (s.coord x) = addCircle.coord (g x : AddCircle (1 : ℝ)) :=
    isPLMap_iff.mp hgPL
  have hc : Continuous fun x => addCircle.coord (g x : AddCircle (1 : ℝ)) :=
    addCircle.continuous_coord.comp ((AddCircle.continuous_mk' 1).comp hg)
  refine ⟨Function.extend s.coord g 0, TauCeti.isPLOn_of_locally ?_,
    s.coord_injective.extend_apply g 0⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, 0 < addCircle.coord (g x : AddCircle (1 : ℝ)) j :=
    addCircle.exists_coord_pos _
  -- The affine lift of the image in the circle at the vertex `j`.
  let L : M → ℝ := fun x' => addCircleLift j (addCircle.coord (g x' : AddCircle (1 : ℝ)))
  have hL : Continuous L := (addCircleLift j).continuous.comp hc
  -- On the open set `U` where the coordinate `j` is positive, `g` and `L + n` are lifts of the
  -- same map into the circle, so the set where they agree is open.
  let U : Set M := {x' | 0 < addCircle.coord (g x' : AddCircle (1 : ℝ)) j}
  have hUo : IsOpen U := isOpen_lt continuous_const ((continuous_apply j).comp hc)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, g x - L x = n :=
    UnitAddCircle.coe_eq_coe_iff.mp (coe_addCircleLift_coord hj).symm
  let W : Set M := Subtype.val '' {y : U | g y = L y + n}
  have hWo : IsOpen W := hUo.isOpenMap_subtypeVal _ <|
    (AddCircle.isLocalHomeomorph_coe (1 : ℝ)).isLocallyInjective.isOpen_eqLocus
      (hg.comp continuous_subtypeVal) ((hL.comp continuous_subtypeVal).add continuous_const) <|
      funext fun y => by
        simp [L, coe_addCircleLift_coord y.property]
  have hW : ∀ x' ∈ W, g x' = L x' + n := by
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  obtain ⟨V, hVo, hVW⟩ := s.isClosedEmbedding_coord.isInducing.isOpen_iff.mp hWo
  have hxW : x ∈ W := ⟨⟨x, hj⟩, eq_add_of_sub_eq' hn, rfl⟩
  refine ⟨V, hVo, by rwa [← mem_preimage, hVW], ?_⟩
  have hA : TauCeti.IsPLOn (fun z => addCircleLift j (Φ z) + (n : ℝ)) (range s.coord ∩ V) :=
    ((TauCeti.isPLOn_continuousAffineMap
      (addCircleLift j + ContinuousAffineMap.const ℝ (Fin 3 → ℝ) (n : ℝ)) univ).comp
      (hΦ.mono inter_subset_left) fun _ _ => mem_univ _).congr fun z _ => by simp
  refine hA.congr ?_
  rintro _ ⟨⟨x', rfl⟩, hx'⟩
  have hx'W : x' ∈ W := by rwa [← hVW]
  rw [s.coord_injective.extend_apply, hW x' hx'W]
  simp only [L, hΦg]

/-- Each translation of the triangulated circle is piecewise linear. -/
theorem isPLMap_addCircle_add_const (a : AddCircle (1 : ℝ)) :
    addCircle.IsPLMap addCircle (· + a) := by
  induction a using QuotientAddGroup.induction_on with | H a => ?_
  refine isPLMap_addCircle_of_locally fun x => ?_
  obtain ⟨j, hj⟩ := addCircle.exists_coord_pos x
  refine ⟨{z | 0 < z j}, isOpen_lt continuous_const (continuous_apply j), hj,
    fun z => addCircleLift j z + a, ?_, fun x' hx' => ?_⟩
  · exact (TauCeti.isPLOn_continuousAffineMap
      (addCircleLift j + ContinuousAffineMap.const ℝ (Fin 3 → ℝ) a) _).congr fun z _ => by simp
  · conv_lhs => rw [← coe_addCircleLift_coord hx']
    -- `QuotientAddGroup.induction_on` writes `a` through the quotient map of `ℝ ⧸ zmultiples 1`,
    -- which is the coercion to `AddCircle 1` by definition: the `rfl` that ends `rw` sees this.
    rw [AddCircle.coe_add]

end OrderedTriangulation

end SymplecticGeometry

end
