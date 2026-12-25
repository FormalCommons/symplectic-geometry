/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Datum
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Segment
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Coordinates
public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.CylinderExp

/-!
# The perturbation terms of a thickening datum on a segment

A thickened Floer trajectory ([Pardon2016], Definition 10.3.2) solves the Floer equation on its
cylinders, and the pseudoholomorphic equation on its spheres, perturbed by a sum over its data
`α` of the pullback of the perturbation `α.perturbation (e α)` of the chart of `α` to the segment
of the domain that `α` is attached to. This file builds these terms for one datum, before the
structure of thickened trajectories exists.

Fix a trajectory domain `D`, punctures `a < b`, a datum
`α : SymplecticGeometry.Floer.ThickeningDatum ω k`, a marking `m` of the segment `D.segment a b h`
by `Fin 2 ⊕ Fin α.r`, a vector `e` of the obstruction space, a point `b₀` of the base of the chart
and an isomorphism `φ` from the segment marked by `m` to the fibre of the chart over `b₀`, and a
map `u` on the punctured domain of `D`.

Each term is a family of linear maps on the segment, read on the components of `D`; the reading
is shared with the regular terms of the regular locus:

* `SymplecticGeometry.Floer.TrajectoryDomain.segmentSphereTerm`: a family `f` of real linear
  maps from the tangent spaces of the normalization of the segment to a fixed space, read on a
  component `v` of `D` at a point `z`: zero unless `v` lies in the segment, and otherwise `f` at
  the point `z` of `v`.
* `SymplecticGeometry.Floer.TrajectoryDomain.segmentCylinderTerm`: the same family read on the
  cylinder `i` of `D` at the point with coordinates `(s, t)`: the reading `segmentSphereTerm` on
  the cylinder at the point `Complex.cylinderExp (s, t)`, composed with the differential of these
  coordinates (`OnePoint.cylinderExpDeriv`); so it is zero unless `a ≤ i < b`.

Both readings are additive and homogeneous in the family, and vanish for the zero family; each
is bundled as a linear map of the family
(`SymplecticGeometry.Floer.TrajectoryDomain.segmentSphereTermLinearMap`,
`SymplecticGeometry.Floer.TrajectoryDomain.segmentCylinderTermLinearMap`).
A family that vanishes near a point `z₀` of a cylinder is read on it as zero for `s` eventually
along any filter along which the coordinates `Complex.cylinderExp (s, t)` tend to `z₀`
(`SymplecticGeometry.Floer.TrajectoryDomain.eventually_segmentCylinderTerm_eq_zero`); so a family
vanishing near the point `∞`, or near the point `0`, is read as zero for `s` large, or for `s`
small enough
(`SymplecticGeometry.Floer.TrajectoryDomain.eventually_segmentCylinderTerm_eq_zero_atTop`,
`SymplecticGeometry.Floer.TrajectoryDomain.eventually_segmentCylinderTerm_eq_zero_atBot`), by
`OnePoint.map_cylinderExp_atTop_prod_top` and `OnePoint.map_cylinderExp_atBot_prod_top`.

Write `D.segmentMap a b h u c` (`SymplecticGeometry.Floer.TrajectoryDomain.segmentMap`) for the map
`u` read on the normalization of the segment, with the value `c` at the points outside the
punctured domain of `D`.

* `SymplecticGeometry.Floer.ThickeningDatum.eventually_pullback_eq_zero_of_notMem_punctured`: if
  the marks `inl` of `m` are those of the segment, the pullback of the perturbation vanishes, for
  every map, near each point outside the punctured domain of the segment, a node or a mark of it.
* `SymplecticGeometry.Floer.ThickeningDatum.pullback_segmentMap_eq`: the pullback
  `α.chart.pullback (α.perturbation e) φ (D.segmentMap a b h u c)` does not depend on `c`, if the
  marks `inl` of `m` are those of the segment. The points outside the punctured domain are nodes
  or marks of the segment, near which the perturbation vanishes (the lemma above); at the
  other points the pullback depends on the map only through its value there
  (`SymplecticGeometry.CurveChart.pullback_eq_pullback_const`).
* `SymplecticGeometry.Floer.ThickeningDatum.cylinderPerturbation`: the term on the cylinder `i`
  of `D`, at the point with coordinates `(s, t)`, the reading `segmentCylinderTerm` of the
  pullback: zero unless `a ≤ i < b`, and otherwise the pullback at the point
  `Complex.cylinderExp (s, t)` of the cylinder `i - a` of the segment
  (`SymplecticGeometry.Floer.TrajectoryDomain.cylinders_segment_sub`), composed with the
  differential of these coordinates, a real linear map from `ℝ × ℝ` to the tangent space of `M`
  at `u (D.cylinderPoint i (s, t))`.
  It vanishes, for every vector and every map, for `s` eventually along a filter along which the
  coordinates tend to a point of the cylinder outside the punctured domain of the segment
  (`SymplecticGeometry.Floer.ThickeningDatum.eventually_cylinderPerturbation_eq_zero`), so for
  `s` large and for `s` small enough
  (`SymplecticGeometry.Floer.ThickeningDatum.eventually_cylinderPerturbation_eq_zero_atTop`,
  `SymplecticGeometry.Floer.ThickeningDatum.eventually_cylinderPerturbation_eq_zero_atBot`),
  if the marks `inl` of `m` are those of the segment.
* `SymplecticGeometry.Floer.ThickeningDatum.spherePerturbation`: the term on a component `v` of
  `D` that is not a cylinder, the reading `segmentSphereTerm` of the pullback: zero unless `v`
  lies in the segment, and otherwise the pullback at the same point of the segment.

The reading on a sphere of a family that depends smoothly on a point of `M`, on each component of
the segment, is smooth on every component of `D`
(`SymplecticGeometry.Floer.TrajectoryDomain.contMDiff_segmentSphereTerm_tangentBundle`). If its
reading on the sphere of a cylinder is smooth, then so is its reading on that cylinder, in the
coordinates `(s, t)` and on a fixed vector of `ℝ × ℝ`
(`SymplecticGeometry.Floer.TrajectoryDomain.contMDiff_uncurry_segmentCylinderTerm_tangentBundle`).

Each term agrees with the pullback along `segmentMap`
(`SymplecticGeometry.Floer.ThickeningDatum.cylinderPerturbation_apply_of_mem`,
`SymplecticGeometry.Floer.ThickeningDatum.spherePerturbation_of_mem`), vanishes off the segment
and for `e = 0`, and a sum of terms over finitely many data is the sum over those whose segment
contains the cylinder (`SymplecticGeometry.Floer.ThickeningDatum.sum_cylinderPerturbation`).
Each term is additive and homogeneous in `e`
(`SymplecticGeometry.Floer.ThickeningDatum.cylinderPerturbation_add`,
`SymplecticGeometry.Floer.ThickeningDatum.cylinderPerturbation_smul`, and the same for spheres).
The pullback at a point of the segment, for a constant map and followed by a continuous linear
map out of the tangent space of `M`, is bundled as a linear map of `e`
(`SymplecticGeometry.Floer.ThickeningDatum.compPullbackLinearMap`).
The terms are invariant under the group of the chart: replacing `e` by
`α.ρ (α.permEquiv γ) e` and `φ` by an isomorphism, from the segment with any marking, that acts as
`φ` followed by `α.chart.fibreIso γ b₀` does not change them
(`SymplecticGeometry.Floer.ThickeningDatum.cylinderPerturbation_eq_of_coe_eq_trans_fibreIso`,
`SymplecticGeometry.Floer.ThickeningDatum.spherePerturbation_eq_of_coe_eq_trans_fibreIso`).
As functions of `e`, the terms are bundled as linear maps, on spheres also followed by a
continuous linear map
(`SymplecticGeometry.Floer.ThickeningDatum.cylinderPerturbationLinearMap`,
`SymplecticGeometry.Floer.ThickeningDatum.spherePerturbationLinearMap`,
`SymplecticGeometry.Floer.ThickeningDatum.compSpherePerturbationLinearMap`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 10.3.2.
-/

public noncomputable section

open Set TauCeti TauCeti.NodalGluing
open scoped Manifold OnePoint Topology

namespace SymplecticGeometry

namespace Floer

/-! ### Reading a family of linear maps on a segment -/

namespace TrajectoryDomain

variable {D : TrajectoryDomain} {a b : Fin (D.length + 2)} (h : a < b)
  {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- **A family of linear maps on a segment, read on a sphere.** For a family `f` of real linear
maps from the tangent spaces of the normalization of the segment `D.segment a b h` to a fixed
real vector space `W`, its reading on a component `v` of `D` at the point `z`: zero unless `v`
lies in the segment, and otherwise `f` at the point `z` of `v` as a component of the segment. -/
def segmentSphereTerm
    (f : ∀ z : Σ _ : (D.segment a b h).V, OnePoint ℂ, TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] W)
    (v : D.V) (z : OnePoint ℂ) : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] W :=
  if hv : v ∈ D.segmentSet a b then f ⟨(⟨v, hv⟩ : D.segmentSet a b), z⟩ else 0

/-- **A family of linear maps on a segment, read on a cylinder.** For a family `f` as in
`segmentSphereTerm`, its reading on the cylinder `i` of `D` at the point with coordinates
`p = (s, t)`: the reading `segmentSphereTerm` of `f` on the component `D.cylinders i` at the point
`Complex.cylinderExp (s, t)`, composed with the differential of the coordinates
`(s, t) ↦ Complex.cylinderExp (s, t)` (`OnePoint.cylinderExpDeriv`). It is zero unless `a ≤ i < b`
(`segmentCylinderTerm_of_notMem`). -/
def segmentCylinderTerm
    (f : ∀ z : Σ _ : (D.segment a b h).V, OnePoint ℂ, TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] W)
    (i : Fin (D.length + 1)) (p : ℝ × ℝ) : (ℝ × ℝ) →ₗ[ℝ] W :=
  D.segmentSphereTerm h f (D.cylinders i)
      ((Complex.cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ) ∘ₗ
    (OnePoint.cylinderExpDeriv p).toLinearMap

variable (f g : ∀ z : Σ _ : (D.segment a b h).V, OnePoint ℂ, TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] W)

theorem segmentSphereTerm_def (v : D.V) (z : OnePoint ℂ) :
    D.segmentSphereTerm h f v z =
      if hv : v ∈ D.segmentSet a b then f ⟨(⟨v, hv⟩ : D.segmentSet a b), z⟩ else 0 :=
  (rfl)

theorem segmentCylinderTerm_def (i : Fin (D.length + 1)) (p : ℝ × ℝ) :
    D.segmentCylinderTerm h f i p =
      D.segmentSphereTerm h f (D.cylinders i)
          ((Complex.cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ) ∘ₗ
        (OnePoint.cylinderExpDeriv p).toLinearMap :=
  (rfl)

variable {h}

/-- On a component of the segment, the reading of `f` is `f` at the point `z` of that
component. -/
theorem segmentSphereTerm_of_mem {v : D.V} (hv : v ∈ D.segmentSet a b) (z : OnePoint ℂ) :
    D.segmentSphereTerm h f v z = f ⟨(⟨v, hv⟩ : D.segmentSet a b), z⟩ := by
  rw [segmentSphereTerm_def, dite_eq_left hv]

/-- Off the segment, the reading of a family on a sphere vanishes. -/
theorem segmentSphereTerm_of_notMem {v : D.V} (hv : v ∉ D.segmentSet a b) (z : OnePoint ℂ) :
    D.segmentSphereTerm h f v z = 0 := by
  rw [segmentSphereTerm_def, dite_eq_right hv]

/-- On a cylinder of the segment, the reading of `f` is `f` at the point
`Complex.cylinderExp (s, t)` of the cylinder, composed with the differential of the
coordinates. -/
theorem segmentCylinderTerm_of_mem {i : Fin (D.length + 1)}
    (hi : D.cylinders i ∈ D.segmentSet a b) (p : ℝ × ℝ) :
    D.segmentCylinderTerm h f i p =
      f ⟨(⟨D.cylinders i, hi⟩ : D.segmentSet a b),
          ((Complex.cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩ ∘ₗ
        (OnePoint.cylinderExpDeriv p).toLinearMap := by
  rw [segmentCylinderTerm_def, segmentSphereTerm_of_mem _ hi]

/-- Off the segment, the reading of a family on a cylinder vanishes. -/
theorem segmentCylinderTerm_of_notMem {i : Fin (D.length + 1)}
    (hi : D.cylinders i ∉ D.segmentSet a b) (p : ℝ × ℝ) :
    D.segmentCylinderTerm h f i p = 0 := by
  rw [segmentCylinderTerm_def, segmentSphereTerm_of_notMem _ hi, LinearMap.zero_comp]

/-- The reading of a family on a cylinder has period one in `t`: it depends on `(s, t)` only
through the point `Complex.cylinderExp (s, t)` and the differential of the coordinates there. -/
@[simp]
theorem segmentCylinderTerm_add_one (i : Fin (D.length + 1)) (s t : ℝ) :
    D.segmentCylinderTerm h f i (s, t + 1) = D.segmentCylinderTerm h f i (s, t) := by
  have ht : ((t + 1 : ℝ) : AddCircle (1 : ℝ)) = t := AddCircle.coe_add_period 1 t
  rw [segmentCylinderTerm_def, segmentCylinderTerm_def, OnePoint.cylinderExpDeriv_def,
    OnePoint.cylinderExpDeriv_def]
  dsimp only
  rw [ht]

/-- The reading of the zero family on a sphere vanishes. -/
@[simp]
theorem segmentSphereTerm_zero (v : D.V) (z : OnePoint ℂ) :
    D.segmentSphereTerm h (fun _ ↦ (0 : _ →ₗ[ℝ] W)) v z = 0 := by
  by_cases hv : v ∈ D.segmentSet a b
  · exact segmentSphereTerm_of_mem _ hv z
  · exact segmentSphereTerm_of_notMem _ hv z

/-- The reading of the zero family on a cylinder vanishes. -/
@[simp]
theorem segmentCylinderTerm_zero (i : Fin (D.length + 1)) (p : ℝ × ℝ) :
    D.segmentCylinderTerm h (fun _ ↦ (0 : _ →ₗ[ℝ] W)) i p = 0 := by
  rw [segmentCylinderTerm_def, segmentSphereTerm_zero, LinearMap.zero_comp]

/-- The reading on a sphere is additive in the family. -/
theorem segmentSphereTerm_add (v : D.V) (z : OnePoint ℂ) :
    D.segmentSphereTerm h (fun z ↦ f z + g z) v z =
      D.segmentSphereTerm h f v z + D.segmentSphereTerm h g v z := by
  by_cases hv : v ∈ D.segmentSet a b
  · simp only [segmentSphereTerm_of_mem _ hv]
  · simp only [segmentSphereTerm_of_notMem _ hv, add_zero]

/-- The reading on a sphere is homogeneous in the family. -/
theorem segmentSphereTerm_smul (c : ℝ) (v : D.V) (z : OnePoint ℂ) :
    D.segmentSphereTerm h (fun z ↦ c • f z) v z = c • D.segmentSphereTerm h f v z := by
  by_cases hv : v ∈ D.segmentSet a b
  · simp only [segmentSphereTerm_of_mem _ hv]
  · simp only [segmentSphereTerm_of_notMem _ hv, smul_zero]

variable (h) in
/-- The reading on a component `v` of `D` at the point `z` (`segmentSphereTerm`), as a linear map
of the family (`segmentSphereTerm_add`, `segmentSphereTerm_smul`). -/
def segmentSphereTermLinearMap (v : D.V) (z : OnePoint ℂ) :
    (∀ z : Σ _ : (D.segment a b h).V, OnePoint ℂ, TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] W) →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] W where
  toFun f := D.segmentSphereTerm h f v z
  map_add' f g := segmentSphereTerm_add f g v z
  map_smul' c f := segmentSphereTerm_smul f c v z

@[simp]
theorem segmentSphereTermLinearMap_apply (v : D.V) (z : OnePoint ℂ) :
    D.segmentSphereTermLinearMap h v z f = D.segmentSphereTerm h f v z :=
  (rfl)

/-- The reading on a cylinder is additive in the family. -/
theorem segmentCylinderTerm_add (i : Fin (D.length + 1)) (p : ℝ × ℝ) :
    D.segmentCylinderTerm h (fun z ↦ f z + g z) i p =
      D.segmentCylinderTerm h f i p + D.segmentCylinderTerm h g i p := by
  rw [segmentCylinderTerm_def, segmentCylinderTerm_def, segmentCylinderTerm_def,
    segmentSphereTerm_add, LinearMap.add_comp]

/-- The reading on a cylinder is homogeneous in the family. -/
theorem segmentCylinderTerm_smul (c : ℝ) (i : Fin (D.length + 1)) (p : ℝ × ℝ) :
    D.segmentCylinderTerm h (fun z ↦ c • f z) i p = c • D.segmentCylinderTerm h f i p := by
  rw [segmentCylinderTerm_def, segmentCylinderTerm_def, segmentSphereTerm_smul,
    LinearMap.smul_comp]

variable (h) in
/-- The reading on the cylinder `i` of `D` at the point with coordinates `p`
(`segmentCylinderTerm`), as a linear map of the family (`segmentCylinderTerm_add`,
`segmentCylinderTerm_smul`). -/
def segmentCylinderTermLinearMap (i : Fin (D.length + 1)) (p : ℝ × ℝ) :
    (∀ z : Σ _ : (D.segment a b h).V, OnePoint ℂ, TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] W) →ₗ[ℝ]
      (ℝ × ℝ) →ₗ[ℝ] W where
  toFun f := D.segmentCylinderTerm h f i p
  map_add' f g := segmentCylinderTerm_add f g i p
  map_smul' c f := segmentCylinderTerm_smul f c i p

@[simp]
theorem segmentCylinderTermLinearMap_apply (i : Fin (D.length + 1)) (p : ℝ × ℝ) :
    D.segmentCylinderTermLinearMap h i p f = D.segmentCylinderTerm h f i p :=
  (rfl)

/-- **A family vanishing near a point of a cylinder is read as zero along a filter of
coordinates converging to it.** Let `f j` be a family of linear maps on the segment for each index
`j`, with values in a space `W j`, and let `l` be a filter on `ℝ` such that
`Complex.cylinderExp (s, t)` tends to the point `z₀` of the Riemann sphere along `l ×ˢ ⊤`. If, on
the cylinder `i` of `D` as a component of the segment, there is a neighbourhood of `z₀` on which
every `f j` vanishes, then for `s` eventually along `l` the reading `segmentCylinderTerm` of every
`f j` at `(s, t)` vanishes for every `t`. Off the segment it vanishes anyway
(`segmentCylinderTerm_of_notMem`). -/
theorem eventually_segmentCylinderTerm_eq_zero {ι : Type*} {W : ι → Type*}
    [∀ j, AddCommGroup (W j)] [∀ j, Module ℝ (W j)]
    (f : ∀ j, ∀ z : Σ _ : (D.segment a b h).V, OnePoint ℂ, TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] W j)
    {l : Filter ℝ} {z₀ : OnePoint ℂ}
    (hl : Filter.Tendsto (fun p : ℝ × ℝ ↦
      ((Complex.cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)) (l ×ˢ ⊤) (𝓝 z₀))
    {i : Fin (D.length + 1)}
    (hf : ∀ hi : D.cylinders i ∈ D.segmentSet a b,
      ∀ᶠ z in 𝓝 z₀, ∀ j, f j ⟨⟨D.cylinders i, hi⟩, z⟩ = 0) :
    ∀ᶠ s in l, ∀ t j, D.segmentCylinderTerm h (f j) i (s, t) = 0 := by
  by_cases hi : D.cylinders i ∈ D.segmentSet a b
  · filter_upwards [Filter.mem_prod_top.1 (hl (hf hi))] with s hs t j
    rw [segmentCylinderTerm_of_mem _ hi, hs t j, LinearMap.zero_comp]
  · exact .of_forall fun s t j ↦ segmentCylinderTerm_of_notMem _ hi _

/-- **A family vanishing near the point `∞` of a cylinder is read as zero near its end
`s → +∞`**: the case `z₀ = ∞` of `eventually_segmentCylinderTerm_eq_zero`. -/
theorem eventually_segmentCylinderTerm_eq_zero_atTop {ι : Type*} {W : ι → Type*}
    [∀ j, AddCommGroup (W j)] [∀ j, Module ℝ (W j)]
    (f : ∀ j, ∀ z : Σ _ : (D.segment a b h).V, OnePoint ℂ, TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] W j)
    {i : Fin (D.length + 1)}
    (hf : ∀ hi : D.cylinders i ∈ D.segmentSet a b,
      ∀ᶠ z in 𝓝 (∞ : OnePoint ℂ), ∀ j, f j ⟨⟨D.cylinders i, hi⟩, z⟩ = 0) :
    ∀ᶠ s in Filter.atTop, ∀ t j, D.segmentCylinderTerm h (f j) i (s, t) = 0 :=
  D.eventually_segmentCylinderTerm_eq_zero f
    (OnePoint.map_cylinderExp_atTop_prod_top.trans_le nhdsWithin_le_nhds) hf

/-- **A family vanishing near the point `0` of a cylinder is read as zero near its end
`s → -∞`**: the case `z₀ = 0` of `eventually_segmentCylinderTerm_eq_zero`. -/
theorem eventually_segmentCylinderTerm_eq_zero_atBot {ι : Type*} {W : ι → Type*}
    [∀ j, AddCommGroup (W j)] [∀ j, Module ℝ (W j)]
    (f : ∀ j, ∀ z : Σ _ : (D.segment a b h).V, OnePoint ℂ, TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] W j)
    {i : Fin (D.length + 1)}
    (hf : ∀ hi : D.cylinders i ∈ D.segmentSet a b,
      ∀ᶠ z in 𝓝 ((0 : ℂ) : OnePoint ℂ), ∀ j, f j ⟨⟨D.cylinders i, hi⟩, z⟩ = 0) :
    ∀ᶠ s in Filter.atBot, ∀ t j, D.segmentCylinderTerm h (f j) i (s, t) = 0 :=
  D.eventually_segmentCylinderTerm_eq_zero f
    (OnePoint.map_cylinderExp_atBot_prod_top.trans_le nhdsWithin_le_nhds) hf

open scoped TauCeti.ComplexManifold in
/-- **The reading on a sphere of a smooth family is smooth.** Let `f q` be a family of linear
maps on the segment for each point `q` of a manifold `M`, with values in the tangent space of `M`
at `q`, such that on each component `c` of the segment the map sending a tangent vector `w` at
`z` and a point `q` of `M` to `f q` at the point `z` of `c`, applied to `w`, is `C^n` from
`T(OnePoint ℂ) × M` to `TM`. Then on every component `v` of `D` the same holds for the reading
`segmentSphereTerm` of `f q` on `v`: on the segment it is `f q`, and off it it is zero. -/
theorem contMDiff_segmentSphereTerm_tangentBundle
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {I : ModelWithCorners ℝ F F}
    {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [IsManifold I 1 M] {n : WithTop ℕ∞}
    (f : ∀ q : M, ∀ z : Σ _ : (D.segment a b h).V, OnePoint ℂ,
      TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] TangentSpace I q)
    (hf : ∀ c : D.segmentSet a b, ContMDiff (𝓘(ℝ, ℂ).tangent.prod I) I.tangent n
      fun p : TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ) × M ↦
        (⟨p.2, f p.2 ⟨c, p.1.proj⟩ p.1.snd⟩ : TangentBundle I M))
    (v : D.V) :
    ContMDiff (𝓘(ℝ, ℂ).tangent.prod I) I.tangent n
      fun p : TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ) × M ↦
        (⟨p.2, D.segmentSphereTerm h (f p.2) v p.1.proj p.1.snd⟩ : TangentBundle I M) := by
  by_cases hv : v ∈ D.segmentSet a b
  · refine (hf ⟨v, hv⟩).congr fun p ↦ ?_
    rw [segmentSphereTerm_of_mem _ hv]
  · refine ((Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).comp contMDiff_snd).congr
      fun p ↦ ?_
    rw [segmentSphereTerm_of_notMem _ hv]
    simp only [Function.comp_apply, Bundle.zeroSection, LinearMap.zero_apply]

open scoped TauCeti.ComplexManifold in
/-- **The reading on a cylinder of a smooth family is smooth.** Let `f q` be a family of linear
maps on the segment for each point `q` of a manifold `M`, with values in the tangent space of `M`
at `q`, whose reading `segmentSphereTerm` on the cylinder `i` of `D`, applied to a tangent vector
`w` at `z` and seen as a function of `w` and `q`, is `C^n` from `T(OnePoint ℂ) × M` to `TM`. Then
for every vector `v` of `ℝ × ℝ`, the map sending coordinates `p` on the cylinder and a point `q`
of `M` to the reading `segmentCylinderTerm` of `f q` at `p`, applied to `v`, is `C^n` from
`(ℝ × ℝ) × M` to `TM`: it is the reading on the sphere applied to the tangent vector
`OnePoint.cylinderExpDeriv p v`, which is smooth in `p`
(`OnePoint.contMDiff_cylinderExpDeriv_tangentBundle`). The hypothesis holds when `f` is smooth on
each component of the segment (`contMDiff_segmentSphereTerm_tangentBundle`). -/
theorem contMDiff_uncurry_segmentCylinderTerm_tangentBundle
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {I : ModelWithCorners ℝ F F}
    {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [IsManifold I 1 M] {n : WithTop ℕ∞}
    (f : ∀ q : M, ∀ z : Σ _ : (D.segment a b h).V, OnePoint ℂ,
      TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] TangentSpace I q)
    {i : Fin (D.length + 1)}
    (hf : ContMDiff (𝓘(ℝ, ℂ).tangent.prod I) I.tangent n
      fun p : TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ) × M ↦
        (⟨p.2, D.segmentSphereTerm h (f p.2) (D.cylinders i) p.1.proj p.1.snd⟩ :
          TangentBundle I M))
    (v : ℝ × ℝ) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) I.tangent n fun q : (ℝ × ℝ) × M ↦
      (⟨q.2, D.segmentCylinderTerm h (f q.2) i q.1 v⟩ : TangentBundle I M) := by
  refine (hf.comp (((OnePoint.contMDiff_cylinderExpDeriv_tangentBundle v).comp
      contMDiff_fst).prodMk contMDiff_snd)).congr fun q ↦ ?_
  rw [segmentCylinderTerm_def]
  simp only [Function.comp_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]

end TrajectoryDomain

/-! ### The perturbation terms of a datum -/

namespace ThickeningDatum

open TrajectoryDomain

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {I : ModelWithCorners ℝ F F}
  {M : Type} [TopologicalSpace M] [ChartedSpace F M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : TauCeti.SmoothTwoForm I M} {k : ℕ} (α : ThickeningDatum ω k)
  {D : TrajectoryDomain} {a b : Fin (D.length + 2)} (h : a < b)
  {m : Marking (D.segment a b h).data (Fin 2 ⊕ Fin α.r)} {b₀ : α.chart.B}

/-- **The pullback of the perturbation vanishes near the punctures.** If the marks `inl` of `m`
are those of the segment, the pullback of the perturbation of `e` along `φ` vanishes, for every
map, at every point near a point `z₀` of the normalization of the segment whose class is not in
its punctured domain: such a point is a node or a mark of the segment
(`TrajectoryDomain.mem_nodeSet_or_eq_mk_marking_point_of_notMem_punctured`), near which the
perturbation vanishes (`CurveChart.perturbationForms_le_relativeFormsVanishingNear`). -/
theorem eventually_pullback_eq_zero_of_notMem_punctured
    (hm : ∀ l, m.point (.inl l) = (D.segment a b h).marking.point l) (e : α.E)
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking)
    {z₀ : Σ _ : (D.segment a b h).V, OnePoint ℂ}
    (hz₀ : Quotient.mk _ z₀ ∉ (D.segment a b h).punctured) :
    ∀ᶠ z in 𝓝 z₀, ∀ u : (Σ _ : (D.segment a b h).V, OnePoint ℂ) → M,
      α.chart.pullback (α.perturbation e).val φ u z = 0 :=
  CurveChart.eventually_pullback_eq_zero
    (NodalCurveFamily.eventually_nhds_of_mem_relativeFormsVanishingNear
      (α.chart.perturbationForms_le_relativeFormsVanishingNear (α.perturbation e).property)
      (α.chart.pointOf_mem_nodes_union_markSet φ
        (((D.segment a b h).mem_nodeSet_or_eq_mk_marking_point_of_notMem_punctured hz₀).imp_right
          fun ⟨l, hl⟩ ↦ ⟨l, by rw [hl, hm]⟩)))

/-- **The pullback of the perturbation does not depend on the values at the punctures.** If the
marks `inl` of `m` are those of the segment, the pullback of the perturbation of `e` along `φ`,
for the map `u` on the normalization of the segment, is the same for any two values `c` and `c'`
at the points `0` and `∞` of its cylinders: these points are nodes or marks of the segment, near
which the perturbation vanishes, and elsewhere the two maps agree. -/
theorem pullback_segmentMap_eq
    (hm : ∀ l, m.point (.inl l) = (D.segment a b h).marking.point l) (e : α.E)
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking) (u : D.punctured → M) (c c' : M)
    (z : Σ _ : (D.segment a b h).V, OnePoint ℂ) :
    α.chart.pullback (α.perturbation e).val φ (D.segmentMap a b h u c) z =
      α.chart.pullback (α.perturbation e).val φ (D.segmentMap a b h u c') z := by
  by_cases hz : Quotient.mk _ (D.segmentIncl a b h z) ∈ D.punctured
  · rw [α.chart.pullback_eq_pullback_const _ _ (D.segmentMap a b h u c),
      α.chart.pullback_eq_pullback_const _ _ (D.segmentMap a b h u c'),
      segmentMap_of_mem h u c hz, segmentMap_of_mem h u c' hz]
  have hz' : Quotient.mk _ z ∉ (D.segment a b h).punctured :=
    fun h' ↦ hz (mk_segmentIncl_mem_punctured h h')
  -- The point `z` is a node or a mark of the segment, so `φ z` is a node or a mark of the fibre.
  have h0 := (α.eventually_pullback_eq_zero_of_notMem_punctured h hm e φ hz').self_of_nhds
  rw [h0, h0]
  -- The two zeros live in the tangent spaces at the two values of the maps at `z`, which are
  -- both `F`; `rfl` sees through this, the syntactic check of `rw` does not.
  rfl

variable (m) in
/-- **The perturbation term of a datum on a cylinder.** On the cylinder `i` of `D`, at the point
with coordinates `p = (s, t)`: zero unless `a ≤ i < b`, and otherwise the pullback of the
perturbation of `e` along `φ` at the point `Complex.cylinderExp (s, t)` of the cylinder `i` of
`D`, a component of the segment (the cylinder `i - a` of the segment, `cylinders_segment_sub`),
composed with the differential of the coordinates `(s, t) ↦ Complex.cylinderExp (s, t)`. It is a
real linear map from `ℝ × ℝ` to the tangent space of `M` at `u (D.cylinderPoint i p)`. At this
point the pullback depends on the map only through its value, so the definition takes the
constant map with value `u (D.cylinderPoint i p)`; it agrees with the pullback for the map `u` on
the normalization of the segment (`cylinderPerturbation_apply_of_mem`). -/
def cylinderPerturbation (e : α.E) (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking)
    (u : D.punctured → M) (i : Fin (D.length + 1)) (p : ℝ × ℝ) :
    (ℝ × ℝ) →ₗ[ℝ] TangentSpace I (u (D.cylinderPoint i p)) :=
  D.segmentCylinderTerm h
    (fun z ↦ α.chart.pullback (α.perturbation e).val φ (fun _ ↦ u (D.cylinderPoint i p)) z) i p

theorem cylinderPerturbation_def (e : α.E)
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking) (u : D.punctured → M)
    (i : Fin (D.length + 1)) (p : ℝ × ℝ) :
    α.cylinderPerturbation h m e φ u i p =
      D.segmentCylinderTerm h
        (fun z ↦ α.chart.pullback (α.perturbation e).val φ (fun _ ↦ u (D.cylinderPoint i p)) z)
        i p :=
  (rfl)

/-- The perturbation term of a datum on a cylinder has period one in `t`. The two sides are maps
into the tangent spaces at `u (D.cylinderPoint i (s, t + 1))` and `u (D.cylinderPoint i (s, t))`,
which are the same point (`TrajectoryDomain.cylinderPoint_add_one`). -/
@[simp]
theorem cylinderPerturbation_add_one (e : α.E)
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking) (u : D.punctured → M)
    (i : Fin (D.length + 1)) (s t : ℝ) :
    α.cylinderPerturbation h m e φ u i (s, t + 1) = α.cylinderPerturbation h m e φ u i (s, t) := by
  rw [cylinderPerturbation_def, cylinderPerturbation_def, D.cylinderPoint_add_one i s t,
    TrajectoryDomain.segmentCylinderTerm_add_one]

variable (m) in
/-- **The perturbation term of a datum on a sphere.** On a component `v` of `D` that is not a
cylinder, at the point `z`: zero unless `v` lies in the segment, and otherwise the pullback of the
perturbation of `e` along `φ` at the point `z` of `v` as a component of the segment, a real linear
map from the tangent space at `z` to that of `M` at `u (D.spherePoint hv z)`. As for
`cylinderPerturbation`, the pullback is taken for the constant map with that value, which agrees
with the pullback for the map `u` on the normalization of the segment
(`spherePerturbation_of_mem`). -/
def spherePerturbation (e : α.E) (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking)
    (u : D.punctured → M) {v : D.V} (hv : v ∉ range D.cylinders) (z : OnePoint ℂ) :
    TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace I (u (D.spherePoint hv z)) :=
  D.segmentSphereTerm h
    (fun z' ↦ α.chart.pullback (α.perturbation e).val φ (fun _ ↦ u (D.spherePoint hv z)) z') v z

theorem spherePerturbation_def (e : α.E)
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking) (u : D.punctured → M)
    {v : D.V} (hv : v ∉ range D.cylinders) (z : OnePoint ℂ) :
    α.spherePerturbation h m e φ u hv z =
      D.segmentSphereTerm h
        (fun z' ↦ α.chart.pullback (α.perturbation e).val φ (fun _ ↦ u (D.spherePoint hv z)) z')
        v z :=
  (rfl)

/-- On a cylinder of the segment, the perturbation term is the pullback for the map `u` on the
normalization of the segment, with any value `c` at the points `0` and `∞` of its cylinders,
composed with the differential of the coordinates. -/
theorem cylinderPerturbation_apply_of_mem (e : α.E)
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking) (u : D.punctured → M) (c : M)
    {i : Fin (D.length + 1)} (hi : D.cylinders i ∈ D.segmentSet a b) (p v : ℝ × ℝ) :
    α.cylinderPerturbation h m e φ u i p v =
      α.chart.pullback (α.perturbation e).val φ (D.segmentMap a b h u c)
        ⟨(⟨D.cylinders i, hi⟩ : D.segmentSet a b),
          ((Complex.cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩
        (OnePoint.cylinderExpDeriv p v) := by
  rw [cylinderPerturbation_def, segmentCylinderTerm_of_mem _ hi,
    α.chart.pullback_eq_pullback_const _ _ (D.segmentMap a b h u c), segmentMap_cylinders,
    LinearMap.comp_apply, ContinuousLinearMap.coe_coe]

/-- On a component of the segment that is not a cylinder, the perturbation term is the pullback
for the map `u` on the normalization of the segment, with any value `c` at the points `0` and `∞`
of its cylinders. -/
theorem spherePerturbation_of_mem (e : α.E)
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking) (u : D.punctured → M) (c : M)
    {v : D.V} (hv : v ∉ range D.cylinders) (hvs : v ∈ D.segmentSet a b) (z : OnePoint ℂ) :
    α.spherePerturbation h m e φ u hv z =
      α.chart.pullback (α.perturbation e).val φ (D.segmentMap a b h u c)
        ⟨(⟨v, hvs⟩ : D.segmentSet a b), z⟩ := by
  rw [spherePerturbation_def, segmentSphereTerm_of_mem _ hvs,
    α.chart.pullback_eq_pullback_const _ _ (D.segmentMap a b h u c),
    segmentMap_of_notMem_range h u c (v := ⟨v, hvs⟩) hv]

/-- Off the segment, the perturbation term on a cylinder vanishes. -/
theorem cylinderPerturbation_of_notMem (e : α.E)
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking) (u : D.punctured → M)
    {i : Fin (D.length + 1)} (hi : D.cylinders i ∉ D.segmentSet a b) (p : ℝ × ℝ) :
    α.cylinderPerturbation h m e φ u i p = 0 := by
  rw [cylinderPerturbation_def, segmentCylinderTerm_of_notMem _ hi]

/-- Off the segment, the perturbation term on a sphere vanishes. -/
theorem spherePerturbation_of_notMem (e : α.E)
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking) (u : D.punctured → M)
    {v : D.V} (hv : v ∉ range D.cylinders) (hvs : v ∉ D.segmentSet a b) (z : OnePoint ℂ) :
    α.spherePerturbation h m e φ u hv z = 0 := by
  rw [spherePerturbation_def, segmentSphereTerm_of_notMem _ hvs]

/-- The perturbation term on a cylinder vanishes for the zero vector. -/
@[simp]
theorem cylinderPerturbation_zero (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking)
    (u : D.punctured → M) (i : Fin (D.length + 1)) (p : ℝ × ℝ) :
    α.cylinderPerturbation h m 0 φ u i p = 0 := by
  simp only [cylinderPerturbation_def, map_zero, ZeroMemClass.coe_zero, CurveChart.pullback_zero,
    TrajectoryDomain.segmentCylinderTerm_zero]

/-- The perturbation term on a sphere vanishes for the zero vector. -/
@[simp]
theorem spherePerturbation_zero (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking)
    (u : D.punctured → M) {v : D.V} (hv : v ∉ range D.cylinders) (z : OnePoint ℂ) :
    α.spherePerturbation h m 0 φ u hv z = 0 := by
  simp only [spherePerturbation_def, map_zero, ZeroMemClass.coe_zero, CurveChart.pullback_zero,
    TrajectoryDomain.segmentSphereTerm_zero]

/-- The perturbation term on a cylinder is additive in the vector. -/
theorem cylinderPerturbation_add (e e' : α.E)
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking) (u : D.punctured → M)
    (i : Fin (D.length + 1)) (p : ℝ × ℝ) :
    α.cylinderPerturbation h m (e + e') φ u i p =
      α.cylinderPerturbation h m e φ u i p + α.cylinderPerturbation h m e' φ u i p := by
  simp only [cylinderPerturbation_def, map_add, Submodule.coe_add, CurveChart.pullback_add]
  exact TrajectoryDomain.segmentCylinderTerm_add _ _ _ _

/-- The perturbation term on a cylinder is homogeneous in the vector. -/
theorem cylinderPerturbation_smul (c : ℝ) (e : α.E)
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking) (u : D.punctured → M)
    (i : Fin (D.length + 1)) (p : ℝ × ℝ) :
    α.cylinderPerturbation h m (c • e) φ u i p = c • α.cylinderPerturbation h m e φ u i p := by
  simp only [cylinderPerturbation_def, map_smul, Submodule.coe_smul, CurveChart.pullback_smul]
  exact TrajectoryDomain.segmentCylinderTerm_smul _ _ _ _

/-- The perturbation term on a sphere is additive in the vector. -/
theorem spherePerturbation_add (e e' : α.E)
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking) (u : D.punctured → M)
    {v : D.V} (hv : v ∉ range D.cylinders) (z : OnePoint ℂ) :
    α.spherePerturbation h m (e + e') φ u hv z =
      α.spherePerturbation h m e φ u hv z + α.spherePerturbation h m e' φ u hv z := by
  simp only [spherePerturbation_def, map_add, Submodule.coe_add, CurveChart.pullback_add]
  exact TrajectoryDomain.segmentSphereTerm_add _ _ _ _

/-- The perturbation term on a sphere is homogeneous in the vector. -/
theorem spherePerturbation_smul (c : ℝ) (e : α.E)
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking) (u : D.punctured → M)
    {v : D.V} (hv : v ∉ range D.cylinders) (z : OnePoint ℂ) :
    α.spherePerturbation h m (c • e) φ u hv z = c • α.spherePerturbation h m e φ u hv z := by
  simp only [spherePerturbation_def, map_smul, Submodule.coe_smul, CurveChart.pullback_smul]
  exact TrajectoryDomain.segmentSphereTerm_smul _ _ _ _

/-- The pullback along `φ` of the perturbation of a vector of the obstruction space, for the
constant map with value `y` and at a point `z` of the normalization of the segment, made
continuous and followed by a continuous linear map `T` out of the tangent space at `y`, as a
linear map of the vector, with values in the continuous linear maps on `ℂ`, the model of the
tangent spaces of the segment. It is the composite of `CurveChart.perturbationPullbackₗ` for
`α.perturbation`, `LinearMap.toContinuousLinearMap` and composition with `T`
(`compPullbackLinearMap_def`). -/
def compPullbackLinearMap {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking) {y : M}
    (T : TangentSpace I y →L[ℝ] G) (z : Σ _ : (D.segment a b h).V, OnePoint ℂ) :
    α.E →ₗ[ℝ] ℂ →L[ℝ] G :=
  (ContinuousLinearMap.compL ℝ ℂ F G T).toLinearMap ∘ₗ
    (LinearMap.toContinuousLinearMap : (ℂ →ₗ[ℝ] F) ≃ₗ[ℝ] (ℂ →L[ℝ] F)).toLinearMap ∘ₗ
    (α.chart.perturbationPullbackₗ α.perturbation φ (fun _ ↦ y) z : α.E →ₗ[ℝ] ℂ →ₗ[ℝ] F)

theorem compPullbackLinearMap_def {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking) {y : M}
    (T : TangentSpace I y →L[ℝ] G) (z : Σ _ : (D.segment a b h).V, OnePoint ℂ) :
    α.compPullbackLinearMap h φ T z =
      (ContinuousLinearMap.compL ℝ ℂ F G T).toLinearMap ∘ₗ
        (LinearMap.toContinuousLinearMap : (ℂ →ₗ[ℝ] F) ≃ₗ[ℝ] (ℂ →L[ℝ] F)).toLinearMap ∘ₗ
        (α.chart.perturbationPullbackₗ α.perturbation φ (fun _ ↦ y) z : α.E →ₗ[ℝ] ℂ →ₗ[ℝ] F) :=
  (rfl)

@[simp]
theorem compPullbackLinearMap_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking) {y : M}
    (T : TangentSpace I y →L[ℝ] G) (z : Σ _ : (D.segment a b h).V, OnePoint ℂ) (e : α.E) :
    α.compPullbackLinearMap h φ T z e = (T ∘L LinearMap.toContinuousLinearMap
      (α.chart.pullback (α.perturbation e).val φ (fun _ ↦ y) z) : ℂ →L[ℝ] G) := by
  rw [compPullbackLinearMap_def]
  -- `exact` sees through Mathlib's composites `compL` and `∘ₗ`, which `rw` and `simp` do not
  -- rewrite here: they are typed with `ℂ` and `F` in place of the tangent spaces.
  exact congrArg (fun A ↦ T ∘L LinearMap.toContinuousLinearMap A)
    (α.chart.perturbationPullbackₗ_apply α.perturbation φ _ z e)

/-- **The perturbation term on a cylinder is invariant under the group of the chart**: for `γ` in
the group of the chart and an isomorphism `ψ` from the segment, with any marking `m'`, to the
fibre over `γ • b₀` that acts as `φ` followed by `α.chart.fibreIso γ b₀`, the term of
`α.ρ (α.permEquiv γ) e` along `ψ` is the term of `e` along `φ`. -/
theorem cylinderPerturbation_eq_of_coe_eq_trans_fibreIso
    {m' : Marking (D.segment a b h).data (Fin 2 ⊕ Fin α.r)} (γ : α.chart.Γ) (e : α.E)
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking)
    {ψ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m' (α.chart.fibre (γ • b₀)).marking}
    (hψ : ⇑ψ = ⇑(φ.trans (α.chart.fibreIso γ b₀))) (u : D.punctured → M)
    (i : Fin (D.length + 1)) (p : ℝ × ℝ) :
    α.cylinderPerturbation h m' (α.ρ (α.permEquiv γ) e) ψ u i p =
      α.cylinderPerturbation h m e φ u i p := by
  rw [cylinderPerturbation_def, cylinderPerturbation_def, CurveChart.pullback_congr _ _ hψ]
  simp only [pullback_perturbation_trans_fibreIso]

/-- **The perturbation term on a sphere is invariant under the group of the chart**: for `γ` in
the group of the chart and an isomorphism `ψ` from the segment, with any marking `m'`, to the
fibre over `γ • b₀` that acts as `φ` followed by `α.chart.fibreIso γ b₀`, the term of
`α.ρ (α.permEquiv γ) e` along `ψ` is the term of `e` along `φ`. -/
theorem spherePerturbation_eq_of_coe_eq_trans_fibreIso
    {m' : Marking (D.segment a b h).data (Fin 2 ⊕ Fin α.r)} (γ : α.chart.Γ) (e : α.E)
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking)
    {ψ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m' (α.chart.fibre (γ • b₀)).marking}
    (hψ : ⇑ψ = ⇑(φ.trans (α.chart.fibreIso γ b₀))) (u : D.punctured → M) {v : D.V}
    (hv : v ∉ range D.cylinders) (z : OnePoint ℂ) :
    α.spherePerturbation h m' (α.ρ (α.permEquiv γ) e) ψ u hv z =
      α.spherePerturbation h m e φ u hv z := by
  rw [spherePerturbation_def, spherePerturbation_def, CurveChart.pullback_congr _ _ hψ]
  simp only [pullback_perturbation_trans_fibreIso]

variable (m) in
/-- The perturbation term of a datum on the cylinder `i`, at the point with coordinates `p`, as a
linear map of the vector of the obstruction space (`cylinderPerturbation_add`,
`cylinderPerturbation_smul`). -/
def cylinderPerturbationLinearMap
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking) (u : D.punctured → M)
    (i : Fin (D.length + 1)) (p : ℝ × ℝ) :
    α.E →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] TangentSpace I (u (D.cylinderPoint i p)) where
  toFun e := α.cylinderPerturbation h m e φ u i p
  map_add' e e' := α.cylinderPerturbation_add h e e' φ u i p
  map_smul' c e := α.cylinderPerturbation_smul h c e φ u i p

@[simp]
theorem cylinderPerturbationLinearMap_apply
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking) (u : D.punctured → M)
    (i : Fin (D.length + 1)) (p : ℝ × ℝ) (e : α.E) :
    α.cylinderPerturbationLinearMap h m φ u i p e = α.cylinderPerturbation h m e φ u i p :=
  (rfl)

/-- **The perturbation term on a cylinder vanishes along a filter of coordinates converging to
a node or a mark.** Let `l` be a filter on `ℝ` such that `Complex.cylinderExp (s, t)` tends to the
point `z₀` of the Riemann sphere along `l ×ˢ ⊤`, and suppose that the point `z₀` of the cylinder
`i`, when that cylinder lies in the segment, is outside the punctured domain of the segment. If
the marks `inl` of `m` are those of the segment, then for `s` eventually along `l` the term at
`(s, t)` vanishes for every `t`, every vector `e` and every map `u`: the pullback of each
perturbation vanishes near `z₀` (`eventually_pullback_eq_zero_of_notMem_punctured`), and the term
is linear in `e`, which ranges over a finite-dimensional space. -/
theorem eventually_cylinderPerturbation_eq_zero
    (hm : ∀ l, m.point (.inl l) = (D.segment a b h).marking.point l)
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking) (i : Fin (D.length + 1))
    {l : Filter ℝ} {z₀ : OnePoint ℂ}
    (hl : Filter.Tendsto (fun p : ℝ × ℝ ↦
      ((Complex.cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)) (l ×ˢ ⊤) (𝓝 z₀))
    (hz₀ : ∀ hi : D.cylinders i ∈ D.segmentSet a b,
      Quotient.mk _ (⟨⟨D.cylinders i, hi⟩, z₀⟩ : Σ _ : (D.segment a b h).V, OnePoint ℂ) ∉
        (D.segment a b h).punctured) :
    ∀ᶠ s in l, ∀ t (e : α.E) (u : D.punctured → M),
      α.cylinderPerturbation h m e φ u i (s, t) = 0 := by
  let B := Module.finBasis ℝ α.E
  filter_upwards [Filter.eventually_all.2 fun k ↦ eventually_segmentCylinderTerm_eq_zero
    (fun y z ↦ α.chart.pullback (α.perturbation (B k)).val φ (fun _ ↦ y) z) hl
    fun hi ↦ ((continuous_sigmaMk.tendsto _).eventually
      (α.eventually_pullback_eq_zero_of_notMem_punctured h hm (B k) φ (hz₀ hi))).mono
        fun _ hz _ ↦ hz _]
    with s hs t e u
  have hP : α.cylinderPerturbationLinearMap h m φ u i (s, t) = 0 := B.ext fun k ↦ by
    rw [cylinderPerturbationLinearMap_apply, cylinderPerturbation_def, LinearMap.zero_apply]
    exact hs k t _
  rw [← cylinderPerturbationLinearMap_apply, hP, LinearMap.zero_apply]

/-- **The perturbation term on a cylinder vanishes near the end `s → +∞`**, for every `t`, every
vector `e` and every map `u`, if the marks `inl` of `m` are those of the segment: the case of the
point `∞` of `eventually_cylinderPerturbation_eq_zero`, which lies outside the punctured domain
(`TrajectoryDomain.mk_cylinders_infty_notMem_punctured`). -/
theorem eventually_cylinderPerturbation_eq_zero_atTop
    (hm : ∀ l, m.point (.inl l) = (D.segment a b h).marking.point l)
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking) (i : Fin (D.length + 1)) :
    ∀ᶠ s in Filter.atTop, ∀ t (e : α.E) (u : D.punctured → M),
      α.cylinderPerturbation h m e φ u i (s, t) = 0 :=
  α.eventually_cylinderPerturbation_eq_zero h hm φ i
    (OnePoint.map_cylinderExp_atTop_prod_top.trans_le nhdsWithin_le_nhds) fun hi hp ↦
      D.mk_cylinders_infty_notMem_punctured i
        (by simpa only [segmentIncl_mk] using mk_segmentIncl_mem_punctured h hp)

/-- **The perturbation term on a cylinder vanishes near the end `s → -∞`**, for every `t`, every
vector `e` and every map `u`, if the marks `inl` of `m` are those of the segment: the case of the
point `0` of `eventually_cylinderPerturbation_eq_zero`, which lies outside the punctured domain
(`TrajectoryDomain.mk_cylinders_zero_notMem_punctured`). -/
theorem eventually_cylinderPerturbation_eq_zero_atBot
    (hm : ∀ l, m.point (.inl l) = (D.segment a b h).marking.point l)
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking) (i : Fin (D.length + 1)) :
    ∀ᶠ s in Filter.atBot, ∀ t (e : α.E) (u : D.punctured → M),
      α.cylinderPerturbation h m e φ u i (s, t) = 0 :=
  α.eventually_cylinderPerturbation_eq_zero h hm φ i
    (OnePoint.map_cylinderExp_atBot_prod_top.trans_le nhdsWithin_le_nhds) fun hi hp ↦
      D.mk_cylinders_zero_notMem_punctured i
        (by simpa only [segmentIncl_mk] using mk_segmentIncl_mem_punctured h hp)

variable (m) in
/-- The perturbation term of a datum on a component `v` of `D` that is not a cylinder, at the
point `z`, as a linear map of the vector of the obstruction space (`spherePerturbation_add`,
`spherePerturbation_smul`). -/
def spherePerturbationLinearMap
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking) (u : D.punctured → M)
    {v : D.V} (hv : v ∉ range D.cylinders) (z : OnePoint ℂ) :
    α.E →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace I (u (D.spherePoint hv z)) where
  toFun e := α.spherePerturbation h m e φ u hv z
  map_add' e e' := α.spherePerturbation_add h e e' φ u hv z
  map_smul' c e := α.spherePerturbation_smul h c e φ u hv z

@[simp]
theorem spherePerturbationLinearMap_apply
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking) (u : D.punctured → M)
    {v : D.V} (hv : v ∉ range D.cylinders) (z : OnePoint ℂ) (e : α.E) :
    α.spherePerturbationLinearMap h m φ u hv z e = α.spherePerturbation h m e φ u hv z :=
  (rfl)

variable (m) in
/-- The perturbation term of a datum on a component `v` of `D` that is not a cylinder, at the
point `z`, made continuous and followed by a continuous linear map `T` out of the tangent space
of `M` at `u (D.spherePoint hv z)`, as a linear map of the vector of the obstruction space, with
values in the continuous linear maps on `ℂ`, the model of the tangent spaces of the sphere. -/
def compSpherePerturbationLinearMap {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking) (u : D.punctured → M)
    {v : D.V} (hv : v ∉ range D.cylinders) (z : OnePoint ℂ)
    (T : TangentSpace I (u (D.spherePoint hv z)) →L[ℝ] G) : α.E →ₗ[ℝ] ℂ →L[ℝ] G :=
  (ContinuousLinearMap.compL ℝ ℂ F G T).toLinearMap ∘ₗ
    (LinearMap.toContinuousLinearMap : (ℂ →ₗ[ℝ] F) ≃ₗ[ℝ] (ℂ →L[ℝ] F)).toLinearMap ∘ₗ
    (α.spherePerturbationLinearMap h m φ u hv z : α.E →ₗ[ℝ] ℂ →ₗ[ℝ] F)

@[simp]
theorem compSpherePerturbationLinearMap_apply {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking)
    (u : D.punctured → M) {v : D.V} (hv : v ∉ range D.cylinders) (z : OnePoint ℂ)
    (T : TangentSpace I (u (D.spherePoint hv z)) →L[ℝ] G) (e : α.E) :
    α.compSpherePerturbationLinearMap h m φ u hv z T e =
      (T ∘L LinearMap.toContinuousLinearMap (α.spherePerturbation h m e φ u hv z) :
        ℂ →L[ℝ] G) :=
  (rfl)

/-- **The sum of the perturbation terms on a cylinder.** For finitely many data `α j`, each
attached to the segment between its punctures `a j < b j`, the sum of their terms on the cylinder
`i` is the sum over the `j` with `a j ≤ i < b j`. -/
theorem sum_cylinderPerturbation {κ : Type*} (s : Finset κ) (α : κ → ThickeningDatum ω k)
    {a b : κ → Fin (D.length + 2)} (h : ∀ j, a j < b j)
    (m : ∀ j, Marking (D.segment (a j) (b j) (h j)).data (Fin 2 ⊕ Fin (α j).r))
    (e : ∀ j, (α j).E) {b₀ : ∀ j, (α j).chart.B}
    (φ : ∀ j, AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) (m j) ((α j).chart.fibre (b₀ j)).marking)
    (u : D.punctured → M) (i : Fin (D.length + 1)) (p : ℝ × ℝ) :
    ∑ j ∈ s, (α j).cylinderPerturbation (h j) (m j) (e j) (φ j) u i p =
      ∑ j ∈ s with (a j : ℕ) ≤ i ∧ (i : ℕ) < b j,
        (α j).cylinderPerturbation (h j) (m j) (e j) (φ j) u i p := by
  rw [Finset.sum_filter_of_ne]
  intro j _ hj
  by_contra hi
  exact hj ((α j).cylinderPerturbation_of_notMem (h j) (e j) (φ j) u
    (fun hm ↦ hi (cylinders_mem_segmentSet_iff.mp hm)) p)

end ThickeningDatum

end Floer

end SymplecticGeometry

end
