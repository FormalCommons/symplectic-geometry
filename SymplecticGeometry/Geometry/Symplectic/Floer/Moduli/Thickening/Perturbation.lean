/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Datum
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Segment
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Coordinates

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

* `SymplecticGeometry.Floer.TrajectoryDomain.segmentMap`: the map `u` read on the normalization
  of the segment, through `SymplecticGeometry.Floer.TrajectoryDomain.segmentIncl`, with a given
  value `c` at the points outside the punctured domain of `D`.
* `SymplecticGeometry.Floer.ThickeningDatum.pullback_segmentMap_eq`: the pullback
  `α.chart.pullback (α.perturbation e) φ (D.segmentMap a b h u c)` does not depend on `c`, if the
  marks `inl` of `m` are those of the segment. The points outside the punctured domain are nodes
  or marks of the segment, near which the perturbation vanishes
  (`SymplecticGeometry.CurveChart.pullback_eq_zero_of_mem_relativeFormsVanishingNear`); at the
  other points the pullback depends on the map only through its value there
  (`SymplecticGeometry.CurveChart.pullback_eq_pullback_const`).
* `SymplecticGeometry.Floer.ThickeningDatum.cylinderPerturbation`: the term on the cylinder `i`
  of `D`, at the point with coordinates `(s, t)`: zero unless `a ≤ i < b`, and otherwise the
  pullback at the point `Complex.cylinderExp (s, t)` of the cylinder `i - a` of the segment
  (`SymplecticGeometry.Floer.TrajectoryDomain.cylinders_segment_sub`), composed with the
  differential of these coordinates, a real linear map from `ℝ × ℝ` to the tangent space of `M`
  at `u (D.cylinderPoint i (s, t))`.
* `SymplecticGeometry.Floer.ThickeningDatum.spherePerturbation`: the term on a component `v` of
  `D` that is not a cylinder: zero unless `v` lies in the segment, and otherwise the pullback at
  the same point of the segment.

Each term agrees with the pullback along `segmentMap`
(`SymplecticGeometry.Floer.ThickeningDatum.cylinderPerturbation_apply_of_mem`,
`SymplecticGeometry.Floer.ThickeningDatum.spherePerturbation_of_mem`), vanishes off the segment
and for `e = 0`, and a sum of terms over finitely many data is the sum over those whose segment
contains the cylinder (`SymplecticGeometry.Floer.ThickeningDatum.sum_cylinderPerturbation`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 10.3.2.
-/

public noncomputable section

open Set TauCeti TauCeti.NodalGluing
open scoped Manifold

namespace SymplecticGeometry

/-! ### Pullbacks at the nodes and the marks -/

namespace CurveChart

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M] {g n r : ℕ}
  (c : CurveChart g n r) {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, ChartedSpace ℂ (X i)] {d : FlagPairData ι Flag X}

variable {c} in
/-- **The pullback vanishes where the form vanishes nearby.** If `η` vanishes near a set `S` of
the total space of the chart, then its pullback along `φ` vanishes, for every map `u`, at every
point that `φ` followed by the identification of the fibre over `b` with the fibre of the family
sends into `S`. -/
theorem pullback_eq_zero_of_mem_relativeFormsVanishingNear {S : Set c.X}
    {η : c.family.RelativeForms I M} (hη : η ∈ c.family.relativeFormsVanishingNear I M S)
    {m : Marking d (Fin n ⊕ Fin r)} {b : c.B} (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (c.fibre b).marking)
    {z : Σ i, X i} (hz : (c.fibreHomeomorph b (Quotient.mk _ (φ z)) : c.X) ∈ S)
    (u : (Σ i, X i) → M) : c.pullback η φ u z = 0 :=
  (eventually_pullback_eq_zero ((NodalCurveFamily.mem_relativeFormsVanishingNear_iff.mp
    hη).filter_mono (nhds_le_nhdsSet hz))).self_of_nhds u

end CurveChart

namespace Floer

/-! ### The map on the normalization of a segment -/

namespace TrajectoryDomain

variable {D : TrajectoryDomain} {a b : Fin (D.length + 2)}

variable {M : Type*}

variable (D a b) in
open scoped Classical in
/-- **The map `u` on the normalization of the segment** between `a` and `b`: at a point whose
image under `segmentIncl` lies in the punctured domain of `D`, the value of `u` there, and `c`
at the other points, which are the points `0` and `∞` of the cylinders of the segment. -/
def segmentMap (h : a < b) (u : D.punctured → M) (c : M) :
    (Σ _ : (D.segment a b h).V, OnePoint ℂ) → M := fun z ↦
  if hz : Quotient.mk _ (D.segmentIncl a b h z) ∈ D.punctured then u ⟨_, hz⟩ else c

/-- At a point whose image under `segmentIncl` lies in the punctured domain, the map on the
normalization of the segment takes the value of `u` there. -/
theorem segmentMap_of_mem (h : a < b) (u : D.punctured → M) (c : M)
    {z : Σ _ : (D.segment a b h).V, OnePoint ℂ}
    (hz : Quotient.mk _ (D.segmentIncl a b h z) ∈ D.punctured) :
    D.segmentMap a b h u c z = u ⟨_, hz⟩ := by
  simp [segmentMap, hz]

/-- At a point whose image under `segmentIncl` lies outside the punctured domain, the map on the
normalization of the segment takes the value `c`. -/
theorem segmentMap_of_notMem (h : a < b) (u : D.punctured → M) (c : M)
    {z : Σ _ : (D.segment a b h).V, OnePoint ℂ}
    (hz : Quotient.mk _ (D.segmentIncl a b h z) ∉ D.punctured) :
    D.segmentMap a b h u c z = c := by
  simp [segmentMap, hz]

/-- At a point whose image under `segmentIncl` is the point `p` of the punctured domain of `D`,
the map on the normalization of the segment takes the value `u p`. -/
theorem segmentMap_eq_of_mk_eq (h : a < b) (u : D.punctured → M) (c : M)
    {z : Σ _ : (D.segment a b h).V, OnePoint ℂ} {p : D.punctured}
    (hp : Quotient.mk _ (D.segmentIncl a b h z) = (p : GluedCurve D.data)) :
    D.segmentMap a b h u c z = u p := by
  rw [segmentMap_of_mem h u c (hp ▸ p.property)]
  exact congrArg u (Subtype.ext hp)

/-- On the cylinder `i` of `D`, for `a ≤ i < b`, the map on the normalization of the segment at
the point `Complex.cylinderExp (s, t)` is `u` at the point with coordinates `(s, t)`. -/
theorem segmentMap_cylinders (h : a < b) (u : D.punctured → M) (c : M) {i : Fin (D.length + 1)}
    (hi : D.cylinders i ∈ D.segmentSet a b) (p : ℝ × ℝ) :
    D.segmentMap a b h u c ⟨⟨D.cylinders i, hi⟩,
        ((Complex.cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩ =
      u (D.cylinderPoint i p) :=
  segmentMap_eq_of_mk_eq h u c (by rw [segmentIncl_mk, coe_cylinderPoint])

/-- On a component `v` of the segment that is not a cylinder, the map on the normalization of the
segment at `z` is `u` at the point `z` of `v`. -/
theorem segmentMap_of_notMem_range (h : a < b) (u : D.punctured → M) (c : M)
    {v : D.segmentSet a b} (hv : v.val ∉ range D.cylinders) (z : OnePoint ℂ) :
    D.segmentMap a b h u c ⟨v, z⟩ = u (D.spherePoint hv z) :=
  segmentMap_eq_of_mk_eq h u c (by rw [segmentIncl_mk, coe_spherePoint])

end TrajectoryDomain

/-! ### The perturbation terms of a datum -/

namespace ThickeningDatum

open TrajectoryDomain

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {I : ModelWithCorners ℝ F F}
  {M : Type} [TopologicalSpace M] [ChartedSpace F M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : TauCeti.SmoothTwoForm I M} {k : ℕ} (α : ThickeningDatum ω k)
  {D : TrajectoryDomain} {a b : Fin (D.length + 2)} (h : a < b)
  {m : Marking (D.segment a b h).data (Fin 2 ⊕ Fin α.r)} {b₀ : α.chart.B}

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
  have h0 : ∀ u', α.chart.pullback (α.perturbation e).val φ u' z = 0 := by
    refine α.chart.pullback_eq_zero_of_mem_relativeFormsVanishingNear
      (α.perturbation_mem_relativeFormsVanishingNear e) φ ?_
    obtain hn | ⟨l, hl⟩ :=
      (D.segment a b h).mem_nodeSet_or_eq_mk_marking_point_of_notMem_punctured hz'
    · refine Or.inl ((α.chart.fibreHomeomorph_mem_nodes_iff b₀ _).2 ?_)
      rw [← AuxiliaryIso.coe_toIso, ← Iso.gluedCurveHomeomorph_mk,
        Iso.gluedCurveHomeomorph_mem_nodeSet_iff]
      exact hn
    · refine Or.inr ?_
      rw [(Marking.mk_eq_mk_point_iff _ _ _).1 hl, ← hm, AuxiliaryIso.apply_inl,
        ← α.chart.incl_markSection]
      exact α.chart.incl_markSection_mem_markSet _ _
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
  if hi : D.cylinders i ∈ D.segmentSet a b then
    α.chart.pullback (α.perturbation e).val φ (fun _ ↦ u (D.cylinderPoint i p))
        ⟨(⟨D.cylinders i, hi⟩ : D.segmentSet a b),
          ((Complex.cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩ ∘ₗ
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
        (fun q : ℝ × ℝ ↦ ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) :
          OnePoint ℂ)) p).toLinearMap
  else 0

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
  if hvs : v ∈ D.segmentSet a b then
    α.chart.pullback (α.perturbation e).val φ (fun _ ↦ u (D.spherePoint hv z))
      ⟨(⟨v, hvs⟩ : D.segmentSet a b), z⟩
  else 0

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
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
          (fun q : ℝ × ℝ ↦ ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) :
            OnePoint ℂ)) p v) := by
  simp only [cylinderPerturbation, hi, ↓reduceDIte]
  rw [α.chart.pullback_eq_pullback_const _ _ (D.segmentMap a b h u c), segmentMap_cylinders]
  -- The codomains of the two sides are tangent spaces of `M` at points that agree only by
  -- `segmentMap_cylinders`; both are `F`, so `exact` closes what `rw` cannot.
  exact LinearMap.comp_apply _ _ v

/-- On a component of the segment that is not a cylinder, the perturbation term is the pullback
for the map `u` on the normalization of the segment, with any value `c` at the points `0` and `∞`
of its cylinders. -/
theorem spherePerturbation_of_mem (e : α.E)
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking) (u : D.punctured → M) (c : M)
    {v : D.V} (hv : v ∉ range D.cylinders) (hvs : v ∈ D.segmentSet a b) (z : OnePoint ℂ) :
    α.spherePerturbation h m e φ u hv z =
      α.chart.pullback (α.perturbation e).val φ (D.segmentMap a b h u c)
        ⟨(⟨v, hvs⟩ : D.segmentSet a b), z⟩ := by
  simp only [spherePerturbation, hvs, ↓reduceDIte]
  rw [α.chart.pullback_eq_pullback_const _ _
    (D.segmentMap a b h u c), segmentMap_of_notMem_range h u c (v := ⟨v, hvs⟩) hv]

/-- Off the segment, the perturbation term on a cylinder vanishes. -/
theorem cylinderPerturbation_of_notMem (e : α.E)
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking) (u : D.punctured → M)
    {i : Fin (D.length + 1)} (hi : D.cylinders i ∉ D.segmentSet a b) (p : ℝ × ℝ) :
    α.cylinderPerturbation h m e φ u i p = 0 := by
  simp [cylinderPerturbation, hi]

/-- Off the segment, the perturbation term on a sphere vanishes. -/
theorem spherePerturbation_of_notMem (e : α.E)
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking) (u : D.punctured → M)
    {v : D.V} (hv : v ∉ range D.cylinders) (hvs : v ∉ D.segmentSet a b) (z : OnePoint ℂ) :
    α.spherePerturbation h m e φ u hv z = 0 := by
  simp [spherePerturbation, hvs]

/-- The perturbation term on a cylinder vanishes for the zero vector. -/
@[simp]
theorem cylinderPerturbation_zero (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking)
    (u : D.punctured → M) (i : Fin (D.length + 1)) (p : ℝ × ℝ) :
    α.cylinderPerturbation h m 0 φ u i p = 0 := by
  rw [cylinderPerturbation]
  split_ifs
  · rw [map_zero, ZeroMemClass.coe_zero, CurveChart.pullback_zero]
    exact LinearMap.zero_comp _
  · rfl

/-- The perturbation term on a sphere vanishes for the zero vector. -/
@[simp]
theorem spherePerturbation_zero (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking)
    (u : D.punctured → M) {v : D.V} (hv : v ∉ range D.cylinders) (z : OnePoint ℂ) :
    α.spherePerturbation h m 0 φ u hv z = 0 := by
  rw [spherePerturbation]
  split_ifs
  · rw [map_zero, ZeroMemClass.coe_zero, CurveChart.pullback_zero]
  · rfl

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
