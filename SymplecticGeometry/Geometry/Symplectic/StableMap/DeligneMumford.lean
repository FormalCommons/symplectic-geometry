/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.DomainCurve
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks

/-!
# Unfoldings of charts of stable curves, and the Deligne–Mumford hypothesis

A chart of stable curves (`SymplecticGeometry.CurveChart`) gives a family of curves over its base.
Pardon's definition of the regular locus of a thickened moduli space lets the auxiliary marks of
a curve move with the map, and the isomorphism to a fibre of the chart follow them
([Pardon2016], §9.1 and Definition 9.2.5). For this a chart must be universal at its fibres for
moving the auxiliary marks on a fixed curve: if the auxiliary marks of the fibre over `b` are moved
a little, the curve obtained is isomorphic to the fibre over a nearby point, by an isomorphism
that depends smoothly on the marks. This is the part of the universality of the Deligne–Mumford
family that moves marks and leaves the complex structure alone; the universal unfoldings of
[RobbinSalamon2006] also deform the complex structure.

A chart need not be universal in this sense: pulled back along a smooth homeomorphism of its base
whose inverse is not smooth, a chart is still a chart. So the data are given as structures and
asked of the charts by the Deligne–Mumford hypothesis.

## Main definitions

* `SymplecticGeometry.CurveChart.remark c b x hx`: the curve over `b` with its auxiliary marks
  moved to the tuple `x` (`TauCeti.NodalGluing.Marking.withAuxiliary`).
* `SymplecticGeometry.CurveChart.Unfolding c b`: an unfolding of a chart at `b`: an open set `U`
  of positions of the auxiliary marks of the curve over `b` around their present position, a
  smooth map `base` from `U` to the base of the chart, and for each `x ∈ U` an arrow `iso x` from
  the curve with its auxiliary marks moved to `x` to the curve over `base x`, which is the
  identity at the present position and depends smoothly on `x` off the flag points.
  `CurveChart.Unfolding.restrict` shrinks `U`.
* `SymplecticGeometry.CurveChart.HasUnfoldings c`: the chart has an unfolding at every point of
  its base; `CurveChart.HasUnfoldings.unfolding` chooses one.
* `SymplecticGeometry.StableMap.DeligneMumfordHypothesis g n`: the properties of the
  Deligne–Mumford spaces assumed here: charts with unfoldings cover the stable curves, the
  classifying maps of all charts are open, `curveModuli g n 0` is compact and Hausdorff,
  `curveModuli.forgetStabilize` is continuous, and two unfoldings of a chart at one point agree
  near the present position of the marks.

## Main results

* `SymplecticGeometry.CurveChart.Unfolding.base_center`: an unfolding at `b` sends the present
  position of the auxiliary marks to `b`.
* `SymplecticGeometry.StableMap.DeligneMumfordHypothesis.isOpenEmbedding_classifyQuotient`: under
  the Deligne–Mumford hypothesis, each chart induces a homeomorphism from the quotient of its base
  onto an open set of stable curves.
* `SymplecticGeometry.StableMap.DeligneMumfordHypothesis.finite_auxiliaryAut`,
  `SymplecticGeometry.StableMap.DeligneMumfordHypothesis.finite_ordered`: under the
  Deligne–Mumford hypothesis, a stable curve has finitely many automorphisms.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], §9.1, Definition 9.2.1 and
  Definition 9.2.5.
* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], §§5–6.
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.NodalGluing
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

namespace CurveChart

variable {g n r : ℕ} (c : CurveChart g n r)

/-- **The curve over `b` with its auxiliary marks moved** to a position `x` of the auxiliary marks
of `c.fibre b`: the nodal curve of `c.fibre b`, with its distinguished marks, and with the
auxiliary mark `j` at `x j`. -/
@[expose]
def remark (b : c.B) (x : Fin r → Σ i, (c.fibre b).X i)
    (hx : x ∈ (c.fibre b).marking.auxiliaryPositions) :
    AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin r) where
  ι := (c.fibre b).ι
  Flag := (c.fibre b).Flag
  X := (c.fibre b).X
  data := (c.fibre b).data
  marking := (c.fibre b).marking.withAuxiliary x hx

/-- The marks of the remarked curve are those of `Marking.withAuxiliary`. -/
@[simp]
theorem remark_marking (b : c.B) (x : Fin r → Σ i, (c.fibre b).X i)
    (hx : x ∈ (c.fibre b).marking.auxiliaryPositions) :
    (c.remark b x hx).marking = (c.fibre b).marking.withAuxiliary x hx :=
  (rfl)

/-- **An unfolding of a chart of stable curves at a point `b` of its base**, for moving the
auxiliary marks of the curve over `b` ([Pardon2016], §9.1).

* `U` is an open set of tuples of points of the normalization of `c.fibre b`, around the present
  position `(c.fibre b).marking.point ∘ Sum.inr` of its auxiliary marks, of positions of the
  auxiliary marks: pairwise distinct points off the flag points and the distinguished marks.
* `base` is a smooth map from `U` to the base of the chart.
* For each `x ∈ U`, `iso x` is an arrow, which may permute the auxiliary marks, from the curve
  over `b` with its auxiliary marks moved to `x` to the curve over `base x`.
* At the present position, `iso` is the identity, read in the total space of the family through
  `c.fibreHomeomorph`; hence `base` sends it to `b` (`Unfolding.base_center`).
* Off the flag points, the point `iso x z` of the normalization of the curve over `base x`, lifted
  to the smooth locus by `c.normalizationLift`, depends smoothly on `(x, z)`.

Pardon's charts are orbifold charts of the Deligne–Mumford space with the universal curve, which
have unfoldings at every point by the universality of that family; a chart in the sense of
`CurveChart` need not have any. -/
structure Unfolding (b : c.B) where
  /-- The open set of positions of the auxiliary marks. -/
  U : TopologicalSpace.Opens (Fin r → Σ i, (c.fibre b).X i)
  /-- The tuples of `U` are positions of the auxiliary marks. -/
  subset_auxiliaryPositions : (U : Set (Fin r → Σ i, (c.fibre b).X i)) ⊆
    (c.fibre b).marking.auxiliaryPositions
  /-- The present position of the auxiliary marks is in `U`. -/
  center_mem : (c.fibre b).marking.point ∘ Sum.inr ∈ U
  /-- The point of the base over which the remarked curve lies. -/
  base : U → c.B
  /-- The map `base` is smooth. -/
  contMDiff_base :
    ContMDiff (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ)) 𝓘(ℝ, CurveChartModel g n r) ∞ base
  /-- The arrow from the remarked curve to the curve over `base x`. -/
  iso : ∀ x : U, c.remark b x (subset_auxiliaryPositions x.property) ⟶ c.fibre (base x)
  /-- At the present position of the auxiliary marks, `iso` is the identity, read in the total
  space of the family. -/
  fibreHomeomorph_iso_center : ∀ z,
    (c.fibreHomeomorph (base ⟨_, center_mem⟩)
        (Quotient.mk _ ((iso ⟨_, center_mem⟩).toIso z)) : c.X) =
      c.fibreHomeomorph b (Quotient.mk _ z)
  /-- Off the flag points, the lift of `iso x z` to the smooth locus depends smoothly on
  `(x, z)`. -/
  contMDiffOn_normalizationLift_iso :
    ContMDiffOn ((ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) ∞
      (fun p : U × (Σ i, (c.fibre b).X i) ↦ c.normalizationLift (base p.1) ((iso p.1).toIso p.2))
      (Set.univ ×ˢ (flagPointSet (c.fibre b).data)ᶜ)

namespace Unfolding

variable {c} {b : c.B} (w : c.Unfolding b)

/-- **An unfolding at `b` sends the present position of the auxiliary marks to `b`.** -/
@[simp]
theorem base_center : w.base ⟨_, w.center_mem⟩ = b := by
  obtain ⟨y, hy⟩ := c.family.nonempty_fibre b
  obtain ⟨z, -⟩ := Quotient.exists_rep ((c.fibreHomeomorph b).symm ⟨y, hy⟩)
  have h₁ := c.family.mem_fibre_iff.mp (c.fibreHomeomorph (w.base ⟨_, w.center_mem⟩)
    (Quotient.mk _ ((w.iso ⟨_, w.center_mem⟩).toIso z))).property
  have h₂ := c.family.mem_fibre_iff.mp (c.fibreHomeomorph b (Quotient.mk _ z)).property
  exact h₁.symm.trans ((congrArg c.family.proj (w.fibreHomeomorph_iso_center z)).trans h₂)

/-- **An unfolding with a smaller open set**: the unfolding `w` restricted to `w.U ⊓ V`, for an
open set `V` containing the present position of the auxiliary marks. -/
@[expose]
def restrict (V : TopologicalSpace.Opens (Fin r → Σ i, (c.fibre b).X i))
    (hV : (c.fibre b).marking.point ∘ Sum.inr ∈ V) : c.Unfolding b where
  U := w.U ⊓ V
  subset_auxiliaryPositions _ hx := w.subset_auxiliaryPositions hx.1
  center_mem := ⟨w.center_mem, hV⟩
  base := w.base ∘ TopologicalSpace.Opens.inclusion inf_le_left
  contMDiff_base := w.contMDiff_base.comp (contMDiff_inclusion inf_le_left)
  iso x := w.iso (TopologicalSpace.Opens.inclusion inf_le_left x)
  fibreHomeomorph_iso_center := w.fibreHomeomorph_iso_center
  contMDiffOn_normalizationLift_iso :=
    w.contMDiffOn_normalizationLift_iso.comp
      ((contMDiff_inclusion inf_le_left).prodMap contMDiff_id).contMDiffOn
      fun _ hp ↦ ⟨trivial, hp.2⟩

variable (V : TopologicalSpace.Opens (Fin r → Σ i, (c.fibre b).X i))
  (hV : (c.fibre b).marking.point ∘ Sum.inr ∈ V)

/-- The open set of the restricted unfolding is `w.U ⊓ V`. -/
@[simp]
theorem restrict_U : (w.restrict V hV).U = w.U ⊓ V :=
  (rfl)

/-- The restricted unfolding has the base map of `w`. -/
@[simp]
theorem restrict_base (x : (w.restrict V hV).U) :
    (w.restrict V hV).base x = w.base (TopologicalSpace.Opens.inclusion inf_le_left x) :=
  (rfl)

/-- The restricted unfolding has the arrows of `w`. -/
@[simp]
theorem restrict_iso (x : (w.restrict V hV).U) :
    (w.restrict V hV).iso x = w.iso (TopologicalSpace.Opens.inclusion inf_le_left x) :=
  (rfl)

end Unfolding

/-- **A chart has unfoldings** when it has an unfolding at every point of its base. -/
def HasUnfoldings : Prop :=
  ∀ b, Nonempty (c.Unfolding b)

/-- A chart has unfoldings exactly when there is an unfolding at each point of its base. -/
theorem hasUnfoldings_def : c.HasUnfoldings ↔ ∀ b, Nonempty (c.Unfolding b) :=
  Iff.rfl

/-- A chosen unfolding at `b` of a chart that has unfoldings. -/
def HasUnfoldings.unfolding {c : CurveChart g n r} (h : c.HasUnfoldings) (b : c.B) :
    c.Unfolding b :=
  (h b).some

end CurveChart

/-- **The Deligne–Mumford hypothesis** for stable curves of genus `g` with `n` marks: properties
of the Deligne–Mumford spaces that are assumed of the charts of stable curves here, since proving
them needs the deformation theory of nodal curves ([Pardon2016], Definition 9.2.1, item 4, and
§9.1).

* For every `r`, every stable curve with `r` auxiliary marks is the class of a point of the base
  of some chart that has unfoldings (`CurveChart.HasUnfoldings`). There are no such curves unless
  `2g + n + r > 2` (`IsStableDomainCurve.two_lt_two_mul_add_add`), so this bound need not be
  assumed.
* The classifying map of every chart is open. With its continuity and
  `CurveChart.classify_eq_iff`, this makes it induce a homeomorphism from the quotient of the
  base by the group of the chart onto its range, an open set
  (`DeligneMumfordHypothesis.isOpenEmbedding_classifyQuotient`).
* The stable curves without auxiliary marks form a compact Hausdorff space.
* For every `r`, when `2g + n > 2`, forgetting the auxiliary marks and stabilizing,
  `curveModuli.forgetStabilize : curveModuli g n r → curveModuli g n 0`, is continuous.
* Two unfoldings of any chart at one point agree near the present position of the auxiliary
  marks.

The topology and the open-map clause concern all charts. They can hold because a chart's family
has the local model of a smoothed node at each node (`NodalCurveFamily.exists_nodeChart`):
without it, collapsing two disjoint compact sets of one fibre of a chart would give a second chart
whose classifying map differs from the first at one point only, which the Hausdorff clause
forbids. -/
structure StableMap.DeligneMumfordHypothesis (g n : ℕ) : Prop where
  /-- Every stable curve with `r` auxiliary marks lies in the range of the classifying map of
  some chart that has unfoldings. -/
  exists_hasUnfoldings_classify_eq : ∀ r (x : curveModuli g n r),
    ∃ c : CurveChart g n r, c.HasUnfoldings ∧ ∃ b : c.B, c.classify b = x
  /-- The classifying map of every chart is an open map. -/
  isOpenMap_classify : ∀ {r} (c : CurveChart g n r), IsOpenMap c.classify
  /-- The stable curves without auxiliary marks form a compact space. -/
  compactSpace : CompactSpace (curveModuli g n 0)
  /-- The stable curves without auxiliary marks form a Hausdorff space. -/
  t2Space : T2Space (curveModuli g n 0)
  /-- For every `r`, when `2g + n > 2`, forgetting the auxiliary marks and stabilizing is
  continuous. -/
  continuous_forgetStabilize : ∀ r (hr : 2 < 2 * g + n),
    Continuous (curveModuli.forgetStabilize (r := r) hr)
  /-- **Two unfoldings of a chart at one point agree near the present position of the auxiliary
  marks**: for positions `x` near it, they have the same base point, and the same arrow to the
  curve over it, read in the total space of the family.

  The reason to expect it: at a tuple `x` in both open sets, the second arrow after the inverse
  of the first is an isomorphism between the curves over the two base points, so these lie in one
  orbit of the group of the chart (`CurveChart.isIsomorphic_fibre_iff`), and up to an element of
  the stabilizer (`CurveChart.bijective_fibreIso`) the isomorphism is the action of one element
  `γ` of the group. At the present position both arrows are the identity, and an element other
  than the identity moves some point of the fibre over `b`. Since the lifts of both arrows depend
  continuously on `x` (`Unfolding.contMDiffOn_normalizationLift_iso`), the total space is
  Hausdorff and the group is finite, only `γ = 1` remains near the present position. This clause
  states the conclusion as an assumption. -/
  unfolding_eventuallyEq : ∀ {r} (c : CurveChart g n r) {b : c.B} (w w' : c.Unfolding b),
    ∀ᶠ x in 𝓝 ((c.fibre b).marking.point ∘ Sum.inr), ∃ (hx : x ∈ w.U) (hx' : x ∈ w'.U),
      w.base ⟨x, hx⟩ = w'.base ⟨x, hx'⟩ ∧ ∀ z,
        (c.fibreHomeomorph (w.base ⟨x, hx⟩) (Quotient.mk _ ((w.iso ⟨x, hx⟩).toIso z)) : c.X) =
          c.fibreHomeomorph (w'.base ⟨x, hx'⟩) (Quotient.mk _ ((w'.iso ⟨x, hx'⟩).toIso z))

namespace StableMap.DeligneMumfordHypothesis

variable {g n r : ℕ} (h : DeligneMumfordHypothesis g n) (c : CurveChart g n r)
include h

/-- Under the Deligne–Mumford hypothesis, the map induced by `classify` on the quotient of the
base of a chart by its group is an open map. -/
theorem isOpenMap_classifyQuotient : IsOpenMap c.classifyQuotient :=
  .of_comp (f := Quotient.mk'') continuous_quotient_mk' Quotient.mk''_surjective
    (by rw [c.classifyQuotient_comp_mk]; exact h.isOpenMap_classify c)

/-- Under the Deligne–Mumford hypothesis, the map induced by `classify` on the quotient of the
base of a chart by its group is an open embedding: a homeomorphism onto its range, which is
open. -/
theorem isOpenEmbedding_classifyQuotient : Topology.IsOpenEmbedding c.classifyQuotient :=
  .of_continuous_injective_isOpenMap c.continuous_classifyQuotient c.injective_classifyQuotient
    (h.isOpenMap_classifyQuotient c)

/-- Under the Deligne–Mumford hypothesis, the range of the classifying map of a chart is open. -/
theorem isOpen_range_classify : IsOpen (Set.range c.classify) :=
  (h.isOpenMap_classify c).isOpen_range

/-- **Under the Deligne–Mumford hypothesis, a stable domain curve has finitely many
automorphisms**: it is isomorphic to the curve over a point of the base of some chart, given by
the covering clause `exists_hasUnfoldings_classify_eq`, whose automorphisms are the stabilizer of
that point in the finite group of the chart (`CurveChart.bijective_stabilizerToAut`). -/
theorem finite_auxiliaryAut {C : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin r)}
    (hC : IsStableDomainCurve g C) :
    Finite (AuxiliaryAut 𝓘(ℂ) ∞ C.marking) := by
  obtain ⟨c, -, b, hb⟩ := h.exists_hasUnfoldings_classify_eq r (curveModuli.mk C hC)
  rw [CurveChart.classify_def, curveModuli.mk_eq_mk_iff] at hb
  obtain ⟨α⟩ := hb
  exact c.finite_auxiliaryAut_of_auxiliaryIso α.inv

/-- Under the Deligne–Mumford hypothesis, a stable domain curve has finitely many automorphisms
fixing every mark. -/
theorem finite_ordered {C : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin r)}
    (hC : IsStableDomainCurve g C) :
    Finite (AuxiliaryAut.ordered 𝓘(ℂ) ∞ C.marking) :=
  have := h.finite_auxiliaryAut hC
  inferInstance

end StableMap.DeligneMumfordHypothesis

end SymplecticGeometry

end
