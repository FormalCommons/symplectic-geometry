/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.DomainCurve
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv
import SymplecticGeometry.Geometry.Symplectic.StableMap.FibreIso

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
asked of the charts by the Deligne–Mumford hypothesis. Two unfoldings at one point agree near
the present position of the marks on every chart (`CurveChart.unfolding_eventuallyEq`), so this
need not be asked.

## Main definitions

* `SymplecticGeometry.CurveChart.Unfolding c b`: an unfolding of a chart at `b`: an open set `U`
  of positions of the auxiliary marks of the curve over `b` around their present position, a
  smooth map `base` from `U` to the base of the chart, and for each `x ∈ U` an arrow `iso x` from
  the curve with its auxiliary marks moved to `x` to the curve over `base x`, which is the
  identity at the present position and depends smoothly on `x` off the flag points, and whose
  image of a point in the total space depends continuously on `x` and the point.
  `CurveChart.Unfolding.restrict` shrinks `U`.
* `SymplecticGeometry.CurveChart.Unfolding.fibreMap w`: the continuous map of an unfolding `w`,
  which takes a position `x` of the auxiliary marks and a point `z` of the curve to the image of
  `iso x z` in the total space of the family.
* `SymplecticGeometry.CurveChart.Unfolding.smul`: an unfolding at `b` moved to an unfolding at
  `γ • b` by an element `γ` of the group of the chart. The arrow `c.fibreIso γ b` carries the
  open set, each tuple being moved pointwise and reordered as the arrow permutes the auxiliary
  marks (`TauCeti.NodalGluing.AuxiliaryIso.mapPosition`); the arrows of the new unfolding are
  those of the old one conjugated by it (`CurveChart.Unfolding.smul_base`,
  `CurveChart.Unfolding.smul_iso`).
* `SymplecticGeometry.CurveChart.HasUnfoldings c`: the chart has an unfolding at every point of
  its base; `CurveChart.HasUnfoldings.unfolding` chooses one.
* `SymplecticGeometry.StableMap.unfoldableCharts 𝒰 r`: the charts with `r` auxiliary marks of a
  family `𝒰` of charts that have unfoldings.
* `SymplecticGeometry.StableMap.IsUnfoldingCover 𝒰`: every stable curve, with any number `r` of
  auxiliary marks, is the class of a point of the base of a chart of `unfoldableCharts 𝒰 r`.
* `SymplecticGeometry.StableMap.DeligneMumfordHypothesis g n`: the properties of the
  Deligne–Mumford spaces assumed here: the family of all charts covers the stable curves by charts
  with unfoldings (`DeligneMumfordHypothesis.isUnfoldingCover_univ`), the classifying maps of all
  charts are open, `curveModuli g n 0` is compact and Hausdorff,
  and `curveModuli.forgetStabilize` is continuous.

## Main results

* `SymplecticGeometry.CurveChart.Unfolding.base_center`: an unfolding at `b` sends the present
  position of the auxiliary marks to `b`.
* `SymplecticGeometry.CurveChart.Unfolding.contMDiffAt_normalizationLift`: if the chart has an
  unfolding at `b`, the lift `CurveChart.normalizationLift b` of the normalization of the curve
  over `b` to the smooth locus is smooth off the flag points: near such a point it is the lift
  along the unfolding at the present position of the marks
  (`CurveChart.Unfolding.normalizationLift_iso_center`).
* `SymplecticGeometry.CurveChart.unfolding_eventuallyEq`: two unfoldings of any chart at one
  point have the same base point and the same arrow near the present position of the auxiliary
  marks. Uniqueness is not assumed: it follows from the finiteness of the group, the Hausdorff
  total space, and the stabilizers being the automorphism groups of the fibres, through
  `SymplecticGeometry.CurveChart.exists_smul_fibreHomeomorph_eq` and
  `SymplecticGeometry.CurveChart.exists_smul_ne_of_ne_one`.
* `SymplecticGeometry.StableMap.IsUnfoldingCover.exists_auxiliaryIso`: a stable domain curve is
  isomorphic to the curve over a point of the base of a chart of a cover by charts with
  unfoldings.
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
* The image of `iso x z` in the total space of the family depends continuously on `(x, z)`,
  flag points included, where the lift to the smooth locus is not defined. The other fields do
  not give this near a flag point: they leave open that the image of `z` reaches the node more
  slowly for some `x` than for others.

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
  /-- The point of the base over which the curve with its auxiliary marks moved lies. -/
  base : U → c.B
  /-- The map `base` is smooth. -/
  contMDiff_base :
    ContMDiff (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ)) 𝓘(ℝ, CurveChartModel g n r) ∞ base
  /-- The arrow from the curve with its auxiliary marks moved to `x` to the curve over
  `base x`. -/
  iso : ∀ x : U,
    (c.fibre b).withAuxiliary x (subset_auxiliaryPositions x.property) ⟶ c.fibre (base x)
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
  /-- The image of `iso x z` in the total space of the family depends continuously on `(x, z)`,
  flag points included. -/
  continuous_fibreHomeomorph_iso :
    Continuous fun p : U × (Σ i, (c.fibre b).X i) ↦
      (c.fibreHomeomorph (base p.1) (Quotient.mk _ ((iso p.1).toIso p.2)) : c.X)

namespace Unfolding

variable {c} {b : c.B} (w : c.Unfolding b)

/-- **An unfolding at `b` sends the present position of the auxiliary marks to `b`.** -/
@[simp]
theorem base_center : w.base ⟨_, w.center_mem⟩ = b :=
  c.eq_of_fibreHomeomorph (fun z ↦ (w.iso ⟨_, w.center_mem⟩).toIso z)
    w.fibreHomeomorph_iso_center

/-- **The continuous map of an unfolding.** At a position `x ∈ U` of the auxiliary marks and a
point `z` of the normalization of the curve over `b`, it takes the image of `iso x z` in the
total space of the family. It is continuous, flag points included
(`Unfolding.continuous_fibreMap`). -/
def fibreMap : w.U × (Σ i, (c.fibre b).X i) → c.X := fun p ↦
  (c.fibreHomeomorph (w.base p.1) (Quotient.mk _ ((w.iso p.1).toIso p.2)) : c.X)

theorem fibreMap_def (p : w.U × (Σ i, (c.fibre b).X i)) :
    w.fibreMap p = (c.fibreHomeomorph (w.base p.1) (Quotient.mk _ ((w.iso p.1).toIso p.2)) : c.X) :=
  (rfl)

/-- **The map of an unfolding is continuous**, flag points included. -/
theorem continuous_fibreMap : Continuous w.fibreMap := by
  rw [show w.fibreMap = _ from funext w.fibreMap_def]
  exact w.continuous_fibreHomeomorph_iso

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
  continuous_fibreHomeomorph_iso :=
    (w.continuous_fibreMap.comp ((continuous_inclusion inf_le_left).prodMap continuous_id)).congr
      fun _ ↦ w.fibreMap_def _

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

/-- The map of the restricted unfolding is the map of `w`, at the same position of the auxiliary
marks, seen as a point of `w.U`. -/
@[simp]
theorem fibreMap_restrict (p : (w.restrict V hV).U × (Σ i, (c.fibre b).X i)) :
    (w.restrict V hV).fibreMap p =
      w.fibreMap (TopologicalSpace.Opens.inclusion inf_le_left p.1, p.2) := by
  rw [fibreMap_def, fibreMap_def]
  -- `rfl`: the base point and the arrow change together, so `rw [restrict_base]` alone gives a
  -- motive that is not type correct; both are those of `w` (`restrict_base`, `restrict_iso`).
  rfl

/-- **At a point of `U` over the present position, the map of an unfolding is the inclusion of
the curve over `b`** into the total space of the family: the arrow there is the identity, read in
the total space. This is `Unfolding.fibreHomeomorph_iso_center` for a point of `U` given by its
value. -/
theorem fibreMap_of_coe_eq (x : w.U) (hx : (x : Fin r → Σ i, (c.fibre b).X i) =
    (c.fibre b).marking.point ∘ Sum.inr) (z : Σ i, (c.fibre b).X i) :
    w.fibreMap (x, z) = c.fibreHomeomorph b (Quotient.mk _ z) := by
  obtain ⟨x, hx'⟩ := x
  subst hx
  rw [fibreMap_def]
  exact w.fibreHomeomorph_iso_center z

/-- At the present position of the auxiliary marks, the map of an unfolding is the inclusion of
the curve over `b` into the total space of the family. -/
@[simp]
theorem fibreMap_center (z : Σ i, (c.fibre b).X i) :
    w.fibreMap (⟨_, w.center_mem⟩, z) = c.fibreHomeomorph b (Quotient.mk _ z) :=
  w.fibreMap_of_coe_eq _ rfl z

/-! ### Moving an unfolding by the group of the chart -/

variable (γ : c.Γ)

/-- The arrow that `smul` gives at a tuple `y`, applied to a point `z`: it is `z` moved by
`(c.fibreIso γ b)⁻¹`, then by the arrow of `w`, then by `c.fibreIso γ`. A step of `smul`, proved
before it so that its fields and `smul_iso_toIso_apply` share it. -/
private theorem toIso_withAuxiliary_trans_iso_comp_fibreIso_apply
    {y : Fin r → Σ i, (c.fibre (γ • b)).X i}
    (hy : (Groupoid.inv (c.fibreIso γ b)).mapPosition y ∈ w.U) (z : Σ i, (c.fibre (γ • b)).X i) :
    (((Groupoid.inv (c.fibreIso γ b)).withAuxiliary y
      ((AuxiliaryIso.mapPosition_mem_auxiliaryPositions_iff _).mp
        (Set.mem_of_subset_of_mem w.subset_auxiliaryPositions hy))).trans
      (w.iso ⟨_, hy⟩ ≫ c.fibreIso γ _)).toIso z =
      (c.fibreIso γ _).toIso ((w.iso ⟨_, hy⟩).toIso ((Groupoid.inv (c.fibreIso γ b)).toIso z)) := by
  -- `erw`: the arrows meet at a curve with its auxiliary marks moved, read once as a bundled
  -- curve (the source of `w.iso`) and once through its marking (the target of
  -- `AuxiliaryIso.withAuxiliary`). These agree only after unfolding `Marking.withAuxiliary` and
  -- `AuxiliaryIso.trans`, whose bodies this file does not see, so `rw`, `simp` and `rfl` alone
  -- fail. The closing `rfl` matches the types of the points.
  erw [AuxiliaryIso.toIso_trans, AuxiliaryMarkedCurve.comp_def, AuxiliaryIso.toIso_trans,
    Iso.trans_apply, Iso.trans_apply, AuxiliaryIso.toIso_withAuxiliaryOfApplyEq]
  rfl

/-- The point of the total space that the arrow of `smul` at a tuple `y` gives to `z`: it is `γ`
applied to the map of `w` at the tuple that `(c.fibreIso γ b)⁻¹` carries `y` to, and at the image
of `z` under `(c.fibreIso γ b)⁻¹`. A step of `smul`, proved before it so that its continuity field
and `fibreMap_smul` share it. -/
private theorem fibreHomeomorph_toIso_withAuxiliary_trans_iso_comp_fibreIso
    {y : Fin r → Σ i, (c.fibre (γ • b)).X i}
    (hy : (Groupoid.inv (c.fibreIso γ b)).mapPosition y ∈ w.U) (z : Σ i, (c.fibre (γ • b)).X i) :
    (c.fibreHomeomorph (γ • w.base ⟨_, hy⟩) (Quotient.mk _
      ((((Groupoid.inv (c.fibreIso γ b)).withAuxiliary y
        ((AuxiliaryIso.mapPosition_mem_auxiliaryPositions_iff _).mp
          (Set.mem_of_subset_of_mem w.subset_auxiliaryPositions hy))).trans
        (w.iso ⟨_, hy⟩ ≫ c.fibreIso γ _)).toIso z)) : c.X) =
      γ • w.fibreMap (⟨_, hy⟩, (Groupoid.inv (c.fibreIso γ b)).toIso z) := by
  rw [w.toIso_withAuxiliary_trans_iso_comp_fibreIso_apply γ hy z, fibreMap_def,
    c.smul_fibreHomeomorph, Iso.gluedCurveHomeomorph_mk]

/-- **An unfolding moved by an element of the group of the chart**: the unfolding `w` at `b`,
carried to an unfolding at `γ • b` by the arrow `e = c.fibreIso γ b`.

* Its open set consists of the tuples `y` of points of the normalization of the curve over `γ • b`
  that `e⁻¹` carries into `w.U` (`AuxiliaryIso.mapPosition`): each entry is mapped by `e⁻¹` and
  the auxiliary labels are permuted as `e⁻¹` permutes them. This is the image of `w.U` under the
  map that `e` gives.
* Its base map sends `y` to `γ • w.base x`, where `x` is the tuple that `e⁻¹` carries `y` to.
* Its arrow at `y` is the arrow `e⁻¹`, read between the curves with their auxiliary marks moved
  to `y` and to `x` (`AuxiliaryIso.withAuxiliary`), then `w.iso x`, then `c.fibreIso γ` at
  `w.base x`. -/
@[expose]
def smul : c.Unfolding (γ • b) where
  U := ⟨(Groupoid.inv (c.fibreIso γ b)).mapPosition ⁻¹' w.U,
    w.U.isOpen.preimage (AuxiliaryIso.continuous_mapPosition _)⟩
  subset_auxiliaryPositions _ hy :=
    (AuxiliaryIso.mapPosition_mem_auxiliaryPositions_iff _).mp (w.subset_auxiliaryPositions hy)
  center_mem := by
    rw [TopologicalSpace.Opens.mem_mk, Set.mem_preimage, AuxiliaryIso.mapPosition_point_comp_inr]
    exact w.center_mem
  base y := γ • w.base ⟨_, y.property⟩
  contMDiff_base := (c.contMDiff_smul γ).comp (w.contMDiff_base.comp
    (ContMDiff.restrictPreimage (Groupoid.inv (c.fibreIso γ b)).contMDiff_mapPosition w.U))
  iso y := ((Groupoid.inv (c.fibreIso γ b)).withAuxiliary y.val
    ((AuxiliaryIso.mapPosition_mem_auxiliaryPositions_iff _).mp
      (Set.mem_of_subset_of_mem w.subset_auxiliaryPositions y.property))).trans
    (w.iso ⟨_, y.property⟩ ≫ c.fibreIso γ _)
  fibreHomeomorph_iso_center z := by
    let x : w.U :=
      ⟨(Groupoid.inv (c.fibreIso γ b)).mapPosition ((c.fibre (γ • b)).marking.point ∘ Sum.inr),
        by rw [AuxiliaryIso.mapPosition_point_comp_inr]; exact w.center_mem⟩
    have hx := w.fibreMap_of_coe_eq x (AuxiliaryIso.mapPosition_point_comp_inr _)
      ((Groupoid.inv (c.fibreIso γ b)).toIso z)
    rw [fibreMap_def] at hx
    have h := c.smul_fibreHomeomorph γ (w.base x)
      (Quotient.mk _ ((w.iso x).toIso ((Groupoid.inv (c.fibreIso γ b)).toIso z)))
    have hz : (c.fibreIso γ b).toIso ((Groupoid.inv (c.fibreIso γ b)).toIso z) = z := by
      rw [AuxiliaryMarkedCurve.toIso_groupoid_inv, Iso.apply_symm_apply (c.fibreIso γ b).toIso z]
    rw [Iso.gluedCurveHomeomorph_mk, hx, c.smul_fibreHomeomorph, Iso.gluedCurveHomeomorph_mk,
      hz] at h
    -- `erw`: the moved curve between the two arrows is written differently here and in the
    -- lemma, and the two agree only after unfolding, so `rw` does not find the pattern.
    erw [toIso_withAuxiliary_trans_iso_comp_fibreIso_apply]
    exact h.symm
  contMDiffOn_normalizationLift_iso := by
    obtain ⟨f, hf, hfi⟩ := c.exists_contMDiff_smul_incl γ
    refine (hf.comp_contMDiffOn (w.contMDiffOn_normalizationLift_iso.comp
      ((ContMDiff.restrictPreimage (Groupoid.inv (c.fibreIso γ b)).contMDiff_mapPosition
          w.U).prodMap
        (Groupoid.inv (c.fibreIso γ b)).contMDiff_real).contMDiffOn
      fun p hp ↦ ⟨trivial, ?_⟩)).congr fun p hp ↦ ?_
    · simpa [Iso.apply_mem_flagPointSet_iff] using hp.2
    · obtain ⟨y, z⟩ := p
      -- `erw` for the reason given in `fibreHomeomorph_iso_center` above.
      erw [toIso_withAuxiliary_trans_iso_comp_fibreIso_apply]
      exact c.normalizationLift_fibreIso γ (w.base ⟨_, y.property⟩) hfi
        ((Iso.apply_mem_flagPointSet_iff (w.iso ⟨_, y.property⟩).toIso _).not.mpr
          ((Iso.apply_mem_flagPointSet_iff (Groupoid.inv (c.fibreIso γ b)).toIso z).not.mpr hp.2))
  continuous_fibreHomeomorph_iso := by
    refine ((w.continuous_fibreMap.comp
      ((Continuous.restrictPreimage (AuxiliaryIso.continuous_mapPosition _)).prodMap
        (Groupoid.inv (c.fibreIso γ b)).continuous)).const_smul γ).congr fun p ↦
      (w.fibreHomeomorph_toIso_withAuxiliary_trans_iso_comp_fibreIso γ p.1.property p.2).symm

/-- A tuple lies in the open set of the moved unfolding exactly when the arrow
`(c.fibreIso γ b)⁻¹` carries it into the open set of `w`. -/
@[simp]
theorem mem_smul_U_iff {y : Fin r → Σ i, (c.fibre (γ • b)).X i} :
    y ∈ (w.smul γ).U ↔ (Groupoid.inv (c.fibreIso γ b)).mapPosition y ∈ w.U :=
  Iff.rfl

/-- The base map of the moved unfolding sends `y` to `γ` applied to the base point that `w`
gives to the tuple `(c.fibreIso γ b)⁻¹` carries `y` to. -/
@[simp]
theorem smul_base (y : (w.smul γ).U) :
    (w.smul γ).base y = γ • w.base ⟨_, (w.mem_smul_U_iff γ).mp y.property⟩ :=
  (rfl)

/-- The arrow of the moved unfolding at `y`: the arrow `(c.fibreIso γ b)⁻¹` between the curves
with their auxiliary marks moved, then the arrow of `w`, then `c.fibreIso γ`. -/
theorem smul_iso (y : (w.smul γ).U) :
    (w.smul γ).iso y = ((Groupoid.inv (c.fibreIso γ b)).withAuxiliary y.val
      ((w.smul γ).subset_auxiliaryPositions y.property)).trans
        (w.iso ⟨_, (w.mem_smul_U_iff γ).mp y.property⟩ ≫ c.fibreIso γ _) :=
  (rfl)

/-- The arrow of the moved unfolding at `y` sends `z` to the image of `(c.fibreIso γ b)⁻¹ z`
under the arrow of `w` and then `c.fibreIso γ`. -/
theorem smul_iso_toIso_apply (y : (w.smul γ).U) (z : Σ i, (c.fibre (γ • b)).X i) :
    ((w.smul γ).iso y).toIso z = (c.fibreIso γ _).toIso
      ((w.iso ⟨_, (w.mem_smul_U_iff γ).mp y.property⟩).toIso
        ((Groupoid.inv (c.fibreIso γ b)).toIso z)) :=
  w.toIso_withAuxiliary_trans_iso_comp_fibreIso_apply γ y.property z

/-- The map of the moved unfolding at `p = (y, z)` is `γ` applied to the map of `w` at the tuple
that `(c.fibreIso γ b)⁻¹` carries `y` to and at the image of `z` under `(c.fibreIso γ b)⁻¹`. -/
@[simp]
theorem fibreMap_smul (p : (w.smul γ).U × (Σ i, (c.fibre (γ • b)).X i)) :
    (w.smul γ).fibreMap p = γ • w.fibreMap (⟨_, (w.mem_smul_U_iff γ).mp p.1.property⟩,
      (Groupoid.inv (c.fibreIso γ b)).toIso p.2) :=
  w.fibreHomeomorph_toIso_withAuxiliary_trans_iso_comp_fibreIso γ p.1.property p.2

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

/-! ### Unfoldings are unique near the present position of the marks -/

/-- **An element of the group of a chart other than the identity moves a point of each fibre off
the nodes**: some point of the normalization of the curve over `b`, not a flag point, has an
image in the total space that `δ` moves. Otherwise `δ` would fix the points of the fibre off the
nodes, hence the whole fibre, which they are dense in; then `δ` would lie in the stabilizer of `b`
and induce the identity automorphism, so `δ = 1` by `CurveChart.bijective_stabilizerToAut`. -/
theorem exists_smul_ne_of_ne_one (b : c.B) {δ : c.Γ} (hδ : δ ≠ 1) :
    ∃ z ∉ flagPointSet (c.fibre b).data, δ • (c.fibreHomeomorph b (Quotient.mk _ z) : c.X) ≠
      c.fibreHomeomorph b (Quotient.mk _ z) := by
  by_contra! h
  have hfix : ∀ p ∈ c.family.fibre b, δ • p = p := by
    refine fun p hp ↦ closure_minimal (s := c.family.smoothLocus ∩ c.family.fibre b) ?_
      (isClosed_eq (continuous_const_smul δ) continuous_id)
      (c.family.fibre_subset_closure_smoothLocus_inter b hp)
    rintro q ⟨hq, hqb⟩
    obtain ⟨u, hu⟩ := (c.fibreHomeomorph b).surjective ⟨q, hqb⟩
    obtain ⟨z, rfl⟩ := Quotient.exists_rep u
    have hz : z ∉ flagPointSet (c.fibre b).data := by
      rw [← c.fibreHomeomorph_mk_mem_smoothLocus_iff, hu]
      exact hq
    simpa [hu] using h z hz
  have hδb : δ • b = b := by
    obtain ⟨y, hy⟩ := c.family.nonempty_fibre b
    have := congrArg c.family.proj (hfix y hy)
    rwa [c.proj_smul, c.family.mem_fibre_iff.mp hy] at this
  have h₁ : c.stabilizerToAut b ⟨δ, hδb⟩ = c.stabilizerToAut b 1 := by
    rw [map_one, c.stabilizerToAut_eq_iff]
    intro z
    simpa [AuxiliaryAut.one_def] using hfix _ (c.fibreHomeomorph b z).property
  exact hδ (congrArg Subtype.val ((c.bijective_stabilizerToAut b).1 h₁))

namespace Unfolding

variable {c} {b : c.B}

/-- **The lift along an unfolding is smooth at a point off the flag points**: for a point `z` of
the normalization of the curve over `b`, not a flag point, the lift of the image of `z'` under
`w.iso y` to the smooth locus is smooth in `(y, z')` at `(y₀, z)`. This is
`Unfolding.contMDiffOn_normalizationLift_iso` at a point of the open set where it holds. -/
theorem contMDiffAt_normalizationLift_iso (w : c.Unfolding b) {z : Σ i, (c.fibre b).X i}
    (hz : z ∉ flagPointSet (c.fibre b).data) (y₀ : w.U) :
    ContMDiffAt ((ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) ∞
      (fun p : w.U × (Σ i, (c.fibre b).X i) ↦
        c.normalizationLift (w.base p.1) ((w.iso p.1).toIso p.2)) (y₀, z) :=
  w.contMDiffOn_normalizationLift_iso.contMDiffAt
    (prod_mem_nhds Filter.univ_mem
      ((complFlagPointSet (c.fibre b).data).isOpen.mem_nhds hz))

/-- **The differential of the lift along an unfolding depends smoothly on the marks and the
point**: for a point `z₀` of the normalization of the curve over `b`, not a flag point, the
differential at `z` of `z' ↦ c.normalizationLift (w.base y) ((w.iso y).toIso z')`, read in the
tangent coordinates of the normalization at `z₀` and of the smooth locus at the image of `z₀` for
`y₀` (`inTangentCoordinates`), is smooth in `(y, z)` at `(y₀, z₀)`. This follows from the joint
smoothness `Unfolding.contMDiffAt_normalizationLift_iso` by `ContMDiffAt.mfderiv_right`, for the
family of maps of `z'` with the marks `y` as parameter. -/
theorem contMDiffAt_prod_inTangentCoordinates_mfderiv_normalizationLift_iso (w : c.Unfolding b)
    {z₀ : Σ i, (c.fibre b).X i} (hz : z₀ ∉ flagPointSet (c.fibre b).data) (y₀ : w.U) :
    ContMDiffAt ((ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ))
      𝓘(ℝ, ℂ →L[ℝ] CurveChartModel g n r × ℂ) ∞
      (inTangentCoordinates 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
        (fun p : w.U × (Σ i, (c.fibre b).X i) ↦ p.2)
        (fun p ↦ c.normalizationLift (w.base p.1) ((w.iso p.1).toIso p.2))
        (fun p ↦ mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
          (fun z' ↦ c.normalizationLift (w.base p.1) ((w.iso p.1).toIso z')) p.2) (y₀, z₀))
      (y₀, z₀) :=
  ContMDiffAt.mfderiv_right (m := ∞) (n := ∞)
    (f := fun y (z' : Σ i, (c.fibre b).X i) ↦ c.normalizationLift (w.base y) ((w.iso y).toIso z'))
    (w.contMDiffAt_normalizationLift_iso hz y₀) (by simp)

/-- **The differential of the lift along an unfolding depends smoothly on the marks**: for a
point `z` of the normalization of the curve over `b`, not a flag point, the differential at `z`
of `z' ↦ c.normalizationLift (w.base y) ((w.iso y).toIso z')`, read in the tangent coordinates
of the normalization at `z` and of the smooth locus at the image of `z` for `y₀`
(`inTangentCoordinates`), is smooth in the position `y` of the marks at `y₀`. This is
`Unfolding.contMDiffAt_prod_inTangentCoordinates_mfderiv_normalizationLift_iso`, where `z` moves
as well, along `y ↦ (y, z)`. -/
theorem contMDiffAt_inTangentCoordinates_mfderiv_normalizationLift_iso (w : c.Unfolding b)
    {z : Σ i, (c.fibre b).X i} (hz : z ∉ flagPointSet (c.fibre b).data) (y₀ : w.U) :
    ContMDiffAt (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ))
      𝓘(ℝ, ℂ →L[ℝ] CurveChartModel g n r × ℂ) ∞
      (inTangentCoordinates 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) (fun _ ↦ z)
        (fun y ↦ c.normalizationLift (w.base y) ((w.iso y).toIso z))
        (fun y ↦ mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
          (fun z' ↦ c.normalizationLift (w.base y) ((w.iso y).toIso z')) z) y₀) y₀ :=
  (w.contMDiffAt_prod_inTangentCoordinates_mfderiv_normalizationLift_iso hz y₀).comp y₀
    (contMDiffAt_id.prodMk contMDiffAt_const)

/-- **The lift along an unfolding at the present position of the marks.** Off the flag points,
the lift to the smooth locus of the image of `z` under the arrow of `w` at the present position
of the auxiliary marks is the lift of `z` itself: both lie over the same point of the total
space (`Unfolding.fibreHomeomorph_iso_center`), and the inclusion of the smooth locus is
injective. -/
theorem normalizationLift_iso_center (w : c.Unfolding b) {z : Σ i, (c.fibre b).X i}
    (hz : z ∉ flagPointSet (c.fibre b).data) :
    c.normalizationLift (w.base ⟨_, w.center_mem⟩) ((w.iso ⟨_, w.center_mem⟩).toIso z) =
      c.normalizationLift b z :=
  c.family.isOpenEmbedding_incl.injective <|
    (c.incl_normalizationLift _ ((Iso.apply_mem_flagPointSet_iff _ z).not.mpr hz)).trans
      ((w.fibreHomeomorph_iso_center z).trans (c.incl_normalizationLift b hz).symm)

/-- **The lift of the normalization is smooth off the flag points when the chart has an
unfolding.** If `w` is an unfolding of the chart at `b`, the lift `c.normalizationLift b` of the
normalization of the curve over `b` to the smooth locus is smooth at every point `z` that is not
a flag point: near `z` it is the lift along `w` at the present position of the marks
(`Unfolding.normalizationLift_iso_center`), which is smooth
(`Unfolding.contMDiffAt_normalizationLift_iso`). The chart alone only makes it differentiable
there (`CurveChart.mdifferentiableAt_normalizationLift`). -/
theorem contMDiffAt_normalizationLift (w : c.Unfolding b) {z : Σ i, (c.fibre b).X i}
    (hz : z ∉ flagPointSet (c.fibre b).data) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) ∞
      (c.normalizationLift b) z := by
  refine ((w.contMDiffAt_normalizationLift_iso hz ⟨_, w.center_mem⟩).comp z
    (contMDiffAt_const.prodMk contMDiffAt_id)).congr_of_eventuallyEq ?_
  filter_upwards [(complFlagPointSet (c.fibre b).data).isOpen.mem_nhds hz]
    with z' hz'
  exact (w.normalizationLift_iso_center hz').symm

end Unfolding

/-- **Two unfoldings of a chart at one point agree near the present position of the auxiliary
marks**: for positions `x` near it, they have the same base point and the same arrow to the curve
over it, up to the `eqToHom` that the equality of base points gives.

At a position `x` in both open sets, the second arrow after the inverse of the first is an arrow
between the curves over the two base points, hence the action of some `δ` of the group
(`CurveChart.exists_smul_fibreHomeomorph_eq`). At the present position both arrows are the
identity, and each `δ ≠ 1` moves the image of some point `z_δ` off the flag points
(`CurveChart.exists_smul_ne_of_ne_one`). The images of `z_δ` under both arrows depend continuously
on `x` (`Unfolding.continuous_fibreMap`) and the total space is Hausdorff, so near the
present position no `δ ≠ 1` relates them; as the group is finite, only `δ = 1` is left there, and
then `CurveChart.exists_eq_eqToHom_of_fibreHomeomorph` applies. -/
theorem unfolding_eventuallyEq {b : c.B} (w w' : c.Unfolding b) :
    ∀ᶠ x in 𝓝 ((c.fibre b).marking.point ∘ Sum.inr), ∃ (hx : x ∈ w.U) (hx' : x ∈ w'.U)
      (h : w.base ⟨x, hx⟩ = w'.base ⟨x, hx'⟩),
      w.iso ⟨x, hx⟩ ≫ eqToHom (congrArg c.fibre h) = w'.iso ⟨x, hx'⟩ := by
  set W := w.U ⊓ w'.U
  have h₀ : (c.fibre b).marking.point ∘ Sum.inr ∈ W :=
    TopologicalSpace.Opens.mem_inf.mpr ⟨w.center_mem, w'.center_mem⟩
  let i : W → w.U := fun y ↦ ⟨y, (TopologicalSpace.Opens.mem_inf.mp y.property).1⟩
  let i' : W → w'.U := fun y ↦ ⟨y, (TopologicalSpace.Opens.mem_inf.mp y.property).2⟩
  have hsep : ∀ δ : c.Γ, ∀ᶠ y in 𝓝 (⟨_, h₀⟩ : W), δ ≠ 1 → ∃ z,
      δ • w.fibreMap (i y, z) ≠ w'.fibreMap (i' y, z) := by
    intro δ
    by_cases hδ : δ = 1
    · exact .of_forall fun _ h ↦ (h hδ).elim
    obtain ⟨z, -, hne⟩ := c.exists_smul_ne_of_ne_one b hδ
    have h₁ : Continuous fun y : W ↦ δ • w.fibreMap (i y, z) :=
      ((w.continuous_fibreMap.comp (Continuous.prodMk_left z)).comp
        (continuous_subtypeVal.subtype_mk _)).const_smul δ
    have h₂ : Continuous fun y : W ↦ w'.fibreMap (i' y, z) :=
      (w'.continuous_fibreMap.comp (Continuous.prodMk_left z)).comp
        (continuous_subtypeVal.subtype_mk _)
    refine Filter.eventually_of_mem ((isClosed_eq h₁ h₂).isOpen_compl.mem_nhds ?_)
      fun y hy _ ↦ ⟨z, by simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq] using hy⟩
    exact fun h ↦ hne (by
      rwa [Set.mem_ofPred_eq, w.fibreMap_of_coe_eq (i ⟨_, h₀⟩) rfl,
        w'.fibreMap_of_coe_eq (i' ⟨_, h₀⟩) rfl] at h)
  have key : ∀ y : W, (∀ δ : c.Γ, δ ≠ 1 → ∃ z,
      δ • w.fibreMap (i y, z) ≠ w'.fibreMap (i' y, z)) →
      ∃ h : w.base (i y) = w'.base (i' y),
        w.iso (i y) ≫ eqToHom (congrArg c.fibre h) = w'.iso (i' y) := by
    intro y hy
    obtain ⟨δ, -, hδ⟩ := c.exists_smul_fibreHomeomorph_eq (inv (w.iso (i y)) ≫ w'.iso (i' y))
    obtain rfl : δ = 1 := by
      by_contra h
      obtain ⟨z, hz⟩ := hy δ h
      refine hz ?_
      rw [Unfolding.fibreMap_def w, hδ, Iso.gluedCurveHomeomorph_mk]
      simp only [AuxiliaryIso.coe_toIso, AuxiliaryMarkedCurve.comp_def, ← Groupoid.inv_eq_inv,
        AuxiliaryMarkedCurve.inv_def, AuxiliaryIso.trans_apply]
      exact congrArg (fun z' ↦ w'.fibreMap (i' y, z')) (AuxiliaryIso.symm_apply_apply _ _)
    obtain ⟨hb, he⟩ := c.exists_eq_eqToHom_of_fibreHomeomorph _ fun u ↦
      ((one_smul c.Γ _).symm.trans (hδ u)).symm
    exact ⟨hb, by rw [← he, IsIso.hom_inv_id_assoc]⟩
  have hmap := W.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨_, h₀⟩
  rw [← hmap]
  exact Filter.eventually_map.2 ((Filter.eventually_all.2 hsep).mono fun y hy ↦
    ⟨(TopologicalSpace.Opens.mem_inf.mp y.property).1,
      (TopologicalSpace.Opens.mem_inf.mp y.property).2, key y hy⟩)
end CurveChart

namespace StableMap

/-- The charts of a family `𝒰` of charts of stable curves, given for each number `r` of auxiliary
marks, that have unfoldings: the charts in `𝒰 r` with an unfolding at every point of their base
(`CurveChart.HasUnfoldings`). -/
def unfoldableCharts {g n : ℕ} (𝒰 : ∀ r, Set (CurveChart g n r)) (r : ℕ) :
    Set (CurveChart g n r) :=
  {c ∈ 𝒰 r | c.HasUnfoldings}

@[simp]
theorem mem_unfoldableCharts_iff {g n r : ℕ} {𝒰 : ∀ r, Set (CurveChart g n r)}
    {c : CurveChart g n r} : c ∈ unfoldableCharts 𝒰 r ↔ c ∈ 𝒰 r ∧ c.HasUnfoldings :=
  Iff.rfl

/-- The charts with unfoldings of a family of charts are among those of any larger family. -/
theorem unfoldableCharts_mono {g n : ℕ} {𝒰 𝒱 : ∀ r, Set (CurveChart g n r)}
    (h : ∀ r, 𝒰 r ⊆ 𝒱 r) (r : ℕ) : unfoldableCharts 𝒰 r ⊆ unfoldableCharts 𝒱 r := fun _ hc ↦
  mem_unfoldableCharts_iff.2
    ⟨h r (mem_unfoldableCharts_iff.1 hc).1, (mem_unfoldableCharts_iff.1 hc).2⟩

/-- A family `𝒰` of charts of stable curves, given for each number `r` of auxiliary marks, covers
the stable curves by charts with unfoldings: for every `r`, every stable curve with `r` auxiliary
marks is the class of a point of the base of a chart of `𝒰 r` that has unfoldings. -/
def IsUnfoldingCover {g n : ℕ} (𝒰 : ∀ r, Set (CurveChart g n r)) : Prop :=
  ∀ r (x : curveModuli g n r), ∃ c ∈ unfoldableCharts 𝒰 r, ∃ b : c.B, c.classify b = x

theorem isUnfoldingCover_iff {g n : ℕ} {𝒰 : ∀ r, Set (CurveChart g n r)} :
    IsUnfoldingCover 𝒰 ↔ ∀ r (x : curveModuli g n r),
      ∃ c ∈ 𝒰 r, c.HasUnfoldings ∧ ∃ b : c.B, c.classify b = x := by
  simp only [IsUnfoldingCover, mem_unfoldableCharts_iff, and_assoc]

/-- A family of charts that contains a cover by charts with unfoldings is one. -/
theorem IsUnfoldingCover.mono {g n : ℕ} {𝒰 𝒱 : ∀ r, Set (CurveChart g n r)}
    (h𝒰 : IsUnfoldingCover 𝒰) (h : ∀ r, 𝒰 r ⊆ 𝒱 r) : IsUnfoldingCover 𝒱 := fun r x ↦
  let ⟨c, hc, hx⟩ := h𝒰 r x
  ⟨c, unfoldableCharts_mono h r hc, hx⟩

/-- A stable domain curve is isomorphic, as a curve with marks and auxiliary marks, to the curve
over a point of the base of a chart of a cover by charts with unfoldings: the cover gives a chart
of `unfoldableCharts 𝒰 r` and a point of its base whose class is that of the curve. -/
theorem IsUnfoldingCover.exists_auxiliaryIso {g n r : ℕ} {𝒰 : ∀ r, Set (CurveChart g n r)}
    (h𝒰 : IsUnfoldingCover 𝒰) {C : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin r)}
    (hC : IsStableDomainCurve g C) :
    ∃ c ∈ unfoldableCharts 𝒰 r, ∃ b : c.B,
      Nonempty (AuxiliaryIso 𝓘(ℂ) ∞ C.marking (c.fibre b).marking) := by
  obtain ⟨c, hc, b, hb⟩ := h𝒰 r (ObjectProperty.IsoClasses.mk C hC)
  rw [CurveChart.classify_def, ObjectProperty.IsoClasses.mk_eq_mk_iff] at hb
  obtain ⟨α⟩ := hb
  exact ⟨c, hc, b, ⟨inv α⟩⟩

end StableMap

/-- **The Deligne–Mumford hypothesis** for stable curves of genus `g` with `n` marks: properties
of the Deligne–Mumford spaces that are assumed of the charts of stable curves here, since proving
them needs the deformation theory of nodal curves ([Pardon2016], Definition 9.2.1, item 4, and
§9.1).

* The family of all charts is an `IsUnfoldingCover`: for every `r`, every stable curve with `r`
  auxiliary marks is the class of a point of the base of some chart that has unfoldings
  (`CurveChart.HasUnfoldings`). There are no such curves unless
  `2g + n + r > 2` (`IsStableDomainCurve.two_lt_two_mul_add_add`), so this bound need not be
  assumed.
* The classifying map of every chart is open. With its continuity and
  `CurveChart.classify_eq_iff`, this makes it induce a homeomorphism from the quotient of the
  base by the group of the chart onto its range, an open set
  (`DeligneMumfordHypothesis.isOpenEmbedding_classifyQuotient`).
* The stable curves without auxiliary marks form a compact Hausdorff space.
* For every `r`, when `2g + n > 2`, forgetting the auxiliary marks and stabilizing,
  `curveModuli.forgetStabilize : curveModuli g n r → curveModuli g n 0`, is continuous.

The topology and the open-map clause concern all charts. They can hold because a chart's family
has the local model of a smoothed node at each node (`NodalCurveFamily.exists_nodeChart`):
without it, collapsing two disjoint compact sets of one fibre of a chart would give a second chart
whose classifying map differs from the first at one point only, which the Hausdorff clause
forbids. -/
structure StableMap.DeligneMumfordHypothesis (g n : ℕ) : Prop where
  /-- The family of all charts covers the stable curves by charts with unfoldings: every stable
  curve with `r` auxiliary marks lies in the range of the classifying map of some chart that has
  unfoldings. -/
  isUnfoldingCover_univ : StableMap.IsUnfoldingCover fun r ↦ (Set.univ : Set (CurveChart g n r))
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
the covering clause `isUnfoldingCover_univ` (`IsUnfoldingCover.exists_auxiliaryIso`), whose
automorphisms are the stabilizer of
that point in the finite group of the chart (`CurveChart.bijective_stabilizerToAut`). -/
theorem finite_auxiliaryAut {C : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin r)}
    (hC : IsStableDomainCurve g C) :
    Finite (AuxiliaryAut 𝓘(ℂ) ∞ C.marking) := by
  obtain ⟨c, -, b, ⟨φ⟩⟩ := h.isUnfoldingCover_univ.exists_auxiliaryIso hC
  exact c.finite_auxiliaryAut_of_auxiliaryIso φ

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
