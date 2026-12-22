/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.DeligneMumford
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Transition
public import SymplecticGeometry.Geometry.Symplectic.StableMap.ThreePointedSphere

/-!
# The gluing condition on charts of stable curves

A chart of stable curves (`SymplecticGeometry.CurveChart`) is a family of stable curves over a
manifold, with node charts `z w = t(b)` at its nodes. The analytic arguments on thickened moduli
spaces of maps need more of the chart: that the base point and the isomorphism to a fibre depend
smoothly on where the auxiliary marks are put, that the gluing parameters of the nodes are part of
a smooth chart of the base, and that each fibre sits smoothly in the smooth locus. The orbifold
charts of the Deligne–Mumford space with its universal curve have these properties
([RobbinSalamon2006], Section 5 and the proof of Theorem 5.6; [McDuffSalamon2012], Appendix D, in
genus zero), but a chart in the sense of `CurveChart` need not: pulled back along a smooth
homeomorphism of its base whose inverse is not smooth, a chart is still a chart. So they are a
condition on the chart, `CurveChart.IsGluingChart`.

## Main definitions

* `SymplecticGeometry.CurveChart.Remarking c b₀`: a remarking of the chart at `b₀`: for the
  positions `(b, y)` of new marks (`SymplecticGeometry.CurveChart.newMarkPositions c r`) in an open
  set around `b₀` with its auxiliary marks, a base point `base` and a map `move` of the total
  space, which carries the curve over `b` with its auxiliary marks moved to `y` onto the curve over
  `base (b, y)` by an arrow of curves; `base` and `move` are smooth off the nodes, `move` is
  continuous through them, and at `b₀` with its auxiliary marks `move` is the identity.
* `SymplecticGeometry.CurveChart.IsGluingChart c`: the chart has a remarking at every point of its
  base, gluing coordinates near every fibre (node charts `SymplecticGeometry.IsNodeChart` at its
  nodes whose gluing parameters, with further smooth functions, have a bijective differential),
  and smooth lifts `CurveChart.normalizationLift` of the normalizations of its fibres off the flag
  points.

## Main results

* `SymplecticGeometry.CurveChart.Remarking.base_center`: a remarking at `b₀` sends `b₀` with its
  auxiliary marks to `b₀`.
* `SymplecticGeometry.CurveChart.Remarking.toUnfolding`: a remarking at `b`, restricted to the
  fibre over `b`, is an unfolding at `b` (`SymplecticGeometry.CurveChart.Unfolding`) once the lift
  of the normalization of that fibre is smooth off the flag points.
* `SymplecticGeometry.CurveChart.IsGluingChart.hasUnfoldings`: a chart with the gluing condition
  has unfoldings.
* `SymplecticGeometry.isGluingChart_threePointedSphereChart`: the chart of the thrice-marked
  sphere has the gluing condition: it has no auxiliary marks, no nodes, a base of dimension `0`,
  and the lift `z ↦ (b, z)`.

## References

* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], Section 5.
* [D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed.,
  AMS (2012)][McDuffSalamon2012], Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], §9.1.
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.NodalGluing
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

namespace CurveChart

variable {g n r : ℕ} (c : CurveChart g n r)

/-! ### Remarkings -/

/-- **A remarking of a chart at a point `b₀` of its base**: a way to move the auxiliary marks of
the curves near the curve over `b₀`, and to find the moved curve as a fibre of the chart.

* `U` is an open set of pairs `(b, y)` of a point of the base and a tuple of points of the smooth
  locus, around the base point `b₀` with its auxiliary marks. Only its pairs that are positions of
  new marks (`CurveChart.newMarkPositions c r`) matter.
* `base (b, y)` is the point of the base over which the curve over `b`, with its auxiliary marks
  moved to `y`, lies; it is smooth on these pairs.
* `move (b, y)` is a map of the total space to itself. For every position `x` of the auxiliary
  marks in the normalization of the curve over `b` whose lift `y = c.normalizationLift b ∘ x` to
  the smooth locus has `(b, y)` in `U`, `move (b, y)` is, on the fibre over `b`, the map of the
  glued curves of an arrow `iso x` from the curve over `b` with its auxiliary marks moved to `x` to
  the curve over `base (b, y)`.
* `move` is continuous in the pair and the point of the fibre, nodes included, and off the nodes
  it is the map `moveLift` of the smooth locus, which is smooth in the pair and the point.
* At `b₀` with its auxiliary marks, `move` is the identity of the fibre; hence `base` is `b₀`
  there (`CurveChart.Remarking.base_center`).

Restricted to the fibre over `b₀`, a remarking is an unfolding at `b₀`
(`CurveChart.Remarking.toUnfolding`) once the lift of the normalization of that fibre is smooth
off the flag points. -/
structure Remarking (b₀ : c.B) where
  /-- The open set of base points and tuples of the smooth locus. -/
  U : TopologicalSpace.Opens (c.B × (Fin r → c.Y))
  /-- The base point `b₀` with its auxiliary marks is in `U`. -/
  center_mem : (b₀, fun j ↦ c.markSection (.inr j) b₀) ∈ U
  /-- The base point of the curve with its auxiliary marks moved. -/
  base : c.B × (Fin r → c.Y) → c.B
  /-- The base point depends smoothly on the base point and the tuple. -/
  contMDiffOn_base :
    ContMDiffOn (𝓘(ℝ, CurveChartModel g n r).prod
        (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)))
      𝓘(ℝ, CurveChartModel g n r) ∞ base ((U : Set (c.B × (Fin r → c.Y))) ∩ c.newMarkPositions r)
  /-- The map of the total space that carries the fibre over `b` to the fibre over
  `base (b, y)`. -/
  move : c.B × (Fin r → c.Y) → c.X → c.X
  /-- The map `move` is continuous in the pair and the point of the fibre, nodes included. -/
  continuousOn_move : ContinuousOn (fun q : (c.B × (Fin r → c.Y)) × c.X ↦ move q.1 q.2)
    {q | q.1 ∈ (U : Set (c.B × (Fin r → c.Y))) ∩ c.newMarkPositions r ∧ c.family.proj q.2 = q.1.1}
  /-- The map `move` read on the smooth locus. -/
  moveLift : c.B × (Fin r → c.Y) → c.Y → c.Y
  /-- Off the nodes, `move` is `moveLift`. -/
  incl_moveLift : ∀ p ∈ (U : Set (c.B × (Fin r → c.Y))) ∩ c.newMarkPositions r, ∀ y : c.Y,
    c.family.proj (c.family.incl y) = p.1 → c.family.incl (moveLift p y) = move p (c.family.incl y)
  /-- Off the nodes, `move` is smooth in the pair and the point. -/
  contMDiffOn_moveLift :
    ContMDiffOn ((𝓘(ℝ, CurveChartModel g n r).prod
        (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))).prod
          (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)))
      (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) ∞
      (fun q : (c.B × (Fin r → c.Y)) × c.Y ↦ moveLift q.1 q.2)
      {q | q.1 ∈ (U : Set (c.B × (Fin r → c.Y))) ∩ c.newMarkPositions r ∧
        c.family.proj (c.family.incl q.2) = q.1.1}
  /-- The arrow from the curve over `b` with its auxiliary marks moved to `x` to the curve over
  the base point that `base` gives. -/
  iso : ∀ {b : c.B} (x : Fin r → Σ i, (c.fibre b).X i)
    (hx : x ∈ (c.fibre b).marking.auxiliaryPositions), (b, c.normalizationLift b ∘ x) ∈ U →
      ((c.fibre b).withAuxiliary x hx ⟶ c.fibre (base (b, c.normalizationLift b ∘ x)))
  /-- On the glued curves, the arrow `iso x` is the map `move`. -/
  fibreHomeomorph_iso : ∀ {b : c.B} (x : Fin r → Σ i, (c.fibre b).X i)
    (hx : x ∈ (c.fibre b).marking.auxiliaryPositions) (hU : (b, c.normalizationLift b ∘ x) ∈ U)
    (z : Σ i, (c.fibre b).X i),
    (c.fibreHomeomorph _ (Quotient.mk _ ((iso x hx hU).toIso z)) : c.X) =
      move (b, c.normalizationLift b ∘ x) (c.fibreHomeomorph b (Quotient.mk _ z))
  /-- At `b₀` with its auxiliary marks, `move` is the identity of the fibre over `b₀`. -/
  move_center : ∀ x : c.X, c.family.proj x = b₀ →
    move (b₀, fun j ↦ c.markSection (.inr j) b₀) x = x

/-- **The gluing condition on a chart of stable curves**: what the gluing analysis of thickened
moduli spaces of maps asks of a chart, beyond its node charts.

* *Remarking*: the chart has a remarking (`CurveChart.Remarking`) at every point of its base.
* *Gluing coordinates*: at every point `b₀` of the base, with the nodes `x₁, …, x_k` of its fibre,
  there are node charts at them (`SymplecticGeometry.IsNodeChart`) with gluing parameters
  `t₁, …, t_k`, and a function `s` to `ℝ^(dim - 2k)` smooth near `b₀`, such that
  `b ↦ (s b, t₁ b, …, t_k b)` has a bijective differential at `b₀`: the gluing parameters, with
  coordinates along the stratum, are a smooth chart of the base near `b₀`.
* *Smooth lifts*: for every `b`, the lift `c.normalizationLift b` of the normalization of the
  curve over `b` to the smooth locus is smooth off the flag points. There it is determined by the
  fibre homeomorphism, since the inclusion of the smooth locus is injective, so this does not
  depend on the choice made in `CurveChart.normalizationLift`. The fields of `CurveChart` make it
  only differentiable there (`CurveChart.normalizationLift_spec`). -/
structure IsGluingChart : Prop where
  /-- The chart has a remarking at every point of its base. -/
  nonempty_remarking : ∀ b₀, Nonempty (c.Remarking b₀)
  /-- Near every fibre, the gluing parameters of node charts at its nodes, with further smooth
  functions, have a bijective differential. -/
  exists_gluingCoordinates : ∀ b₀, ∃ (k : ℕ) (x : Fin k → c.X) (t : Fin k → c.B → ℂ),
    Set.BijOn x Set.univ (c.family.nodes ∩ c.family.fibre b₀) ∧
    (∀ j, ∃ (U : Set c.X) (V : Set c.B) (φ : c.X → c.B × ℂ × ℂ),
      IsNodeChart 𝓘(ℝ, CurveChartModel g n r) c.family.proj c.family.incl
        c.family.verticalStructure (x j) U V (t j) φ) ∧
    ∃ s : c.B → EuclideanSpace ℝ (Fin (curveChartDim g n r - 2 * k)), ∃ W ∈ 𝓝 b₀,
      ContMDiffOn 𝓘(ℝ, CurveChartModel g n r)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (curveChartDim g n r - 2 * k))) ∞ s W ∧
      Function.Bijective (mfderiv 𝓘(ℝ, CurveChartModel g n r)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (curveChartDim g n r - 2 * k)) × (Fin k → ℂ))
        (fun b ↦ (s b, fun j ↦ t j b)) b₀)
  /-- The lift of the normalization of every fibre is smooth off the flag points. -/
  contMDiffOn_normalizationLift : ∀ b, ContMDiffOn 𝓘(ℝ, ℂ)
    (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) ∞
    (c.normalizationLift b) (flagPointSet (c.fibre b).data)ᶜ

/-! ### A remarking restricted to one fibre is an unfolding -/

namespace Remarking

variable {c} {b₀ : c.B} (R : c.Remarking b₀)

/-- **A remarking at `b₀` sends `b₀` with its auxiliary marks to `b₀`.** At that pair, `move` is
the identity of the fibre over `b₀`, and it carries the fibre over `b₀` to the fibre over the
image of `base`. -/
theorem base_center : R.base (b₀, fun j ↦ c.markSection (.inr j) b₀) = b₀ := by
  have hU : (b₀, c.normalizationLift b₀ ∘ (c.fibre b₀).marking.point ∘ Sum.inr) ∈ R.U := by
    rw [c.normalizationLift_comp_point_comp_inr]
    exact R.center_mem
  have h := c.eq_of_fibreHomeomorph _ fun z ↦ (R.fibreHomeomorph_iso _
    (c.fibre b₀).marking.point_comp_inr_mem_auxiliaryPositions hU z).trans <| by
      rw [c.normalizationLift_comp_point_comp_inr]
      exact R.move_center _ (c.family.proj_coe_fibre _)
  rwa [c.normalizationLift_comp_point_comp_inr] at h

/-- The open set of positions of the auxiliary marks of the curve over `b₀` whose lift to the
smooth locus lies in the open set of a remarking, given that the lift is continuous off the flag
points. -/
def unfoldingU (hl : ContinuousOn (c.normalizationLift b₀) (flagPointSet (c.fibre b₀).data)ᶜ) :
    TopologicalSpace.Opens (Fin r → Σ i, (c.fibre b₀).X i) :=
  ⟨(c.fibre b₀).marking.auxiliaryPositions ∩
      (fun x ↦ (b₀, c.normalizationLift b₀ ∘ x)) ⁻¹' (R.U : Set (c.B × (Fin r → c.Y))),
    ContinuousOn.isOpen_inter_preimage
      (continuousOn_const.prodMk (c.continuousOn_normalizationLift_comp hl))
      (Marking.isOpen_auxiliaryPositions _) R.U.isOpen⟩

/-- A position of the auxiliary marks is in `unfoldingU` exactly when its lift to the smooth
locus, with `b₀`, is in the open set of the remarking. -/
theorem mem_unfoldingU_iff
    {hl : ContinuousOn (c.normalizationLift b₀) (flagPointSet (c.fibre b₀).data)ᶜ}
    {x : Fin r → Σ i, (c.fibre b₀).X i} :
    x ∈ R.unfoldingU hl ↔ x ∈ (c.fibre b₀).marking.auxiliaryPositions ∧
      (b₀, c.normalizationLift b₀ ∘ x) ∈ R.U :=
  Iff.rfl

variable (hl : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) ∞
    (c.normalizationLift b₀) (flagPointSet (c.fibre b₀).data)ᶜ)

/-- A point of `unfoldingU`, lifted to the smooth locus, is a point of the open set of the
remarking and a position of new marks. -/
theorem mem_inter_newMarkPositions (x : R.unfoldingU hl.continuousOn) :
    (b₀, c.normalizationLift b₀ ∘ x.val) ∈
      (R.U : Set (c.B × (Fin r → c.Y))) ∩ c.newMarkPositions r :=
  ⟨(R.mem_unfoldingU_iff.1 x.property).2,
    c.mk_normalizationLift_comp_mem_newMarkPositions (R.mem_unfoldingU_iff.1 x.property).1⟩

/-- Lifting the points of `unfoldingU` to the smooth locus is smooth. -/
theorem contMDiff_normalizationLift_comp_val :
    ContMDiff (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ))
      (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) ∞
      (fun x : R.unfoldingU hl.continuousOn ↦ c.normalizationLift b₀ ∘ x.val) :=
  (c.contMDiffOn_normalizationLift_comp hl).comp_contMDiff contMDiff_subtypeVal
    fun x ↦ (R.mem_unfoldingU_iff.1 x.property).1

/-- **A remarking at `b₀`, restricted to the fibre over `b₀`, is an unfolding at `b₀`**, once the
lift of the normalization of the curve over `b₀` is smooth off the flag points: its open set
consists of the positions of the auxiliary marks whose lift is in the open set of the remarking,
and its base map and arrows are those of the remarking at these lifts. -/
@[expose]
def toUnfolding : c.Unfolding b₀ where
  U := R.unfoldingU hl.continuousOn
  subset_auxiliaryPositions _ hx := (R.mem_unfoldingU_iff.1 hx).1
  center_mem := R.mem_unfoldingU_iff.2
    ⟨(c.fibre b₀).marking.point_comp_inr_mem_auxiliaryPositions, by
      rw [c.normalizationLift_comp_point_comp_inr]; exact R.center_mem⟩
  base x := R.base (b₀, c.normalizationLift b₀ ∘ x.val)
  contMDiff_base := R.contMDiffOn_base.comp_contMDiff (contMDiff_const.prodMk
    (R.contMDiff_normalizationLift_comp_val hl)) (R.mem_inter_newMarkPositions hl)
  iso x := R.iso x.val (R.mem_unfoldingU_iff.1 x.property).1 (R.mem_unfoldingU_iff.1 x.property).2
  fibreHomeomorph_iso_center z := by
    refine (R.fibreHomeomorph_iso _ _ _ z).trans ?_
    dsimp only
    rw [c.normalizationLift_comp_point_comp_inr]
    exact R.move_center _ (c.family.proj_coe_fibre _)
  contMDiffOn_normalizationLift_iso := by
    refine (R.contMDiffOn_moveLift.comp
      ((contMDiff_const.prodMk
        ((R.contMDiff_normalizationLift_comp_val hl).comp contMDiff_fst)).contMDiffOn.prodMk
        (hl.comp contMDiff_snd.contMDiffOn fun p (hp : p ∈ Set.univ ×ˢ _) ↦ hp.2))
      fun p (hp : p ∈ Set.univ ×ˢ _) ↦ ⟨R.mem_inter_newMarkPositions hl p.1,
        c.proj_incl_normalizationLift b₀ hp.2⟩).congr fun p hp ↦ ?_
    have hz : (R.iso p.1.val (R.mem_unfoldingU_iff.1 p.1.property).1
        (R.mem_unfoldingU_iff.1 p.1.property).2).toIso p.2 ∉ flagPointSet _ :=
      (Iso.apply_mem_flagPointSet_iff _ _).not.mpr hp.2
    refine c.family.isOpenEmbedding_incl.injective ?_
    dsimp only [Function.comp_apply]
    rw [(c.normalizationLift_spec _ hz).1, R.fibreHomeomorph_iso,
      R.incl_moveLift _ (R.mem_inter_newMarkPositions hl p.1) _
        (c.proj_incl_normalizationLift b₀ hp.2), (c.normalizationLift_spec b₀ hp.2).1]
  continuous_fibreHomeomorph_iso := by
    refine (R.continuousOn_move.comp_continuous
      ((continuous_const.prodMk ((R.contMDiff_normalizationLift_comp_val hl).continuous.comp
        continuous_fst)).prodMk
        (continuous_subtypeVal.comp ((c.fibreHomeomorph b₀).continuous.comp
          (continuous_quotient_mk'.comp continuous_snd))))
      fun p ↦ ⟨R.mem_inter_newMarkPositions hl p.1, c.family.proj_coe_fibre _⟩).congr
      fun p ↦ (R.fibreHomeomorph_iso _ _ _ _).symm

variable {hl}

/-- A position of the auxiliary marks is in the open set of `toUnfolding` exactly when its lift to
the smooth locus, with `b₀`, is in the open set of the remarking. -/
@[simp]
theorem mem_toUnfolding_U_iff {x : Fin r → Σ i, (c.fibre b₀).X i} :
    x ∈ (R.toUnfolding hl).U ↔ x ∈ (c.fibre b₀).marking.auxiliaryPositions ∧
      (b₀, c.normalizationLift b₀ ∘ x) ∈ R.U :=
  Iff.rfl

/-- The base map of `toUnfolding` is that of the remarking at the lifted position. -/
@[simp]
theorem toUnfolding_base (x : (R.toUnfolding hl).U) :
    (R.toUnfolding hl).base x = R.base (b₀, c.normalizationLift b₀ ∘ x.val) :=
  (rfl)

/-- The arrows of `toUnfolding` are those of the remarking. -/
theorem toUnfolding_iso (x : (R.toUnfolding hl).U) :
    (R.toUnfolding hl).iso x =
      R.iso x.val (R.mem_toUnfolding_U_iff.1 x.property).1
        (R.mem_toUnfolding_U_iff.1 x.property).2 :=
  (rfl)

end Remarking

/-- **A chart with the gluing condition has unfoldings**: at each point `b` of its base, the
remarking at `b`, restricted to the fibre over `b`, is an unfolding, since the lift of the
normalization of that fibre is smooth off the flag points. -/
theorem IsGluingChart.hasUnfoldings {c : CurveChart g n r} (h : c.IsGluingChart) :
    c.HasUnfoldings :=
  c.hasUnfoldings_def.2 fun b ↦
    ⟨(h.nonempty_remarking b).some.toUnfolding (h.contMDiffOn_normalizationLift b)⟩

/-! ### Charts without auxiliary marks -/

/-- **A remarking of a chart without auxiliary marks**: there are no marks to move, so the base
point stays and the total space does not move. -/
def remarkingOfIsEmpty {c : CurveChart g n 0} (b₀ : c.B) : c.Remarking b₀ where
  U := ⊤
  center_mem := trivial
  base p := p.1
  contMDiffOn_base := contMDiff_fst.contMDiffOn
  move _ := id
  continuousOn_move := continuous_snd.continuousOn
  moveLift _ := id
  incl_moveLift _ _ _ _ := rfl
  contMDiffOn_moveLift := contMDiff_snd.contMDiffOn
  iso x hx _ := AuxiliaryIso.ofIsEmpty (Iso.refl 𝓘(ℂ) ∞ (c.fibre _).data) fun a ↦
    (Iso.refl_apply (d := (c.fibre _).data) _).trans (Marking.point_withAuxiliary_inl _ x hx a)
  fibreHomeomorph_iso x hx _ z := by
    exact congrArg (fun w ↦ (c.fibreHomeomorph _ (Quotient.mk _ w) : c.X))
      ((DFunLike.congr_fun (AuxiliaryIso.toIso_ofIsEmpty _ _) z).trans
        (Iso.refl_apply (d := (c.fibre _).data) z))
  move_center _ _ := rfl

end CurveChart

/-! ### The chart of the thrice-marked sphere -/

/-- **The chart of the thrice-marked sphere has the gluing condition**: it has no auxiliary marks,
so the base point and the total space stay put (`CurveChart.remarkingOfIsEmpty`); it has no nodes
and a base of dimension `0`, so the gluing coordinates are empty; and its lift of the
normalization is `z ↦ (b, z)`. -/
theorem isGluingChart_threePointedSphereChart : threePointedSphereChart.IsGluingChart where
  nonempty_remarking b₀ := ⟨CurveChart.remarkingOfIsEmpty b₀⟩
  exists_gluingCoordinates _ := ⟨0, Fin.elim0, Fin.elim0,
    by rw [threePointedSphereChart_nodes, Set.empty_inter]
       exact ⟨fun j ↦ j.elim0, fun j ↦ j.elim0, Set.empty_subset _⟩,
    fun j ↦ j.elim0, 0, Set.univ, Filter.univ_mem, contMDiffOn_const,
    ⟨fun _ _ _ ↦ Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _, fun _ ↦
      ⟨0, Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0) × (Fin 0 → ℂ)) _ _⟩⟩⟩
  contMDiffOn_normalizationLift := contMDiffOn_normalizationLift_threePointedSphereChart

end SymplecticGeometry

end
