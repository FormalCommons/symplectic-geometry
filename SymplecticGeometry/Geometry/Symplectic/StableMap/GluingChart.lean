/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.DeligneMumford
public import SymplecticGeometry.Geometry.Symplectic.StableMap.NormalizationLift
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Transition
public import SymplecticGeometry.Geometry.Symplectic.StableMap.ThreePointedSphere

/-!
# The gluing condition on charts of stable curves

A chart of stable curves (`SymplecticGeometry.CurveChart`) is a family of stable curves over a
manifold, with node charts `z w = t(b)` at its nodes. The analytic arguments on thickened moduli
spaces of maps need more of the chart: that the base point and the isomorphism to a fibre depend
smoothly on where the auxiliary marks are put, that the chart can be reglued at each point of its
base (its nodes moved along their branches and smoothed as `z w = τ` in Möbius coordinates, with
the plumbed curve found as a fibre), that the gluing parameters of the nodes are part of a smooth
chart of the base, and that each fibre sits smoothly in the smooth locus. The orbifold charts of
the Deligne–Mumford space with its universal curve have these properties ([RobbinSalamon2006],
Section 5 and the proof of Theorem 5.6; [McDuffSalamon2012], Appendix D, in genus zero), but a
chart in the sense of `CurveChart` need not: pulled back along a smooth homeomorphism of its base
whose inverse is not smooth, a chart is still a chart. So they are a condition on the chart,
`CurveChart.IsGluingChart`.

The regluing clause of that condition (`CurveChart.IsGluingChart.nonempty_regluing`) asks, at each
point `b₀` of the base and in all Möbius coordinates at the branches of the nodes of the curve
over `b₀`, for a regluing: the nodes are moved along their branches and smoothed as `z w = τ`, the
auxiliary marks are moved, and the plumbed curve is found as a fibre of the chart. Pardon glues
the domains of maps in the same way, at the ends of their components, and maps the glued curve
onto a fibre of the universal curve ([Pardon2016], Appendix C, §C.1).

## Main definitions

* `SymplecticGeometry.CurveChart.Remarking c b₀`: a remarking of the chart at `b₀`: for the
  positions `(b, y)` of new marks (`SymplecticGeometry.CurveChart.newMarkPositions c r`) in an open
  set around `b₀` with its auxiliary marks, a base point `base` and a map `move` of the total
  space, which carries the curve over `b` with its auxiliary marks moved to `y` onto the curve over
  `base (b, y)` by an arrow of curves; `base` and `move` are smooth off the nodes, `move` is
  continuous through them, and at `b₀` with its auxiliary marks `move` is the identity.
* `SymplecticGeometry.CurveChart.BranchCoordinates c b₀`: Möbius coordinates at the branches of the
  nodes of the curve over `b₀`, biholomorphisms from the Riemann sphere onto the components that
  send `0` to the flag points, with disjoint discs of radius `2` free of marks.
* `SymplecticGeometry.CurveChart.Regluing ζ`: a regluing of the chart in the coordinates `ζ`: for
  parameters `(σ, τ, x)` that move the nodes, glue them and move the auxiliary marks, a base point
  `base` and a map `glue` from the plumbed domain onto the fibre over it, which identifies exactly
  the points that the plumbing relation relates; continuous in all parameters for points of the
  thick domain (`SymplecticGeometry.CurveChart.BranchCoordinates.thickDomain`), which stays off
  the discs of radius `√‖τ f‖` at the glued nodes; smooth in the marks
  and the point off the nodes that stay, and the map of the curve over `b₀` onto its fibre at
  `(0, 0, x₀)`.
* `SymplecticGeometry.CurveChart.IsGluingChart c`: the chart has a remarking at every point of its
  base, a regluing at every point of its base in all Möbius coordinates, gluing coordinates near
  every fibre (node charts `SymplecticGeometry.IsNodeChart` at its
  nodes whose gluing parameters, with further smooth functions, have a bijective differential).

## Main results

* `SymplecticGeometry.CurveChart.Remarking.base_center`: a remarking at `b₀` sends `b₀` with its
  auxiliary marks to `b₀`.
* `SymplecticGeometry.CurveChart.Remarking.toUnfolding`: a remarking at `b`, restricted to the
  fibre over `b`, is an unfolding at `b` (`SymplecticGeometry.CurveChart.Unfolding`), since the
  lift of the normalization of that fibre is smooth off the flag points
  (`SymplecticGeometry.CurveChart.contMDiffOn_normalizationLift_comp`).
* `SymplecticGeometry.CurveChart.BranchCoordinates.isCompact_thickDomain`: the thick domain is
  compact, so it is a compact space.
* `SymplecticGeometry.CurveChart.BranchCoordinates.exists_mem_thickDomain_of_mem_plumbedDomain`:
  for `‖σ e‖ < 1` and `‖τ f‖ < 1`, every point of the plumbed domain is a point of the thick
  domain or related to one by the plumbing relation.
* `SymplecticGeometry.CurveChart.Regluing.base_center`: a regluing at `b₀` sends `(0, 0, x₀)` to
  `b₀`.
* `SymplecticGeometry.CurveChart.Regluing.toUnfolding`: at `σ = 0` and `τ = 0` a regluing at `b₀`
  is an unfolding at `b₀`.
* `SymplecticGeometry.CurveChart.regluingOfIsEmpty`: the regluing at a fibre without nodes in a
  chart without auxiliary marks, and `SymplecticGeometry.nonempty_regluing_threePointedSphereChart`,
  its instance for the chart of the thrice-marked sphere.
* `SymplecticGeometry.CurveChart.IsGluingChart.hasUnfoldings`: a chart with the gluing condition
  has unfoldings.
* `SymplecticGeometry.isGluingChart_threePointedSphereChart`: the chart of the thrice-marked
  sphere has the gluing condition: it has no auxiliary marks, no nodes, and a base of dimension
  `0`, so its remarkings and regluings leave the base point where it is.

## References

* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], Section 5.
* [D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed.,
  AMS (2012)][McDuffSalamon2012], Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], §9.1 and Appendix C.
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
(`CurveChart.Remarking.toUnfolding`). -/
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
smooth locus lies in the open set of a remarking. -/
def unfoldingU : TopologicalSpace.Opens (Fin r → Σ i, (c.fibre b₀).X i) :=
  ⟨(c.fibre b₀).marking.auxiliaryPositions ∩
      (fun x ↦ (b₀, c.normalizationLift b₀ ∘ x)) ⁻¹' (R.U : Set (c.B × (Fin r → c.Y))),
    ContinuousOn.isOpen_inter_preimage
      (continuousOn_const.prodMk c.continuousOn_normalizationLift_comp)
      (Marking.isOpen_auxiliaryPositions _) R.U.isOpen⟩

/-- A position of the auxiliary marks is in `unfoldingU` exactly when its lift to the smooth
locus, with `b₀`, is in the open set of the remarking. -/
theorem mem_unfoldingU_iff {x : Fin r → Σ i, (c.fibre b₀).X i} :
    x ∈ R.unfoldingU ↔ x ∈ (c.fibre b₀).marking.auxiliaryPositions ∧
      (b₀, c.normalizationLift b₀ ∘ x) ∈ R.U :=
  Iff.rfl

/-- A point of `unfoldingU`, lifted to the smooth locus, is a point of the open set of the
remarking and a position of new marks. -/
theorem mem_inter_newMarkPositions (x : R.unfoldingU) :
    (b₀, c.normalizationLift b₀ ∘ x.val) ∈
      (R.U : Set (c.B × (Fin r → c.Y))) ∩ c.newMarkPositions r :=
  ⟨(R.mem_unfoldingU_iff.1 x.property).2,
    c.mk_normalizationLift_comp_mem_newMarkPositions (R.mem_unfoldingU_iff.1 x.property).1⟩

/-- Lifting the points of `unfoldingU` to the smooth locus is smooth. -/
theorem contMDiff_normalizationLift_comp_val :
    ContMDiff (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ))
      (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) ∞
      (fun x : R.unfoldingU ↦ c.normalizationLift b₀ ∘ x.val) :=
  (c.contMDiffOn_normalizationLift_comp b₀).comp_contMDiff contMDiff_subtypeVal
    fun x ↦ (R.mem_unfoldingU_iff.1 x.property).1

/-- **A remarking at `b₀`, restricted to the fibre over `b₀`, is an unfolding at `b₀`**: its open
set consists of the positions of the auxiliary marks whose lift is in the open set of the
remarking, and its base map and arrows are those of the remarking at these lifts. -/
@[expose]
def toUnfolding : c.Unfolding b₀ where
  U := R.unfoldingU
  subset_auxiliaryPositions _ hx := (R.mem_unfoldingU_iff.1 hx).1
  center_mem := R.mem_unfoldingU_iff.2
    ⟨(c.fibre b₀).marking.point_comp_inr_mem_auxiliaryPositions, by
      rw [c.normalizationLift_comp_point_comp_inr]; exact R.center_mem⟩
  base x := R.base (b₀, c.normalizationLift b₀ ∘ x.val)
  contMDiff_base := R.contMDiffOn_base.comp_contMDiff (contMDiff_const.prodMk
    R.contMDiff_normalizationLift_comp_val) R.mem_inter_newMarkPositions
  iso x := R.iso x.val (R.mem_unfoldingU_iff.1 x.property).1 (R.mem_unfoldingU_iff.1 x.property).2
  pointOf_iso_center z := by
    refine (c.pointOf_def _ z).trans ?_
    refine (R.fibreHomeomorph_iso _ _ _ z).trans ?_
    dsimp only
    rw [c.normalizationLift_comp_point_comp_inr]
    exact R.move_center _ (c.family.proj_coe_fibre _)
  contMDiffOn_normalizationLift_iso := by
    refine (R.contMDiffOn_moveLift.comp
      ((contMDiff_const.prodMk
        (R.contMDiff_normalizationLift_comp_val.comp contMDiff_fst)).contMDiffOn.prodMk
        ((c.contMDiffOn_normalizationLift b₀).comp contMDiff_snd.contMDiffOn
          fun p (hp : p ∈ Set.univ ×ˢ _) ↦ hp.2))
      fun p (hp : p ∈ Set.univ ×ˢ _) ↦ ⟨R.mem_inter_newMarkPositions p.1,
        c.proj_incl_normalizationLift b₀ hp.2⟩).congr fun p hp ↦ ?_
    have hz : (R.iso p.1.val (R.mem_unfoldingU_iff.1 p.1.property).1
        (R.mem_unfoldingU_iff.1 p.1.property).2).toIso p.2 ∉ flagPointSet _ :=
      (Iso.apply_mem_flagPointSet_iff _ _).not.mpr hp.2
    refine c.family.isOpenEmbedding_incl.injective ?_
    dsimp only [Function.comp_apply]
    rw [c.incl_normalizationLift _ hz, R.fibreHomeomorph_iso,
      R.incl_moveLift _ (R.mem_inter_newMarkPositions p.1) _
        (c.proj_incl_normalizationLift b₀ hp.2), c.incl_normalizationLift b₀ hp.2]
  continuous_fibreHomeomorph_iso := by
    refine (R.continuousOn_move.comp_continuous
      ((continuous_const.prodMk (R.contMDiff_normalizationLift_comp_val.continuous.comp
        continuous_fst)).prodMk
        (continuous_subtypeVal.comp ((c.fibreHomeomorph b₀).continuous.comp
          (continuous_quotient_mk'.comp continuous_snd))))
      fun p ↦ ⟨R.mem_inter_newMarkPositions p.1, c.family.proj_coe_fibre _⟩).congr
      fun p ↦ (R.fibreHomeomorph_iso _ _ _ _).symm

/-- A position of the auxiliary marks is in the open set of `toUnfolding` exactly when its lift to
the smooth locus, with `b₀`, is in the open set of the remarking. -/
@[simp]
theorem mem_toUnfolding_U_iff {x : Fin r → Σ i, (c.fibre b₀).X i} :
    x ∈ R.toUnfolding.U ↔ x ∈ (c.fibre b₀).marking.auxiliaryPositions ∧
      (b₀, c.normalizationLift b₀ ∘ x) ∈ R.U :=
  Iff.rfl

/-- The base map of `toUnfolding` is that of the remarking at the lifted position. -/
@[simp]
theorem toUnfolding_base (x : R.toUnfolding.U) :
    R.toUnfolding.base x = R.base (b₀, c.normalizationLift b₀ ∘ x.val) :=
  (rfl)

/-- The arrows of `toUnfolding` are those of the remarking. -/
theorem toUnfolding_iso (x : R.toUnfolding.U) :
    R.toUnfolding.iso x =
      R.iso x.val (R.mem_toUnfolding_U_iff.1 x.property).1
        (R.mem_toUnfolding_U_iff.1 x.property).2 :=
  (rfl)

end Remarking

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

/-! ### Möbius coordinates at the branches of the nodes -/

/-- **Möbius coordinates at the branches of the nodes of the curve over `b₀`**: for each branch
`e = (f, s)` of a node, that is each flag `f` of the curve over `b₀` and side `s`, a
biholomorphism `coord e` from the Riemann sphere onto the component of the flag point
`flagPoint (c.fibre b₀).data e`, which sends `0` to that flag point, such that the images of the
closed disc of radius `2` about `0` under the coordinates are pairwise disjoint, and the image for
`e` contains no mark and no flag point other than that of `e`. -/
structure BranchCoordinates (b₀ : c.B) where
  /-- The coordinate at the branch `e`, onto the component of its flag point. -/
  coord : ∀ e : (c.fibre b₀).Flag × Bool,
    OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ), 𝓘(ℂ)⟯ (c.fibre b₀).X (flagPoint (c.fibre b₀).data e).1
  /-- The coordinate at the branch `e` sends `0` to the flag point of `e`. -/
  mk_coord_zero : ∀ e, (⟨_, coord e ((0 : ℂ) : OnePoint ℂ)⟩ : Σ i, (c.fibre b₀).X i) =
    flagPoint (c.fibre b₀).data e
  /-- The images of the closed disc of radius `2` at different branches are disjoint. -/
  pairwise_disjoint : Pairwise fun e e' ↦
    Disjoint ((fun w : ℂ ↦ (⟨_, coord e w⟩ : Σ i, (c.fibre b₀).X i)) '' Metric.closedBall 0 2)
      ((fun w : ℂ ↦ (⟨_, coord e' w⟩ : Σ i, (c.fibre b₀).X i)) '' Metric.closedBall 0 2)
  /-- The image of the closed disc of radius `2` at a branch contains no mark. -/
  point_notMem : ∀ k e, (c.fibre b₀).marking.point k ∉
    (fun w : ℂ ↦ (⟨_, coord e w⟩ : Σ i, (c.fibre b₀).X i)) '' Metric.closedBall 0 2
  /-- The image of the closed disc of radius `2` at a branch contains no other flag point. -/
  flagPoint_notMem : ∀ e e', e' ≠ e → flagPoint (c.fibre b₀).data e' ∉
    (fun w : ℂ ↦ (⟨_, coord e w⟩ : Σ i, (c.fibre b₀).X i)) '' Metric.closedBall 0 2

/-- **The parameters of a regluing at `b₀`**: triples `(σ, τ, x)` of a complex number `σ e` for
each branch `e` of a node of the curve over `b₀`, which moves the node on that branch, a complex
number `τ f` for each flag `f`, the gluing parameter of its node, and a tuple `x` of points of the
normalization, the auxiliary marks. -/
abbrev ReglueParam (b₀ : c.B) : Type :=
  ((c.fibre b₀).Flag × Bool → ℂ) × ((c.fibre b₀).Flag → ℂ) × (Fin r → Σ i, (c.fibre b₀).X i)

namespace BranchCoordinates

variable {c} {b₀ : c.B} (ζ : c.BranchCoordinates b₀)

/-- The point of the normalization with coordinate `w` at the branch `e`. -/
def pt (e : (c.fibre b₀).Flag × Bool) (w : ℂ) : Σ i, (c.fibre b₀).X i :=
  ⟨_, ζ.coord e w⟩

theorem pt_def (e : (c.fibre b₀).Flag × Bool) (w : ℂ) : ζ.pt e w = ⟨_, ζ.coord e w⟩ :=
  (rfl)

/-- Distinct coordinates at a branch give distinct points of the normalization. -/
theorem pt_injective (e : (c.fibre b₀).Flag × Bool) : Function.Injective (ζ.pt e) := by
  intro w w' h
  rw [pt_def, pt_def, Sigma.mk.inj_iff] at h
  exact OnePoint.coe_injective ((ζ.coord e).injective (eq_of_heq h.2))

/-- The point with coordinate `0` at a branch is its flag point. -/
@[simp]
theorem pt_zero (e : (c.fibre b₀).Flag × Bool) : ζ.pt e 0 = flagPoint (c.fibre b₀).data e :=
  ζ.mk_coord_zero e

/-- The coordinate at a branch, read in the normalization, is continuous. -/
theorem continuous_pt (e : (c.fibre b₀).Flag × Bool) : Continuous (ζ.pt e) :=
  continuous_sigmaMk.comp ((ζ.coord e).continuous.comp OnePoint.continuous_coe)

/-- The coordinate at a branch, read in the normalization, is an open embedding of `ℂ`. -/
theorem isOpenEmbedding_pt (e : (c.fibre b₀).Flag × Bool) :
    Topology.IsOpenEmbedding (ζ.pt e) :=
  Topology.IsOpenEmbedding.sigmaMk.comp
    ((ζ.coord e).toHomeomorph.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe)

/-- The image of the closed disc of radius `2` about `0` at the branch `e`. -/
def disc (e : (c.fibre b₀).Flag × Bool) : Set (Σ i, (c.fibre b₀).X i) :=
  ζ.pt e '' Metric.closedBall 0 2

theorem disc_def (e : (c.fibre b₀).Flag × Bool) : ζ.disc e = ζ.pt e '' Metric.closedBall 0 2 :=
  (rfl)

/-- The point with coordinate `w` at a branch lies in the disc there exactly when `‖w‖ ≤ 2`. -/
@[simp]
theorem pt_mem_disc_iff {e : (c.fibre b₀).Flag × Bool} {w : ℂ} :
    ζ.pt e w ∈ ζ.disc e ↔ ‖w‖ ≤ 2 := by
  rw [disc_def, (ζ.pt_injective e).mem_set_image, mem_closedBall_zero_iff]

/-- The point with coordinate `w` at a branch lies in the disc there when `‖w‖ ≤ 2`. -/
theorem pt_mem_disc {e : (c.fibre b₀).Flag × Bool} {w : ℂ} (hw : ‖w‖ ≤ 2) :
    ζ.pt e w ∈ ζ.disc e :=
  ζ.pt_mem_disc_iff.2 hw

/-- The flag point of a branch lies in the disc there. -/
@[simp]
theorem flagPoint_mem_disc (e : (c.fibre b₀).Flag × Bool) :
    flagPoint (c.fibre b₀).data e ∈ ζ.disc e := by
  rw [← ζ.pt_zero e]
  exact ζ.pt_mem_disc (by simp)

/-- The discs at the branches are compact. -/
theorem isCompact_disc (e : (c.fibre b₀).Flag × Bool) : IsCompact (ζ.disc e) :=
  (isCompact_closedBall 0 2).image (ζ.continuous_pt e)

/-- The discs at two different branches are disjoint. -/
theorem disjoint_disc {e e' : (c.fibre b₀).Flag × Bool} (h : e ≠ e') :
    Disjoint (ζ.disc e) (ζ.disc e') :=
  ζ.pairwise_disjoint h

/-- No mark lies in the disc at a branch. -/
theorem point_notMem_disc (k : Fin n ⊕ Fin r) (e : (c.fibre b₀).Flag × Bool) :
    (c.fibre b₀).marking.point k ∉ ζ.disc e :=
  ζ.point_notMem k e

/-- The disc at a branch contains no flag point other than that of the branch. -/
theorem flagPoint_notMem_disc {e e' : (c.fibre b₀).Flag × Bool} (h : e' ≠ e) :
    flagPoint (c.fibre b₀).data e' ∉ ζ.disc e :=
  ζ.flagPoint_notMem e e' h

/-- **The parameters of a regluing**: the triples `(σ, τ, x)` with `‖σ e‖ < 1` at every branch,
`‖τ f‖ < 1` at every flag, and `x` a position of the auxiliary marks off the discs of radius `2`
at the branches. -/
def parameters : Set (ReglueParam c b₀) :=
  {p | (∀ e, ‖p.1 e‖ < 1) ∧ (∀ f, ‖p.2.1 f‖ < 1) ∧
    p.2.2 ∈ (c.fibre b₀).marking.auxiliaryPositions ∧ ∀ j e, p.2.2 j ∉ ζ.disc e}

theorem mem_parameters_iff {p : ReglueParam c b₀} :
    p ∈ ζ.parameters ↔ (∀ e, ‖p.1 e‖ < 1) ∧ (∀ f, ‖p.2.1 f‖ < 1) ∧
      p.2.2 ∈ (c.fibre b₀).marking.auxiliaryPositions ∧ ∀ j e, p.2.2 j ∉ ζ.disc e :=
  Iff.rfl

/-- The present position of the auxiliary marks, with no move of the nodes and no gluing, is a
parameter. -/
theorem zero_zero_mem_parameters :
    ((0, 0, (c.fibre b₀).marking.point ∘ Sum.inr) : ReglueParam c b₀) ∈ ζ.parameters :=
  ⟨fun _ ↦ by simp, fun _ ↦ by simp,
    (c.fibre b₀).marking.point_comp_inr_mem_auxiliaryPositions,
    fun j e ↦ ζ.point_notMem_disc (.inr j) e⟩

/-- **The parameters of a regluing form an open set**: the bounds on `σ` and `τ` are open
conditions, the positions of the auxiliary marks form an open set, and the discs of radius `2` at
the branches are compact. -/
theorem isOpen_parameters : IsOpen ζ.parameters := by
  have hx : Continuous fun p : ReglueParam c b₀ ↦ p.2.2 := continuous_snd.snd
  have h : ζ.parameters = (⋂ e, {p : ReglueParam c b₀ | ‖p.1 e‖ < 1}) ∩
      ((⋂ f, {p : ReglueParam c b₀ | ‖p.2.1 f‖ < 1}) ∩
        ((fun p : ReglueParam c b₀ ↦ p.2.2) ⁻¹' (c.fibre b₀).marking.auxiliaryPositions ∩
          ⋂ j, ⋂ e, {p : ReglueParam c b₀ | p.2.2 j ∉ ζ.disc e})) := by
    ext p
    simp only [mem_parameters_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Set.mem_preimage]
  rw [h]
  exact (isOpen_iInter_of_finite fun e ↦ isOpen_lt
      ((continuous_apply e).comp continuous_fst).norm continuous_const).inter
    ((isOpen_iInter_of_finite fun f ↦ isOpen_lt
      ((continuous_apply f).comp continuous_snd.fst).norm continuous_const).inter
    (((Marking.isOpen_auxiliaryPositions _).preimage hx).inter
      (isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun e ↦
        (ζ.isCompact_disc e).isClosed.isOpen_compl.preimage ((continuous_apply j).comp hx))))

/-- **The plumbed domain** of the parameters `(σ, τ)`: the points of the normalization that lie
in no core `pt e '' closedBall (σ e) ‖τ e.1‖` of a branch `e` whose node is glued, `τ e.1 ≠ 0`. -/
def plumbedDomain (σ : (c.fibre b₀).Flag × Bool → ℂ) (τ : (c.fibre b₀).Flag → ℂ) :
    Set (Σ i, (c.fibre b₀).X i) :=
  {z | ∀ e, τ e.1 ≠ 0 → z ∉ ζ.pt e '' Metric.closedBall (σ e) ‖τ e.1‖}

theorem mem_plumbedDomain_iff {σ : (c.fibre b₀).Flag × Bool → ℂ} {τ : (c.fibre b₀).Flag → ℂ}
    {z : Σ i, (c.fibre b₀).X i} :
    z ∈ ζ.plumbedDomain σ τ ↔ ∀ e, τ e.1 ≠ 0 → z ∉ ζ.pt e '' Metric.closedBall (σ e) ‖τ e.1‖ :=
  Iff.rfl

/-- Without gluing, the plumbed domain is the whole normalization. -/
@[simp]
theorem plumbedDomain_zero (σ : (c.fibre b₀).Flag × Bool → ℂ) : ζ.plumbedDomain σ 0 = .univ :=
  Set.eq_univ_of_forall fun _ _ h ↦ (h rfl).elim

/-- For `‖σ e‖ < 1` and `‖τ f‖ < 1`, a point outside the discs of radius `2` at the branches lies
in the plumbed domain: the closed disc of radius `‖τ e.1‖` about `σ e` lies in the closed disc of
radius `2` about `0`. -/
theorem mem_plumbedDomain_of_forall_notMem_disc {σ : (c.fibre b₀).Flag × Bool → ℂ}
    {τ : (c.fibre b₀).Flag → ℂ} (hσ : ∀ e, ‖σ e‖ < 1) (hτ : ∀ f, ‖τ f‖ < 1)
    {z : Σ i, (c.fibre b₀).X i} (hz : ∀ e, z ∉ ζ.disc e) : z ∈ ζ.plumbedDomain σ τ := by
  refine fun e _ hmem ↦ hz e ?_
  rw [disc_def]
  refine Set.image_mono (Metric.closedBall_subset_closedBall' ?_) hmem
  rw [dist_zero_right]
  linarith [hσ e, hτ e.1]

/-- **The thick domain** of the parameters `(σ, τ)`: the points of the normalization that lie in
no open disc `pt e '' ball (σ e) √‖τ e.1‖` of a branch `e` whose node is glued, `τ e.1 ≠ 0`.
Of the two points `σ e + u` and `σ e' + u'` with `u * u' = τ e.1` that a neck identifies, one
has `‖u‖ ≥ √‖τ e.1‖` or `‖u'‖ ≥ √‖τ e.1‖`. A regluing is continuous on this domain
(`Regluing`); on the whole plumbed domain none is, when the curve over `b₀` has a node. -/
def thickDomain (σ : (c.fibre b₀).Flag × Bool → ℂ) (τ : (c.fibre b₀).Flag → ℂ) :
    Set (Σ i, (c.fibre b₀).X i) :=
  {z | ∀ e, τ e.1 ≠ 0 → z ∉ ζ.pt e '' Metric.ball (σ e) √‖τ e.1‖}

theorem mem_thickDomain_iff {σ : (c.fibre b₀).Flag × Bool → ℂ} {τ : (c.fibre b₀).Flag → ℂ}
    {z : Σ i, (c.fibre b₀).X i} :
    z ∈ ζ.thickDomain σ τ ↔ ∀ e, τ e.1 ≠ 0 → z ∉ ζ.pt e '' Metric.ball (σ e) √‖τ e.1‖ :=
  Iff.rfl

/-- Without gluing, the thick domain is the whole normalization. -/
@[simp]
theorem thickDomain_zero (σ : (c.fibre b₀).Flag × Bool → ℂ) : ζ.thickDomain σ 0 = .univ :=
  Set.eq_univ_of_forall fun _ _ h ↦ (h rfl).elim

/-- For gluing parameters of norm less than `1`, the thick domain lies in the plumbed domain:
the core of radius `‖τ f‖` lies in the open disc of radius `√‖τ f‖`. -/
theorem thickDomain_subset_plumbedDomain {σ : (c.fibre b₀).Flag × Bool → ℂ}
    {τ : (c.fibre b₀).Flag → ℂ} (hτ : ∀ f, ‖τ f‖ < 1) :
    ζ.thickDomain σ τ ⊆ ζ.plumbedDomain σ τ := fun _ hz e he hmem ↦
  hz e he (Set.image_mono (Metric.closedBall_subset_ball ((Real.lt_sqrt (norm_nonneg _)).2
    (pow_lt_self_of_lt_one₀ (norm_pos_iff.2 he) (hτ e.1) one_lt_two))) hmem)

/-- **The thick domain is closed**: it is the complement of finitely many images of open discs
under the coordinates at the branches, which are open embeddings. -/
theorem isClosed_thickDomain (σ : (c.fibre b₀).Flag × Bool → ℂ) (τ : (c.fibre b₀).Flag → ℂ) :
    IsClosed (ζ.thickDomain σ τ) := by
  have h : ζ.thickDomain σ τ =
      ⋂ e, ⋂ (_ : τ e.1 ≠ 0), (ζ.pt e '' Metric.ball (σ e) √‖τ e.1‖)ᶜ := by
    ext z
    simp only [mem_thickDomain_iff, Set.mem_iInter, Set.mem_compl_iff]
  rw [h]
  exact isClosed_iInter fun e ↦ isClosed_iInter fun _ ↦
    ((ζ.isOpenEmbedding_pt e).isOpenMap _ Metric.isOpen_ball).isClosed_compl

/-- **The thick domain is compact**, as a closed set of the compact normalization of the curve
over `b₀`. -/
theorem isCompact_thickDomain (σ : (c.fibre b₀).Flag × Bool → ℂ) (τ : (c.fibre b₀).Flag → ℂ) :
    IsCompact (ζ.thickDomain σ τ) :=
  (ζ.isClosed_thickDomain σ τ).isCompact

/-- The thick domain, with the subspace topology, is a compact space. -/
instance (σ : (c.fibre b₀).Flag × Bool → ℂ) (τ : (c.fibre b₀).Flag → ℂ) :
    CompactSpace (ζ.thickDomain σ τ) :=
  isCompact_iff_compactSpace.1 (ζ.isCompact_thickDomain σ τ)

/-- **The nodes that stay** at the parameters `(σ, τ)`: the moved points `pt e (σ e)` of the
branches `e` whose node is not glued, `τ e.1 = 0`. -/
def remainingNodes (σ : (c.fibre b₀).Flag × Bool → ℂ) (τ : (c.fibre b₀).Flag → ℂ) :
    Set (Σ i, (c.fibre b₀).X i) :=
  {z | ∃ e, τ e.1 = 0 ∧ z = ζ.pt e (σ e)}

theorem mem_remainingNodes_iff {σ : (c.fibre b₀).Flag × Bool → ℂ} {τ : (c.fibre b₀).Flag → ℂ}
    {z : Σ i, (c.fibre b₀).X i} :
    z ∈ ζ.remainingNodes σ τ ↔ ∃ e, τ e.1 = 0 ∧ z = ζ.pt e (σ e) :=
  Iff.rfl

/-- Without moves and without gluing, the nodes that stay are at the flag points. -/
@[simp]
theorem remainingNodes_zero_zero : ζ.remainingNodes 0 0 = flagPointSet (c.fibre b₀).data := by
  ext z
  simp [mem_remainingNodes_iff, flagPointSet_eq_range, eq_comm]

/-- **The plumbing relation** at the parameters `(σ, τ)`: it relates `pt e (σ e + u)` to
`pt e' (σ e' + u')`, for a branch `e` and the other branch `e'` of its node, when `‖u‖ < 1`,
`‖u'‖ < 1` and `u * u' = τ e.1`, with `u = u' = 0` when the node is not glued. -/
def PlumbingRel (σ : (c.fibre b₀).Flag × Bool → ℂ) (τ : (c.fibre b₀).Flag → ℂ)
    (z z' : Σ i, (c.fibre b₀).X i) : Prop :=
  ∃ (e : (c.fibre b₀).Flag × Bool) (u u' : ℂ), ‖u‖ < 1 ∧ ‖u'‖ < 1 ∧ u * u' = τ e.1 ∧
    (τ e.1 = 0 → u = 0 ∧ u' = 0) ∧ z = ζ.pt e (σ e + u) ∧
      z' = ζ.pt (e.1, !e.2) (σ (e.1, !e.2) + u')

theorem plumbingRel_def (σ : (c.fibre b₀).Flag × Bool → ℂ) (τ : (c.fibre b₀).Flag → ℂ)
    (z z' : Σ i, (c.fibre b₀).X i) :
    ζ.PlumbingRel σ τ z z' ↔ ∃ (e : (c.fibre b₀).Flag × Bool) (u u' : ℂ), ‖u‖ < 1 ∧ ‖u'‖ < 1 ∧
      u * u' = τ e.1 ∧ (τ e.1 = 0 → u = 0 ∧ u' = 0) ∧ z = ζ.pt e (σ e + u) ∧
        z' = ζ.pt (e.1, !e.2) (σ (e.1, !e.2) + u') :=
  Iff.rfl

/-- The plumbing relation is symmetric. -/
theorem PlumbingRel.symm {σ : (c.fibre b₀).Flag × Bool → ℂ} {τ : (c.fibre b₀).Flag → ℂ}
    {z z' : Σ i, (c.fibre b₀).X i} (h : ζ.PlumbingRel σ τ z z') : ζ.PlumbingRel σ τ z' z := by
  obtain ⟨⟨f, s⟩, u, u', hu, hu', huu', h0, rfl, rfl⟩ := h
  exact ⟨(f, !s), u', u, hu', hu, by rwa [mul_comm], fun h ↦ (h0 h).symm, rfl, by
    simp only [Bool.not_not]⟩

/-- Without a flag, the plumbing relation relates no points. -/
theorem not_plumbingRel_of_isEmpty [IsEmpty (c.fibre b₀).Flag]
    (σ : (c.fibre b₀).Flag × Bool → ℂ) (τ : (c.fibre b₀).Flag → ℂ)
    (z z' : Σ i, (c.fibre b₀).X i) : ¬ ζ.PlumbingRel σ τ z z' :=
  fun ⟨e, _⟩ ↦ isEmptyElim e.1

/-- **Every point of the plumbed domain is a point of the thick domain, or related to one.** For
`‖σ e‖ < 1` and `‖τ f‖ < 1`, a point `z` of the plumbed domain that is not in the thick domain is
`pt e (σ e + u)` with `‖τ e.1‖ < ‖u‖ < √‖τ e.1‖`, and the plumbing relation relates it to the
point `pt (e.1, !e.2) (σ (e.1, !e.2) + τ e.1 / u)` of the opposite branch, which lies in the thick
domain. -/
theorem exists_mem_thickDomain_of_mem_plumbedDomain {σ : (c.fibre b₀).Flag × Bool → ℂ}
    {τ : (c.fibre b₀).Flag → ℂ} (hσ : ∀ e, ‖σ e‖ < 1) (hτ : ∀ f, ‖τ f‖ < 1)
    {z : Σ i, (c.fibre b₀).X i} (hz : z ∈ ζ.plumbedDomain σ τ) :
    ∃ z' ∈ ζ.thickDomain σ τ, z' = z ∨ ζ.PlumbingRel σ τ z z' := by
  by_cases h : z ∈ ζ.thickDomain σ τ
  · exact ⟨z, h, .inl rfl⟩
  simp only [mem_thickDomain_iff, not_forall, not_not] at h
  obtain ⟨e, he, w, hw, rfl⟩ := h
  have hsqrt : ∀ f, √‖τ f‖ < 1 := fun f ↦
    (Real.sqrt_lt' one_pos).2 (by rw [one_pow]; exact hτ f)
  have hτ0 : 0 < ‖τ e.1‖ := norm_pos_iff.2 he
  -- The point is `pt e (σ e + u)` with `‖τ e.1‖ < ‖u‖ < √‖τ e.1‖`.
  set u := w - σ e with hu_def
  have hu_lt : ‖u‖ < √‖τ e.1‖ := by rwa [Metric.mem_ball, dist_eq_norm] at hw
  have hu_gt : ‖τ e.1‖ < ‖u‖ := lt_of_not_ge fun hle ↦
    ζ.mem_plumbedDomain_iff.1 hz e he ⟨w, by rwa [Metric.mem_closedBall, dist_eq_norm], rfl⟩
  have hu0 : 0 < ‖u‖ := hτ0.trans hu_gt
  -- The point of the opposite branch, at `u' = τ e.1 / u`, with `√‖τ e.1‖ < ‖u'‖ < 1`.
  set e' : (c.fibre b₀).Flag × Bool := (e.1, !e.2)
  set u' := τ e.1 / u
  have hu' : ‖u'‖ = ‖τ e.1‖ / ‖u‖ := norm_div _ _
  have hu'_lt : ‖u'‖ < 1 := by rwa [hu', div_lt_one hu0]
  have hu'_gt : √‖τ e.1‖ < ‖u'‖ := by
    rw [hu', lt_div_iff₀ hu0]
    calc √‖τ e.1‖ * ‖u‖ < √‖τ e.1‖ * √‖τ e.1‖ :=
          mul_lt_mul_of_pos_left hu_lt (Real.sqrt_pos.2 hτ0)
      _ = ‖τ e.1‖ := Real.mul_self_sqrt (norm_nonneg _)
  refine ⟨ζ.pt e' (σ e' + u'), ?_, .inr ⟨e, u, u', hu_lt.trans (hsqrt _), hu'_lt,
    mul_div_cancel₀ _ (norm_pos_iff.1 hu0), fun h ↦ (he h).elim, by rw [hu_def, add_sub_cancel],
    rfl⟩⟩
  refine ζ.mem_thickDomain_iff.2 fun e'' _ ⟨v, hv, hveq⟩ ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm] at hv
  by_cases hee : e'' = e'
  · subst hee
    rw [ζ.pt_injective _ hveq, add_sub_cancel_left] at hv
    exact (hu'_gt.trans hv).false
  · -- Otherwise the two points lie in the disjoint discs at `e''` and `e'`.
    refine (ζ.disjoint_disc hee).ne_of_mem (ζ.pt_mem_disc ?_) (ζ.pt_mem_disc ?_) hveq
    · calc ‖v‖ = ‖σ e'' + (v - σ e'')‖ := by rw [add_sub_cancel]
        _ ≤ ‖σ e''‖ + ‖v - σ e''‖ := norm_add_le _ _
        _ ≤ 2 := by linarith [hσ e'', hsqrt e''.1]
    · calc ‖σ e' + u'‖ ≤ ‖σ e'‖ + ‖u'‖ := norm_add_le _ _
        _ ≤ 2 := by linarith [hσ e']

end BranchCoordinates

/-! ### Regluings -/

/-- **A regluing of a chart at `b₀` in the Möbius coordinates `ζ`**: a way to move the nodes of
the curve over `b₀` along their branches, to smooth them, and to move its auxiliary marks, and to
find the resulting curve as a fibre of the chart.

* `U` is an open set of parameters `p = (σ, τ, x)` (`BranchCoordinates.parameters`) around
  `(0, 0, x₀)`, with `x₀` the auxiliary marks of the curve over `b₀`.
* `base p` is the point of the base over which the plumbed curve lies: continuous in `p`, and
  smooth in `x` for fixed `(σ, τ)`.
* `glue p` maps the plumbed domain of `(σ, τ)` onto the fibre over `base p`, identifying two
  distinct points exactly when the plumbing relation relates them, so that it is the map of the
  plumbed curve onto that fibre; it sends the ordered marks and the points `x j` to the marks
  over `base p`, and it is continuous in `(p, z)` for `z` in the thick domain of `(σ, τ)`
  (`BranchCoordinates.thickDomain`), nodes included. When the curve over `b₀` has a node, no
  such map is continuous on the whole plumbed domain.
* Off the nodes that stay, `glue p` is `incl ∘ glueLift p`, with `glueLift p` holomorphic into the
  smooth locus, and smooth in `(x, z)` for fixed `(σ, τ)`.
* At `(0, 0, x)`, `glue` is the map of glued curves of an arrow `iso x` from the curve over `b₀`
  with its auxiliary marks moved to `x`, and at `(0, 0, x₀)` it is the map of the curve over
  `b₀` onto its fibre; hence `base` is `b₀` there (`CurveChart.Regluing.base_center`).

At `σ = 0` and `τ = 0` a regluing is an unfolding at `b₀` (`CurveChart.Regluing.toUnfolding`). -/
structure Regluing {b₀ : c.B} (ζ : c.BranchCoordinates b₀) where
  /-- The open set of parameters. -/
  U : TopologicalSpace.Opens (ReglueParam c b₀)
  /-- The points of `U` are parameters. -/
  subset_parameters : (U : Set (ReglueParam c b₀)) ⊆ ζ.parameters
  /-- No move of the nodes, no gluing and the present auxiliary marks are a point of `U`. -/
  center_mem : ((0, 0, (c.fibre b₀).marking.point ∘ Sum.inr) : ReglueParam c b₀) ∈ U
  /-- The base point of the plumbed curve. -/
  base : ReglueParam c b₀ → c.B
  /-- The base point depends continuously on the parameters. -/
  continuousOn_base : ContinuousOn base U
  /-- For fixed `(σ, τ)`, the base point depends smoothly on the auxiliary marks. -/
  contMDiffOn_base : ∀ σ τ, ContMDiffOn (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ))
    𝓘(ℝ, CurveChartModel g n r) ∞ (fun x ↦ base (σ, τ, x)) {x | (σ, τ, x) ∈ U}
  /-- The map of the plumbed domain onto the fibre over the base point. -/
  glue : ReglueParam c b₀ → (Σ i, (c.fibre b₀).X i) → c.X
  /-- On the plumbed domain, `glue p` takes values in the fibre over `base p`. -/
  proj_glue : ∀ p ∈ U, ∀ z ∈ ζ.plumbedDomain p.1 p.2.1, c.family.proj (glue p z) = base p
  /-- The plumbed domain covers the fibre over `base p`. -/
  exists_glue_eq : ∀ p ∈ U, ∀ y : c.X, c.family.proj y = base p →
    ∃ z ∈ ζ.plumbedDomain p.1 p.2.1, glue p z = y
  /-- On the plumbed domain, `glue p` identifies two distinct points exactly when the plumbing
  relation relates them. -/
  glue_eq_glue_iff : ∀ p ∈ U, ∀ z ∈ ζ.plumbedDomain p.1 p.2.1, ∀ z' ∈ ζ.plumbedDomain p.1 p.2.1,
    z ≠ z' → (glue p z = glue p z' ↔ ζ.PlumbingRel p.1 p.2.1 z z')
  /-- The map `glue p` sends the ordered marks to the ordered marks over `base p`. -/
  glue_point_inl : ∀ p ∈ U, ∀ a, glue p ((c.fibre b₀).marking.point (.inl a)) =
    c.family.incl (c.markSection (.inl a) (base p))
  /-- The map `glue p` sends the points `x j` to the auxiliary marks over `base p`. -/
  glue_inr : ∀ p ∈ U, ∀ j, glue p (p.2.2 j) = c.family.incl (c.markSection (.inr j) (base p))
  /-- The map `glue` is continuous in the parameters and the point of the thick domain, nodes
  included. -/
  continuousOn_glue : ContinuousOn (fun q : ReglueParam c b₀ × (Σ i, (c.fibre b₀).X i) ↦
    glue q.1 q.2) {q | q.1 ∈ U ∧ q.2 ∈ ζ.thickDomain q.1.1 q.1.2.1}
  /-- The map `glue` read on the smooth locus. -/
  glueLift : ReglueParam c b₀ → (Σ i, (c.fibre b₀).X i) → c.Y
  /-- Off the nodes that stay, `glue` is `glueLift`. -/
  incl_glueLift : ∀ p ∈ U, ∀ z ∈ ζ.plumbedDomain p.1 p.2.1, z ∉ ζ.remainingNodes p.1 p.2.1 →
    c.family.incl (glueLift p z) = glue p z
  /-- Off the nodes that stay, `glueLift p` is holomorphic into the smooth locus of the family. -/
  isHolomorphicAt_glueLift : ∀ p ∈ U, ∀ z ∈ ζ.plumbedDomain p.1 p.2.1,
    z ∉ ζ.remainingNodes p.1 p.2.1 → c.family.IsHolomorphicAt (glueLift p) z
  /-- For fixed `(σ, τ)`, `glueLift` is smooth in the auxiliary marks and the point, on the
  plumbed domain off the nodes that stay. -/
  contMDiffOn_glueLift : ∀ σ τ,
    ContMDiffOn ((ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) ∞
      (fun q : (Fin r → Σ i, (c.fibre b₀).X i) × (Σ i, (c.fibre b₀).X i) ↦
        glueLift (σ, τ, q.1) q.2)
      {q | (σ, τ, q.1) ∈ U ∧ q.2 ∈ ζ.plumbedDomain σ τ ∧ q.2 ∉ ζ.remainingNodes σ τ}
  /-- Without moves and gluing, the arrow from the curve over `b₀` with its auxiliary marks moved
  to `x` to the curve over the base point. -/
  iso : ∀ (x : Fin r → Σ i, (c.fibre b₀).X i) (hx : x ∈ (c.fibre b₀).marking.auxiliaryPositions),
    ((0, 0, x) : ReglueParam c b₀) ∈ U →
      ((c.fibre b₀).withAuxiliary x hx ⟶ c.fibre (base (0, 0, x)))
  /-- On the glued curves, the arrow `iso x` is the map `glue (0, 0, x)`. -/
  fibreHomeomorph_iso : ∀ (x : Fin r → Σ i, (c.fibre b₀).X i)
    (hx : x ∈ (c.fibre b₀).marking.auxiliaryPositions) (hU : ((0, 0, x) : ReglueParam c b₀) ∈ U)
    (z : Σ i, (c.fibre b₀).X i),
    (c.fibreHomeomorph _ (Quotient.mk _ ((iso x hx hU).toIso z)) : c.X) = glue (0, 0, x) z
  /-- Without moves and gluing, and at the present auxiliary marks, `glue` is the map of the curve
  over `b₀` onto its fibre. -/
  glue_center : ∀ z : Σ i, (c.fibre b₀).X i,
    glue (0, 0, (c.fibre b₀).marking.point ∘ Sum.inr) z = c.fibreHomeomorph b₀ (Quotient.mk _ z)

namespace Regluing

variable {c} {b₀ : c.B} {ζ : c.BranchCoordinates b₀} (R : c.Regluing ζ)

/-- **A regluing at `b₀` sends the parameters without moves and gluing, at the present auxiliary
marks, to `b₀`.** There `glue` is the map of the curve over `b₀` onto its fibre, and it carries
the plumbed domain into the fibre over the image of `base`. -/
theorem base_center : R.base (0, 0, (c.fibre b₀).marking.point ∘ Sum.inr) = b₀ :=
  c.eq_of_fibreHomeomorph _ fun z ↦ (R.fibreHomeomorph_iso _
    (c.fibre b₀).marking.point_comp_inr_mem_auxiliaryPositions R.center_mem z).trans
      (R.glue_center z)

/-- The open set of positions `x` of the auxiliary marks with `(0, 0, x)` in the open set of a
regluing. -/
def unfoldingU : TopologicalSpace.Opens (Fin r → Σ i, (c.fibre b₀).X i) :=
  ⟨(fun x ↦ ((0, 0, x) : ReglueParam c b₀)) ⁻¹' (R.U : Set (ReglueParam c b₀)),
    R.U.isOpen.preimage (continuous_const.prodMk (continuous_const.prodMk continuous_id))⟩

theorem mem_unfoldingU_iff {x : Fin r → Σ i, (c.fibre b₀).X i} :
    x ∈ R.unfoldingU ↔ ((0, 0, x) : ReglueParam c b₀) ∈ R.U :=
  Iff.rfl

/-- A point of `unfoldingU` is a position of the auxiliary marks. -/
theorem mem_auxiliaryPositions_of_mem_unfoldingU {x : Fin r → Σ i, (c.fibre b₀).X i}
    (hx : x ∈ R.unfoldingU) : x ∈ (c.fibre b₀).marking.auxiliaryPositions :=
  (R.subset_parameters hx).2.2.1

/-- Off the flag points, `glue (0, 0, x)` is `glueLift (0, 0, x)` followed by the inclusion of the
smooth locus. -/
theorem incl_glueLift_zero_zero {x : Fin r → Σ i, (c.fibre b₀).X i}
    (hx : ((0, 0, x) : ReglueParam c b₀) ∈ R.U) {z : Σ i, (c.fibre b₀).X i}
    (hz : z ∉ flagPointSet (c.fibre b₀).data) :
    c.family.incl (R.glueLift (0, 0, x) z) = R.glue (0, 0, x) z :=
  R.incl_glueLift _ hx z (by simp) (by simpa using hz)

/-- **At `σ = 0` and `τ = 0` a regluing at `b₀` is an unfolding at `b₀`**: its open set consists
of the positions `x` of the auxiliary marks with `(0, 0, x)` in the open set of the regluing, and
its base map and arrows are those of the regluing at `(0, 0, x)`. -/
@[expose]
def toUnfolding : c.Unfolding b₀ where
  U := R.unfoldingU
  subset_auxiliaryPositions _ hx := R.mem_auxiliaryPositions_of_mem_unfoldingU hx
  center_mem := R.mem_unfoldingU_iff.2 R.center_mem
  base x := R.base (0, 0, x.val)
  contMDiff_base := (R.contMDiffOn_base 0 0).comp_contMDiff contMDiff_subtypeVal
    fun x ↦ R.mem_unfoldingU_iff.1 x.property
  iso x := R.iso x.val (R.mem_auxiliaryPositions_of_mem_unfoldingU x.property)
    (R.mem_unfoldingU_iff.1 x.property)
  pointOf_iso_center z := by
    refine (c.pointOf_def _ z).trans ?_
    exact (R.fibreHomeomorph_iso _ _ _ z).trans (R.glue_center z)
  contMDiffOn_normalizationLift_iso := by
    refine ((R.contMDiffOn_glueLift 0 0).comp
      (contMDiff_subtypeVal.prodMap contMDiff_id).contMDiffOn
      fun p (hp : p ∈ Set.univ ×ˢ _) ↦ ⟨R.mem_unfoldingU_iff.1 p.1.property, by simp,
        by simpa using hp.2⟩).congr
      fun p hp ↦ ?_
    have hz : (R.iso p.1.val (R.mem_auxiliaryPositions_of_mem_unfoldingU p.1.property)
        (R.mem_unfoldingU_iff.1 p.1.property)).toIso p.2 ∉ flagPointSet _ :=
      (Iso.apply_mem_flagPointSet_iff _ _).not.mpr hp.2
    refine c.family.isOpenEmbedding_incl.injective ?_
    dsimp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
    rw [c.incl_normalizationLift _ hz, R.fibreHomeomorph_iso,
      R.incl_glueLift_zero_zero (R.mem_unfoldingU_iff.1 p.1.property) hp.2]
  continuous_fibreHomeomorph_iso := by
    refine (R.continuousOn_glue.comp_continuous
      ((continuous_const.prodMk (continuous_const.prodMk
        (continuous_subtypeVal.comp continuous_fst))).prodMk continuous_snd)
      fun p ↦ ⟨R.mem_unfoldingU_iff.1 p.1.property, by simp⟩).congr
      fun p ↦ (R.fibreHomeomorph_iso _ _ _ _).symm

/-- A position of the auxiliary marks is in the open set of `toUnfolding` exactly when, without
moves and gluing, it gives a point of the open set of the regluing. -/
@[simp]
theorem mem_toUnfolding_U_iff {x : Fin r → Σ i, (c.fibre b₀).X i} :
    x ∈ R.toUnfolding.U ↔ ((0, 0, x) : ReglueParam c b₀) ∈ R.U :=
  Iff.rfl

/-- The base map of `toUnfolding` is that of the regluing without moves and gluing. -/
@[simp]
theorem toUnfolding_base (x : R.toUnfolding.U) : R.toUnfolding.base x = R.base (0, 0, x.val) :=
  (rfl)

/-- The arrows of `toUnfolding` are those of the regluing. -/
theorem toUnfolding_iso (x : R.toUnfolding.U) :
    R.toUnfolding.iso x =
      R.iso x.val (R.mem_auxiliaryPositions_of_mem_unfoldingU x.property)
    (R.mem_unfoldingU_iff.1 x.property) :=
  (rfl)

end Regluing

/-- **A regluing at a fibre without nodes, in a chart without auxiliary marks**: there is no node
to move or smooth and no mark to move, so the base point stays and `glue` is the map of the curve
over `b₀` onto its fibre. -/
def regluingOfIsEmpty {c : CurveChart g n 0} {b₀ : c.B} [IsEmpty (c.fibre b₀).Flag]
    (ζ : c.BranchCoordinates b₀) : c.Regluing ζ where
  U := ⊤
  subset_parameters p _ := ⟨isEmptyElim, isEmptyElim,
    Marking.mem_auxiliaryPositions_iff.2 ⟨fun j ↦ j.elim0, fun j ↦ j.elim0⟩, fun j ↦ j.elim0⟩
  center_mem := trivial
  base _ := b₀
  continuousOn_base := continuousOn_const
  contMDiffOn_base _ _ := contMDiffOn_const
  glue _ z := c.fibreHomeomorph b₀ (Quotient.mk _ z)
  proj_glue _ _ _ _ := c.family.proj_coe_fibre _
  exists_glue_eq _ _ y hy := by
    obtain ⟨q, hq⟩ := (c.fibreHomeomorph b₀).surjective
      ⟨y, c.family.mem_fibre_iff.mpr hy⟩
    obtain ⟨z, rfl⟩ := Quotient.exists_rep q
    exact ⟨z, fun e ↦ isEmptyElim e.1, congrArg Subtype.val hq⟩
  glue_eq_glue_iff _ _ z _ z' _ hzz' := iff_of_false
    (fun h ↦ hzz' (c.eq_of_fibreHomeomorph_mk_eq (by simp [flagPointSet_eq_empty]) h))
    (ζ.not_plumbingRel_of_isEmpty _ _ _ _)
  glue_point_inl _ _ a := (c.incl_markSection _ _).symm
  glue_inr _ _ j := j.elim0
  continuousOn_glue := (continuous_subtypeVal.comp ((c.fibreHomeomorph b₀).continuous.comp
    (continuous_quotient_mk'.comp continuous_snd))).continuousOn
  glueLift _ := c.normalizationLift b₀
  incl_glueLift _ _ z _ _ := c.incl_normalizationLift b₀ (by simp [flagPointSet_eq_empty])
  isHolomorphicAt_glueLift _ _ z _ _ :=
    c.isHolomorphicAt_normalizationLift b₀ (by simp [flagPointSet_eq_empty])
  contMDiffOn_glueLift _ _ :=
    (c.contMDiffOn_normalizationLift b₀).comp contMDiff_snd.contMDiffOn
    fun _ _ ↦ by simp [flagPointSet_eq_empty]
  iso x hx _ := (remarkingOfIsEmpty b₀).iso x hx trivial
  fibreHomeomorph_iso x hx _ z := (remarkingOfIsEmpty b₀).fibreHomeomorph_iso x hx trivial z
  glue_center _ := rfl

/-! ### The gluing condition -/

/-- **The gluing condition on a chart of stable curves**: what the gluing analysis of thickened
moduli spaces of maps asks of a chart, beyond its node charts.

* *Remarking*: the chart has a remarking (`CurveChart.Remarking`) at every point of its base.
* *Regluing*: at every point `b₀` of its base, the chart has a regluing (`CurveChart.Regluing`)
  in every choice of Möbius coordinates at the branches of the nodes of the curve over `b₀`.
* *Gluing coordinates*: at every point `b₀` of the base, with the nodes `x₁, …, x_k` of its fibre,
  there are node charts at them (`SymplecticGeometry.IsNodeChart`) with gluing parameters
  `t₁, …, t_k`, and a function `s` to `ℝ^(dim - 2k)` smooth near `b₀`, such that
  `b ↦ (s b, t₁ b, …, t_k b)` has a bijective differential at `b₀`: the gluing parameters, with
  coordinates along the stratum, are a smooth chart of the base near `b₀`. -/
structure IsGluingChart : Prop where
  /-- The chart has a remarking at every point of its base. -/
  nonempty_remarking : ∀ b₀, Nonempty (c.Remarking b₀)
  /-- At every point of its base, the chart has a regluing in all Möbius coordinates at the
  branches of the nodes of the fibre. -/
  nonempty_regluing : ∀ b₀ (ζ : c.BranchCoordinates b₀), Nonempty (c.Regluing ζ)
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

/-- **A chart with the gluing condition has unfoldings**: at each point `b` of its base, the
remarking at `b`, restricted to the fibre over `b`, is an unfolding
(`CurveChart.Remarking.toUnfolding`). -/
theorem IsGluingChart.hasUnfoldings {c : CurveChart g n r} (h : c.IsGluingChart) :
    c.HasUnfoldings :=
  c.hasUnfoldings_def.2 fun b ↦
    ⟨(h.nonempty_remarking b).some.toUnfolding⟩

end CurveChart

/-! ### The chart of the thrice-marked sphere -/

/-- **The chart of the thrice-marked sphere has a regluing in all Möbius coordinates**: its fibre
has no node and it has no auxiliary marks (`CurveChart.regluingOfIsEmpty`). -/
theorem nonempty_regluing_threePointedSphereChart (b₀ : threePointedSphereChart.B)
    (ζ : threePointedSphereChart.BranchCoordinates b₀) :
    Nonempty (threePointedSphereChart.Regluing ζ) :=
  haveI : IsEmpty (threePointedSphereChart.fibre b₀).Flag := by
    rw [threePointedSphereChart_fibre]; infer_instance
  ⟨CurveChart.regluingOfIsEmpty ζ⟩

/-- **The chart of the thrice-marked sphere has the gluing condition**: it has no auxiliary marks,
so the base point and the total space stay put (`CurveChart.remarkingOfIsEmpty`); its fibres
have no nodes, so a regluing has nothing to move or smooth
(`nonempty_regluing_threePointedSphereChart`); and it has no nodes and a base of dimension `0`,
so the gluing coordinates are empty. -/
theorem isGluingChart_threePointedSphereChart : threePointedSphereChart.IsGluingChart where
  nonempty_remarking b₀ := ⟨CurveChart.remarkingOfIsEmpty b₀⟩
  nonempty_regluing := nonempty_regluing_threePointedSphereChart
  exists_gluingCoordinates _ := ⟨0, Fin.elim0, Fin.elim0,
    by rw [threePointedSphereChart_nodes, Set.empty_inter]
       exact ⟨fun j ↦ j.elim0, fun j ↦ j.elim0, Set.empty_subset _⟩,
    fun j ↦ j.elim0, 0, Set.univ, Filter.univ_mem, contMDiffOn_const,
    ⟨fun _ _ _ ↦ Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _, fun _ ↦
      ⟨0, Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0) × (Fin 0 → ℂ)) _ _⟩⟩⟩

end SymplecticGeometry

end
