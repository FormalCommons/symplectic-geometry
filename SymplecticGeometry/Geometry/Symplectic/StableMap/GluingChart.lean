/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.DeligneMumford
public import SymplecticGeometry.Geometry.Symplectic.StableMap.ThreePointedSphere
import TauCeti.Topology.Constructions.Pi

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

* `SymplecticGeometry.NodalCurveFamily.IsNodeChart F x U V t φ`: the map `φ` is a node chart of
  the family `F` at the node `x`, on the open set `U`, with gluing parameter `t` over `V`: the
  local model that the field `NodalCurveFamily.exists_nodeChart` asks for at every node.
* `SymplecticGeometry.CurveChart.auxiliaryTuples c`: the pairs `(b, y)` of a point of the base and
  a tuple of pairwise distinct points of the smooth locus in the fibre over `b`, none of them an
  ordered mark: the positions of the auxiliary marks, read in the smooth locus.
* `SymplecticGeometry.CurveChart.Remarking c b₀`: a remarking of the chart at `b₀`: for the pairs
  of `auxiliaryTuples c` in an open set around the marks over `b₀`, a base point `base` and a map
  `move` of the total space, which carries the curve over `b` with its auxiliary marks moved to
  `y` onto the curve over `base (b, y)` by an arrow of curves; `base` and `move` are smooth off
  the nodes, `move` is continuous through them, and at the marks over `b₀` they are `b₀` and the
  identity.
* `SymplecticGeometry.CurveChart.IsGluingChart c`: the chart has a remarking at every point of its
  base, gluing coordinates near every fibre (node charts at its nodes whose gluing parameters,
  with further smooth functions, have a bijective differential), and smooth lifts
  `CurveChart.normalizationLift` of the normalizations of its fibres off the flag points.

## Main results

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

namespace TauCeti.NodalGluing.Marking

variable {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
  [Finite Flag] {d : FlagPairData ι Flag X} {N R R' : Type*} [Finite N] [Finite R']

/-- **The positions of the auxiliary marks form an open set**: pairwise distinctness and avoiding
the finitely many flag points and distinguished marks are open conditions on a finite tuple of
points of a Hausdorff space. -/
theorem isOpen_auxiliaryPositions (m : Marking d (N ⊕ R)) :
    IsOpen (m.auxiliaryPositions (R' := R')) := by
  have h : m.auxiliaryPositions (R' := R') = {x | Function.Injective x} ∩
      ⋂ j, ((fun x : R' → Σ i, X i ↦ x j) ⁻¹' (flagPointSet d)ᶜ ∩
        ⋂ a, (fun x : R' → Σ i, X i ↦ x j) ⁻¹' {m.point (.inl a)}ᶜ) := by
    ext x
    simp [mem_auxiliaryPositions_iff]
  rw [h]
  exact TauCeti.isOpen_setOf_injective.inter (isOpen_iInter_of_finite fun j ↦
    ((flagPointSet_finite d).isClosed.isOpen_compl.preimage (continuous_apply j)).inter
      (isOpen_iInter_of_finite fun _ ↦ isOpen_compl_singleton.preimage (continuous_apply j)))

end TauCeti.NodalGluing.Marking

namespace TauCeti.NodalGluing.AuxiliaryMarkedCurve

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {N R : Type*}

/-- **Without auxiliary marks, moving them changes nothing**: the identity of the nodal curve is an
arrow from the curve with its auxiliary marks moved, which are none, to the curve. -/
def withAuxiliaryHomOfIsEmpty [IsEmpty R] (C : AuxiliaryMarkedCurve I n N R)
    (x : R → Σ i, C.X i) (hx : x ∈ C.marking.auxiliaryPositions) : C.withAuxiliary x hx ⟶ C :=
  (⟨Iso.refl I n C.data, Equiv.refl R, fun a ↦ by
      exact (Iso.refl_apply (I := I) (n := n) (d := C.data) _).trans
        (Marking.point_withAuxiliary_inl C.marking x hx a),
    fun j ↦ isEmptyElim j⟩ : AuxiliaryIso I n (C.withAuxiliary x hx).marking C.marking)

/-- The arrow `withAuxiliaryHomOfIsEmpty` is the identity on points. -/
@[simp]
theorem toIso_withAuxiliaryHomOfIsEmpty_apply [IsEmpty R] (C : AuxiliaryMarkedCurve I n N R)
    (x : R → Σ i, C.X i) (hx : x ∈ C.marking.auxiliaryPositions) (z : Σ i, C.X i) :
    (C.withAuxiliaryHomOfIsEmpty x hx).toIso z = z :=
  Iso.refl_apply (I := I) (n := n) (d := C.data) z

end TauCeti.NodalGluing.AuxiliaryMarkedCurve

namespace SymplecticGeometry

/-! ### Node charts -/

namespace NodalCurveFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (ModelProd H ℂ) Y] [IsManifold (I.prod 𝓘(ℝ, ℂ)) ∞ Y]
  (F : NodalCurveFamily I B X Y)

/-- **A node chart of a family of nodal curves** at the node `x`: an open neighbourhood `U` of `x`
that `φ` maps homeomorphically, over the base, onto the model `nodeModel V t` of a smoothed node
`z w = t b` over an open set `V`, with `t` smooth on `V`, sending `x` to `(proj x, 0, 0)` and
exactly the nodes in `U` to points with `z = w = 0`, and with coordinates `(z, w)` smooth on the
smooth locus and complex linear on its fibres. These are the conditions of the field
`NodalCurveFamily.exists_nodeChart`, which gives such a chart at every node
(`NodalCurveFamily.exists_isNodeChart`). -/
def IsNodeChart (x : X) (U : Set X) (V : Set B) (t : B → ℂ) (φ : X → B × ℂ × ℂ) : Prop :=
  IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ ContMDiffOn I 𝓘(ℝ, ℂ) ∞ t V ∧
    Topology.IsEmbedding (U.domRestrict φ) ∧ φ '' U = nodeModel V t ∧
    (∀ x' ∈ U, (φ x').1 = F.proj x') ∧ φ x = (F.proj x, 0, 0) ∧
    (∀ x' ∈ U, x' ∉ Set.range F.incl ↔ (φ x').2 = 0) ∧
    ContMDiffOn (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞ (fun y ↦ (φ (F.incl y)).2) (F.incl ⁻¹' U) ∧
    ∀ y ∈ F.incl ⁻¹' U, TauCeti.IsComplexLinear (F.verticalStructure y).toLinearMap
      (DistribSMul.toLinearMap ℝ (ℂ × ℂ) Complex.I)
      ((mfderiv (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) (fun y ↦ (φ (F.incl y)).2) y).toLinearMap ∘ₗ
        (mfderiv (I.prod 𝓘(ℝ, ℂ)) I (F.proj ∘ F.incl) y).ker.subtype)

/-- **Every node of a family of nodal curves has a node chart.** -/
theorem exists_isNodeChart {x : X} (hx : x ∉ Set.range F.incl) :
    ∃ (U : Set X) (V : Set B) (t : B → ℂ) (φ : X → B × ℂ × ℂ), F.IsNodeChart x U V t φ :=
  F.exists_nodeChart x hx

variable {F}

/-- The gluing parameter of a node chart is smooth on its open set of the base. -/
theorem IsNodeChart.contMDiffOn {x : X} {U : Set X} {V : Set B} {t : B → ℂ}
    {φ : X → B × ℂ × ℂ} (h : F.IsNodeChart x U V t φ) : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ t V :=
  h.2.2.2.1

/-- The node of a node chart lies over its open set of the base. -/
theorem IsNodeChart.proj_mem {x : X} {U : Set X} {V : Set B} {t : B → ℂ}
    {φ : X → B × ℂ × ℂ} (h : F.IsNodeChart x U V t φ) : F.proj x ∈ V := by
  have hx : φ x ∈ φ '' U := ⟨x, h.2.1, rfl⟩
  rw [h.2.2.2.2.2.1, mem_nodeModel_iff, h.2.2.2.2.2.2.2.1] at hx
  exact hx.1

end NodalCurveFamily

/-! ### Positions of auxiliary marks in the smooth locus -/


namespace CurveChart

variable {g n r : ℕ} (c : CurveChart g n r)

/-- **The positions of the auxiliary marks in the smooth locus**: the pairs `(b, y)` of a point
`b` of the base and a tuple `y` of pairwise distinct points of the smooth locus in the fibre over
`b`, none of them the value at `b` of an ordered mark. Points of the smooth locus are off the
nodes, so these are the positions of the auxiliary marks of the curve over `b`, read in the total
space. The base point is part of the pair, since without auxiliary marks the tuple does not
determine it. -/
def auxiliaryTuples : Set (c.B × (Fin r → c.Y)) :=
  {p | Function.Injective p.2 ∧
    ∀ j, c.family.proj (c.family.incl (p.2 j)) = p.1 ∧ ∀ a, p.2 j ≠ c.markSection (.inl a) p.1}

theorem mem_auxiliaryTuples_iff {p : c.B × (Fin r → c.Y)} :
    p ∈ c.auxiliaryTuples ↔ Function.Injective p.2 ∧
      ∀ j, c.family.proj (c.family.incl (p.2 j)) = p.1 ∧ ∀ a, p.2 j ≠ c.markSection (.inl a) p.1 :=
  Iff.rfl

/-- The auxiliary marks over `b` are the values at `b` of the sections `markSection (.inr j)`. -/
def auxiliaryMarks (b : c.B) : Fin r → c.Y :=
  fun j ↦ c.markSection (.inr j) b

theorem auxiliaryMarks_apply (b : c.B) (j : Fin r) :
    c.auxiliaryMarks b j = c.markSection (.inr j) b :=
  (rfl)

/-- **A remarking of a chart at a point `b₀` of its base**: a way to move the auxiliary marks of
the curves near the curve over `b₀`, and to find the moved curve as a fibre of the chart.

* `U` is an open set of pairs `(b, y)` of a point of the base and a tuple of points of the smooth
  locus, around the base point `b₀` with its auxiliary marks. Only its pairs in
  `CurveChart.auxiliaryTuples c` matter.
* `base (b, y)` is the point of the base over which the curve over `b`, with its auxiliary marks
  moved to `y`, lies; it is smooth on these pairs.
* `move (b, y)` maps the total space to itself, the fibre over `b` to the fibre over
  `base (b, y)`; for every position `x` of the auxiliary marks in the normalization of the curve
  over `b` whose lift to the smooth locus is in `U`, it is the map of the glued curves of an arrow
  `iso x` from the curve over `b` with its auxiliary marks moved to `x` to the curve over
  `base (b, c.normalizationLift b ∘ x)`.
* `move` is continuous in the pair and the point of the fibre, nodes included, and off the nodes
  it is the map `moveLift` of the smooth locus, which is smooth in the pair and the point.
* At `b₀` with its auxiliary marks, `base` is `b₀` and `move` is the identity of the fibre.

Restricted to the fibre over `b₀`, a remarking is an unfolding at `b₀`
(`CurveChart.Remarking.toUnfolding`) once the lift of the normalization of that fibre is smooth
off the flag points. -/
structure Remarking (b₀ : c.B) where
  /-- The open set of base points and tuples of the smooth locus. -/
  U : TopologicalSpace.Opens (c.B × (Fin r → c.Y))
  /-- The base point `b₀` with its auxiliary marks is in `U`. -/
  center_mem : (b₀, c.auxiliaryMarks b₀) ∈ U
  /-- The base point of the curve with its auxiliary marks moved. -/
  base : c.B × (Fin r → c.Y) → c.B
  /-- The base point depends smoothly on the base point and the tuple. -/
  contMDiffOn_base :
    ContMDiffOn (𝓘(ℝ, CurveChartModel g n r).prod
        (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)))
      𝓘(ℝ, CurveChartModel g n r) ∞ base ((U : Set (c.B × (Fin r → c.Y))) ∩ c.auxiliaryTuples)
  /-- The map of the total space that carries the fibre over `b` to the fibre over
  `base (b, y)`. -/
  move : c.B × (Fin r → c.Y) → c.X → c.X
  /-- The map `move` is continuous in the pair and the point of the fibre, nodes included. -/
  continuousOn_move : ContinuousOn (fun q : (c.B × (Fin r → c.Y)) × c.X ↦ move q.1 q.2)
    {q | q.1 ∈ (U : Set (c.B × (Fin r → c.Y))) ∩ c.auxiliaryTuples ∧ c.family.proj q.2 = q.1.1}
  /-- The map `move` read on the smooth locus. -/
  moveLift : c.B × (Fin r → c.Y) → c.Y → c.Y
  /-- Off the nodes, `move` is `moveLift`. -/
  incl_moveLift : ∀ p ∈ (U : Set (c.B × (Fin r → c.Y))) ∩ c.auxiliaryTuples, ∀ y : c.Y,
    c.family.proj (c.family.incl y) = p.1 → c.family.incl (moveLift p y) = move p (c.family.incl y)
  /-- Off the nodes, `move` is smooth in the pair and the point. -/
  contMDiffOn_moveLift :
    ContMDiffOn ((𝓘(ℝ, CurveChartModel g n r).prod
        (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))).prod
          (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)))
      (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) ∞
      (fun q : (c.B × (Fin r → c.Y)) × c.Y ↦ moveLift q.1 q.2)
      {q | q.1 ∈ (U : Set (c.B × (Fin r → c.Y))) ∩ c.auxiliaryTuples ∧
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
  /-- At `b₀` with its auxiliary marks, `base` is `b₀`. -/
  base_center : base (b₀, c.auxiliaryMarks b₀) = b₀
  /-- At `b₀` with its auxiliary marks, `move` is the identity of the fibre over `b₀`. -/
  move_center : ∀ x : c.X, c.family.proj x = b₀ → move (b₀, c.auxiliaryMarks b₀) x = x

/-- **The gluing condition on a chart of stable curves**: what the gluing analysis of thickened
moduli spaces of maps asks of a chart, beyond its node charts.

* *Remarking*: the chart has a remarking (`CurveChart.Remarking`) at every point of its base.
* *Gluing coordinates*: at every point `b₀` of the base, with the nodes `x₁, …, x_k` of its fibre,
  there are node charts at them (`NodalCurveFamily.IsNodeChart`) with gluing parameters
  `t₁, …, t_k`, and a function `s` to `ℝ^(dim - 2k)` smooth near `b₀`, such that
  `b ↦ (s b, t₁ b, …, t_k b)` has a bijective differential at `b₀`: the gluing parameters, with
  coordinates along the stratum, are a smooth chart of the base near `b₀`.
* *Smooth lifts*: for every `b`, the lift `c.normalizationLift b` of the normalization of the
  curve over `b` to the smooth locus is smooth off the flag points. There it is determined by the
  fibre homeomorphism, since the inclusion of the smooth locus is injective, so this does not
  depend on the choice made in `CurveChart.normalizationLift`. The fields of `CurveChart` make it
  only differentiable there (`CurveChart.normalizationLift_spec`). -/
def IsGluingChart : Prop :=
  (∀ b₀, Nonempty (c.Remarking b₀)) ∧
  (∀ b₀, ∃ (k : ℕ) (x : Fin k → c.X) (t : Fin k → c.B → ℂ),
    Set.BijOn x Set.univ (c.family.nodes ∩ c.family.fibre b₀) ∧
    (∀ j, ∃ (U : Set c.X) (V : Set c.B) (φ : c.X → c.B × ℂ × ℂ),
      c.family.IsNodeChart (x j) U V (t j) φ) ∧
    ∃ s : c.B → EuclideanSpace ℝ (Fin (curveChartDim g n r - 2 * k)), ∃ W ∈ 𝓝 b₀,
      ContMDiffOn 𝓘(ℝ, CurveChartModel g n r)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (curveChartDim g n r - 2 * k))) ∞ s W ∧
      Function.Bijective (mfderiv 𝓘(ℝ, CurveChartModel g n r)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (curveChartDim g n r - 2 * k)) × (Fin k → ℂ))
        (fun b ↦ (s b, fun j ↦ t j b)) b₀)) ∧
  ∀ b, ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) ∞
    (c.normalizationLift b) (flagPointSet (c.fibre b).data)ᶜ

/-! ### A remarking restricted to one fibre is an unfolding -/

/-- **The lift of the normalization is injective off the flag points**: there the glued curve
identifies no points, and the fibre homeomorphism and the inclusion of the smooth locus are
injective. -/
theorem injOn_normalizationLift (b : c.B) :
    Set.InjOn (c.normalizationLift b) (flagPointSet (c.fibre b).data)ᶜ := by
  intro z hz z' hz' h
  have h' := congrArg c.family.incl h
  rw [(c.normalizationLift_spec b hz).1, (c.normalizationLift_spec b hz').1] at h'
  exact eq_of_mk_eq_of_notMem_flagPointSet hz ((c.fibreHomeomorph b).injective (Subtype.ext h'))

/-- **The lift of the normalization sends the marks to the mark sections.** -/
theorem normalizationLift_point (b : c.B) (k : Fin n ⊕ Fin r) :
    c.normalizationLift b ((c.fibre b).marking.point k) = c.markSection k b :=
  c.family.isOpenEmbedding_incl.injective <| by
    rw [(c.normalizationLift_spec b ((c.fibre b).marking.point_notMem_flagPointSet k)).1,
      c.incl_markSection]

/-- The lift of the normalization sends the auxiliary marks over `b` to `auxiliaryMarks b`. -/
theorem normalizationLift_comp_point_comp_inr (b : c.B) :
    c.normalizationLift b ∘ (c.fibre b).marking.point ∘ Sum.inr = c.auxiliaryMarks b :=
  funext fun j ↦ c.normalizationLift_point b (.inr j)

/-- **A position of the auxiliary marks, lifted to the smooth locus, is in `auxiliaryTuples`.** -/
theorem mk_normalizationLift_comp_mem_auxiliaryTuples {b : c.B}
    {x : Fin r → Σ i, (c.fibre b).X i} (hx : x ∈ (c.fibre b).marking.auxiliaryPositions) :
    (b, c.normalizationLift b ∘ x) ∈ c.auxiliaryTuples := by
  rw [Marking.mem_auxiliaryPositions_iff] at hx
  refine ⟨fun i i' h ↦ hx.1 (c.injOn_normalizationLift b (hx.2 i).1 (hx.2 i').1 h), fun j ↦
    ⟨c.proj_incl_normalizationLift b (hx.2 j).1, fun a h ↦ (hx.2 j).2 a ?_⟩⟩
  rw [← c.normalizationLift_point b (.inl a)] at h
  exact c.injOn_normalizationLift b (hx.2 j).1
    ((c.fibre b).marking.point_notMem_flagPointSet _) h

/-- **Lifting positions of the auxiliary marks is continuous** where the lift of the
normalization is continuous off the flag points. -/
theorem continuousOn_normalizationLift_comp {b : c.B}
    (hl : ContinuousOn (c.normalizationLift b) (flagPointSet (c.fibre b).data)ᶜ) :
    ContinuousOn (fun x : Fin r → Σ i, (c.fibre b).X i ↦ c.normalizationLift b ∘ x)
      (c.fibre b).marking.auxiliaryPositions :=
  continuousOn_pi.2 fun j ↦ hl.comp (continuous_apply j).continuousOn fun _ hx ↦
    (Marking.mem_auxiliaryPositions_iff.1 hx |>.2 j).1

/-- **Lifting positions of the auxiliary marks is smooth** where the lift of the normalization is
smooth off the flag points. -/
theorem contMDiffOn_normalizationLift_comp {b : c.B}
    (hl : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) ∞
      (c.normalizationLift b) (flagPointSet (c.fibre b).data)ᶜ) :
    ContMDiffOn (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ))
      (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) ∞
      (fun x : Fin r → Σ i, (c.fibre b).X i ↦ c.normalizationLift b ∘ x)
      (c.fibre b).marking.auxiliaryPositions :=
  contMDiffOn_pi_iff.2 fun j ↦ hl.comp contMDiffOn_apply fun _ hx ↦
    (Marking.mem_auxiliaryPositions_iff.1 hx |>.2 j).1

namespace Remarking

variable {c} {b₀ : c.B} (R : c.Remarking b₀)

/-- The open set of positions of the auxiliary marks of the curve over `b₀` whose lift to the
smooth locus lies in the open set of a remarking, given that the lift is continuous off the flag
points. -/
@[expose]
def unfoldingU (hl : ContinuousOn (c.normalizationLift b₀) (flagPointSet (c.fibre b₀).data)ᶜ) :
    TopologicalSpace.Opens (Fin r → Σ i, (c.fibre b₀).X i) :=
  ⟨(c.fibre b₀).marking.auxiliaryPositions ∩
      (fun x ↦ (b₀, c.normalizationLift b₀ ∘ x)) ⁻¹' (R.U : Set (c.B × (Fin r → c.Y))),
    ContinuousOn.isOpen_inter_preimage
      (continuousOn_const.prodMk (c.continuousOn_normalizationLift_comp hl))
      (Marking.isOpen_auxiliaryPositions _) R.U.isOpen⟩

variable (hl : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) ∞
    (c.normalizationLift b₀) (flagPointSet (c.fibre b₀).data)ᶜ)

/-- A point of `unfoldingU`, lifted to the smooth locus, is a point of the open set of the
remarking and of `auxiliaryTuples`. -/
theorem mem_inter_auxiliaryTuples (x : R.unfoldingU hl.continuousOn) :
    (b₀, c.normalizationLift b₀ ∘ x.val) ∈ (R.U : Set (c.B × (Fin r → c.Y))) ∩ c.auxiliaryTuples :=
  ⟨x.property.2, c.mk_normalizationLift_comp_mem_auxiliaryTuples x.property.1⟩

/-- Lifting the points of `unfoldingU` to the smooth locus is smooth. -/
theorem contMDiff_normalizationLift_comp_val :
    ContMDiff (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ))
      (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) ∞
      (fun x : R.unfoldingU hl.continuousOn ↦ c.normalizationLift b₀ ∘ x.val) :=
  (c.contMDiffOn_normalizationLift_comp hl).comp_contMDiff contMDiff_subtypeVal
    fun x ↦ x.property.1

/-- **A remarking at `b₀`, restricted to the fibre over `b₀`, is an unfolding at `b₀`**, once the
lift of the normalization of the curve over `b₀` is smooth off the flag points: its open set
consists of the positions of the auxiliary marks whose lift is in the open set of the remarking,
and its base map and arrows are those of the remarking at these lifts. -/
@[expose]
def toUnfolding : c.Unfolding b₀ where
  U := R.unfoldingU hl.continuousOn
  subset_auxiliaryPositions _ hx := hx.1
  center_mem := ⟨(c.fibre b₀).marking.point_comp_inr_mem_auxiliaryPositions, by
    rw [Set.mem_preimage, c.normalizationLift_comp_point_comp_inr]; exact R.center_mem⟩
  base x := R.base (b₀, c.normalizationLift b₀ ∘ x.val)
  contMDiff_base := R.contMDiffOn_base.comp_contMDiff (contMDiff_const.prodMk
    (R.contMDiff_normalizationLift_comp_val hl)) (R.mem_inter_auxiliaryTuples hl)
  iso x := R.iso x.val x.property.1 x.property.2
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
      fun p (hp : p ∈ Set.univ ×ˢ _) ↦ ⟨R.mem_inter_auxiliaryTuples hl p.1,
        c.proj_incl_normalizationLift b₀ hp.2⟩).congr fun p hp ↦ ?_
    have hz : (R.iso p.1.val p.1.property.1 p.1.property.2).toIso p.2 ∉ flagPointSet _ :=
      (Iso.apply_mem_flagPointSet_iff _ _).not.mpr hp.2
    refine c.family.isOpenEmbedding_incl.injective ?_
    dsimp only [Function.comp_apply]
    rw [(c.normalizationLift_spec _ hz).1, R.fibreHomeomorph_iso,
      R.incl_moveLift _ (R.mem_inter_auxiliaryTuples hl p.1) _
        (c.proj_incl_normalizationLift b₀ hp.2), (c.normalizationLift_spec b₀ hp.2).1]
  continuous_fibreHomeomorph_iso := by
    refine (R.continuousOn_move.comp_continuous
      ((continuous_const.prodMk ((R.contMDiff_normalizationLift_comp_val hl).continuous.comp
        continuous_fst)).prodMk
        (continuous_subtypeVal.comp ((c.fibreHomeomorph b₀).continuous.comp
          (continuous_quotient_mk'.comp continuous_snd))))
      fun p ↦ ⟨R.mem_inter_auxiliaryTuples hl p.1, c.family.proj_coe_fibre _⟩).congr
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
  c.hasUnfoldings_def.2 fun b ↦ ⟨(h.1 b).some.toUnfolding (h.2.2 b)⟩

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
  iso x hx _ := (c.fibre _).withAuxiliaryHomOfIsEmpty x hx
  fibreHomeomorph_iso x hx _ z := by
    rw [AuxiliaryMarkedCurve.toIso_withAuxiliaryHomOfIsEmpty_apply]
    rfl
  base_center := rfl
  move_center _ _ := rfl

end CurveChart

/-! ### The chart of the thrice-marked sphere -/

/-- **The chart of the thrice-marked sphere has the gluing condition**: it has no auxiliary marks,
so the base point and the total space stay put (`CurveChart.remarkingOfIsEmpty`); it has no nodes
and a base of dimension `0`, so the gluing coordinates are empty; and its lift of the
normalization is `z ↦ (b, z)`. -/
theorem isGluingChart_threePointedSphereChart : threePointedSphereChart.IsGluingChart := by
  refine ⟨fun b₀ ↦ ⟨CurveChart.remarkingOfIsEmpty b₀⟩, fun b₀ ↦ ⟨0, Fin.elim0, Fin.elim0, ?_,
    fun j ↦ j.elim0, 0, Set.univ, Filter.univ_mem, contMDiffOn_const,
    ⟨fun _ _ _ ↦ Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _, fun _ ↦
      ⟨0, Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0) × (Fin 0 → ℂ)) _ _⟩⟩⟩, fun b ↦ ?_⟩
  · rw [show threePointedSphereChart.family.nodes = ∅ from NodalCurveFamily.trivial_nodes,
      Set.empty_inter]
    exact ⟨fun j ↦ j.elim0, fun j ↦ j.elim0, Set.empty_subset _⟩
  · have hf : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel 0 3 0).prod 𝓘(ℝ, ℂ)) ∞
        (fun z : Σ i, threePointedSphere.X i ↦ ((b, z.2) : CurveChartModel 0 3 0 × OnePoint ℂ)) :=
      TauCeti.contMDiff_sigma_iff.2 fun _ ↦ contMDiff_const.prodMk contMDiff_id
    refine hf.contMDiffOn.congr fun z hz ↦ ?_
    have h := (threePointedSphereChart.normalizationLift_spec b hz).1
    rw [show threePointedSphereChart.family.incl = id from NodalCurveFamily.trivial_incl] at h
    exact h.trans (coe_threePointedSphereHomeomorph_mk b z)

end SymplecticGeometry

end
