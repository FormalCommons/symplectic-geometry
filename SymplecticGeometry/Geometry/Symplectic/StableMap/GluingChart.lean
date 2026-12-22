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
      {q | q.1 ∈ (U : Set (c.B × (Fin r → c.Y))) ∩ c.auxiliaryTuples ∧ c.family.proj (c.family.incl q.2) = q.1.1}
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

end CurveChart

end SymplecticGeometry

end
