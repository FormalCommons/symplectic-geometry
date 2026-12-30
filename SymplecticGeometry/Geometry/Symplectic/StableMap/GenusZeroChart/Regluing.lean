/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.ReglueParam
public import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.Remarking
import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.ReglueFibre
import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.ReglueContinuous
import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.ReglueLift
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Mark
import SymplecticGeometry.Topology.Constructions.Sigma

/-!
# A regluing of the genus-zero chart at every point

For `1 ≤ r`, every point `b₀` of the base of the genus-zero chart `genusZeroChart r` and every
choice `ζ` of Möbius coordinates at the branches of the nodes of the curve over `b₀`, this file
builds a regluing `StableCurve.genusZeroRegluing ζ : (genusZeroChart r).Regluing ζ`
(`CurveChart.Regluing`, `StableMap/GluingChart.lean`).

Its maps `base`, `glue` and `glueLift` are those of `GenusZeroChart/ReglueParam.lean`, which
read `TreeCurve.reglueBase`, `TreeCurve.reglueMove` and `TreeCurve.reglueMoveLift` of the tree
`genusZeroTree b₀` as maps of the chart. Its fields hold near the center `(0, 0, point ∘ inr)`:
those on the fibre over the base point by `GenusZeroChart/ReglueFibre.lean`, the continuity and
the smoothness of `base` and the continuity of `glue` by `GenusZeroChart/ReglueContinuous.lean`,
and those of `glueLift` by `GenusZeroChart/ReglueLift.lean`. Its open set is an open
neighbourhood of the center on which all of these hold, inside the parameters of `ζ`, which form an
open set (`CurveChart.BranchCoordinates.isOpen_parameters`, `StableMap/GluingChart.lean`).

Without moves of the nodes and without gluing, the regluing is the remarking of
`GenusZeroChart/Remarking.lean`: near the present marks, `reglueBase` and `reglueMove` at
`σ = 0`, `τ = 0` are `remarkBase` and `remarkMove` at the pair of `b₀` and the lifted marks
(`StableCurve.eventually_genusZeroReglueBase_zero_zero`,
`StableCurve.eventually_genusZeroReglueGlue_zero_zero`), from
`TreeCurve.eventually_reglueBase_zero_eq_remarkBase` and
`TreeCurve.eventually_reglueMove_zero_eq_remarkMove`. The arrow `iso x` is then the arrow
`genusZeroRemarkIso` of the remarking, carried to the fibre over `base (0, 0, x)` along this
equality of base points; the tree with the marks moved stays stable since each moved mark stays on
its component (`StableCurve.isStable_remarkTree_genusZeroRemarkPair`), and on the glued curves
that arrow is `remarkMove` (`StableCurve.coe_fibreHomeomorph_genusZeroRemarkIso_eq_remarkMove`),
which gives `fibreHomeomorph_iso`. At the present marks `remarkMove` is the identity
(`StableCurve.remarkMove_markSection`), which gives `glue_center`. The lifted marks are read as
the moved points of `Smooth/Reglue/` by `StableCurve.genusZeroRemarkPair_eq_fiberSmoothPoints`;
these three lemmas are in `GenusZeroChart/Remarking.lean`.

## Main definitions

* `SymplecticGeometry.StableCurve.genusZeroRegluing ζ`: a regluing of the genus-zero chart at
  `b₀` in the Möbius coordinates `ζ`.

## Main results

* `SymplecticGeometry.StableCurve.eventually_genusZeroReglueBase_zero_zero`,
  `SymplecticGeometry.StableCurve.eventually_genusZeroReglueGlue_zero_zero`: at `σ = 0`, `τ = 0`
  and near the present marks, the base point and `glue` are those of the remarking.
* `SymplecticGeometry.StableCurve.nonempty_regluing_genusZeroChart`: the genus-zero chart has a
  regluing at every point of its base, in every choice of Möbius coordinates.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Appendix C, §C.1.
* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], Section 5.
-/

public section

noncomputable section

open CategoryTheory Filter Topology TauCeti TauCeti.NodalGluing
open OnePoint (ofHomogeneous toHomogeneous)
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace StableCurve

open TreeCurve

variable {r : ℕ} [Fact (1 ≤ r)] {b₀ : (genusZeroChart r).B}

variable (ζ : (genusZeroChart r).BranchCoordinates b₀)

/-- **Without moves and gluing the base point is that of the remarking.** Near the present marks,
for a position `x` of the auxiliary marks, `genusZeroReglueBase ζ (0, 0, x)` is the point
`remarkBase` of the pair of `b₀` and the lift of `x`. -/
theorem eventually_genusZeroReglueBase_zero_zero :
    ∀ᶠ x in 𝓝 (((genusZeroChart r).fibre b₀).marking.point ∘ Sum.inr),
      x ∈ ((genusZeroChart r).fibre b₀).marking.auxiliaryPositions →
        genusZeroReglueBase ζ ((0, 0, x) : (genusZeroChart r).ReglueParam b₀) =
          genusZeroBaseHomeomorph r (remarkBase Fact.out
            (genusZeroRemarkPair r (b₀, (genusZeroChart r).normalizationLift b₀ ∘ x))) := by
  filter_upwards [(tendsto_genusZeroMarkCoords ζ).eventually
      ((genusZeroTree b₀).eventually_reglueBase_zero_eq_remarkBase
        (Z := fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ))
        (genusZeroSpecialVector ζ) (eq_of_det_genusZeroSpecialVector_eq_zero ζ)
        (genusZeroSpecialVector_inl ζ) (isStable_genusZeroTree b₀)
        (ofHomogeneous_genusZeroSpecialVector ζ)),
    eventually_mk_ofHomogeneous_genusZeroMarkCoords] with x hb hm hx
  obtain ⟨-, hgn, -, hb⟩ := hb
  rw [genusZeroReglueBase_def, genusZeroReglueParam_def,
    genusZeroRemarkPair_eq_fiberSmoothPoints hx hgn
      fun j ↦ (reglueMovedPoints_def _ _ j).trans (congrArg (Quotient.mk _) (hm j))]
  exact congrArg (genusZeroBaseHomeomorph r) hb

/-- **Without moves and gluing `glue` is the map of the remarking.** Near the present marks, for a
position `x` of the auxiliary marks, `genusZeroReglueGlue ζ (0, 0, x)` sends a point `z` of the
normalization to the image under `remarkMove`, at the pair of `b₀` and the lift of `x`, of the
point of the fibre over `b₀` that `fiberHomeomorph` of `genusZeroTree b₀` gives for `z`. -/
theorem eventually_genusZeroReglueGlue_zero_zero :
    ∀ᶠ x in 𝓝 (((genusZeroChart r).fibre b₀).marking.point ∘ Sum.inr),
      x ∈ ((genusZeroChart r).fibre b₀).marking.auxiliaryPositions →
        ∀ z : Σ i, ((genusZeroChart r).fibre b₀).X i,
          genusZeroReglueGlue ζ ((0, 0, x) : (genusZeroChart r).ReglueParam b₀) z =
            remarkMove Fact.out
              (genusZeroRemarkPair r (b₀, (genusZeroChart r).normalizationLift b₀ ∘ x))
              (fiberHomeomorph (isStable_genusZeroTree b₀) (Quotient.mk _ z)) := by
  filter_upwards [(tendsto_genusZeroMarkCoords ζ).eventually
      ((genusZeroTree b₀).eventually_reglueMove_zero_eq_remarkMove
        (Z := fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ))
        (genusZeroSpecialVector ζ) (eq_of_det_genusZeroSpecialVector_eq_zero ζ)
        (genusZeroSpecialVector_inl ζ) (isStable_genusZeroTree b₀)
        (ofHomogeneous_genusZeroSpecialVector ζ)),
    eventually_mk_ofHomogeneous_genusZeroMarkCoords] with x hb hm hx z
  obtain ⟨-, hgn, -, hb⟩ := hb
  obtain ⟨v, a⟩ := z
  rw [genusZeroReglueGlue_def, genusZeroReglueParam_def,
    genusZeroRemarkPair_eq_fiberSmoothPoints hx hgn
      fun j ↦ (reglueMovedPoints_def _ _ j).trans (congrArg (Quotient.mk _) (hm j))]
  refine (hb v _ (OnePoint.toHomogeneous_ne_zero a)).trans ?_
  exact congrArg (fun w ↦ remarkMove _ _ (fiberHomeomorph (isStable_genusZeroTree b₀)
    (Quotient.mk _ ⟨v, w⟩) : Moduli (Option (Fin 2 ⊕ Fin r))))
    (OnePoint.ofHomogeneous_toHomogeneous a)


/-- **The conditions on the open set of the regluing.** A parameter `p` satisfies them when it is a
parameter of `ζ` in the set `V`, the statements of `GenusZeroChart/ReglueFibre.lean`,
`GenusZeroChart/ReglueContinuous.lean` and `GenusZeroChart/ReglueLift.lean` hold at `p`, and at
the marks `p.2.2` each mark lies on its component and in a chart around it, and the regluing at
`σ = 0`, `τ = 0` is the remarking. -/
private structure GenusZeroReglueGood (V : Set ((genusZeroChart r).ReglueParam b₀))
    (p : (genusZeroChart r).ReglueParam b₀) : Prop where
  mem_parameters : p ∈ ζ.parameters
  mem_V : p ∈ V
  continuousAt_base : ContinuousAt (genusZeroReglueBase ζ) p
  contMDiffAt_base : ContMDiffAt (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ))
    𝓘(ℝ, CurveChartModel 0 2 r) ∞ (fun x ↦ genusZeroReglueBase ζ (p.1, p.2.1, x)) p.2.2
  continuousWithinAt_glue : ∀ z : Σ i, ((genusZeroChart r).fibre b₀).X i,
    ContinuousWithinAt
      (fun q : (genusZeroChart r).ReglueParam b₀ × (Σ i, ((genusZeroChart r).fibre b₀).X i) ↦
        genusZeroReglueGlue ζ q.1 q.2)
      {q | q.2 ∈ ζ.thickDomain q.1.1 q.1.2.1} (p, z)
  proj_glue : ∀ z ∈ ζ.plumbedDomain p.1 p.2.1,
    (genusZeroChart r).family.proj (genusZeroReglueGlue ζ p z) = genusZeroReglueBase ζ p
  exists_glue_eq : ∀ y : (genusZeroChart r).X,
    (genusZeroChart r).family.proj y = genusZeroReglueBase ζ p →
      ∃ z ∈ ζ.plumbedDomain p.1 p.2.1, genusZeroReglueGlue ζ p z = y
  glue_eq_glue_iff : ∀ z ∈ ζ.plumbedDomain p.1 p.2.1, ∀ z' ∈ ζ.plumbedDomain p.1 p.2.1, z ≠ z' →
    (genusZeroReglueGlue ζ p z = genusZeroReglueGlue ζ p z' ↔ ζ.PlumbingRel p.1 p.2.1 z z')
  glue_point_inl : ∀ a, genusZeroReglueGlue ζ p (((genusZeroChart r).fibre b₀).marking.point
    (.inl a)) = (genusZeroChart r).family.incl
      ((genusZeroChart r).markSection (.inl a) (genusZeroReglueBase ζ p))
  glue_inr : ∀ j, genusZeroReglueGlue ζ p (p.2.2 j) = (genusZeroChart r).family.incl
    ((genusZeroChart r).markSection (.inr j) (genusZeroReglueBase ζ p))
  incl_glueLift : ∀ z ∈ ζ.plumbedDomain p.1 p.2.1, z ∉ ζ.remainingNodes p.1 p.2.1 →
    (genusZeroChart r).family.incl (genusZeroReglueGlueLift ζ p z) = genusZeroReglueGlue ζ p z
  holomorphic_glueLift : ∀ z ∈ ζ.plumbedDomain p.1 p.2.1, z ∉ ζ.remainingNodes p.1 p.2.1 →
    MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ))
        (genusZeroReglueGlueLift ζ p) z ∧
      ∃ hv : ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ))
          (genusZeroReglueGlueLift ζ p) z v ∈
            (genusZeroChart r).family.verticalSpace (genusZeroReglueGlueLift ζ p z),
        IsComplexLinear (DistribSMul.toLinearMap ℝ ℂ Complex.I)
          ((genusZeroChart r).family.verticalStructure (genusZeroReglueGlueLift ζ p z)).toLinearMap
          (LinearMap.codRestrict _
            (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ))
              (genusZeroReglueGlueLift ζ p) z : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] _) hv)
  fst_eq : ∀ j : Fin r, (p.2.2 j).1 = ((genusZeroTree b₀).marking.point (.inr j)).1
  base_zero_zero : p.2.2 ∈ ((genusZeroChart r).fibre b₀).marking.auxiliaryPositions →
    genusZeroReglueBase ζ ((0, 0, p.2.2) : (genusZeroChart r).ReglueParam b₀) =
      genusZeroBaseHomeomorph r (remarkBase Fact.out
        (genusZeroRemarkPair r (b₀, (genusZeroChart r).normalizationLift b₀ ∘ p.2.2)))
  glue_zero_zero : p.2.2 ∈ ((genusZeroChart r).fibre b₀).marking.auxiliaryPositions →
    ∀ z : Σ i, ((genusZeroChart r).fibre b₀).X i,
      genusZeroReglueGlue ζ ((0, 0, p.2.2) : (genusZeroChart r).ReglueParam b₀) z =
        remarkMove Fact.out
          (genusZeroRemarkPair r (b₀, (genusZeroChart r).normalizationLift b₀ ∘ p.2.2))
          (fiberHomeomorph (isStable_genusZeroTree b₀) (Quotient.mk _ z))

/-- The conditions `GenusZeroReglueGood` for the open set of
`exists_isOpen_contMDiffOn_genusZeroReglueGlueLift` hold near the center. -/
private theorem eventually_genusZeroReglueGood :
    ∀ᶠ p in 𝓝 ((0, 0, ((genusZeroChart r).fibre b₀).marking.point ∘ Sum.inr) :
        (genusZeroChart r).ReglueParam b₀),
      GenusZeroReglueGood ζ (exists_isOpen_contMDiffOn_genusZeroReglueGlueLift ζ).choose p := by
  have hV := exists_isOpen_contMDiffOn_genusZeroReglueGlueLift ζ
  have hx : Continuous fun p : (genusZeroChart r).ReglueParam b₀ ↦ p.2.2 := continuous_snd.snd
  filter_upwards [ζ.isOpen_parameters.eventually_mem ζ.zero_zero_mem_parameters,
    hV.choose_spec.1.eventually_mem hV.choose_spec.2.1,
    eventually_continuousAt_genusZeroReglueBase ζ, eventually_contMDiffAt_genusZeroReglueBase ζ,
    eventually_forall_continuousWithinAt_genusZeroReglueGlue ζ,
    eventually_proj_genusZeroReglueGlue ζ, eventually_exists_genusZeroReglueGlue_eq ζ,
    eventually_genusZeroReglueGlue_eq_genusZeroReglueGlue_iff ζ,
    eventually_genusZeroReglueGlue_point_inl ζ, eventually_genusZeroReglueGlue_inr ζ,
    eventually_incl_genusZeroReglueGlueLift ζ, eventually_holomorphic_genusZeroReglueGlueLift ζ,
    hx.continuousAt.eventually (eventually_all.2 fun j ↦
      (continuous_apply j).continuousAt.eventually
        (((Filter.Eventually.of_forall (f := 𝓝 ((genusZeroTree b₀).marking.point (.inr j)).2)
          (p := fun _ ↦ True) fun _ ↦ trivial).sigma_nhds_mk
          (ι := (genusZeroTree b₀).V) ((genusZeroTree b₀).marking.point (.inr j)).1).mono
          fun _ h ↦ h.1)),
    hx.continuousAt.eventually (eventually_genusZeroReglueBase_zero_zero ζ),
    hx.continuousAt.eventually (eventually_genusZeroReglueGlue_zero_zero ζ)]
    with p h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅⟩

/-- **A regluing of the genus-zero chart at `b₀` in the Möbius coordinates `ζ`.** Its maps are
`genusZeroReglueBase ζ`, `genusZeroReglueGlue ζ` and `genusZeroReglueGlueLift ζ`; its open set is
an open neighbourhood of the center, inside the parameters of `ζ`, on which the statements of
`GenusZeroChart/ReglueFibre.lean`, `GenusZeroChart/ReglueContinuous.lean` and
`GenusZeroChart/ReglueLift.lean` hold and, at `σ = 0` and `τ = 0`, the regluing is the remarking;
its arrows are `genusZeroRemarkIso`, carried to the fibre over the base point of the regluing. -/
def genusZeroRegluing : (genusZeroChart r).Regluing ζ :=
  let hV := exists_isOpen_contMDiffOn_genusZeroReglueGlueLift ζ
  let hU := eventually_nhds_iff.1 (eventually_genusZeroReglueGood ζ)
  { U := ⟨hU.choose, hU.choose_spec.2.1⟩
    subset_parameters := fun _ hp ↦ (hU.choose_spec.1 _ hp).mem_parameters
    center_mem := hU.choose_spec.2.2
    base := genusZeroReglueBase ζ
    continuousOn_base := fun _ hp ↦ (hU.choose_spec.1 _ hp).continuousAt_base.continuousWithinAt
    contMDiffOn_base := fun _ _ _ hp ↦
      (hU.choose_spec.1 _ hp).contMDiffAt_base.contMDiffWithinAt
    glue := genusZeroReglueGlue ζ
    proj_glue := fun _ hp ↦ (hU.choose_spec.1 _ hp).proj_glue
    exists_glue_eq := fun _ hp ↦ (hU.choose_spec.1 _ hp).exists_glue_eq
    glue_eq_glue_iff := fun _ hp ↦ (hU.choose_spec.1 _ hp).glue_eq_glue_iff
    glue_point_inl := fun _ hp ↦ (hU.choose_spec.1 _ hp).glue_point_inl
    glue_inr := fun _ hp ↦ (hU.choose_spec.1 _ hp).glue_inr
    continuousOn_glue := fun q hq ↦
      ((hU.choose_spec.1 _ hq.1).continuousWithinAt_glue q.2).mono fun _ hq' ↦ hq'.2
    glueLift := genusZeroReglueGlueLift ζ
    incl_glueLift := fun _ hp ↦ (hU.choose_spec.1 _ hp).incl_glueLift
    holomorphic_glueLift := fun _ hp ↦ (hU.choose_spec.1 _ hp).holomorphic_glueLift
    contMDiffOn_glueLift := fun σ τ ↦
      (hV.choose_spec.2.2 σ τ).mono fun _ hq ↦ ⟨(hU.choose_spec.1 _ hq.1).mem_V, hq.2⟩
    iso := fun x hx hp ↦
      genusZeroRemarkIso hx (isStable_remarkTree_genusZeroRemarkPair hx
        fun j ↦ (hU.choose_spec.1 _ hp).fst_eq j) ≫
      eqToHom (congrArg (genusZeroChart r).fibre ((hU.choose_spec.1 _ hp).base_zero_zero hx).symm)
    fibreHomeomorph_iso := fun x hx hp z ↦ by
      have hC' := isStable_remarkTree_genusZeroRemarkPair hx
        fun j ↦ (hU.choose_spec.1 _ hp).fst_eq j
      exact ((genusZeroChart r).coe_fibreHomeomorph_comp_eqToHom (genusZeroRemarkIso hx hC')
        ((hU.choose_spec.1 _ hp).base_zero_zero hx).symm z).trans
          ((coe_fibreHomeomorph_genusZeroRemarkIso_eq_remarkMove hx hC' z).trans
            ((hU.choose_spec.1 _ hp).glue_zero_zero hx z).symm)
    glue_center := fun z ↦ by
      refine ((hU.choose_spec.1 _ hU.choose_spec.2.2).glue_zero_zero
        ((genusZeroChart r).fibre b₀).marking.point_comp_inr_mem_auxiliaryPositions z).trans ?_
      rw [(genusZeroChart r).normalizationLift_comp_point_comp_inr]
      refine ((congrArg (fun p ↦ remarkMove Fact.out p _)
        (genusZeroRemarkPair_markSection b₀)).trans (remarkMove_markSection _ _)).trans ?_
      exact (coe_genusZeroFibreHomeomorph b₀ _).symm }

/-- **The genus-zero chart has a regluing at every point of its base**, in every choice of Möbius
coordinates at the branches of the nodes of the curve over that point. -/
theorem nonempty_regluing_genusZeroChart (b₀ : (genusZeroChart r).B)
    (ζ : (genusZeroChart r).BranchCoordinates b₀) : Nonempty ((genusZeroChart r).Regluing ζ) :=
  ⟨genusZeroRegluing ζ⟩

end StableCurve

end SymplecticGeometry

end
