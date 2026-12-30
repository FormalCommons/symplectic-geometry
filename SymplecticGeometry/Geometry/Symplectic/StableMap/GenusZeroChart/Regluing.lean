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
its component (`StableCurve.isStable_remarkTree_genusZeroRemarkPair`,
`GenusZeroChart/Remarking.lean`). At the present marks
`remarkMove` is the identity (`StableCurve.remarkMove_markSection`), which gives `glue_center`.
The lifted marks are read as the moved points of `Smooth/Reglue/` by
`StableCurve.genusZeroRemarkPair_eq_fiberSmoothPoints`.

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

/-- **The lifted marks are the moved points.** For a position `x` of the auxiliary marks of the
curve over `b₀` at which the points `TreeCurve.reglueMovedPoints` of the coordinates
`genusZeroMarkCoords b₀ x` are the points `x j`, the pair of `b₀` and the lift of `x` reads on the
universal curve as the point of `genusZeroTree b₀` and the points `fiberSmoothPoints` of these
moved points. -/
theorem genusZeroRemarkPair_eq_fiberSmoothPoints
    {x : Fin r → Σ i, ((genusZeroChart r).fibre b₀).X i}
    (hx : x ∈ ((genusZeroChart r).fibre b₀).marking.auxiliaryPositions)
    (hgn : ∀ j, (genusZeroTree b₀).reglueMovedPoints (genusZeroMarkCoords b₀ x) j ∉
      nodeSet (genusZeroTree b₀).data)
    (hm : ∀ j, (genusZeroTree b₀).reglueMovedPoints (genusZeroMarkCoords b₀ x) j =
      Quotient.mk _ (x j)) :
    genusZeroRemarkPair r (b₀, (genusZeroChart r).normalizationLift b₀ ∘ x) =
      ((genusZeroTree b₀).toModuli (isStable_genusZeroTree b₀),
        fiberSmoothPoints (isStable_genusZeroTree b₀) hgn) := by
  refine Prod.ext (toModuli_genusZeroTree_eq_genusZeroRemarkPair_fst _).symm
    (funext fun j ↦ Subtype.ext ?_)
  have h := (genusZeroChart r).incl_normalizationLift b₀
    ((Marking.mem_auxiliaryPositions_iff.1 hx).2 j).1
  rw [genusZeroChart_incl_apply, genusZeroChart_fibreHomeomorph] at h
  rw [genusZeroRemarkPair_snd, coe_fiberSmoothPoints, hm j]
  exact h.trans (coe_genusZeroFibreHomeomorph b₀ _)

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

/-- **A regluing of the genus-zero chart at `b₀` in the Möbius coordinates `ζ`.** Its maps are
`genusZeroReglueBase ζ`, `genusZeroReglueGlue ζ` and `genusZeroReglueGlueLift ζ`; its open set is
an open neighbourhood of the center, inside the parameters of `ζ`, on which the statements of
`GenusZeroChart/ReglueFibre.lean`, `GenusZeroChart/ReglueContinuous.lean` and
`GenusZeroChart/ReglueLift.lean` hold and, at `σ = 0` and `τ = 0`, the regluing is the remarking;
its arrows are `genusZeroRemarkIso`, carried to the fibre over the base point of the regluing. -/
def genusZeroRegluing : (genusZeroChart r).Regluing ζ :=
  let hV := exists_isOpen_contMDiffOn_genusZeroReglueGlueLift ζ
  have hx : Continuous fun p : (genusZeroChart r).ReglueParam b₀ ↦ p.2.2 := continuous_snd.snd
  let hU := eventually_nhds_iff.1
    ((ζ.isOpen_parameters.eventually_mem ζ.zero_zero_mem_parameters).and <|
    (hV.choose_spec.1.eventually_mem hV.choose_spec.2.1).and <|
    (eventually_continuousAt_genusZeroReglueBase ζ).and <|
    (eventually_contMDiffAt_genusZeroReglueBase ζ).and <|
    (eventually_forall_continuousWithinAt_genusZeroReglueGlue ζ).and <|
    (eventually_proj_genusZeroReglueGlue ζ).and <|
    (eventually_exists_genusZeroReglueGlue_eq ζ).and <|
    (eventually_genusZeroReglueGlue_eq_genusZeroReglueGlue_iff ζ).and <|
    (eventually_genusZeroReglueGlue_point_inl ζ).and <|
    (eventually_genusZeroReglueGlue_inr ζ).and <|
    (eventually_incl_genusZeroReglueGlueLift ζ).and <|
    (eventually_holomorphic_genusZeroReglueGlueLift ζ).and <|
    hx.continuousAt.eventually <|
      eventually_fst_eq_and_snd_mem_chartAt_genusZeroTree_point.and <|
      (eventually_genusZeroReglueBase_zero_zero ζ).and
      (eventually_genusZeroReglueGlue_zero_zero ζ))
  { U := ⟨hU.choose, hU.choose_spec.2.1⟩
    subset_parameters := fun _ hp ↦ (hU.choose_spec.1 _ hp).1
    center_mem := hU.choose_spec.2.2
    base := genusZeroReglueBase ζ
    continuousOn_base := fun _ hp ↦ (hU.choose_spec.1 _ hp).2.2.1.continuousWithinAt
    contMDiffOn_base := fun _ _ _ hp ↦ (hU.choose_spec.1 _ hp).2.2.2.1.contMDiffWithinAt
    glue := genusZeroReglueGlue ζ
    proj_glue := fun _ hp ↦ (hU.choose_spec.1 _ hp).2.2.2.2.2.1
    exists_glue_eq := fun _ hp ↦ (hU.choose_spec.1 _ hp).2.2.2.2.2.2.1
    glue_eq_glue_iff := fun _ hp ↦ (hU.choose_spec.1 _ hp).2.2.2.2.2.2.2.1
    glue_point_inl := fun _ hp ↦ (hU.choose_spec.1 _ hp).2.2.2.2.2.2.2.2.1
    glue_inr := fun _ hp ↦ (hU.choose_spec.1 _ hp).2.2.2.2.2.2.2.2.2.1
    continuousOn_glue := fun q hq ↦
      ((hU.choose_spec.1 _ hq.1).2.2.2.2.1 q.2).mono fun _ hq' ↦ hq'.2
    glueLift := genusZeroReglueGlueLift ζ
    incl_glueLift := fun _ hp ↦ (hU.choose_spec.1 _ hp).2.2.2.2.2.2.2.2.2.2.1
    holomorphic_glueLift := fun _ hp ↦ (hU.choose_spec.1 _ hp).2.2.2.2.2.2.2.2.2.2.2.1
    contMDiffOn_glueLift := fun σ τ ↦
      (hV.choose_spec.2.2 σ τ).mono fun _ hq ↦ ⟨(hU.choose_spec.1 _ hq.1).2.1, hq.2⟩
    iso := fun x hx hp ↦
      genusZeroRemarkIso hx (isStable_remarkTree_genusZeroRemarkPair hx
        fun j ↦ ((hU.choose_spec.1 _ hp).2.2.2.2.2.2.2.2.2.2.2.2.1 j).1) ≫
      eqToHom (congrArg (genusZeroChart r).fibre
        ((hU.choose_spec.1 _ hp).2.2.2.2.2.2.2.2.2.2.2.2.2.1 hx).symm)
    fibreHomeomorph_iso := fun x hx hp z ↦ by
      have hC' := isStable_remarkTree_genusZeroRemarkPair hx
        fun j ↦ ((hU.choose_spec.1 _ hp).2.2.2.2.2.2.2.2.2.2.2.2.1 j).1
      have hb := toModuli_genusZeroTree_eq_genusZeroRemarkPair_fst (b := b₀)
        ((genusZeroChart r).normalizationLift b₀ ∘ x)
      have hw : proj Fact.out (fiberHomeomorph (isStable_genusZeroTree b₀) (Quotient.mk _ z) :
          Moduli (Option (Fin 2 ⊕ Fin r))) = (genusZeroRemarkPair r
            (b₀, (genusZeroChart r).normalizationLift b₀ ∘ x)).1 :=
        (fiberHomeomorph _ (Quotient.mk _ z)).property.trans hb
      -- Composing with the `eqToHom` of an equality of base points does not move the image in
      -- the total space.
      have key : ∀ {b b' : (genusZeroChart r).B} (h : b = b')
          (f : ((genusZeroChart r).fibre b₀).withAuxiliary x hx ⟶ (genusZeroChart r).fibre b),
          ((genusZeroChart r).fibreHomeomorph b' (Quotient.mk _
            ((f ≫ eqToHom (congrArg (genusZeroChart r).fibre h)).toIso z)) :
              (genusZeroChart r).X) =
            (genusZeroChart r).fibreHomeomorph b (Quotient.mk _ (f.toIso z)) := by
        rintro b _ rfl f
        rw [eqToHom_refl, Category.comp_id]
      refine (key ((hU.choose_spec.1 _ hp).2.2.2.2.2.2.2.2.2.2.2.2.2.1 hx).symm
        (genusZeroRemarkIso hx hC')).trans
          ((coe_fibreHomeomorph_genusZeroRemarkIso hx hC' z).trans ?_)
      refine Eq.symm (((hU.choose_spec.1 _ hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2 hx z).trans ?_)
      refine (remarkMove_eq_fiberHomeomorph (genusZeroRemarkPair_mem_remarkPositions hx) _ hb
        hC' hw).trans ?_
      -- The point `⟨↑w, _⟩` of the fibre is `w` by eta for structures.
      exact congrArg (fun w ↦ (fiberHomeomorph hC' w : Moduli (Option (Fin 2 ⊕ Fin r))))
        ((fiberHomeomorph (isStable_genusZeroTree b₀)).symm_apply_apply _)
    glue_center := fun z ↦ by
      refine ((hU.choose_spec.1 _ hU.choose_spec.2.2).2.2.2.2.2.2.2.2.2.2.2.2.2.2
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
