/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.ReglueParam
import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.MobiusPlumbing
import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.ReglueDomain
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.MarkSection
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Proj
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Related.Converse
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Surjective

/-!
# The fibre fields of the regluing of the genus-zero chart, near the center

For Möbius coordinates `ζ : (genusZeroChart r).BranchCoordinates b₀`, the maps
`StableCurve.genusZeroReglueBase ζ` and `StableCurve.genusZeroReglueGlue ζ` of
`GenusZeroChart/ReglueParam.lean` read the regluing `TreeCurve.reglueBase`,
`TreeCurve.reglueMove` of `genusZeroTree b₀` as maps of the chart. This file proves the five
fields of `CurveChart.Regluing` (`StableMap/GluingChart.lean`) that concern the fibre over the
base point, each for all parameters `p` near the center `(0, 0, point ∘ inr)`:

* on the plumbed domain, `glue p` lands in the fibre over `base p`
  (`StableCurve.eventually_proj_genusZeroReglueGlue`);
* the plumbed domain covers that fibre (`StableCurve.eventually_exists_genusZeroReglueGlue_eq`);
* on the plumbed domain, `glue p` identifies two distinct points exactly when the plumbing
  relation of `ζ` relates them
  (`StableCurve.eventually_genusZeroReglueGlue_eq_genusZeroReglueGlue_iff`);
* `glue p` sends the ordered marks, and the points `x j` of the parameter, to the sections of the
  marks over `base p` (`StableCurve.eventually_genusZeroReglueGlue_point_inl`,
  `StableCurve.eventually_genusZeroReglueGlue_inr`).

Each is the corresponding eventual statement of `Smooth/Reglue/` near `((0, 0), x₀)`, pulled back
along `StableCurve.tendsto_genusZeroReglueParam`, for the vectors `genusZeroSpecialVector ζ` and
the matrices `genusZeroMobiusMatrix ζ`, whose hypotheses `GenusZeroChart/MobiusMatrix.lean`
proves. A point `⟨v, a⟩` of the normalization is read as the point of the nonzero vector
`toHomogeneous a` on `v`; the plumbed domain and the plumbing relation of `ζ` are read in these
coordinates by `StableCurve.mem_plumbedDomain_iff_mem_regluePlumbedDomain` and
`StableCurve.genusZeroChart_plumbingRel_mk_ofHomogeneous_iff`.

## Main results

* `SymplecticGeometry.StableCurve.eventually_proj_genusZeroReglueGlue`
* `SymplecticGeometry.StableCurve.eventually_exists_genusZeroReglueGlue_eq`
* `SymplecticGeometry.StableCurve.eventually_genusZeroReglueGlue_eq_genusZeroReglueGlue_iff`
* `SymplecticGeometry.StableCurve.eventually_genusZeroReglueGlue_point_inl`
* `SymplecticGeometry.StableCurve.eventually_genusZeroReglueGlue_inr`

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Appendix C, §C.1.
* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], Section 5.
-/

public section

noncomputable section

open Filter Topology TauCeti TauCeti.NodalGluing Matrix
open OnePoint (ofHomogeneous toHomogeneous)

namespace SymplecticGeometry

namespace StableCurve

variable {r : ℕ} [Fact (1 ≤ r)] {b₀ : (genusZeroChart r).B}
  (ζ : (genusZeroChart r).BranchCoordinates b₀)

/-- **On the plumbed domain, `glue` lands in the fibre over `base`.** For parameters `p` near the
center, every point `z` of the plumbed domain of `p` is sent by `genusZeroReglueGlue ζ p` to a
point over `genusZeroReglueBase ζ p`. -/
theorem eventually_proj_genusZeroReglueGlue :
    ∀ᶠ p in 𝓝 ((0, 0, ((genusZeroChart r).fibre b₀).marking.point ∘ Sum.inr) :
        (genusZeroChart r).ReglueParam b₀),
      ∀ z ∈ ζ.plumbedDomain p.1 p.2.1,
        (genusZeroChart r).family.proj (genusZeroReglueGlue ζ p z) = genusZeroReglueBase ζ p := by
  have hsep := (radiusTwoDiscs_genusZeroMobiusMatrix ζ).branchCoordsSeparated
  have hdet e := (genusZeroMobiusMatrix ζ e).det_ne_zero
  filter_upwards [(tendsto_genusZeroReglueParam ζ).eventually
      ((genusZeroTree b₀).eventually_forall_proj_reglueMove_of_mem_regluePlumbedDomain
        (genusZeroSpecialVector ζ) (eq_of_det_genusZeroSpecialVector_eq_zero ζ)
        (genusZeroSpecialVector_inl ζ) Fact.out (isStable_genusZeroTree b₀) hdet
        (ofHomogeneous_genusZeroSpecialVector ζ) hsep),
    (tendsto_genusZeroReglueParam ζ).eventually
      ((genusZeroTree b₀).eventually_forall_proj_reglueMove_of_isAtStayingNode
        (genusZeroSpecialVector ζ) (eq_of_det_genusZeroSpecialVector_eq_zero ζ)
        (genusZeroSpecialVector_inl ζ) Fact.out (isStable_genusZeroTree b₀) hdet
        (ofHomogeneous_genusZeroSpecialVector ζ) hsep)] with p hP hS
  rintro ⟨v, a⟩ hz
  have hw := OnePoint.toHomogeneous_ne_zero a
  rw [genusZeroChart_proj_apply, genusZeroReglueBase_def, genusZeroReglueGlue_def]
  refine congrArg (genusZeroBaseHomeomorph r) ?_
  by_cases hst : (genusZeroTree b₀).IsAtStayingNode
      (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ))
      (genusZeroReglueParam p).1.1 (genusZeroReglueParam p).1.2 v (toHomogeneous a)
  · exact hS v _ hw hst
  · refine hP v _ hw ?_ hst
    rw [genusZeroReglueParam_def]
    exact (mem_plumbedDomain_iff_mem_regluePlumbedDomain ζ _ _ hw
      (OnePoint.ofHomogeneous_toHomogeneous a)).1 hz

/-- **The plumbed domain covers the fibre over `base`.** For parameters `p` near the center,
every point `y` of the total space over `genusZeroReglueBase ζ p` is the image under
`genusZeroReglueGlue ζ p` of a point of the plumbed domain of `p`. -/
theorem eventually_exists_genusZeroReglueGlue_eq :
    ∀ᶠ p in 𝓝 ((0, 0, ((genusZeroChart r).fibre b₀).marking.point ∘ Sum.inr) :
        (genusZeroChart r).ReglueParam b₀),
      ∀ y : (genusZeroChart r).X, (genusZeroChart r).family.proj y = genusZeroReglueBase ζ p →
        ∃ z ∈ ζ.plumbedDomain p.1 p.2.1, genusZeroReglueGlue ζ p z = y := by
  filter_upwards [(tendsto_genusZeroReglueParam ζ).eventually
      ((genusZeroTree b₀).eventually_iUnion_image_reglueMove_eq_preimage_proj
        (genusZeroSpecialVector ζ) (eq_of_det_genusZeroSpecialVector_eq_zero ζ)
        (genusZeroSpecialVector_inl ζ) (isStable_genusZeroTree b₀)
        (fun e ↦ (genusZeroMobiusMatrix ζ e).det_ne_zero)
        (ofHomogeneous_genusZeroSpecialVector ζ) (radiusTwoDiscs_genusZeroMobiusMatrix ζ))]
    with p hp y hy
  rw [genusZeroChart_proj_apply, genusZeroReglueBase_def] at hy
  obtain ⟨v, w, ⟨hw, hwP⟩, rfl⟩ :=
    Set.mem_iUnion.1 ((Set.ext_iff.1 hp y).2 ((genusZeroBaseHomeomorph r).injective hy))
  rw [genusZeroReglueParam_def] at hwP
  exact ⟨⟨v, ofHomogeneous w⟩, (mk_ofHomogeneous_mem_plumbedDomain_iff ζ _ _ v hw).2 hwP,
    genusZeroReglueGlue_mk_ofHomogeneous ζ p v hw⟩

/-- **On the plumbed domain, `glue` identifies exactly the points of the plumbing relation.** For
parameters `p` near the center, two distinct points `z ≠ z'` of the plumbed domain of `p` have
the same image under `genusZeroReglueGlue ζ p` exactly when `ζ.PlumbingRel` relates them. -/
theorem eventually_genusZeroReglueGlue_eq_genusZeroReglueGlue_iff :
    ∀ᶠ p in 𝓝 ((0, 0, ((genusZeroChart r).fibre b₀).marking.point ∘ Sum.inr) :
        (genusZeroChart r).ReglueParam b₀),
      ∀ z ∈ ζ.plumbedDomain p.1 p.2.1, ∀ z' ∈ ζ.plumbedDomain p.1 p.2.1, z ≠ z' →
        (genusZeroReglueGlue ζ p z = genusZeroReglueGlue ζ p z' ↔
          ζ.PlumbingRel p.1 p.2.1 z z') := by
  filter_upwards [(tendsto_genusZeroReglueParam ζ).eventually
      ((genusZeroTree b₀).eventually_reglueMove_eq_iff_exists_regluePlumbingRel
        (genusZeroSpecialVector ζ) (eq_of_det_genusZeroSpecialVector_eq_zero ζ)
        (genusZeroSpecialVector_inl ζ) (isStable_genusZeroTree b₀)
        (fun e ↦ (genusZeroMobiusMatrix ζ e).det_ne_zero)
        (ofHomogeneous_genusZeroSpecialVector ζ) (radiusTwoDiscs_genusZeroMobiusMatrix ζ))]
    with p hp
  rintro ⟨v, a⟩ hz ⟨v', a'⟩ hz' hne
  have hw := OnePoint.toHomogeneous_ne_zero a
  have hw' := OnePoint.toHomogeneous_ne_zero a'
  have hP : toHomogeneous a ∈ (genusZeroTree b₀).regluePlumbedDomain
      (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ))
      (genusZeroReglueParam p).1.1 (genusZeroReglueParam p).1.2 v := by
    rw [genusZeroReglueParam_def]
    exact (mem_plumbedDomain_iff_mem_regluePlumbedDomain ζ _ _ hw
      (OnePoint.ofHomogeneous_toHomogeneous a)).1 hz
  have hP' : toHomogeneous a' ∈ (genusZeroTree b₀).regluePlumbedDomain
      (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ))
      (genusZeroReglueParam p).1.1 (genusZeroReglueParam p).1.2 v' := by
    rw [genusZeroReglueParam_def]
    exact (mem_plumbedDomain_iff_mem_regluePlumbedDomain ζ _ _ hw'
      (OnePoint.ofHomogeneous_toHomogeneous a')).1 hz'
  rw [← OnePoint.ofHomogeneous_toHomogeneous a] at hne ⊢
  rw [← OnePoint.ofHomogeneous_toHomogeneous a'] at hne ⊢
  -- Two distinct points lie on different components or have independent vectors.
  have hvw : v ≠ v' ∨ (of ![toHomogeneous a, toHomogeneous a']).det ≠ 0 := by
    refine or_iff_not_imp_left.2 fun hv h ↦ hne ?_
    obtain rfl := not_not.1 hv
    exact congrArg (Sigma.mk v) ((OnePoint.ofHomogeneous_eq_ofHomogeneous_iff hw hw').2 h)
  have hrel := genusZeroChart_plumbingRel_mk_ofHomogeneous_iff ζ p.1 p.2.1 (v := v) (v' := v')
    hw hw'
  simp only [SerreGraph.src_rev] at hrel
  refine (Eq.congr (genusZeroReglueGlue_mk_ofHomogeneous ζ p v hw)
    (genusZeroReglueGlue_mk_ofHomogeneous ζ p v' hw')).trans
      ((hp v v' _ _ hP hP' hw hw' hvw).trans ?_)
  rw [genusZeroReglueParam_def]
  exact hrel.symm

/-- **`glue` sends the ordered marks to their sections.** For parameters `p` near the center,
`genusZeroReglueGlue ζ p` sends each ordered mark `inl a` of the curve over `b₀` to the value of
the section of that mark at `genusZeroReglueBase ζ p`. -/
theorem eventually_genusZeroReglueGlue_point_inl :
    ∀ᶠ p in 𝓝 ((0, 0, ((genusZeroChart r).fibre b₀).marking.point ∘ Sum.inr) :
        (genusZeroChart r).ReglueParam b₀),
      ∀ a, genusZeroReglueGlue ζ p (((genusZeroChart r).fibre b₀).marking.point (.inl a)) =
        (genusZeroChart r).family.incl
          ((genusZeroChart r).markSection (.inl a) (genusZeroReglueBase ζ p)) := by
  refine eventually_all.2 fun a ↦ ?_
  filter_upwards [(tendsto_genusZeroReglueParam ζ).eventually
      ((genusZeroTree b₀).eventually_reglueMove_inl_eq_markSection (genusZeroSpecialVector ζ)
        (eq_of_det_genusZeroSpecialVector_eq_zero ζ) (genusZeroSpecialVector_inl ζ)
        (isStable_genusZeroTree b₀) (fun e ↦ (genusZeroMobiusMatrix ζ e).det_ne_zero)
        (k := a) rfl)] with p hp
  rw [genusZeroChart_incl_apply, genusZeroReglueBase_def, genusZeroChart_markSection,
    genusZeroMarkSection_apply, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply,
    coe_markSectionSmoothLocus, ← hp, genusZeroReglueGlue_def, genusZeroSpecialVector_inr]
  -- The marks of `(genusZeroChart r).fibre b₀` are those of `genusZeroTree b₀` by
  -- `genusZeroChart_fibre`, which holds by `rfl` and which `rw` cannot apply inside the types
  -- of the points.
  rfl

/-- **`glue` sends the points of the parameter to the auxiliary marks.** For parameters
`p = (σ, τ, x)` near the center, `genusZeroReglueGlue ζ p` sends each point `x j` to the value of
the section of the auxiliary mark `inr j` at `genusZeroReglueBase ζ p`. -/
theorem eventually_genusZeroReglueGlue_inr :
    ∀ᶠ p in 𝓝 ((0, 0, ((genusZeroChart r).fibre b₀).marking.point ∘ Sum.inr) :
        (genusZeroChart r).ReglueParam b₀),
      ∀ j, genusZeroReglueGlue ζ p (p.2.2 j) =
        (genusZeroChart r).family.incl
          ((genusZeroChart r).markSection (.inr j) (genusZeroReglueBase ζ p)) := by
  have hx : Continuous fun p : (genusZeroChart r).ReglueParam b₀ ↦ p.2.2 :=
    continuous_snd.snd
  refine eventually_all.2 fun j ↦ ?_
  filter_upwards [(tendsto_genusZeroReglueParam ζ).eventually
      ((genusZeroTree b₀).eventually_reglueMove_inr_eq_markSection (genusZeroSpecialVector ζ)
        (eq_of_det_genusZeroSpecialVector_eq_zero ζ) (genusZeroSpecialVector_inl ζ)
        (isStable_genusZeroTree b₀) (fun e ↦ (genusZeroMobiusMatrix ζ e).det_ne_zero)
        (j := j) rfl),
    hx.continuousAt.eventually eventually_mk_ofHomogeneous_genusZeroMarkCoords] with p hp hm
  rw [genusZeroChart_incl_apply, genusZeroReglueBase_def, genusZeroChart_markSection,
    genusZeroMarkSection_apply, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply,
    coe_markSectionSmoothLocus, ← hp, ← hm j]
  have hw : genusZeroMarkCoords b₀ p.2.2 j ≠ 0 := by
    rw [genusZeroMarkCoords_def]
    exact OnePoint.chartHomogeneous_ne_zero _ _
  refine (genusZeroReglueGlue_mk_ofHomogeneous ζ p _ hw).trans ?_
  rw [genusZeroReglueParam_def]

end StableCurve

end SymplecticGeometry

end
