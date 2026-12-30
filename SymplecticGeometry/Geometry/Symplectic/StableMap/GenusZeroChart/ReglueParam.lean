/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.MobiusMatrix
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.MoveLift
public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.ChartHomogeneous

/-!
# The parameters of a regluing of the genus-zero chart in tree coordinates

For Möbius coordinates `ζ : (genusZeroChart r).BranchCoordinates b₀`, a regluing of the
genus-zero chart (`CurveChart.Regluing`, `StableMap/GluingChart.lean`) takes parameters
`p = (σ, τ, x)` in `(genusZeroChart r).ReglueParam b₀`: node positions `σ e` at the branches,
gluing parameters `τ f` at the flags, and auxiliary marks `x j`, points of the normalization of
`genusZeroTree b₀`. The regluing of `Smooth/Reglue/` (`TreeCurve.reglueBase`,
`TreeCurve.reglueMove`, `TreeCurve.reglueMoveLift`) takes instead `((σ, τ), x')`, where `x' j` are
homogeneous coordinates of the moved marks on the components of the marks `inr j`. This file
translates the first parameters into the second, and reads the three maps of `Smooth/Reglue/`
as maps of the chart.

The branches `(genusZeroTree b₀).Flag × Bool` are the edges of `serreGraph`, so `σ` and `τ` are
kept. The homogeneous coordinates of `x j` are those of the chart of `OnePoint ℂ` at the present
mark `inr j` (`OnePoint.chartHomogeneous`): `StableCurve.genusZeroMarkCoords b₀ x`. At the present
marks they are the vectors `genusZeroSpecialVector ζ (inr (inr j))`, so the map
`StableCurve.genusZeroReglueParam` sends the center `(0, 0, point ∘ inr)` to the point
`((0, 0), x₀)` at which the statements of `Smooth/Reglue/` hold eventually
(`StableCurve.genusZeroReglueParam_center`), and it is continuous near the center
(`StableCurve.eventually_continuousAt_genusZeroReglueParam`), so that each such statement pulls
back to a neighbourhood of the center (`StableCurve.tendsto_genusZeroReglueParam`). The
coordinates are smooth in `x` near the present marks
(`StableCurve.eventually_contMDiffAt_genusZeroMarkCoords`), and give back the points `x j` there
(`StableCurve.eventually_mk_ofHomogeneous_genusZeroMarkCoords`,
`StableCurve.eventually_reglueMovedPoints_genusZeroReglueParam`).

The maps of the chart are read as `GenusZeroChart/Remarking.lean` reads `remarkBase` and
`remarkMove`: the base point through `genusZeroBaseHomeomorph r`, a point of the total space as a
point of `Moduli (Option (Fin 2 ⊕ Fin r))`, and a point of the smooth locus through
`genusZeroSmoothLocusHomeomorph r`, with the matrices `genusZeroMobiusMatrix ζ` and the vectors
`genusZeroSpecialVector ζ` of `GenusZeroChart/MobiusMatrix.lean`. A point `z` of the
normalization is read as its component and the homogeneous coordinates `toHomogeneous z.2`; any
other nonzero coordinates of that point give the same value, since `TreeCurve.reglueMove` does
not change when its coordinates are rescaled (`TreeCurve.reglueMove_smul`,
`TreeCurve.reglueMoveLift_smul`;
`StableCurve.genusZeroReglueGlue_mk_ofHomogeneous`,
`StableCurve.genusZeroReglueGlueLift_mk_ofHomogeneous`).

## Main definitions

* `SymplecticGeometry.StableCurve.genusZeroMarkCoords b₀ x`: homogeneous coordinates of the
  auxiliary marks `x j`, in the charts at the present marks.
* `SymplecticGeometry.StableCurve.genusZeroReglueParam p`: the parameters of `Smooth/Reglue/` of
  the chart parameters `p`.
* `SymplecticGeometry.StableCurve.genusZeroReglueBase ζ`, `genusZeroReglueGlue ζ`,
  `genusZeroReglueGlueLift ζ`: `TreeCurve.reglueBase`, `TreeCurve.reglueMove` and
  `TreeCurve.reglueMoveLift` of `genusZeroTree b₀`, read as maps of the chart.

## Main results

* `SymplecticGeometry.StableCurve.tendsto_genusZeroReglueParam`: the parameters near the center
  tend to `((0, 0), x₀)`.
* `SymplecticGeometry.StableCurve.eventually_contMDiffAt_genusZeroMarkCoords`: the coordinates
  of the marks are smooth near the present marks.
* `SymplecticGeometry.StableCurve.eventually_reglueMovedPoints_genusZeroReglueParam`: near the
  center, the points of the coordinates of the marks are the points `x j`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Appendix C, §C.1.
* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], Section 5.
-/

public section

noncomputable section

open Filter Topology TauCeti TauCeti.NodalGluing
open OnePoint (ofHomogeneous toHomogeneous chartHomogeneous)
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace StableCurve

variable {r : ℕ} [Fact (1 ≤ r)]

/-! ### The coordinates of the auxiliary marks -/

variable (b₀ : (genusZeroChart r).B) in
/-- **Homogeneous coordinates of the auxiliary marks.** For a position `x` of the auxiliary marks
of the curve over `b₀`, the coordinates of the point `x j` in the chart of `OnePoint ℂ` at the
present mark `inr j` (`OnePoint.chartHomogeneous`). Near the present marks, they are homogeneous
coordinates of `x j` on the component of the mark `inr j`
(`StableCurve.eventually_mk_ofHomogeneous_genusZeroMarkCoords`). -/
def genusZeroMarkCoords (x : Fin r → Σ i, ((genusZeroChart r).fibre b₀).X i) :
    Fin r → Fin 2 → ℂ :=
  fun j ↦ chartHomogeneous ((genusZeroTree b₀).marking.point (.inr j)).2 (x j).2

variable {b₀ : (genusZeroChart r).B}

theorem genusZeroMarkCoords_def (x : Fin r → Σ i, ((genusZeroChart r).fibre b₀).X i) :
    genusZeroMarkCoords b₀ x =
      fun j ↦ chartHomogeneous ((genusZeroTree b₀).marking.point (.inr j)).2 (x j).2 :=
  (rfl)

/-- At the present marks, the coordinates of the marks are their vectors
`genusZeroSpecialVector ζ (inr (inr j))`. -/
theorem genusZeroMarkCoords_point (ζ : (genusZeroChart r).BranchCoordinates b₀) :
    genusZeroMarkCoords b₀ (((genusZeroChart r).fibre b₀).marking.point ∘ Sum.inr) =
      fun j ↦ genusZeroSpecialVector ζ (.inr (.inr j)) :=
  funext fun _ ↦ (OnePoint.chartHomogeneous_self _).trans (genusZeroSpecialVector_inr ζ _).symm

/-- Near the present marks, each point `x j` lies on the component of the mark `inr j`, in the
source of the chart at that mark. -/
theorem eventually_fst_eq_and_snd_mem_chartAt_genusZeroTree_point :
    ∀ᶠ x in 𝓝 (((genusZeroChart r).fibre b₀).marking.point ∘ Sum.inr), ∀ j : Fin r,
      (x j).1 = ((genusZeroTree b₀).marking.point (.inr j)).1 ∧
        (x j).2 ∈ (chartAt ℂ ((genusZeroTree b₀).marking.point (.inr j)).2).source := by
  refine eventually_all.2 fun j ↦ ?_
  have hc : Continuous fun x : Fin r → Σ i, ((genusZeroChart r).fibre b₀).X i ↦ x j :=
    continuous_apply j
  have hU : {z : Σ i, ((genusZeroChart r).fibre b₀).X i |
      z.1 = ((genusZeroTree b₀).marking.point (.inr j)).1 ∧
        z.2 ∈ (chartAt ℂ ((genusZeroTree b₀).marking.point (.inr j)).2).source} ∈
      𝓝 ((genusZeroTree b₀).marking.point (.inr j)) := by
    obtain ⟨v, a⟩ := (genusZeroTree b₀).marking.point (.inr j)
    refine (isOpen_sigma_iff.2 fun i ↦ ?_).mem_nhds ⟨rfl, mem_chart_source ℂ a⟩
    by_cases hi : i = v
    · subst hi
      convert (chartAt ℂ a).open_source using 1
      ext b
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩
    · convert isOpen_empty using 1
      ext b
      exact iff_of_false (fun h ↦ hi h.1) id
  exact (hc.tendsto (((genusZeroChart r).fibre b₀).marking.point ∘ Sum.inr)).eventually_mem hU

/-- **The coordinates of the marks are smooth** near the present marks, for the real models. -/
theorem eventually_contMDiffAt_genusZeroMarkCoords :
    ∀ᶠ x in 𝓝 (((genusZeroChart r).fibre b₀).marking.point ∘ Sum.inr),
      ContMDiffAt (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin r → Fin 2 → ℂ) ∞
        (genusZeroMarkCoords b₀) x := by
  filter_upwards [eventually_fst_eq_and_snd_mem_chartAt_genusZeroTree_point] with x hx
  refine contMDiffAt_pi_module_iff.2 fun j ↦ ?_
  exact ContMDiffAt.comp (g := fun z : Σ i, ((genusZeroChart r).fibre b₀).X i ↦
      chartHomogeneous ((genusZeroTree b₀).marking.point (.inr j)).2 z.2)
    (f := fun x : Fin r → Σ i, ((genusZeroChart r).fibre b₀).X i ↦ x j) x
    (OnePoint.contMDiffAt_chartHomogeneous_snd ℝ (hx j).2) contMDiff_apply.contMDiffAt

/-- The coordinates of the marks are continuous near the present marks. -/
theorem eventually_continuousAt_genusZeroMarkCoords :
    ∀ᶠ x in 𝓝 (((genusZeroChart r).fibre b₀).marking.point ∘ Sum.inr),
      ContinuousAt (genusZeroMarkCoords b₀) x :=
  eventually_contMDiffAt_genusZeroMarkCoords.mono fun _ h ↦ h.continuousAt

/-- The coordinates of the marks tend to the vectors of the marks at the present marks. -/
theorem tendsto_genusZeroMarkCoords (ζ : (genusZeroChart r).BranchCoordinates b₀) :
    Tendsto (genusZeroMarkCoords b₀) (𝓝 (((genusZeroChart r).fibre b₀).marking.point ∘ Sum.inr))
      (𝓝 fun j ↦ genusZeroSpecialVector ζ (.inr (.inr j))) := by
  rw [← genusZeroMarkCoords_point ζ]
  exact eventually_continuousAt_genusZeroMarkCoords.self_of_nhds

/-- **The coordinates of the marks give back the marks.** Near the present marks, the point with
the coordinates `genusZeroMarkCoords b₀ x j` on the component of the mark `inr j` is `x j`. -/
theorem eventually_mk_ofHomogeneous_genusZeroMarkCoords :
    ∀ᶠ x in 𝓝 (((genusZeroChart r).fibre b₀).marking.point ∘ Sum.inr), ∀ j : Fin r,
      (⟨((genusZeroTree b₀).marking.point (.inr j)).1,
        ofHomogeneous (genusZeroMarkCoords b₀ x j)⟩ : Σ _ : (genusZeroTree b₀).V, OnePoint ℂ) =
          x j := by
  filter_upwards [eventually_fst_eq_and_snd_mem_chartAt_genusZeroTree_point] with x hx j
  obtain ⟨h1, h2⟩ := hx j
  rw [genusZeroMarkCoords_def, OnePoint.ofHomogeneous_chartHomogeneous h2]
  exact Sigma.ext h1.symm HEq.rfl

/-! ### The parameters of `Smooth/Reglue/` -/

/-- **The parameters of `Smooth/Reglue/` of a chart parameter.** The chart parameter
`p = (σ, τ, x)` gives the node positions `σ` at the branches, read as edges of `serreGraph`, the
gluing parameters `τ`, and the coordinates `genusZeroMarkCoords b₀ x` of the auxiliary marks. -/
def genusZeroReglueParam (p : (genusZeroChart r).ReglueParam b₀) :
    (((serreGraph (genusZeroTree b₀).data).E → ℂ) × ((genusZeroTree b₀).Flag → ℂ)) ×
      (Fin r → Fin 2 → ℂ) :=
  ((p.1, p.2.1), genusZeroMarkCoords b₀ p.2.2)

theorem genusZeroReglueParam_def (p : (genusZeroChart r).ReglueParam b₀) :
    genusZeroReglueParam p = ((p.1, p.2.1), genusZeroMarkCoords b₀ p.2.2) :=
  (rfl)

/-- **The center goes to `((0, 0), x₀)`.** The chart parameter without moves and gluing at the
present marks gives the parameters `((0, 0), x₀)` with `x₀ j = genusZeroSpecialVector ζ
(inr (inr j))`, at which the statements of `Smooth/Reglue/` hold eventually. -/
theorem genusZeroReglueParam_center (ζ : (genusZeroChart r).BranchCoordinates b₀) :
    genusZeroReglueParam
        ((0, 0, ((genusZeroChart r).fibre b₀).marking.point ∘ Sum.inr) :
          (genusZeroChart r).ReglueParam b₀) =
      ((0 : ((serreGraph (genusZeroTree b₀).data).E → ℂ) × ((genusZeroTree b₀).Flag → ℂ)),
        fun j ↦ genusZeroSpecialVector ζ (.inr (.inr j))) :=
  Prod.ext rfl (genusZeroMarkCoords_point ζ)

/-- The parameters of `Smooth/Reglue/` depend continuously on the chart parameters near the
center. -/
theorem eventually_continuousAt_genusZeroReglueParam :
    ∀ᶠ p in 𝓝 ((0, 0, ((genusZeroChart r).fibre b₀).marking.point ∘ Sum.inr) :
        (genusZeroChart r).ReglueParam b₀),
      ContinuousAt genusZeroReglueParam p := by
  have hx : Continuous fun p : (genusZeroChart r).ReglueParam b₀ ↦ p.2.2 :=
    continuous_snd.snd
  filter_upwards [hx.continuousAt.eventually eventually_continuousAt_genusZeroMarkCoords]
    with p hp
  exact (continuous_fst.prodMk continuous_snd.fst).continuousAt.prodMk
    (ContinuousAt.comp (g := genusZeroMarkCoords b₀)
      (f := fun p : (genusZeroChart r).ReglueParam b₀ ↦ p.2.2) hp hx.continuousAt)

/-- **The parameters near the center tend to `((0, 0), x₀)`**, so every statement of
`Smooth/Reglue/` that holds eventually near `((0, 0), x₀)` holds for the parameters of the chart
parameters near the center. -/
theorem tendsto_genusZeroReglueParam (ζ : (genusZeroChart r).BranchCoordinates b₀) :
    Tendsto genusZeroReglueParam
      (𝓝 ((0, 0, ((genusZeroChart r).fibre b₀).marking.point ∘ Sum.inr) :
        (genusZeroChart r).ReglueParam b₀))
      (𝓝 ((0 : ((serreGraph (genusZeroTree b₀).data).E → ℂ) × ((genusZeroTree b₀).Flag → ℂ)),
        fun j ↦ genusZeroSpecialVector ζ (.inr (.inr j)))) := by
  have h := eventually_continuousAt_genusZeroReglueParam (b₀ := b₀)
  rw [← genusZeroReglueParam_center ζ]
  exact h.self_of_nhds

/-- **The points of the coordinates of the marks are the marks.** Near the center, the point of
the glued curve given by the coordinates of the mark `inr j` on its component
(`TreeCurve.reglueMovedPoints`) is the image of `x j`. -/
theorem eventually_reglueMovedPoints_genusZeroReglueParam :
    ∀ᶠ p in 𝓝 ((0, 0, ((genusZeroChart r).fibre b₀).marking.point ∘ Sum.inr) :
        (genusZeroChart r).ReglueParam b₀), ∀ j : Fin r,
      (genusZeroTree b₀).reglueMovedPoints (genusZeroReglueParam p).2 j =
        Quotient.mk _ (p.2.2 j) := by
  have hx : Continuous fun p : (genusZeroChart r).ReglueParam b₀ ↦ p.2.2 :=
    continuous_snd.snd
  filter_upwards [hx.continuousAt.eventually eventually_mk_ofHomogeneous_genusZeroMarkCoords]
    with p hp j
  rw [TreeCurve.reglueMovedPoints_def, genusZeroReglueParam_def]
  exact congrArg (Quotient.mk _) (hp j)

/-! ### The maps of the regluing -/

variable (ζ : (genusZeroChart r).BranchCoordinates b₀)

/-- **The base point of the regluing of the genus-zero chart**: the regluing
`TreeCurve.reglueBase` of `genusZeroTree b₀`, with the vectors `genusZeroSpecialVector ζ`, the
matrices `genusZeroMobiusMatrix ζ` and the parameters `genusZeroReglueParam p`, read in the base
of the chart through `genusZeroBaseHomeomorph r`. -/
def genusZeroReglueBase (p : (genusZeroChart r).ReglueParam b₀) : (genusZeroChart r).B :=
  genusZeroBaseHomeomorph r ((genusZeroTree b₀).reglueBase (isStable_genusZeroTree b₀)
    (genusZeroSpecialVector ζ) (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ))
    (genusZeroReglueParam p).1.1 (genusZeroReglueParam p).1.2 (genusZeroReglueParam p).2)

theorem genusZeroReglueBase_def (p : (genusZeroChart r).ReglueParam b₀) :
    genusZeroReglueBase ζ p =
      genusZeroBaseHomeomorph r ((genusZeroTree b₀).reglueBase (isStable_genusZeroTree b₀)
        (genusZeroSpecialVector ζ) (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ))
        (genusZeroReglueParam p).1.1 (genusZeroReglueParam p).1.2 (genusZeroReglueParam p).2) :=
  (rfl)

/-- **The map `glue` of the regluing of the genus-zero chart**: the regluing with an extra point
`TreeCurve.reglueMove` of `genusZeroTree b₀`, with the vectors `genusZeroSpecialVector ζ`, the
matrices `genusZeroMobiusMatrix ζ` and the parameters `genusZeroReglueParam p`, at the component
`z.1` of the point `z` and its homogeneous coordinates `toHomogeneous z.2`. -/
def genusZeroReglueGlue (p : (genusZeroChart r).ReglueParam b₀)
    (z : Σ i, ((genusZeroChart r).fibre b₀).X i) : (genusZeroChart r).X :=
  (genusZeroTree b₀).reglueMove (isStable_genusZeroTree b₀) (genusZeroSpecialVector ζ)
    (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ))
    (genusZeroReglueParam p).1.1 (genusZeroReglueParam p).1.2 (genusZeroReglueParam p).2 z.1
    (toHomogeneous z.2)

theorem genusZeroReglueGlue_def (p : (genusZeroChart r).ReglueParam b₀)
    (z : Σ i, ((genusZeroChart r).fibre b₀).X i) :
    genusZeroReglueGlue ζ p z =
      (genusZeroTree b₀).reglueMove (isStable_genusZeroTree b₀) (genusZeroSpecialVector ζ)
        (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ))
        (genusZeroReglueParam p).1.1 (genusZeroReglueParam p).1.2 (genusZeroReglueParam p).2 z.1
        (toHomogeneous z.2) :=
  (rfl)

/-- **The map `glue` in any homogeneous coordinates.** At the point with nonzero homogeneous
coordinates `w` on the component `v`, the map `glue` is the regluing with an extra point at
`(v, w)`. -/
theorem genusZeroReglueGlue_mk_ofHomogeneous (p : (genusZeroChart r).ReglueParam b₀)
    (v : (genusZeroTree b₀).V) {w : Fin 2 → ℂ} (hw : w ≠ 0) :
    genusZeroReglueGlue ζ p ⟨v, ofHomogeneous w⟩ =
      (genusZeroTree b₀).reglueMove (isStable_genusZeroTree b₀) (genusZeroSpecialVector ζ)
        (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ))
        (genusZeroReglueParam p).1.1 (genusZeroReglueParam p).1.2 (genusZeroReglueParam p).2 v
        w := by
  obtain ⟨c, hc, hcw⟩ := OnePoint.exists_toHomogeneous_ofHomogeneous_eq_smul hw
  rw [genusZeroReglueGlue_def, hcw, TreeCurve.reglueMove_smul _ _ _ _ _ _ _ _ _ hc]

/-- The default point of `genusZeroReglueGlueLift`, where the regluing with an extra point lies on
the node locus: the section of the mark `inl 0` at `b₀`. -/
def genusZeroReglueLiftDefault (b₀ : (genusZeroChart r).B) : curveSmoothLocus (Fin 2 ⊕ Fin r) :=
  markSectionSmoothLocus (.inl 0) ((genusZeroBaseHomeomorph r).symm b₀)

/-- The definition of `genusZeroReglueLiftDefault`. -/
theorem genusZeroReglueLiftDefault_def (b₀ : (genusZeroChart r).B) :
    genusZeroReglueLiftDefault b₀ =
      markSectionSmoothLocus (.inl 0) ((genusZeroBaseHomeomorph r).symm b₀) :=
  (rfl)

/-- **The map `glueLift` of the regluing of the genus-zero chart**: the regluing with an extra
point read on the smooth locus, `TreeCurve.reglueMoveLift` of `genusZeroTree b₀`, with the vectors
`genusZeroSpecialVector ζ`, the matrices `genusZeroMobiusMatrix ζ`, the default point
`genusZeroReglueLiftDefault b₀` and the parameters `genusZeroReglueParam p`, at the component
`z.1` of the point `z` and its homogeneous coordinates `toHomogeneous z.2`, read in the smooth
locus of the chart through `genusZeroSmoothLocusHomeomorph r`. -/
def genusZeroReglueGlueLift (p : (genusZeroChart r).ReglueParam b₀)
    (z : Σ i, ((genusZeroChart r).fibre b₀).X i) : (genusZeroChart r).Y :=
  genusZeroSmoothLocusHomeomorph r ((genusZeroTree b₀).reglueMoveLift (isStable_genusZeroTree b₀)
    (genusZeroSpecialVector ζ) (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ))
    (genusZeroReglueLiftDefault b₀) (genusZeroReglueParam p).1.1 (genusZeroReglueParam p).1.2
    (genusZeroReglueParam p).2 z.1 (toHomogeneous z.2))

theorem genusZeroReglueGlueLift_def (p : (genusZeroChart r).ReglueParam b₀)
    (z : Σ i, ((genusZeroChart r).fibre b₀).X i) :
    genusZeroReglueGlueLift ζ p z =
      genusZeroSmoothLocusHomeomorph r ((genusZeroTree b₀).reglueMoveLift
        (isStable_genusZeroTree b₀) (genusZeroSpecialVector ζ)
        (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ))
        (genusZeroReglueLiftDefault b₀) (genusZeroReglueParam p).1.1 (genusZeroReglueParam p).1.2
        (genusZeroReglueParam p).2 z.1 (toHomogeneous z.2)) :=
  (rfl)

/-- **The map `glueLift` in any homogeneous coordinates.** At the point with nonzero homogeneous
coordinates `w` on the component `v`, the map `glueLift` is the regluing with an extra point at
`(v, w)` read on the smooth locus. -/
theorem genusZeroReglueGlueLift_mk_ofHomogeneous (p : (genusZeroChart r).ReglueParam b₀)
    (v : (genusZeroTree b₀).V) {w : Fin 2 → ℂ} (hw : w ≠ 0) :
    genusZeroReglueGlueLift ζ p ⟨v, ofHomogeneous w⟩ =
      genusZeroSmoothLocusHomeomorph r ((genusZeroTree b₀).reglueMoveLift
        (isStable_genusZeroTree b₀) (genusZeroSpecialVector ζ)
        (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ))
        (genusZeroReglueLiftDefault b₀) (genusZeroReglueParam p).1.1 (genusZeroReglueParam p).1.2
        (genusZeroReglueParam p).2 v w) := by
  obtain ⟨c, hc, hcw⟩ := OnePoint.exists_toHomogeneous_ofHomogeneous_eq_smul hw
  rw [genusZeroReglueGlueLift_def, hcw, TreeCurve.reglueMoveLift_smul _ _ _ _ _ _ _ _ _ _ hc]

end StableCurve

end SymplecticGeometry

end
