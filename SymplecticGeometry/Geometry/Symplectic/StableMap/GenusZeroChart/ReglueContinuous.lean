/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.ReglueParam
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Continuous
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Smooth
import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.ReglueDomain

/-!
# Continuity of the regluing of the genus-zero chart near the center

For Möbius coordinates `ζ : (genusZeroChart r).BranchCoordinates b₀`, the maps
`StableCurve.genusZeroReglueBase ζ` and `StableCurve.genusZeroReglueGlue ζ` of
`GenusZeroChart/ReglueParam.lean` read the regluing of `Smooth/Reglue/` of the tree
`genusZeroTree b₀` as maps of the chart. This file proves, for the chart parameters `p` near the
center `(0, 0, point ∘ inr)`:

* the base point is continuous at `p`
  (`StableCurve.eventually_continuousAt_genusZeroReglueBase`), from
  `TreeCurve.eventually_continuousAt_reglueBase`;
* for `p = (σ, τ, x)`, the base point is smooth in the auxiliary marks at `x`
  (`StableCurve.eventually_contMDiffAt_genusZeroReglueBase`), from
  `TreeCurve.eventually_contMDiffAt_reglueBase` and the smoothness of the coordinates of the
  marks, `StableCurve.eventually_contMDiffAt_genusZeroMarkCoords`;
* for every point `z` of the normalization, `glue` is continuous at `(p, z)` within the set of
  the pairs `(q, z')` with `z'` in the thick domain of `q`
  (`StableCurve.eventually_forall_continuousWithinAt_genusZeroReglueGlue`), from
  `TreeCurve.eventually_forall_continuousWithinAt_reglueMove`. Near `z`, a point of the
  normalization is read in the homogeneous coordinates of the chart of `OnePoint ℂ` at `z.2`
  (`OnePoint.chartHomogeneous`), which depend continuously on the point, and in which the thick
  domain of the chart is that of `Smooth/Reglue/`
  (`StableCurve.mk_ofHomogeneous_mem_thickDomain_iff`).

Each statement holds on a neighbourhood of the center, so on any open set `U` inside that
neighbourhood it gives the fields `continuousOn_base`, `contMDiffOn_base` and `continuousOn_glue`
of a regluing (`CurveChart.Regluing`, `StableMap/GluingChart.lean`) with that set of parameters.

## Main results

* `SymplecticGeometry.StableCurve.eventually_continuousAt_genusZeroReglueBase`
* `SymplecticGeometry.StableCurve.eventually_contMDiffAt_genusZeroReglueBase`
* `SymplecticGeometry.StableCurve.eventually_forall_continuousWithinAt_genusZeroReglueGlue`

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Appendix C, §C.1.
* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], Section 5.
-/

public section

noncomputable section

open Filter Topology TauCeti TauCeti.NodalGluing
open OnePoint (ofHomogeneous chartHomogeneous)
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace StableCurve

open scoped Moduli

variable {r : ℕ} [Fact (1 ≤ r)] {b₀ : (genusZeroChart r).B}
  (ζ : (genusZeroChart r).BranchCoordinates b₀)

/-- **The base point of the regluing is continuous near the center.** For the chart parameters
`p` near `(0, 0, point ∘ inr)`, the base point `genusZeroReglueBase ζ` is continuous at `p`. -/
theorem eventually_continuousAt_genusZeroReglueBase :
    ∀ᶠ p in 𝓝 ((0, 0, ((genusZeroChart r).fibre b₀).marking.point ∘ Sum.inr) :
        (genusZeroChart r).ReglueParam b₀),
      ContinuousAt (genusZeroReglueBase ζ) p := by
  filter_upwards [(tendsto_genusZeroReglueParam ζ).eventually
      ((genusZeroTree b₀).eventually_continuousAt_reglueBase (genusZeroSpecialVector ζ)
        (eq_of_det_genusZeroSpecialVector_eq_zero ζ) (genusZeroSpecialVector_inl ζ)
        (isStable_genusZeroTree b₀) fun e ↦ (genusZeroMobiusMatrix ζ e).det_ne_zero),
    eventually_continuousAt_genusZeroReglueParam] with p hp hq
  have h := (genusZeroBaseHomeomorph r).continuous.continuousAt.comp (hp.comp hq)
  exact h.congr (Eventually.of_forall fun p ↦ (genusZeroReglueBase_def ζ p).symm)

/-- **The base point of the regluing is smooth in the auxiliary marks near the center.** For the
chart parameters `p = (σ, τ, x)` near `(0, 0, point ∘ inr)`, the map
`x' ↦ genusZeroReglueBase ζ (σ, τ, x')` is smooth at `x`. -/
theorem eventually_contMDiffAt_genusZeroReglueBase :
    ∀ᶠ p in 𝓝 ((0, 0, ((genusZeroChart r).fibre b₀).marking.point ∘ Sum.inr) :
        (genusZeroChart r).ReglueParam b₀),
      ContMDiffAt (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, ℂ)) 𝓘(ℝ, CurveChartModel 0 2 r) ∞
        (fun x ↦ genusZeroReglueBase ζ (p.1, p.2.1, x)) p.2.2 := by
  have hx : Continuous fun p : (genusZeroChart r).ReglueParam b₀ ↦ p.2.2 :=
    continuous_snd.snd
  filter_upwards [(tendsto_genusZeroReglueParam ζ).eventually
      ((genusZeroTree b₀).eventually_contMDiffAt_reglueBase (genusZeroSpecialVector ζ)
        (eq_of_det_genusZeroSpecialVector_eq_zero ζ) (genusZeroSpecialVector_inl ζ)
        (isStable_genusZeroTree b₀) fun e ↦ (genusZeroMobiusMatrix ζ e).det_ne_zero),
    hx.continuousAt.eventually eventually_contMDiffAt_genusZeroMarkCoords] with p hp hc
  simp only [genusZeroReglueParam_def] at hp
  have h := (contMDiff_genusZeroBaseHomeomorph (r := r)).contMDiffAt.comp _ (hp.comp _ hc)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦
    (genusZeroReglueBase_def ζ _).trans ?_)
  simp only [genusZeroReglueParam_def, Function.comp_apply]
  -- The two sides agree up to reducible unfolding of the types of the base point.
  with_reducible rfl

/-- **The map `glue` of the regluing is continuous on the thick domain near the center.** For
the chart parameters `p` near `(0, 0, point ∘ inr)` and every point `z` of the normalization, the
map `(q, z') ↦ genusZeroReglueGlue ζ q z'` is continuous at `(p, z)` within the set of the pairs
with `z'` in the thick domain `ζ.thickDomain q.1 q.2.1`. -/
theorem eventually_forall_continuousWithinAt_genusZeroReglueGlue :
    ∀ᶠ p in 𝓝 ((0, 0, ((genusZeroChart r).fibre b₀).marking.point ∘ Sum.inr) :
        (genusZeroChart r).ReglueParam b₀), ∀ z : Σ i, ((genusZeroChart r).fibre b₀).X i,
      ContinuousWithinAt
        (fun q : (genusZeroChart r).ReglueParam b₀ × (Σ i, ((genusZeroChart r).fibre b₀).X i) ↦
          genusZeroReglueGlue ζ q.1 q.2)
        {q | q.2 ∈ ζ.thickDomain q.1.1 q.1.2.1} (p, z) := by
  filter_upwards [(tendsto_genusZeroReglueParam ζ).eventually
      ((genusZeroTree b₀).eventually_forall_continuousWithinAt_reglueMove
        (genusZeroSpecialVector ζ) (eq_of_det_genusZeroSpecialVector_eq_zero ζ)
        (genusZeroSpecialVector_inl ζ) (isStable_genusZeroTree b₀)
        (fun e ↦ (genusZeroMobiusMatrix ζ e).det_ne_zero)
        (ofHomogeneous_genusZeroSpecialVector ζ)),
    eventually_continuousAt_genusZeroReglueParam] with p hp hq z
  obtain ⟨v, a⟩ := z
  -- Near `⟨v, a⟩`, a point of the normalization is `⟨v, b⟩` with `b` in the source of the chart
  -- at `a`, and has the homogeneous coordinates `chartHomogeneous a b` there.
  have hN : Prod.snd ⁻¹' (Sigma.mk v '' (chartAt ℂ a).source) ∈
      𝓝 ((p, ⟨v, a⟩) :
        (genusZeroChart r).ReglueParam b₀ × (Σ i, ((genusZeroChart r).fibre b₀).X i)) :=
    continuous_snd.continuousAt.preimage_mem_nhds <|
      (isOpenMap_sigmaMk _ (chartAt ℂ a).open_source).mem_nhds ⟨a, mem_chart_source ℂ a, rfl⟩
  -- The map of `Smooth/Reglue/` on `v` and the coordinates of the parameters and of the point.
  let H : ((((serreGraph (genusZeroTree b₀).data).E → ℂ) × ((genusZeroTree b₀).Flag → ℂ)) ×
      (Fin r → Fin 2 → ℂ)) × (Fin 2 → ℂ) → (genusZeroChart r).X := fun q ↦
    (genusZeroTree b₀).reglueMove (isStable_genusZeroTree b₀) (genusZeroSpecialVector ζ)
      (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ)) q.1.1.1 q.1.1.2 q.1.2 v q.2
  let Ψ : (genusZeroChart r).ReglueParam b₀ × (Σ i, ((genusZeroChart r).fibre b₀).X i) →
      ((((serreGraph (genusZeroTree b₀).data).E → ℂ) × ((genusZeroTree b₀).Flag → ℂ)) ×
        (Fin r → Fin 2 → ℂ)) × (Fin 2 → ℂ) :=
    fun q ↦ (genusZeroReglueParam q.1, chartHomogeneous a q.2.2)
  have hΨ : ContinuousAt Ψ (p, ⟨v, a⟩) := by
    have hc : ContinuousAt (fun z : Σ i, ((genusZeroChart r).fibre b₀).X i ↦
        chartHomogeneous a z.2) ⟨v, a⟩ :=
      (OnePoint.contMDiffAt_chartHomogeneous_snd ℝ (n := 0)
        (z := (⟨v, a⟩ : Σ _ : (genusZeroTree b₀).V, OnePoint ℂ))
        (mem_chart_source ℂ a)).continuousAt
    exact (hq.comp continuous_fst.continuousAt).prodMk
      (ContinuousAt.comp (g := fun z : Σ i, ((genusZeroChart r).fibre b₀).X i ↦
        chartHomogeneous a z.2) (f := Prod.snd) hc continuous_snd.continuousAt)
  have h : ContinuousWithinAt (H ∘ Ψ)
      (Ψ ⁻¹' {q | q.2 ∈ (genusZeroTree b₀).reglueThickDomain
        (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ)) q.1.1.1 q.1.1.2 v})
      (p, ⟨v, a⟩) :=
    ContinuousWithinAt.comp (hp v (chartHomogeneous a a) (OnePoint.chartHomogeneous_ne_zero a a))
      hΨ.continuousWithinAt (Set.mapsTo_preimage _ _)
  -- On the neighbourhood, `glue` is `H ∘ Ψ`, and the thick domains agree.
  have hmk {q : (genusZeroChart r).ReglueParam b₀ × (Σ i, ((genusZeroChart r).fibre b₀).X i)}
      (hq : q.2 ∈ Sigma.mk v '' (chartAt ℂ a).source) :
      q.2 = (⟨v, ofHomogeneous (chartHomogeneous a q.2.2)⟩ :
        Σ _ : (genusZeroTree b₀).V, OnePoint ℂ) := by
    obtain ⟨q, i, b⟩ := q
    obtain ⟨b, hb, h⟩ := hq
    cases h
    exact congrArg _ (OnePoint.ofHomogeneous_chartHomogeneous hb).symm
  have hglue {q : (genusZeroChart r).ReglueParam b₀ × (Σ i, ((genusZeroChart r).fibre b₀).X i)}
      (hq : q.2 ∈ Sigma.mk v '' (chartAt ℂ a).source) :
      genusZeroReglueGlue ζ q.1 q.2 = H (Ψ q) := by
    rw [hmk hq]
    exact genusZeroReglueGlue_mk_ofHomogeneous ζ q.1 v (OnePoint.chartHomogeneous_ne_zero a _)
  refine (continuousWithinAt_inter hN).1 ((h.mono fun q hq' ↦ ?_).congr
    (fun q hq' ↦ hglue hq'.2) (hglue ⟨a, mem_chart_source ℂ a, rfl⟩))
  have h1 : q.2 ∈ ζ.thickDomain q.1.1 q.1.2.1 := hq'.1
  rw [hmk hq'.2] at h1
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Ψ, genusZeroReglueParam_def]
  exact (mk_ofHomogeneous_mem_thickDomain_iff ζ _ _ v (OnePoint.chartHomogeneous_ne_zero a _)).1 h1

end StableCurve

end SymplecticGeometry

end
