/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.MoveLift
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.FibreHolomorphic
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.OffThick
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Proj
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Smooth
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Sigma
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.Instances.OnePoint.Projectivization
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# The regluing with an extra point is holomorphic in the point

The lift `TreeCurve.reglueMoveLift C hC y Z d σ τ x v w` of the regluing with an extra point to
the smooth locus of the universal curve (`Smooth/Reglue/MoveLift.lean`) takes a component `v` and
homogeneous coordinates `w` on it. Reading `w` as the homogeneous coordinates
`OnePoint.toHomogeneous z.2` of a point `z` of the normalization `Σ _ : C.V, OnePoint ℂ` gives a
map from the normalization to the smooth locus. Under separated coordinates and for
`((σ, τ), x)` near `((0, 0), x₀)`, this map is differentiable at every point of the plumbed domain
at no node that stays, its differential takes values in the vertical space of the universal curve
(`TreeCurve.eventually_mfderiv_reglueMoveLift_mem_verticalSpace`), and, as a map to that space, it
is complex linear for the complex structure of the fibres
(`TreeCurve.eventually_isComplexLinear_mfderiv_reglueMoveLift`).

The argument is that of `mfderiv_normalizationLift_mem_verticalSpace` and
`isComplexLinear_mfderiv_normalizationLift` (`Smooth/NormalizationLift.lean`), which treat
`σ = 0`, `τ = 0` at `x₀`, through the general statements of `Smooth/FibreHolomorphic.lean`. For
fixed `(σ, τ, x)`, the lift lies over the regluing `TreeCurve.reglueBase`, which does not depend
on the point (`TreeCurve.eventually_forall_proj_reglueMove_of_mem_regluePlumbedDomain`). Near a
point `a` of `OnePoint ℂ`, the identity map has homogeneous coordinates `u b` holomorphic in `b`
(`OnePoint.exists_contMDiffAt_eventually_equivProjectivization_eq_mk`), proportional to
`OnePoint.toHomogeneous b`; the lift does not change when its coordinates are rescaled
(`TreeCurve.reglueMoveCrossRatios_smul`), and the plumbed domain and the set of coordinates at no
node that stays are open (`TreeCurve.isOpen_regluePlumbedDomain`,
`TreeCurve.isOpen_setOf_not_isAtStayingNode`), so near `a` the fibre coordinate of the lift is the
affine reading of a cross ratio `TreeCurve.reglueMoveCrossRatios` at `u b`. That reading is
holomorphic in the homogeneous coordinates
(`TreeCurve.contDiffAt_affineChart_reglueMoveCrossRatios` over `ℂ`), so the fibre coordinate is
holomorphic in `b`.

## Main results

* `TreeCurve.eventually_mfderiv_reglueMoveLift_mem_verticalSpace`: near `((0, 0), x₀)`, the lift
  read on the normalization is differentiable at the points of the plumbed domain at no node that
  stays, with a vertical differential.
* `TreeCurve.eventually_isComplexLinear_mfderiv_reglueMoveLift`: there, its differential is
  complex linear for the complex structure of the fibres.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
* [D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open Set Filter Topology Matrix TauCeti NodalGluing
open scoped Matrix Manifold ContDiff

namespace SymplecticGeometry.StableCurve

open scoped Moduli

namespace TreeCurve

variable {K M : Type*} (C : TreeCurve (K ⊕ M))

variable [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]

variable {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])

open Classical in
/-- Near a point `a` of `OnePoint ℂ`, the identity map has homogeneous coordinates `u b` that are
holomorphic at `a` and proportional to `OnePoint.toHomogeneous b` by a nonzero factor. -/
private theorem exists_contMDiffAt_toHomogeneous_eq_smul (a : OnePoint ℂ) :
    ∃ u : OnePoint ℂ → Fin 2 → ℂ, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 2 → ℂ) 1 u a ∧
      ∀ᶠ b in 𝓝 a, ∃ c : ℂ, c ≠ 0 ∧ OnePoint.toHomogeneous b = c • u b := by
  obtain ⟨u, hu, hmk⟩ := OnePoint.exists_contMDiffAt_eventually_equivProjectivization_eq_mk
    (n := 1) (contMDiffAt_id (I := 𝓘(ℂ, ℂ)) (x := a))
  refine ⟨u, hu, hmk.mono fun b ⟨hb, hbe⟩ ↦ ?_⟩
  obtain ⟨c, hc, hce⟩ := OnePoint.exists_toHomogeneous_ofHomogeneous_eq_smul hb
  refine ⟨c, hc, ?_⟩
  rwa [(OnePoint.equivProjectivization ℂ).injective
    ((OnePoint.equivProjectivization_ofHomogeneous hb).trans hbe.symm)] at hce

/-- Step of `TreeCurve.eventually_mfderiv_reglueMoveLift_mem_verticalSpace`: for fixed
`(σ, τ, x)` at which the lift has the cross ratios `reglueMoveCrossRatios` and lies over
`reglueBase` on the plumbed domain at no node that stays, the map `b ↦ lift (toHomogeneous b)` on
the component `v` is differentiable at such a point `a`, with differential `(0, D)` in the product
chart, `D` commuting with multiplication by `i`. -/
private theorem mfderiv_reglueMoveLift_toHomogeneous_eq [hK : Fact (3 ≤ Fintype.card (K ⊕ M))]
    {hC : C.IsStable} {d : curveSmoothLocus (K ⊕ M)} {σ : (serreGraph C.data).E → ℂ}
    {τ : C.Flag → ℂ} {x : M → Fin 2 → ℂ} {v : C.V} {a : OnePoint ℂ}
    (hf : ∀ w : Fin 2 → ℂ, w ≠ 0 → w ∈ C.regluePlumbedDomain Z σ τ v →
      ¬ C.IsAtStayingNode Z σ τ v w → ∀ (z : OnePoint ℂ) (hz : z ∉ C.marking.specialPoints v),
        ((C.reglueMoveLift hC y Z d σ τ x v w : Moduli (Option (K ⊕ M))) :
          (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ) = C.reglueMoveCrossRatios hz y Z σ τ x w)
    (hp : ∀ w : Fin 2 → ℂ, w ≠ 0 → w ∈ C.regluePlumbedDomain Z σ τ v →
      ¬ C.IsAtStayingNode Z σ τ v w →
        proj hK.out (C.reglueMoveLift hC y Z d σ τ x v w : Moduli (Option (K ⊕ M))) =
          C.reglueBase hC y Z σ τ x)
    (ha : OnePoint.toHomogeneous a ∈ C.regluePlumbedDomain Z σ τ v)
    (hn : ¬ C.IsAtStayingNode Z σ τ v (OnePoint.toHomogeneous a)) :
    MDifferentiableAt 𝓘(ℝ, ℂ)
        (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ))
        (fun b ↦ C.reglueMoveLift hC y Z d σ τ x v (OnePoint.toHomogeneous b)) a ∧
      ∃ D : ℂ →L[ℝ] ℂ, (∀ w, D (Complex.I • w) = Complex.I • D w) ∧
        mfderiv 𝓘(ℝ, ℂ)
          (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ))
          (fun b ↦ C.reglueMoveLift hC y Z d σ τ x v (OnePoint.toHomogeneous b)) a =
          (0 : ℂ →L[ℝ] EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod D := by
  have h : 3 ≤ Fintype.card (K ⊕ M) := hK.out
  set F := fun b ↦ C.reglueMoveLift hC y Z d σ τ x v (OnePoint.toHomogeneous b)
  obtain ⟨z, hz⟩ := (C.marking.finite_specialPoints v).infinite_compl.nonempty
  set G := fun w ↦ C.reglueMoveCrossRatios hz y Z σ τ x w
  obtain ⟨u, hu, hsm⟩ := exists_contMDiffAt_toHomogeneous_eq_smul a
  -- The coordinates `u a` lie in the open set of the plumbed domain at no node that stays, and
  -- so do the `u b` for `b` near `a`.
  obtain ⟨c₀, hc₀, hc₀e⟩ := hsm.self_of_nhds
  have hua : u a = c₀⁻¹ • OnePoint.toHomogeneous a := by
    rw [hc₀e, smul_smul, inv_mul_cancel₀ hc₀, one_smul]
  have hU : ∀ᶠ b in 𝓝 a, u b ∈ C.regluePlumbedDomain Z σ τ v ∧
      ¬ C.IsAtStayingNode Z σ τ v (u b) := by
    refine hu.continuousAt.eventually_mem (((C.isOpen_regluePlumbedDomain Z σ τ v).inter
      (C.isOpen_setOf_not_isAtStayingNode Z σ τ v)).mem_nhds ?_)
    rw [hua]
    exact ⟨C.smul_mem_regluePlumbedDomain (inv_ne_zero hc₀) ha,
      (C.isAtStayingNode_smul_iff (inv_ne_zero hc₀)).not.2 hn⟩
  -- Near `a`, the lift has the cross ratios `G (u b)` and lies over `reglueBase`.
  have hFu : ∀ᶠ b in 𝓝 a, ((F b : Moduli (Option (K ⊕ M))) :
      (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ) = G (u b) ∧
      proj h (F b : Moduli (Option (K ⊕ M))) = C.reglueBase hC y Z σ τ x := by
    filter_upwards [hsm, hU] with b ⟨c, hc, hce⟩ ⟨hbP, hbn⟩
    have hP : OnePoint.toHomogeneous b ∈ C.regluePlumbedDomain Z σ τ v := by
      rw [hce]
      exact C.smul_mem_regluePlumbedDomain hc hbP
    have hN : ¬ C.IsAtStayingNode Z σ τ v (OnePoint.toHomogeneous b) := by
      rw [hce]
      exact (C.isAtStayingNode_smul_iff hc).not.2 hbn
    refine ⟨?_, hp _ (OnePoint.toHomogeneous_ne_zero b) hP hN⟩
    rw [hf _ (OnePoint.toHomogeneous_ne_zero b) hP hN z hz, hce]
    exact C.reglueMoveCrossRatios_smul hz y Z σ τ x (u b) hc
  have hproj : ∀ᶠ b in 𝓝 a, proj h (F b : Moduli (Option (K ⊕ M))) =
      proj h (F a : Moduli (Option (K ⊕ M))) :=
    hFu.mono fun b hb ↦ hb.2.trans hFu.self_of_nhds.2.symm
  set t := curveSmoothLocusTriple (F a)
  obtain ⟨huniq, hfin⟩ := (mem_fibreCoordChart_source_iff h t).1
    (mem_fibreCoordChart_curveSmoothLocusTriple_source (F a))
  have hfinG : G (u a) t.snocNone ≠ OnePoint.infty := by rwa [← hFu.self_of_nhds.1]
  -- The cross ratio at `t.snocNone` is continuous in `b`, and its affine reading holomorphic.
  have hux : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, (M → Fin 2 → ℂ) × (Fin 2 → ℂ)) 1
      (fun b ↦ (x, u b)) a :=
    contMDiffAt_const.prodMk_space hu
  have hGc : ContinuousAt (fun b ↦ G (u b) t.snocNone) a :=
    (C.continuousAt_reglueMoveCrossRatios_of_ne_infty y hz σ τ hfinG).comp
      (f := fun b ↦ (x, u b)) hux.continuousAt
  have hcS : ContinuousAt (fun b ↦ ((F b : Moduli (Option (K ⊕ M))) :
      (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ) t.snocNone) a :=
    hGc.congr (hFu.mono fun b hb ↦ by dsimp only; rw [hb.1])
  have hmem : ∀ᶠ b in 𝓝 a, (F b : Moduli (Option (K ⊕ M))) ∈ (fibreCoordChart h t).source := by
    have hpS : ContinuousAt (fun b ↦ proj h (F b : Moduli (Option (K ⊕ M)))) a :=
      continuousAt_const.congr (hproj.mono fun b hb ↦ hb.symm)
    have hU' := eventually_mem_uniqueCoordLocus_of_continuousWithinAt t h
      (f := fun b ↦ (F b : Moduli (Option (K ⊕ M)))) (s := univ) (x := a) huniq
      hpS.continuousWithinAt hcS.continuousWithinAt
    rw [nhdsWithin_univ] at hU'
    filter_upwards [hU', hcS.eventually_ne hfin] with b hb1 hb2
    exact (mem_fibreCoordChart_source_iff h t).2 ⟨hb1, hb2⟩
  have hchart : (fun b ↦ (fibreCoordChart h t (F b)).2) =ᶠ[𝓝 a]
      fun b ↦ OnePoint.affineChart (G (u b) t.snocNone) :=
    hFu.mono fun b hb ↦ by dsimp only; rw [fibreCoordChart_apply, hb.1]
  have hA := (C.contDiffAt_affineChart_reglueMoveCrossRatios (𝕜 := ℂ) (n := 1) y hz σ τ
    t.snocNone hfinG).contMDiffAt
  have hAu : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1
      (fun b ↦ OnePoint.affineChart (G (u b) t.snocNone)) a :=
    ContMDiffAt.comp (g := fun p : (M → Fin 2 → ℂ) × (Fin 2 → ℂ) ↦
      OnePoint.affineChart (C.reglueMoveCrossRatios hz y Z σ τ p.1 p.2 t.snocNone)) a hA hux
  have hφℂ : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (fun b ↦ (fibreCoordChart h t (F b)).2) a :=
    hAu.congr_of_eventuallyEq hchart
  have hφ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun b ↦ (fibreCoordChart h t (F b)).2) a := by
    have := hφℂ.restrictScalars ℝ
    rwa [modelWithCornersSelf_restrictScalars] at this
  have hFc : ContinuousAt F a := by
    have := contMDiffWithinAt_curveSmoothLocus_of_fibreCoordChart (n := 1) (s := univ)
      (by rwa [nhdsWithin_univ]) ((contMDiffWithinAt_const (c := proj h
        (F a : Moduli (Option (K ⊕ M))))).congr_of_eventuallyEq
        (by rw [nhdsWithin_univ]; exact hproj) rfl)
      hφ.contMDiffWithinAt
    exact (continuousWithinAt_univ _ _).1 this.continuousWithinAt
  refine ⟨mdifferentiableAt_curveSmoothLocus_of_eventually_proj_eq hFc hproj
    (hφ.mdifferentiableAt one_ne_zero), _, fun w ↦ ?_,
    mfderiv_curveSmoothLocus_eq_of_eventually_proj_eq hFc hproj
      (hφ.mdifferentiableAt one_ne_zero)⟩
  exact (hφℂ.mdifferentiableAt one_ne_zero).mfderiv_modelWithCornersSelf_smul ℝ Complex.I w

include hy hZ in
/-- Step of `TreeCurve.eventually_mfderiv_reglueMoveLift_mem_verticalSpace` and
`TreeCurve.eventually_isComplexLinear_mfderiv_reglueMoveLift`: near `((0, 0), x₀)`, the lift read
on the normalization is differentiable at the points of the plumbed domain at no node that stays,
with differential `(0, D)` in the product chart, `D` commuting with multiplication by `i`. -/
private theorem eventually_mfderiv_reglueMoveLift_eq [hK : Fact (3 ≤ Fintype.card (K ⊕ M))]
    (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0)
    (hyC : ∀ p, OnePoint.ofHomogeneous (y p) = (C.marking.specialPoint p).2)
    (hsep : C.BranchCoordsSeparated Z) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (d : curveSmoothLocus (K ⊕ M)) (z : Σ _ : C.V, OnePoint ℂ),
        OnePoint.toHomogeneous z.2 ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 z.1 →
        ¬ C.IsAtStayingNode Z p.1.1 p.1.2 z.1 (OnePoint.toHomogeneous z.2) →
        MDifferentiableAt 𝓘(ℝ, ℂ)
            (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ))
            (fun z' : Σ _ : C.V, OnePoint ℂ ↦
              C.reglueMoveLift hC y Z d p.1.1 p.1.2 p.2 z'.1 (OnePoint.toHomogeneous z'.2)) z ∧
          ∃ D : ℂ →L[ℝ] ℂ, (∀ w, D (Complex.I • w) = Complex.I • D w) ∧
            mfderiv 𝓘(ℝ, ℂ)
              (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ))
              (fun z' : Σ _ : C.V, OnePoint ℂ ↦
                C.reglueMoveLift hC y Z d p.1.1 p.1.2 p.2 z'.1 (OnePoint.toHomogeneous z'.2)) z =
              (0 : ℂ →L[ℝ] EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod D := by
  filter_upwards [C.eventually_coe_reglueMoveLift y hy hZ hC hdet hyC hsep,
    C.eventually_forall_coe_reglueMove_of_mem_regluePlumbedDomain y hy hZ hC hdet hyC hsep,
    C.eventually_forall_proj_reglueMove_of_mem_regluePlumbedDomain y hy hZ hK.out hC hdet hyC
      hsep] with p h1 h2 h3 d z hz hn
  obtain ⟨v, a⟩ := z
  obtain ⟨hd, D, hD, hmf⟩ := C.mfderiv_reglueMoveLift_toHomogeneous_eq y
    (fun w hw hwP hns z hz ↦ by rw [h1 d v w hw hwP hns, h2 v w hw hwP hns z hz])
    (fun w hw hwP hns ↦ by rw [h1 d v w hw hwP hns, h3 v w hw hwP hns]) hz hn
  exact ⟨mdifferentiableAt_sigma_iff.2 hd, D, hD,
    (mfderiv_sigma (M := fun _ : C.V ↦ OnePoint ℂ) _ a).trans hmf⟩

include hy hZ in
/-- **The differential in the point of the regluing with an extra point is vertical.** Under the
hypotheses of `TreeCurve.eventually_coe_reglueMoveLift`, for `((σ, τ), x)` near `((0, 0), x₀)`,
where `x₀ j = y (inr (inr j))`, and every point `d` of the smooth locus, the map from the
normalization `Σ _ : C.V, OnePoint ℂ` to the smooth locus of the universal curve that sends `z` to
`C.reglueMoveLift hC y Z d σ τ x z.1 (OnePoint.toHomogeneous z.2)` is differentiable at every `z`
whose homogeneous coordinates lie in the plumbed domain of `(σ, τ)` on `z.1` and at no node that
stays, and its differential there takes values in the vertical space of the universal curve, the
kernel of the differential of the projection. -/
theorem eventually_mfderiv_reglueMoveLift_mem_verticalSpace [Fact (3 ≤ Fintype.card (K ⊕ M))]
    (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0)
    (hyC : ∀ p, OnePoint.ofHomogeneous (y p) = (C.marking.specialPoint p).2)
    (hsep : C.BranchCoordsSeparated Z) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (d : curveSmoothLocus (K ⊕ M)) (z : Σ _ : C.V, OnePoint ℂ),
        OnePoint.toHomogeneous z.2 ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 z.1 →
        ¬ C.IsAtStayingNode Z p.1.1 p.1.2 z.1 (OnePoint.toHomogeneous z.2) →
        MDifferentiableAt 𝓘(ℝ, ℂ)
            (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ))
            (fun z' : Σ _ : C.V, OnePoint ℂ ↦
              C.reglueMoveLift hC y Z d p.1.1 p.1.2 p.2 z'.1 (OnePoint.toHomogeneous z'.2)) z ∧
          ∀ w : ℂ, mfderiv 𝓘(ℝ, ℂ)
              (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ))
              (fun z' : Σ _ : C.V, OnePoint ℂ ↦
                C.reglueMoveLift hC y Z d p.1.1 p.1.2 p.2 z'.1 (OnePoint.toHomogeneous z'.2)) z w ∈
            (nodalCurveFamily (K ⊕ M)).verticalSpace
              (C.reglueMoveLift hC y Z d p.1.1 p.1.2 p.2 z.1 (OnePoint.toHomogeneous z.2)) := by
  filter_upwards [C.eventually_mfderiv_reglueMoveLift_eq y hy hZ hC hdet hyC hsep]
    with p hp d z hz hn
  obtain ⟨hd, D, -, hmf⟩ := hp d z hz hn
  exact ⟨hd, mfderiv_mem_verticalSpace_of_mfderiv_eq_prod hmf⟩

include hy hZ in
/-- **The regluing with an extra point is holomorphic in the point.** Under the hypotheses of
`TreeCurve.eventually_coe_reglueMoveLift`, for `((σ, τ), x)` near `((0, 0), x₀)`, where
`x₀ j = y (inr (inr j))`, and every point `d` of the smooth locus, at every point `z` of the
normalization whose homogeneous coordinates lie in the plumbed domain of `(σ, τ)` on `z.1` and at
no node that stays, the differential of
`z ↦ C.reglueMoveLift hC y Z d σ τ x z.1 (OnePoint.toHomogeneous z.2)` takes values in the
vertical space of the universal curve, and as a map to that space it is complex linear from
multiplication by `i` on the tangent space `ℂ` of the normalization to the complex structure of
the fibre (`curveSmoothLocusVerticalStructure`). -/
theorem eventually_isComplexLinear_mfderiv_reglueMoveLift [Fact (3 ≤ Fintype.card (K ⊕ M))]
    (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0)
    (hyC : ∀ p, OnePoint.ofHomogeneous (y p) = (C.marking.specialPoint p).2)
    (hsep : C.BranchCoordsSeparated Z) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (d : curveSmoothLocus (K ⊕ M)) (z : Σ _ : C.V, OnePoint ℂ),
        OnePoint.toHomogeneous z.2 ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 z.1 →
        ¬ C.IsAtStayingNode Z p.1.1 p.1.2 z.1 (OnePoint.toHomogeneous z.2) →
        ∃ hv : ∀ w : ℂ, mfderiv 𝓘(ℝ, ℂ)
            (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ))
            (fun z' : Σ _ : C.V, OnePoint ℂ ↦
              C.reglueMoveLift hC y Z d p.1.1 p.1.2 p.2 z'.1 (OnePoint.toHomogeneous z'.2)) z w ∈
            (nodalCurveFamily (K ⊕ M)).verticalSpace
              (C.reglueMoveLift hC y Z d p.1.1 p.1.2 p.2 z.1 (OnePoint.toHomogeneous z.2)),
          IsComplexLinear (DistribSMul.toLinearMap ℝ ℂ Complex.I)
            ((nodalCurveFamily (K ⊕ M)).verticalStructure
              (C.reglueMoveLift hC y Z d p.1.1 p.1.2 p.2 z.1
                (OnePoint.toHomogeneous z.2))).toLinearMap
            (LinearMap.codRestrict _
              (mfderiv 𝓘(ℝ, ℂ)
                (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ))
                (fun z' : Σ _ : C.V, OnePoint ℂ ↦
                  C.reglueMoveLift hC y Z d p.1.1 p.1.2 p.2 z'.1 (OnePoint.toHomogeneous z'.2))
                z : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] _) hv) := by
  filter_upwards [C.eventually_mfderiv_reglueMoveLift_eq y hy hZ hC hdet hyC hsep]
    with p hp d z hz hn
  obtain ⟨-, D, hD, hmf⟩ := hp d z hz hn
  exact ⟨mfderiv_mem_verticalSpace_of_mfderiv_eq_prod hmf,
    isComplexLinear_mfderiv_of_mfderiv_eq_prod hmf hD⟩


end TreeCurve

end SymplecticGeometry.StableCurve

end
