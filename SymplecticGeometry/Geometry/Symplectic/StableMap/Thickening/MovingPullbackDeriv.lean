/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular
import SymplecticGeometry.Analysis.Calculus.Deriv.LinearMap
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.ComplexLinearPart
import SymplecticGeometry.Geometry.Symplectic.StableMap.PerturbationDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# The derivative of the moving term along a smooth family

The moving term `SymplecticGeometry.StableMap.ThickenedMap.movingPullback x w α e u` of a datum
`α` of a thickened map `x` pulls the perturbation of `e` back along an arrow that follows the
points where `u` meets the divisor of `α`. This file computes the derivative of its antilinear
part along a smooth family `t ↦ (u t, e t)` through `x.u`, with `e` differentiable at `0`:

* `SymplecticGeometry.StableMap.ThickenedMap.sectionDeriv_movingPullback`: at every point `z`, the
  derivative at `t = 0` of the antilinear part, for `Jfam x.p` at `u t z`, of the moving term of
  `e t` at `u t` is the derivative of the antilinear part of the frozen pullback, along the fixed
  isomorphism `x.φ α`, plus the antilinear part of the derivative in the marks of the pullback
  (`SymplecticGeometry.StableMap.Datum.pullbackIsoDeriv`) of the perturbation of `e 0`, at
  `x.φ α z`, in the direction `D` of the derivative at `0` of the motion of the marks
  `t ↦ x.markDirection α (fun k ↦ u t x_k) ∘ (x.φ α).perm.symm`, composed with the differential
  of `x.φ α` at `z`.
* `SymplecticGeometry.StableMap.ThickenedMap.hasDerivAt_sectionInChart_movingPullback`: the same,
  read in the chart of `M` at `u 0 z`, as a derivative that exists.

For a fixed vector `f`, near `t = 0` the map `u t` follows the marks
(`ThickenedMap.eventually_followsMarks`), and the moving term at `z` is `G (y t) (u t z)`, where
`y t` is the image in the fibre of the followed marks and `G y q` the antilinear part of the
pullback along the arrow of the unfolding at `y`, for the constant map with value `q`, after the
differential of `x.φ α` (`ThickenedMap.movingPullback_eq_comp_of_followsMarks`). The frozen term
is `G` at the centre of the unfolding (`ThickenedMap.pullback_eq_comp_iso_center`). The position
`y t` moves smoothly with derivative `D` at `0`
(`ThickenedMap.exists_hasMFDerivAt_mapPosition_followedMarks`), and `G` is smooth jointly
(`Datum.contMDiffOn_continuousLinearMapAt_comp_pullback_iso`), so the derivative splits into the
two partial derivatives (`SymplecticGeometry.StableMap.sectionDeriv_eq_sectionDeriv_add_mfderiv`);
the one in `y` is `Datum.pullbackIsoDeriv` by its definition. The general lemma
`SymplecticGeometry.StableMap.differentiableAt_sectionInChart_of_eventuallyEq` gives that both
chart readings are differentiable; its proof is the first step of the proof of
`SymplecticGeometry.StableMap.sectionDeriv_eq_sectionDeriv_add_mfderiv`, the reading of such a
family in the trivialization at `u 0 z`. For a family `e t`, both terms are linear in the vector and
agree at `t = 0` (`ThickenedMap.movingPullback_u`), so the product rule on the finite-dimensional
obstruction space (`SymplecticGeometry.hasDerivAt_linearMap_apply`) reduces the derivative to the
one at the fixed vector `e 0`. This is the motion of the extra marks to first order in Pardon's
definition of the regular locus ([Pardon2016], §9.1 and Definition 9.2.5).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §9.1 and Definition 9.2.5.
-/

public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold Topology

namespace SymplecticGeometry

namespace StableMap

open TauCeti TauCeti.NodalGluing

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ}

section Parameter

variable {EP HP Q : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace Q] [ChartedSpace HP Q]
  {ι : Type*} {C : ι → Type*} [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)]
  {u : ℝ → (Σ i, C i) → M} {s : ∀ t z, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u t z)}
  {z : Σ i, C i}


/-- **A family of sections through a moving parameter is differentiable in a chart.** Let
`G p q : ℂ →L[ℝ] T_q M` depend on a point `p` of a manifold `Q` and on `q : M`, with its reading
in the trivialization of the tangent bundle at `u 0 z` differentiable at `(y 0, u 0 z)`, and let
`t ↦ y t` and `t ↦ u t z` be differentiable at `0`. If `s t z = G (y t) (u t z)` for `t` near
`0`, then the reading of `s` in the extended chart of `M` at `u 0 z` is differentiable at `0`. -/
theorem differentiableAt_sectionInChart_of_eventuallyEq
    (G : Q → ∀ q : M, ℂ →L[ℝ] TangentSpace I q) {y : ℝ → Q}
    (hG : MDifferentiableAt (IP.prod I) 𝓘(ℝ, ℂ →L[ℝ] F)
      (fun x : Q × M ↦ (trivializationAt F (TangentSpace I) (u 0 z)).continuousLinearMapAt ℝ
        x.2 ∘L G x.1 x.2) (y 0, u 0 z))
    (hy : MDifferentiableAt 𝓘(ℝ) IP y 0) (hu : MDifferentiableAt 𝓘(ℝ) I (fun t ↦ u t z) 0)
    (hs : ∀ᶠ t in 𝓝 0, s t z = G (y t) (u t z)) :
    DifferentiableAt ℝ (sectionInChart (u 0 z) u s z) 0 := by
  have hsrc : ∀ᶠ t in 𝓝 (0 : ℝ), u t z ∈ (chartAt H (u 0 z)).source :=
    hu.continuousAt.preimage_mem_nhds ((chartAt H (u 0 z)).open_source.mem_nhds
      (mem_chart_source H (u 0 z)))
  refine (mdifferentiableAt_iff_differentiableAt.1 (hG.comp 0 (hy.prodMk hu))).congr_of_eventuallyEq
    ?_
  filter_upwards [hsrc, hs] with t ht hst
  rw [sectionInChart_def, hst, ← TangentBundle.continuousLinearMapAt_trivializationAt ht]
  -- `TangentBundle.continuousLinearMapAt_trivializationAt` leaves the same composite.
  rfl

end Parameter

namespace ThickenedMap

variable {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)} {x : ThickenedMap Jfam β A}
  {w : ∀ α : A, α.val.chart.Unfolding (x.b α)} {α : A} [FiniteDimensional ℝ F] [T2Space M]
  {u : ℝ → (Σ i, x.curve.X i) → M}

/-- The derivative of the moving term of `α` along a smooth family through `x.u`, for a fixed
vector `f` of the obstruction space, together with the differentiability of the chart readings
of the moving and the frozen terms at `f`. -/
private theorem sectionDeriv_movingPullback_const (hu : IsSmoothFamily I u) (h0 : u 0 = x.u)
    (f : α.val.E) (z : Σ i, x.curve.X i) :
    DifferentiableAt ℝ (sectionInChart (u 0 z) u (fun t z ↦ LinearMap.toContinuousLinearMap
      (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X z.1)).almostComplexStructureAt
          z.2).toLinearMap
        ((Jfam x.p).almostComplexStructureAt (u t z)).toLinearMap
        (x.movingPullback w α f (u t) z))) z) 0 ∧
    DifferentiableAt ℝ (sectionInChart (u 0 z) u (fun t z ↦ LinearMap.toContinuousLinearMap
      (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X z.1)).almostComplexStructureAt
          z.2).toLinearMap
        ((Jfam x.p).almostComplexStructureAt (u t z)).toLinearMap
        (α.val.pullback f (x.φ α) (u t) z))) z) 0 ∧
    sectionDeriv u (fun t z ↦ LinearMap.toContinuousLinearMap
      (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X z.1)).almostComplexStructureAt
          z.2).toLinearMap
        ((Jfam x.p).almostComplexStructureAt (u t z)).toLinearMap
        (x.movingPullback w α f (u t) z))) z =
      sectionDeriv u (fun t z ↦ LinearMap.toContinuousLinearMap
        (complexAntilinearPart
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
            (x.curve.X z.1)).almostComplexStructureAt z.2).toLinearMap
          ((Jfam x.p).almostComplexStructureAt (u t z)).toLinearMap
          (α.val.pullback f (x.φ α) (u t) z))) z +
      LinearMap.toContinuousLinearMap (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
          (x.curve.X z.1)).almostComplexStructureAt z.2).toLinearMap
        ((Jfam x.p).almostComplexStructureAt (u 0 z)).toLinearMap
        ((ContinuousLinearMap.compL ℝ ℂ ℂ F).flip (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z)
          (α.val.pullbackIsoDeriv f (w α) (x.φ α z) (u 0 z)
            (mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin α.val.r → ℂ)
              (fun t ↦ x.markDirection α (fun k ↦ u t ((x.marking α).point (.inr k))) ∘
                (x.φ α).perm.symm) 0 1)) : ℂ →ₗ[ℝ] F)) := by
  classical
  obtain ⟨ζ, hζ0, hζf, hζs, hζd⟩ :=
    exists_hasMFDerivAt_mapPosition_followedMarks (x := x) (w := w) (α := α) hu h0
  -- The image in the fibre of the followed marks, as a point of the open set of the unfolding.
  set Y : ℝ → Fin α.val.r → Σ i, (α.val.chart.fibre (x.b α)).X i :=
    fun t ↦ (x.φ α).mapPosition (ζ t)
  have hY0 : Y 0 = (α.val.chart.fibre (x.b α)).marking.point ∘ Sum.inr := by
    simp only [Y, hζ0]
    exact AuxiliaryIso.mapPosition_point_comp_inr _
  have hYU : ∀ᶠ t in 𝓝 0, Y t ∈ (w α).U :=
    hζs.self_of_nhds.continuousAt.preimage_mem_nhds
      ((w α).U.isOpen.mem_nhds (hY0 ▸ (w α).center_mem))
  let y : ℝ → (w α).U := fun t ↦ if h : Y t ∈ (w α).U then ⟨_, h⟩ else ⟨_, (w α).center_mem⟩
  have hyY : (Subtype.val ∘ y) =ᶠ[𝓝 0] Y := by
    filter_upwards [hYU] with t ht
    simp only [Function.comp_apply, y, ht, dite_true]
  have hy0 : y 0 = ⟨_, (w α).center_mem⟩ :=
    Subtype.ext (by simp only [y, hYU.self_of_nhds, dite_true]; exact hY0)
  have hYd := hζd.congr_of_eventuallyEq hyY
  have hy : MDifferentiableAt 𝓘(ℝ) (ModelWithCorners.pi fun _ : Fin α.val.r ↦ 𝓘(ℝ, ℂ)) y 0 :=
    TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff.1 hYd.mdifferentiableAt
  have hyv : mfderiv 𝓘(ℝ) (ModelWithCorners.pi fun _ : Fin α.val.r ↦ 𝓘(ℝ, ℂ)) y 0 1 =
      mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin α.val.r → ℂ)
        (fun t ↦ x.markDirection α (fun k ↦ u t ((x.marking α).point (.inr k))) ∘
          (x.φ α).perm.symm) 0 1 := by
    rw [← TauCeti.Manifold.mfderiv_subtype_val_comp_apply, hYd.mfderiv]
    -- The tangent spaces at `(Subtype.val ∘ y) 0` and at `Y 0` are the same space.
    rfl
  -- The moving term through the unfolding at a position `p` and a target point `q`.
  let G : (w α).U → ∀ q : M, ℂ →L[ℝ] TangentSpace I q := fun p q ↦
    LinearMap.toContinuousLinearMap (complexAntilinearPart
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X z.1)).almostComplexStructureAt
        z.2).toLinearMap
      ((Jfam x.p).almostComplexStructureAt q).toLinearMap
      (α.val.pullback f ((w α).iso p) (fun _ ↦ q) (x.φ α z) ∘ₗ
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z :
          TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) (x.φ α z))))
  have hG : MDifferentiableAt ((ModelWithCorners.pi fun _ : Fin α.val.r ↦ 𝓘(ℝ, ℂ)).prod I)
      𝓘(ℝ, ℂ →L[ℝ] F)
      (fun p : (w α).U × M ↦
        (trivializationAt F (TangentSpace I) (u 0 z)).continuousLinearMapAt ℝ p.2 ∘L G p.1 p.2)
      (y 0, u 0 z) := by
    by_cases hz : x.φ α z ∈ flagPointSet (α.val.chart.fibre (x.b α)).data
    · refine (mdifferentiableAt_const (c := (0 : ℂ →L[ℝ] F))).congr_of_eventuallyEq
        (.of_forall fun p ↦ ?_)
      have h := α.val.pullback_eq_zero_of_mem f ((w α).iso p.1) (fun _ ↦ p.2) (z := x.φ α z)
        ((AuxiliaryIso.apply_mem_flagPointSet_iff _ _).mpr hz)
      have h' : (α.val.pullback f ((w α).iso p.1) (fun _ ↦ p.2) (x.φ α z) ∘ₗ
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z :
            TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) (x.φ α z)) :
          TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] TangentSpace I p.2) = 0 :=
        LinearMap.ext fun v ↦ LinearMap.congr_fun h _
      have hG0 : G p.1 p.2 = 0 := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        simp only [G, h', map_zero]
        -- The zero map into `T_q M` is the zero map into `F`.
        rfl
      simp only [hG0, ContinuousLinearMap.comp_zero]
    have h := (Jfam x.p).contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart_comp
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X z.1)).almostComplexStructureAt
        z.2).toLinearMap contMDiffOn_snd (trivializationAt F (TangentSpace I) (u 0 z))
      (L := fun p : (w α).U × M ↦ α.val.pullback f ((w α).iso p.1) (fun _ ↦ p.2) (x.φ α z) ∘ₗ
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z :
          TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) (x.φ α z)))
      (fun _ hp ↦ by simpa using hp.2)
      -- The reading of the pullback after `dφ` is the reading of the pullback, after `dφ`.
      (((α.val.contMDiffOn_continuousLinearMapAt_comp_pullback_iso f (w α) hz (u 0 z)).clm_comp
        (contMDiffOn_const (M' := ℂ →L[ℝ] ℂ) (c := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z))).congr
          fun p _ ↦ by ext v; rfl)
    exact (h.contMDiffAt (prod_mem_nhds Filter.univ_mem ((chartAt H (u 0 z)).open_source.mem_nhds
      (mem_chart_source H (u 0 z))))).mdifferentiableAt (by simp)
  have hu' : MDifferentiableAt 𝓘(ℝ) I (fun t ↦ u t z) 0 :=
    (hu.contMDiff_apply_left z).mdifferentiableAt (by simp)
  have hs : ∀ᶠ t in 𝓝 0, (fun t z ↦ LinearMap.toContinuousLinearMap (complexAntilinearPart
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X z.1)).almostComplexStructureAt
        z.2).toLinearMap
      ((Jfam x.p).almostComplexStructureAt (u t z)).toLinearMap
      (x.movingPullback w α f (u t) z))) t z = G (y t) (u t z) := by
    filter_upwards [eventually_followsMarks (w := w) (α := α) hu h0, hζf, hyY] with t ht hft hyt
    have hyt' : y t = ⟨_, mapPosition_followedMarks_mem ht⟩ :=
      Subtype.ext (hyt.trans (congrArg (x.φ α).mapPosition (hft ht).symm))
    rw [hyt', x.movingPullback_eq_comp_of_followsMarks w α f ht z]
    -- The two sides are the body of `G` at `y t`.
    rfl
  have hs₀ : ∀ᶠ t in 𝓝 0, (fun t z ↦ LinearMap.toContinuousLinearMap (complexAntilinearPart
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X z.1)).almostComplexStructureAt
        z.2).toLinearMap
      ((Jfam x.p).almostComplexStructureAt (u t z)).toLinearMap
      (α.val.pullback f (x.φ α) (u t) z))) t z = G (y 0) (u t z) :=
    .of_forall fun t ↦ by
      rw [hy0]
      simp only [x.pullback_eq_comp_iso_center w α f (u t) z]
      -- The two sides are the body of `G` at the centre.
      rfl
  refine ⟨differentiableAt_sectionInChart_of_eventuallyEq G hG hy hu' hs,
    differentiableAt_sectionInChart_of_eventuallyEq (y := fun _ ↦ y 0)
      (s := fun t z ↦ LinearMap.toContinuousLinearMap (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
          (x.curve.X z.1)).almostComplexStructureAt z.2).toLinearMap
        ((Jfam x.p).almostComplexStructureAt (u t z)).toLinearMap
        (α.val.pullback f (x.φ α) (u t) z))) G hG mdifferentiableAt_const hu' hs₀, ?_⟩
  rw [sectionDeriv_eq_sectionDeriv_add_mfderiv (s₀ := fun t z ↦ LinearMap.toContinuousLinearMap
    (complexAntilinearPart
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X z.1)).almostComplexStructureAt
        z.2).toLinearMap
      ((Jfam x.p).almostComplexStructureAt (u t z)).toLinearMap
      (α.val.pullback f (x.φ α) (u t) z))) G hG hy hu' hs hs₀]
  -- The moving term at `u 0 z` is a fixed continuous linear map of the pullback, which is
  -- differentiable in the position with derivative `Datum.pullbackIsoDeriv` at the centre.
  set Λ : (ℂ →L[ℝ] F) →L[ℝ] ℂ →L[ℝ] F := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ complexAntilinearPart
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X z.1)).almostComplexStructureAt
        z.2).toLinearMap
      ((Jfam x.p).almostComplexStructureAt (u 0 z)).toLinearMap ∘ₗ
      (ContinuousLinearMap.coeLM ℝ : (ℂ →L[ℝ] F) →ₗ[ℝ] ℂ →ₗ[ℝ] F) ∘ₗ
      ((ContinuousLinearMap.compL ℝ ℂ ℂ F).flip
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z)).toLinearMap)
  have hGΛ : (fun p ↦ G p (u 0 z)) = fun p : (w α).U ↦ Λ (LinearMap.toContinuousLinearMap
      (α.val.pullback f ((w α).iso p) (fun _ ↦ u 0 z) (x.φ α z) :
        ℂ →ₗ[ℝ] TangentSpace I (u 0 z))) :=
    -- `G p (u 0 z)` is `Λ` of the pullback, by the definitions of `G` and `Λ`.
    rfl
  -- The derivative in the position, at a point `c'` that is the centre; stated for every such
  -- point, since `y 0` enters the types of the differentials.
  have key : ∀ c' : (w α).U, c' = ⟨_, (w α).center_mem⟩ → ∀ v,
      mfderiv (M' := ℂ →L[ℝ] F) (ModelWithCorners.pi fun _ : Fin α.val.r ↦ 𝓘(ℝ, ℂ))
        𝓘(ℝ, ℂ →L[ℝ] F) (fun p ↦ G p (u 0 z)) c' v =
      Λ (α.val.pullbackIsoDeriv f (w α) (x.φ α z) (u 0 z) v) := by
    rintro _ rfl v
    have hP := ((α.val.contMDiff_pullback_iso f (w α) (x.φ α z) (u 0 z)).mdifferentiableAt
      (x := ⟨_, (w α).center_mem⟩) (by simp)).hasMFDerivAt
    rw [hGΛ]
    exact (congrArg (fun L ↦ L v) (Λ.hasMFDerivAt.comp _ hP).mfderiv).trans
      (congrArg Λ (congrArg (fun L ↦ L v) (Datum.pullbackIsoDeriv_def ..).symm))
  refine congrArg _ ((key _ hy0 _).trans ((congrArg
    (fun v ↦ Λ (α.val.pullbackIsoDeriv f (w α) (x.φ α z) (u 0 z) v)) hyv).trans ?_))
  -- `Λ` is the antilinear part after the differential of `x.φ α`, by its definition.
  rfl

/-- **The moving term of a datum along a smooth family, read in a chart, has a derivative.** Let
`u` be a smooth family of maps from the normalization (`StableMap.IsSmoothFamily`) with
`u 0 = x.u`, and `e` a family of vectors of the obstruction space of `α`, differentiable at `0`.
At every point `z`, the reading in the extended chart of `M` at `u 0 z` of the antilinear part,
for the complex structure of the curve at `z` and for `Jfam x.p` at `u t z`, of the moving term
of `e t` at `u t` has, at `t = 0`, the derivative of the reading of the antilinear part of the
frozen pullback of `e t` along `x.φ α` plus the antilinear part, for `Jfam x.p` at `u 0 z`, of
the derivative in the marks of the pullback of the perturbation of `e 0`
(`Datum.pullbackIsoDeriv`), at `x.φ α z` and for the constant map with value `u 0 z`, in the
direction of the derivative at `0` of the motion of the marks
`t ↦ x.markDirection α (fun k ↦ u t x_k) ∘ (x.φ α).perm.symm`, composed with the differential of
`x.φ α` at `z`. -/
theorem hasDerivAt_sectionInChart_movingPullback (hu : IsSmoothFamily I u) (h0 : u 0 = x.u)
    {e : ℝ → α.val.E} (he : DifferentiableAt ℝ e 0) (z : Σ i, x.curve.X i) :
    HasDerivAt (sectionInChart (u 0 z) u (fun t z ↦ LinearMap.toContinuousLinearMap
      (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X z.1)).almostComplexStructureAt
          z.2).toLinearMap
        ((Jfam x.p).almostComplexStructureAt (u t z)).toLinearMap
        (x.movingPullback w α (e t) (u t) z))) z)
      (deriv (sectionInChart (u 0 z) u (fun t z ↦ LinearMap.toContinuousLinearMap
        (complexAntilinearPart
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
            (x.curve.X z.1)).almostComplexStructureAt z.2).toLinearMap
          ((Jfam x.p).almostComplexStructureAt (u t z)).toLinearMap
          (α.val.pullback (e t) (x.φ α) (u t) z))) z) 0 +
      (LinearMap.toContinuousLinearMap (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
          (x.curve.X z.1)).almostComplexStructureAt z.2).toLinearMap
        ((Jfam x.p).almostComplexStructureAt (u 0 z)).toLinearMap
        ((ContinuousLinearMap.compL ℝ ℂ ℂ F).flip (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z)
          (α.val.pullbackIsoDeriv (e 0) (w α) (x.φ α z) (u 0 z)
            (mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin α.val.r → ℂ)
              (fun t ↦ x.markDirection α (fun k ↦ u t ((x.marking α).point (.inr k))) ∘
                (x.φ α).perm.symm) 0 1)) : ℂ →ₗ[ℝ] F)) : ℂ →L[ℝ] F)) 0 := by
  -- The chart readings of the moving and the frozen terms at time `t`, as linear maps of the
  -- vector of the obstruction space.
  let Lm : ℝ → α.val.E →ₗ[ℝ] ℂ →L[ℝ] F := fun t ↦
    { toFun := fun f ↦ sectionInChart (u 0 z) u (fun t z ↦ LinearMap.toContinuousLinearMap
        (complexAntilinearPart
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
            (x.curve.X z.1)).almostComplexStructureAt z.2).toLinearMap
          ((Jfam x.p).almostComplexStructureAt (u t z)).toLinearMap
          (x.movingPullback w α f (u t) z))) z t
      map_add' := fun f f' ↦ by
        simp only [movingPullback_add, map_add]
        exact congrFun (sectionInChart_add _ u _ _ z) t
      map_smul' := fun a f ↦ by
        simp only [movingPullback_smul, map_smul, RingHom.id_apply]
        exact congrFun (sectionInChart_smul _ u _ a z) t }
  let Lf : ℝ → α.val.E →ₗ[ℝ] ℂ →L[ℝ] F := fun t ↦
    { toFun := fun f ↦ sectionInChart (u 0 z) u (fun t z ↦ LinearMap.toContinuousLinearMap
        (complexAntilinearPart
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
            (x.curve.X z.1)).almostComplexStructureAt z.2).toLinearMap
          ((Jfam x.p).almostComplexStructureAt (u t z)).toLinearMap
          (α.val.pullback f (x.φ α) (u t) z))) z t
      map_add' := fun f f' ↦ by
        simp only [Datum.pullback_add, map_add]
        exact congrFun (sectionInChart_add _ u _ _ z) t
      map_smul' := fun a f ↦ by
        simp only [Datum.pullback_smul, map_smul, RingHom.id_apply]
        exact congrFun (sectionInChart_smul _ u _ a z) t }
  have hLm (f : α.val.E) : (fun t ↦ Lm t f) = sectionInChart (u 0 z) u
      (fun t z ↦ LinearMap.toContinuousLinearMap (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X z.1)).almostComplexStructureAt
          z.2).toLinearMap
        ((Jfam x.p).almostComplexStructureAt (u t z)).toLinearMap
        (x.movingPullback w α f (u t) z))) z :=
    -- `Lm t f` is this reading by the definition of `Lm`.
    rfl
  have hLf (f : α.val.E) : (fun t ↦ Lf t f) = sectionInChart (u 0 z) u
      (fun t z ↦ LinearMap.toContinuousLinearMap (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X z.1)).almostComplexStructureAt
          z.2).toLinearMap
        ((Jfam x.p).almostComplexStructureAt (u t z)).toLinearMap
        (α.val.pullback f (x.φ α) (u t) z))) z :=
    -- `Lf t f` is this reading by the definition of `Lf`.
    rfl
  -- The readings along `e` are those linear maps applied to `e t`.
  have hreadm : sectionInChart (u 0 z) u (fun t z ↦ LinearMap.toContinuousLinearMap
      (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X z.1)).almostComplexStructureAt
          z.2).toLinearMap
        ((Jfam x.p).almostComplexStructureAt (u t z)).toLinearMap
        (x.movingPullback w α (e t) (u t) z))) z = fun t ↦ Lm t (e t) := by
    funext t
    exact (sectionInChart_def _ _ _ _ _).trans
      ((sectionInChart_def _ _ _ _ _).symm.trans (congrFun (hLm (e t)) t).symm)
  have hreadf : sectionInChart (u 0 z) u (fun t z ↦ LinearMap.toContinuousLinearMap
      (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X z.1)).almostComplexStructureAt
          z.2).toLinearMap
        ((Jfam x.p).almostComplexStructureAt (u t z)).toLinearMap
        (α.val.pullback (e t) (x.φ α) (u t) z))) z = fun t ↦ Lf t (e t) := by
    funext t
    exact (sectionInChart_def _ _ _ _ _).trans
      ((sectionInChart_def _ _ _ _ _).symm.trans (congrFun (hLf (e t)) t).symm)
  have hc (f : α.val.E) := sectionDeriv_movingPullback_const (w := w) hu h0 f z
  have hm := hasDerivAt_linearMap_apply (L := Lm) (fun f ↦ hLm f ▸ (hc f).1) he.hasDerivAt
  have hf := hasDerivAt_linearMap_apply (L := Lf) (fun f ↦ hLf f ▸ (hc f).2.1) he.hasDerivAt
  -- At `t = 0` the moving term is the frozen one.
  have hL0 : Lm 0 = Lf 0 := by
    have hmu (f : α.val.E) : x.movingPullback w α f (u 0) = α.val.pullback f (x.φ α) (u 0) := by
      rw [h0]
      exact x.movingPullback_u w α f
    ext f : 1
    refine (congrFun (hLm f) 0).trans ((sectionInChart_def _ _ _ _ _).trans (Eq.trans ?_
      ((sectionInChart_def _ _ _ _ _).symm.trans (congrFun (hLf f) 0).symm)))
    rw [hmu]
  -- At the fixed vector `e 0`, the derivatives differ by the motion of the marks.
  have he0 := (hc (e 0)).2.2
  rw [sectionDeriv_eq_deriv_self (hu.continuous z).continuousAt,
    sectionDeriv_eq_deriv_self (hu.continuous z).continuousAt, ← hLm, ← hLf] at he0
  rw [hreadm, hreadf, hf.deriv, ← hL0, add_assoc]
  exact hm.congr_deriv (congrArg _ he0)

/-- **The derivative of the moving term of a datum along a smooth family.** Let `u` be a smooth
family of maps from the normalization (`StableMap.IsSmoothFamily`) with `u 0 = x.u`, and `e` a
family of vectors of the obstruction space of `α`, differentiable at `0`. Then at every point `z`,
the derivative at `t = 0` of the antilinear part, for the complex structure of the curve at `z`
and for `Jfam x.p` at `u t z`, of the moving term of `e t` at `u t` is the derivative of the
antilinear part of the frozen pullback of `e t` along `x.φ α`, plus the antilinear part, for
`Jfam x.p` at `u 0 z`, of the derivative in the marks of the pullback of the perturbation of
`e 0` (`Datum.pullbackIsoDeriv`), at `x.φ α z` and for the constant map with value `u 0 z`, in the
direction `D`, composed with the differential of `x.φ α` at `z`. Here `D` is the derivative at
`0` of the motion of the marks `t ↦ x.markDirection α (fun k ↦ u t x_k) ∘ (x.φ α).perm.symm`,
which is also the derivative of the followed marks carried to the fibre
(`ThickenedMap.exists_hasMFDerivAt_mapPosition_followedMarks`). -/
theorem sectionDeriv_movingPullback (hu : IsSmoothFamily I u) (h0 : u 0 = x.u)
    {e : ℝ → α.val.E} (he : DifferentiableAt ℝ e 0) (z : Σ i, x.curve.X i) :
    sectionDeriv u (fun t z ↦ LinearMap.toContinuousLinearMap
      (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X z.1)).almostComplexStructureAt
          z.2).toLinearMap
        ((Jfam x.p).almostComplexStructureAt (u t z)).toLinearMap
        (x.movingPullback w α (e t) (u t) z))) z =
      sectionDeriv u (fun t z ↦ LinearMap.toContinuousLinearMap
        (complexAntilinearPart
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
            (x.curve.X z.1)).almostComplexStructureAt z.2).toLinearMap
          ((Jfam x.p).almostComplexStructureAt (u t z)).toLinearMap
          (α.val.pullback (e t) (x.φ α) (u t) z))) z +
      LinearMap.toContinuousLinearMap (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
          (x.curve.X z.1)).almostComplexStructureAt z.2).toLinearMap
        ((Jfam x.p).almostComplexStructureAt (u 0 z)).toLinearMap
        ((ContinuousLinearMap.compL ℝ ℂ ℂ F).flip (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z)
          (α.val.pullbackIsoDeriv (e 0) (w α) (x.φ α z) (u 0 z)
            (mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin α.val.r → ℂ)
              (fun t ↦ x.markDirection α (fun k ↦ u t ((x.marking α).point (.inr k))) ∘
                (x.φ α).perm.symm) 0 1)) : ℂ →ₗ[ℝ] F)) := by
  rw [sectionDeriv_eq_deriv_self (hu.continuous z).continuousAt,
    sectionDeriv_eq_deriv_self (hu.continuous z).continuousAt]
  exact (hasDerivAt_sectionInChart_movingPullback hu h0 he z).deriv

end ThickenedMap

end StableMap

end SymplecticGeometry

end
