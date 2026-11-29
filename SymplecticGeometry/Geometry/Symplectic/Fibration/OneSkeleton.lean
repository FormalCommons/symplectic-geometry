/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.LoopTrivialization
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.StructureGroup
public import SymplecticGeometry.Geometry.Symplectic.Fibration.Holonomy
public import SymplecticGeometry.Geometry.Symplectic.Fibration.LoopTransgression
import SymplecticGeometry.Geometry.Manifold.DeRham.HomologyPeriod
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Homotopy

/-!
# Symplectic trivializations over an open set of the base

Let `proj : M → B` carry a smooth atlas `A` with model fibre `F`, and let `σ` be a two-form on
`F`. A *symplectic trivialization over an open set* `U ⊆ B` is a trivialization
`Φ : Bundle.Trivialization F proj` with base set `U` that is smooth with a smooth inverse and
whose coordinate changes with the charts of `A`, at each point of `U` and of their base sets,
preserve `σ`. The library has no separate name for this: it is
`Φ.IsContMDiffCoordChangeMem IM IB A (TauCeti.SmoothForm.diffeomorphStabilizer σ)`
(`Bundle.Trivialization.IsContMDiffCoordChangeMem`), with `U = Φ.baseSet`.

Such a trivialization is always an assumption here: nothing in this file shows that one exists
over a given open set.

Restricting `Φ` to a smooth `1`-periodic loop `γ` inside `U` gives the map
`(t, v) ↦ Φ⁻¹ (γ t, v)`, a symplectic trivialization along `γ` in the sense of
`TauCeti.MapFiber.Atlas.IsSymplecticTrivializationAlong`. So the loops in `U` can all be
trivialized compatibly, through one trivialization of the fibration over `U`.

## Main results

* `TauCeti.MapFiber.Atlas.isSymplecticTrivializationAlong_of_trivialization`: a smooth
  `1`-periodic loop in the base set of a symplectic trivialization `Φ` has the symplectic
  trivialization `(t, v) ↦ Φ⁻¹ (γ t, v)` along it.
* `TauCeti.MapFiber.Atlas.loopTransgression_trivialization_eq_zero_of_boundsSmoothDisc`: if
  moreover `γ` bounds a smooth disc inside an open subset of the base set, the loop
  transgression of that trivialization is zero.

## Implementation notes

The proof of the first result adapts that of
`TauCeti.MapFiber.Atlas.HasStructureGroup.isSymplecticTrivializationAlong_trivAt`
(`Fibration/LoopTrivialization.lean`), for a chart of the atlas, with the coordinate changes of
`Φ` in place of those between two charts.

For the second, a class of degree one on `F` is zero once its periods on smooth loops vanish
(`TauCeti.deRhamCohomology.eq_zero_of_forall_homologyPeriod_loopClass_eq_zero`). The period of
the loop transgression of `[τ]` on a smooth loop `c` is minus the integral of `τ` over the torus
`(s, t) ↦ Φ⁻¹ (γ t, c s)` (`homologyPeriod_loopTransgression`). A smooth disc `D` bounding `γ`
(`SymplecticGeometry.BoundsSmoothDisc.exists_isSmoothDisc`) deforms it through the tori
`(s, t) ↦ Φ⁻¹ (D (r, t), c s)` to one that depends on `s` alone, whose integral vanishes. Along
the deformation, Tau Ceti's Stokes formula for a homotopy of maps of a rectangle
(`TauCeti.rectangleIntegral_sub_rectangleIntegral_eq_sides`) leaves the integral of the closed
form `τ` unchanged, since the faces swept out by opposite edges of the square agree: `c` closes
up on `[0, 1]`, and `D` is `1`-periodic in `t`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.5, Theorem 6.5.3.
-/

public section

open Set Function
open scoped Manifold ContDiff

namespace TauCeti.MapFiber.Atlas

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {proj : M → B}

section Loop

variable {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  {A : Atlas F proj} {σ : SmoothTwoForm IF F} {Φ : Bundle.Trivialization F proj}

/-- **Loops in the base set of a symplectic trivialization.** Let `Φ` be a trivialization of
`proj`, smooth with a smooth inverse, whose coordinate changes with the charts of the atlas `A`
preserve `σ` (a symplectic trivialization over its base set). Then every smooth `1`-periodic loop
`γ` whose range lies in the base set of `Φ` has the symplectic trivialization
`(t, v) ↦ Φ⁻¹ (γ t, v)` along it. The trivialization `Φ` is a hypothesis: this does not say
that one exists. -/
theorem isSymplecticTrivializationAlong_of_trivialization
    (hΦ : Φ.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ))
    {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) (hγp : Periodic γ 1)
    (hγΦ : range γ ⊆ Φ.baseSet) :
    A.IsSymplecticTrivializationAlong IM σ γ
      fun p ↦ Φ.toOpenPartialHomeomorph.symm (γ p.1, p.2) where
  contMDiff := Φ.contMDiff_symm_comp_prodMap hΦ.isContMDiff.contMDiffOn_symm hγ hγΦ
  periodic t v := by rw [hγp t]
  proj_apply t v := Φ.proj_symm_apply' (hγΦ (mem_range_self t))
  mem_diffeomorphStabilizer t b hb := by
    obtain ⟨φ, hφ, hφe⟩ :=
      Bundle.Trivialization.coordChangeMem_iff.1 hΦ.coordChangeMem b (γ t)
        (hγΦ (mem_range_self t)) hb
    exact ⟨φ, hφ, fun v ↦ by rw [hφe, Bundle.Trivialization.coordChange]⟩

end Loop

section Disc

variable [IsManifold IM ∞ M] [FiniteDimensional ℝ EF] {F : Type} [TopologicalSpace F]
  [ChartedSpace HF F] [IsManifold IF ∞ F] [BoundarylessManifold IF F] [T2Space F]
  {A : Atlas F proj} {σ : SmoothTwoForm IF F} {Φ : Bundle.Trivialization F proj}

/-- **Loops bounding a disc in the base set have no loop transgression.** Let `Φ` be a symplectic
trivialization over its base set, and `γ` a loop in an open set `U` contained in the base set that
bounds a smooth disc in `U`. Then the loop transgression `H²_dR(M) → H¹_dR(F)` of the symplectic
trivialization `(t, v) ↦ Φ⁻¹ (γ t, v)` along `γ`
(`isSymplecticTrivializationAlong_of_trivialization`) vanishes. -/
theorem loopTransgression_trivialization_eq_zero_of_boundsSmoothDisc
    (hΦ : Φ.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ))
    {U : TopologicalSpace.Opens B} (hU : (U : Set B) ⊆ Φ.baseSet) {γ : ℝ → U}
    (hγ : SymplecticGeometry.BoundsSmoothDisc IB γ) (a : deRhamCohomology IM M 2) :
    (isSymplecticTrivializationAlong_of_trivialization hΦ
        (contMDiff_subtypeVal.comp hγ.contMDiff) (hγ.periodic.comp _)
        (range_subset_iff.2 fun t ↦ hU (γ t).property)).loopTransgression a = 0 := by
  obtain ⟨τ, rfl⟩ := deRhamCohomology.mk_surjective IM 2 a
  refine deRhamCohomology.eq_zero_of_forall_homologyPeriod_loopClass_eq_zero
    fun c hc _ x q hq ↦ ?_
  have hc₀ : c 0 = x := by simpa using (hq 0).symm
  have hc₁ : c 1 = x := by simpa using (hq 1).symm
  rw [IsSymplecticTrivializationAlong.homologyPeriod_loopTransgression _ τ (hc.of_le (by simp)) hq,
    neg_eq_zero]
  obtain ⟨D, hD⟩ := hγ.exists_isSmoothDisc
  -- The tori `(s, t) ↦ Φ⁻¹ (D (r, t), c s)`, which the disc shrinks to a curve as `r` goes from
  -- `1` to `0`.
  set K : (ℝ × ℝ) × ℝ → M := fun z ↦
    Φ.toOpenPartialHomeomorph.symm ((D (z.2, z.1.2) : B), c z.1.1)
  have hK : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) IM 2 K :=
    ((Φ.contMDiff_symm_comp_prodMap hΦ.isContMDiff.contMDiffOn_symm
      (contMDiff_subtypeVal.comp hD.contMDiff) (range_subset_iff.2 fun z ↦ hU (D z).property)).comp
      (((contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)).contMDiff).prodMk
        (hc.comp (contDiff_fst.comp contDiff_fst).contMDiff))).of_le (by simp)
  have key := rectangleIntegral_sub_rectangleIntegral_eq_sides
    (τ.val.isSmoothForm.of_le (by simp)) ((mem_closedForms IM _).mp τ.property) hK (0, 0) (1, 1)
  -- The faces swept by the edges `s = 0` and `s = 1` agree, since `c` is a loop on `[0, 1]`, and
  -- so do those swept by `t = 0` and `t = 1`, since the disc is periodic in `t`.
  have hs : (fun p : ℝ × ℝ ↦ K ((0, p.1), p.2)) = fun p ↦ K ((1, p.1), p.2) := by
    funext p
    simp only [K, hc₀, hc₁]
  have ht : (fun p : ℝ × ℝ ↦ K ((p.1, 0), p.2)) = fun p ↦ K ((p.1, 1), p.2) := by
    funext p
    simp only [K]
    rw [← zero_add (1 : ℝ), hD.apply_add_one (p.2, 0)]
  rw [hs, ht, sub_self, sub_self, sub_zero, sub_eq_zero] at key
  -- At `r = 0` the torus only depends on `s`, so its integral vanishes.
  have h₀ : (fun z ↦ K (z, 0)) =
      (fun s ↦ Φ.toOpenPartialHomeomorph.symm (((γ 0 : U) : B), c s)) ∘ Prod.fst := by
    funext z
    simp only [K, comp_apply, hD.apply_zero_eq]
  rw [h₀, rectangleIntegral_comp_fst] at key
  -- At `r = 1` it is the torus of the period.
  refine Eq.trans (rectangleIntegral_congr fun p hp ↦ ?_) key
  rw [uIcc_of_le zero_le_one] at hp
  have hD₁ := hD.apply_one ⟨p.2, hp.2⟩
  rw [SymplecticGeometry.BoundsSmoothDisc.path_apply] at hD₁
  simp only [K, hD₁, comp_apply]

end Disc

end TauCeti.MapFiber.Atlas

end
