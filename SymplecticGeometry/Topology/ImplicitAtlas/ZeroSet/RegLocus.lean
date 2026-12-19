/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.ZeroSet.Atlas
public import TauCeti.Geometry.Manifold.Boundary.TangentSpace
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# The regular loci of the atlas of a section

Let `B` be a manifold with boundary modelled on the half-space `𝓡∂ (d + 1)`, `V → B` a vector
bundle with model fibre `F` and `s` a section of `V`. For a finite set `I` of indices of the atlas
of `s` (`SectionThickeningIndex`), the regular locus `SectionThickeningIndex.regLocus s I` is the
set of points `x = (b, e)` of the thickening `X_I` at which the linearization
`TauCeti.sectionLinearization` of the thickened section `s_I`, a section of `V` along
`Prod.fst : B × ∏_(α ∈ I) ℝ^{n_α} → B`, is onto `V b`, and, when `b` lies in the boundary of `B`,
is already onto on `T_b∂B × ∏_(α ∈ I) ℝ^{n_α}` (Pardon, Definition 5.3.1).

The tangent space of the boundary is Tau Ceti's `TauCeti.boundaryTangentSpace`, which is defined
for manifolds modelled on `𝓡∂ (d + 1)`; this is why the regular loci, unlike the thickenings of
`SymplecticGeometry/Topology/ImplicitAtlas/ZeroSet/Atlas.lean`, are stated for that model only.

## Main declarations

* `SectionThickeningIndex.regLocus`, with `SectionThickeningIndex.mem_regLocus`.
* `SectionThickeningIndex.mem_regLocus_iff_of_mem_baseSet`: in a trivialization of `V` in which
  the fibre coordinate of `s_I` is differentiable at `x`, regularity is the same condition for the
  derivative of that coordinate, by Tau Ceti's `TauCeti.surjective_sectionLinearization_iff`.
* `SectionThickeningIndex.mk_zero_mem_regLocus`: if `s b = 0`, `s` is differentiable at `b`, `b`
  lies in `U_β` for every `β ∈ I` and `λ_α(b)` is onto `V b` for some `α ∈ I`, then `(b, 0)` is a
  regular point of `X_I`, also over the boundary of `B`.

The regular locus is the analogue for sections of a vector bundle over a manifold with boundary of
Tau Ceti's `TauCeti.ImplicitAtlas.ThickeningData.regLocus`, for a map on an open subset of a vector
space.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 5.3.1.
-/

public section

open Set Function Topology Bundle
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace SectionThickeningIndex

variable {d : ℕ} {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace (d + 1)) B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : B → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [∀ b, TopologicalSpace (V b)] [FiberBundle F V] [VectorBundle ℝ F V] (s : (b : B) → V b)

/-- The **regular locus** of the thickening `X_I`: the points `x = (b, e)` at which the
linearization `T_x(B × ∏_(α ∈ I) ℝ^{n_α}) → V b` of the thickened section `s_I` is onto, and, when
`b` lies in the boundary of `B`, already onto on the directions `T_b∂B × ∏_(α ∈ I) ℝ^{n_α}`
(Pardon, Definition 5.3.1). -/
def regLocus (I : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)) : Set (thickening s I) :=
  {x | Surjective (TauCeti.sectionLinearization (F := F)
      ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val)) Prod.fst (thickenedSection s I)
      x.val) ∧
    ∀ h : x.val.1 ∈ (𝓡∂ (d + 1)).boundary B, ∀ w : V x.val.1,
      ∃ u ∈ TauCeti.boundaryTangentSpace (⟨x.val.1, h⟩ : (𝓡∂ (d + 1)).boundary B),
        ∃ v : (α : I) → Obstruction α.val, TauCeti.sectionLinearization (F := F)
          ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val)) Prod.fst
          (thickenedSection s I) x.val (u, v) = w}

variable {s}

/-- A point of `X_I` is regular when the linearization of the thickened section there is onto,
and, over the boundary of `B`, onto on `T_b∂B × ∏_(α ∈ I) ℝ^{n_α}`. -/
theorem mem_regLocus {I : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)}
    {x : thickening s I} :
    x ∈ regLocus s I ↔ Surjective (TauCeti.sectionLinearization (F := F)
      ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val)) Prod.fst (thickenedSection s I)
      x.val) ∧
    ∀ h : x.val.1 ∈ (𝓡∂ (d + 1)).boundary B, ∀ w : V x.val.1,
      ∃ u ∈ TauCeti.boundaryTangentSpace (⟨x.val.1, h⟩ : (𝓡∂ (d + 1)).boundary B),
        ∃ v : (α : I) → Obstruction α.val, TauCeti.sectionLinearization (F := F)
          ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val)) Prod.fst
          (thickenedSection s I) x.val (u, v) = w :=
  Iff.rfl

/-- **The regular locus in a trivialization.** If `e` is a trivialization of `V` over a
neighbourhood of `b`, and the fibre coordinate of the thickened section in `e` is differentiable at
the point `x = (b, v)` of `X_I`, then `x` is regular exactly when the derivative of that fibre
coordinate at `x` is onto `F`, and, when `b` lies in the boundary of `B`, already onto on
`T_b∂B × ∏_(α ∈ I) ℝ^{n_α}`. -/
theorem mem_regLocus_iff_of_mem_baseSet (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    {I : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)} {x : thickening s I}
    (he : x.val.1 ∈ e.baseSet)
    (hs : MDifferentiableAt ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val)) 𝓘(ℝ, F)
      (fun p ↦ (e ⟨p.1, thickenedSection s I p⟩).2) x.val) :
    x ∈ regLocus s I ↔ Surjective (mvfderiv ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val))
      (fun p ↦ (e ⟨p.1, thickenedSection s I p⟩).2) x.val) ∧
    ∀ h : x.val.1 ∈ (𝓡∂ (d + 1)).boundary B, ∀ w : F,
      ∃ u ∈ TauCeti.boundaryTangentSpace (⟨x.val.1, h⟩ : (𝓡∂ (d + 1)).boundary B),
        ∃ v : (α : I) → Obstruction α.val,
          mvfderiv ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val))
            (fun p ↦ (e ⟨p.1, thickenedSection s I p⟩).2) x.val (u, v) = w := by
  have hx0 := (mem_thickening.1 x.property).2
  rw [mem_regLocus, TauCeti.surjective_sectionLinearization_iff continuousAt_fst he hs hx0,
    TauCeti.sectionLinearization_eq_symmL_comp continuousAt_fst he hs hx0,
    ← e.symm_continuousLinearEquivAt_eq' he]
  refine and_congr Iff.rfl (forall_congr' fun h ↦ ⟨fun H w ↦ ?_, fun H w ↦ ?_⟩)
  · obtain ⟨u, hu, v, huv⟩ := H ((e.continuousLinearEquivAt ℝ x.val.1 he).symm w)
    exact ⟨u, hu, v, (e.continuousLinearEquivAt ℝ x.val.1 he).symm.injective huv⟩
  · obtain ⟨u, hu, v, huv⟩ := H (e.continuousLinearEquivAt ℝ x.val.1 he w)
    refine ⟨u, hu, v, ?_⟩
    exact (congrArg (e.continuousLinearEquivAt ℝ x.val.1 he).symm huv).trans
      ((e.continuousLinearEquivAt ℝ x.val.1 he).symm_apply_apply w)

/-! ### Regularity at a zero of `s` -/

omit [VectorBundle ℝ F V] in
/-- The point `(b, 0)` lies in `X_I` when `s b = 0` and `b ∈ U_α` for every `α ∈ I`. -/
theorem mk_zero_mem_thickening {I : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)} {b : B}
    (hb : ∀ α : I, b ∈ α.val.domain) (hs0 : s b = 0) :
    ((b, 0) : B × ((α : I) → Obstruction α.val)) ∈ thickening s I :=
  mem_thickening.2 ⟨hb, by simp [thickenedSection_apply, hs0]⟩

/-- In the trivialization `e` of `V` at `b`, when `s` is differentiable at `b`, the fibre
coordinate of the thickened section is differentiable at `(b, 0)`, and its derivative there takes
`t = (u, v)` to the derivative at `b` of the fibre coordinate of `s` applied to `u`, plus
`∑_(α ∈ I) e_b(λ_α(b)(v_α))`. -/
private theorem mvfderiv_thickenedSection_zero
    {I : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)} {b : B}
    (hb : ∀ α : I, b ∈ α.val.domain)
    (hs : MDifferentiableAt (𝓡∂ (d + 1)) ((𝓡∂ (d + 1)).prod 𝓘(ℝ, F))
      (fun b' ↦ TotalSpace.mk' F b' (s b')) b) :
    MDifferentiableAt ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val)) 𝓘(ℝ, F)
      (fun p ↦ (trivializationAt F V b ⟨p.1, thickenedSection s I p⟩).2)
      ((b, 0) : B × ((α : I) → Obstruction α.val)) ∧
    ∀ t : TangentSpace ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val)) (b, 0),
    mvfderiv ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val))
      (fun p ↦ (trivializationAt F V b ⟨p.1, thickenedSection s I p⟩).2)
      ((b, 0) : B × ((α : I) → Obstruction α.val)) t =
      mvfderiv (𝓡∂ (d + 1)) (fun b' ↦ (trivializationAt F V b ⟨b', s b'⟩).2) b t.1 +
      ∑ α : I, (trivializationAt F V b).continuousLinearMapAt ℝ b (α.val.map b (t.2 α)) := by
  set e := trivializationAt F V b
  have hbe : b ∈ e.baseSet := mem_baseSet_trivializationAt F V b
  set g : B → F := fun b' ↦ (e ⟨b', s b'⟩).2
  obtain ⟨C, hC_def⟩ : ∃ C : B → ((α : I) → Obstruction α.val) →L[ℝ] F, C = fun b' ↦
      ∑ α : I, ((e.continuousLinearMapAt ℝ b').comp (α.val.map b')).comp
        (ContinuousLinearMap.proj (R := ℝ) α) := ⟨_, rfl⟩
  have hg : MDifferentiableAt (𝓡∂ (d + 1)) 𝓘(ℝ, F) g b :=
    ((mdifferentiableAt_totalSpace_iff _ _).1 hs).2
  have hC : ContinuousAt C b := by
    subst hC_def
    refine tendsto_finsetSum _ fun α _ ↦ ?_
    refine ContinuousAt.clm_comp ?_ continuousAt_const
    refine (continuousAt_clm_apply).2 fun w ↦ ?_
    have h1 : ContinuousAt (fun b' ↦ TotalSpace.mk' F b' (α.val.map b' w)) b :=
      (α.val.contMDiffOn_map w).continuousOn.continuousAt
        (α.val.isOpen_domain.mem_nhds (hb α))
    have h2 : ContinuousAt (fun b' ↦ (e ⟨b', α.val.map b' w⟩).2) b :=
      ((e.continuousOn.continuousAt (e.open_source.mem_nhds (e.mem_source.2 hbe))).comp h1).snd
    refine h2.congr ?_
    filter_upwards [e.open_baseSet.mem_nhds hbe] with b' hb'
    simp [e.continuousLinearMapAt_apply_of_mem (R := ℝ) hb']
  have hev : (fun p : B × ((α : I) → Obstruction α.val) ↦ (e ⟨p.1, thickenedSection s I p⟩).2)
      =ᶠ[𝓝 (b, 0)] (g ∘ Prod.fst) + fun p ↦ C p.1 p.2 := by
    filter_upwards [continuousAt_fst.preimage_mem_nhds (e.open_baseSet.mem_nhds hbe)] with p hp
    subst hC_def
    simp only [Pi.add_apply, comp_apply, g, sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, thickenedSection_apply]
    rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hp, map_add, map_sum,
      e.continuousLinearMapAt_apply_of_mem (R := ℝ) hp]
  have hsnd : MDifferentiableAt ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val))
      𝓘(ℝ, (α : I) → Obstruction α.val) Prod.snd ((b, 0) : B × ((α : I) → Obstruction α.val)) :=
    mdifferentiableAt_snd
  have hcont : ContinuousAt (fun p : B × ((α : I) → Obstruction α.val) ↦ C p.1) (b, 0) :=
    ContinuousAt.comp (g := C) hC continuousAt_fst
  have h1 : MDifferentiableAt ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val)) 𝓘(ℝ, F)
      (g ∘ Prod.fst) ((b, 0) : B × ((α : I) → Obstruction α.val)) :=
    hg.comp _ mdifferentiableAt_fst
  have h2 : MDifferentiableAt ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val)) 𝓘(ℝ, F)
      (fun p : B × ((α : I) → Obstruction α.val) ↦ C p.1 p.2) (b, 0) :=
    TauCeti.mdifferentiableAt_of_eventuallyEq_clm_apply (c := fun p ↦ C p.1) (u := Prod.snd)
      (Filter.EventuallyEq.refl _ _) hcont hsnd rfl
  refine ⟨(h1.add h2).congr_of_eventuallyEq hev, fun t ↦ ?_⟩
  rw [hev.mvfderiv_eq, mvfderiv_add h1 h2, add_apply, TauCeti.mvfderiv_comp_fst_apply]
  rw [add_right_inj]
  have h3 : mvfderiv ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val))
      (fun p : B × ((α : I) → Obstruction α.val) ↦ C p.1 p.2) (b, 0) =
      (C b).comp (mvfderiv ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val)) Prod.snd
        ((b, 0) : B × ((α : I) → Obstruction α.val))) :=
    TauCeti.mvfderiv_eq_comp_of_eventuallyEq_clm_apply (c := fun p ↦ C p.1) (u := Prod.snd)
      (f := fun p ↦ C p.1 p.2) (Filter.EventuallyEq.refl _ _) hcont hsnd rfl
  have hv : mvfderiv ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val)) Prod.snd
      ((b, 0) : B × ((α : I) → Obstruction α.val)) t = t.2 := by
    rw [mvfderiv, mfderiv_snd]
    -- `NormedSpace.fromTangentSpace` at `Prod.snd (b, 0)` is the identity of the model space.
    rfl
  rw [h3, ContinuousLinearMap.comp_apply, hv, hC_def]
  simp only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  -- `e` is the name given by `set` to `trivializationAt F V b`, which the statement keeps.
  rfl

/-- **Regularity at a zero of `s` where an obstruction map is onto.** If `s b = 0`, `s` is
differentiable at `b`, `b ∈ U_β` for every `β ∈ I`, and `λ_α(b)` is onto `V b` for some `α ∈ I`,
then `(b, 0)` is a regular point of `X_I`, also when `b` lies in the boundary of `B`: the derivative
of `s_I` in the direction of `ℝ^{n_α}` is `λ_α(b)`. -/
theorem mk_zero_mem_regLocus {I : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)} {b : B}
    (hb : ∀ α : I, b ∈ α.val.domain) (hs0 : s b = 0)
    (hs : MDifferentiableAt (𝓡∂ (d + 1)) ((𝓡∂ (d + 1)).prod 𝓘(ℝ, F))
      (fun b' ↦ TotalSpace.mk' F b' (s b')) b) (α : I) (hα : Surjective (α.val.map b)) :
    (⟨(b, 0), mk_zero_mem_thickening hb hs0⟩ : thickening s I) ∈ regLocus s I := by
  classical
  have hbe : b ∈ (trivializationAt F V b).baseSet := mem_baseSet_trivializationAt F V b
  have hD := mvfderiv_thickenedSection_zero (I := I) hb hs
  have key : ∀ w : F, ∃ v : (β : I) → Obstruction β.val,
      mvfderiv ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (β : I) → Obstruction β.val))
        (fun p ↦ (trivializationAt F V b ⟨p.1, thickenedSection s I p⟩).2)
        ((b, 0) : B × ((β : I) → Obstruction β.val)) (0, v) = w := by
    intro w
    obtain ⟨y, hy⟩ := hα (((trivializationAt F V b).continuousLinearEquivAt ℝ b hbe).symm w)
    refine ⟨Pi.single α y, ?_⟩
    refine (hD.2 _).trans ?_
    dsimp only
    -- The vector `0` here has the type of the model space, not of the tangent space at `b`, so
    -- `rw [map_zero]` does not see the application; `erw` unfolds `TangentSpace`.
    erw [map_zero]
    rw [zero_add, Finset.sum_eq_single α (fun β _ hβ ↦ by simp [Pi.single_eq_of_ne hβ])
      (by simp), Pi.single_eq_same, hy, ← Trivialization.coe_continuousLinearEquivAt_eq _ hbe]
    exact ContinuousLinearEquiv.apply_symm_apply _ w
  rw [mem_regLocus_iff_of_mem_baseSet _ hbe hD.1]
  exact ⟨fun w ↦ let ⟨v, hv⟩ := key w; ⟨(0, v), hv⟩,
    fun h w ↦ ⟨0, Submodule.zero_mem _, key w⟩⟩

end SectionThickeningIndex

end SymplecticGeometry

end
