/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.ZeroSet.Atlas
public import TauCeti.Geometry.Manifold.Boundary.TangentSpace
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.Basic
import SymplecticGeometry.Geometry.Manifold.Boundary.Charts

/-!
# The regular loci of the atlas of a section

Let `B` be a manifold with boundary modelled on the half-space `𝓡∂ (d + 1)`, `V → B` a vector
bundle with model fibre `F` and `s` a section of `V`. For a finite set `I` of indices of the atlas
of `s` (`SectionThickeningIndex`), the regular locus `SectionThickeningIndex.regLocus s I` is the
set of points `x = (b, e)` of the thickening `X_I` at which the linearization
`TauCeti.sectionLinearization` of the thickened section `s_I`, a section of `V` along
`Prod.fst : B × ∏_(α ∈ I) ℝ^{n_α} → B`, is onto `V b`, and, when `b` lies in the boundary of `B`,
its restriction to `T_b∂B × ∏_(α ∈ I) ℝ^{n_α}` is onto as well.

The first condition is the transversality of `s_I` in Pardon, Definition 5.3.1. Pardon asks
nothing more at boundary points; the second condition is added here, so that near `∂B` the regular
locus is a manifold whose boundary lies over `∂B`. Without it, for `B = [0, 1]` and `s(t) = t`,
the point `0` of `X_∅ = {0}` would be regular, although it lies over `∂B` and a manifold of
dimension `0` has no boundary.

The tangent space of the boundary is Tau Ceti's `TauCeti.boundaryTangentSpace`, which is defined
for manifolds modelled on `𝓡∂ (d + 1)`; this is why the regular loci, unlike the thickenings of
`SymplecticGeometry/Topology/ImplicitAtlas/ZeroSet/Atlas.lean`, are stated for that model only.

## Main declarations

* `SectionThickeningIndex.mdifferentiableAt_trivializationAt_thickenedSection_zero` and
  `SectionThickeningIndex.mvfderiv_trivializationAt_thickenedSection_zero_apply`: for a model
  `IB` of any kind, if `s` is differentiable at `b` and `b ∈ U_α` for every `α ∈ I`, the fibre
  coordinate of `s_I` in the trivialization of `V` at `b` is differentiable at `(b, 0)`, with
  derivative `(u, v) ↦ d(e ∘ s)_b(u) + ∑_(α ∈ I) e_b(λ_α(b)(v_α))`.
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

/-! ### The derivative of the thickened section at `(b, 0)` -/

section Derivative

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : B → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [∀ b, TopologicalSpace (V b)] [FiberBundle F V] [VectorBundle ℝ F V] {s : (b : B) → V b}
  {I : Finset (SectionThickeningIndex IB F V)} {b : B}

/-- If `s` is differentiable at `b` and `b ∈ U_α` for every `α ∈ I`, the fibre coordinate of the
thickened section in the trivialization of `V` at `b` is differentiable at `(b, 0)`. -/
theorem mdifferentiableAt_trivializationAt_thickenedSection_zero
    (hb : ∀ α : I, b ∈ α.val.domain)
    (hs : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun b' ↦ TotalSpace.mk' F b' (s b')) b) :
    MDifferentiableAt (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val)) 𝓘(ℝ, F)
      (fun p ↦ (trivializationAt F V b ⟨p.1, thickenedSection s I p⟩).2)
      ((b, 0) : B × ((α : I) → Obstruction α.val)) := by
  have hbe := mem_baseSet_trivializationAt F V b
  refine ((((mdifferentiableAt_totalSpace_iff _ _).1 hs).2.comp _ mdifferentiableAt_fst).add
    (TauCeti.mdifferentiableAt_of_eventuallyEq_clm_apply (u := Prod.snd)
      (Filter.EventuallyEq.refl _ _)
      ((continuousAt_sum_continuousLinearMapAt_comp_map_comp_proj _ hb hbe).comp
        continuousAt_fst) mdifferentiableAt_snd rfl)).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.preimage_mem_nhds
    ((trivializationAt F V b).open_baseSet.mem_nhds hbe)] with p hp
  simp [trivialization_thickenedSection_snd _ hp]

/-- If `s` is differentiable at `b` and `b ∈ U_α` for every `α ∈ I`, the derivative at `(b, 0)` of
the fibre coordinate of the thickened section in the trivialization of `V` at `b` takes
`(u, v)` to the derivative at `b` of the fibre coordinate of `s` applied to `u`, plus
`∑_(α ∈ I) e_b(λ_α(b)(v_α))`. -/
theorem mvfderiv_trivializationAt_thickenedSection_zero_apply
    (hb : ∀ α : I, b ∈ α.val.domain)
    (hs : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun b' ↦ TotalSpace.mk' F b' (s b')) b)
    (u : TangentSpace IB b) (v : (α : I) → Obstruction α.val) :
    mvfderiv (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val))
      (fun p ↦ (trivializationAt F V b ⟨p.1, thickenedSection s I p⟩).2)
      ((b, 0) : B × ((α : I) → Obstruction α.val)) (u, v) =
      mvfderiv IB (fun b' ↦ (trivializationAt F V b ⟨b', s b'⟩).2) b u +
      ∑ α : I, (trivializationAt F V b).continuousLinearMapAt ℝ b (α.val.map b (v α)) := by
  have hbe := mem_baseSet_trivializationAt F V b
  have hC : ContinuousAt (fun p : B × ((α : I) → Obstruction α.val) ↦
      ∑ α : I, (((trivializationAt F V b).continuousLinearMapAt ℝ p.1).comp
        (α.val.map p.1)).comp (ContinuousLinearMap.proj (R := ℝ) α)) (b, 0) :=
    (continuousAt_sum_continuousLinearMapAt_comp_map_comp_proj _ hb hbe).fst'
  have h1 : MDifferentiableAt (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val)) 𝓘(ℝ, F)
      ((fun b' ↦ (trivializationAt F V b ⟨b', s b'⟩).2) ∘ Prod.fst)
      ((b, 0) : B × ((α : I) → Obstruction α.val)) :=
    ((mdifferentiableAt_totalSpace_iff _ _).1 hs).2.comp _ mdifferentiableAt_fst
  have hsnd : MDifferentiableAt (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val))
      𝓘(ℝ, (α : I) → Obstruction α.val) Prod.snd ((b, 0) : B × ((α : I) → Obstruction α.val)) :=
    mdifferentiableAt_snd
  have h2 := TauCeti.mdifferentiableAt_of_eventuallyEq_clm_apply (u := Prod.snd)
    (Filter.EventuallyEq.refl _ _) hC hsnd rfl
  have hev : (fun p : B × ((α : I) → Obstruction α.val) ↦
      (trivializationAt F V b ⟨p.1, thickenedSection s I p⟩).2) =ᶠ[𝓝 (b, 0)]
      ((fun b' ↦ (trivializationAt F V b ⟨b', s b'⟩).2) ∘ Prod.fst) + fun p ↦
        (∑ α : I, (((trivializationAt F V b).continuousLinearMapAt ℝ p.1).comp
          (α.val.map p.1)).comp (ContinuousLinearMap.proj (R := ℝ) α)) p.2 := by
    filter_upwards [continuousAt_fst.preimage_mem_nhds
      ((trivializationAt F V b).open_baseSet.mem_nhds hbe)] with p hp
    exact (trivialization_thickenedSection_snd _ hp).trans (by simp)
  -- Rewriting under the pair `(u, v)` fails, since its first component is typed as a tangent
  -- vector of `B` and not of the model space; so compute on a general tangent vector `t`.
  suffices key : ∀ t : TangentSpace (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val))
      ((b, 0) : B × ((α : I) → Obstruction α.val)),
      mvfderiv (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val))
        (fun p ↦ (trivializationAt F V b ⟨p.1, thickenedSection s I p⟩).2) (b, 0) t =
        mvfderiv IB (fun b' ↦ (trivializationAt F V b ⟨b', s b'⟩).2) b t.1 +
        ∑ α : I, (trivializationAt F V b).continuousLinearMapAt ℝ b (α.val.map b (t.2 α)) from
    key (u, v)
  intro t
  rw [hev.mvfderiv_eq, mvfderiv_add h1 h2, add_apply, TauCeti.mvfderiv_comp_fst_apply,
    TauCeti.mvfderiv_eq_comp_of_eventuallyEq_clm_apply (u := Prod.snd)
      (Filter.EventuallyEq.refl _ _) hC hsnd rfl,
    ContinuousLinearMap.comp_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply, TauCeti.mfderiv_snd_apply]
  simp

/-- If `s` is `C¹` at `b` and `b ∈ U_α` for every `α ∈ I`, the fibre coordinate of the thickened
section in the trivialization of `V` at `b` is `C¹` at every point `(b, v)`. -/
theorem contMDiffAt_trivializationAt_thickenedSection
    {x : B × ((α : I) → Obstruction α.val)} (hx : ∀ α : I, x.1 ∈ α.val.domain)
    (hs : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) 1 (fun b' ↦ TotalSpace.mk' F b' (s b')) x.1) :
    ContMDiffAt (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val)) 𝓘(ℝ, F) 1
      (fun p ↦ (trivializationAt F V x.1 ⟨p.1, thickenedSection s I p⟩).2) x := by
  have hbe := mem_baseSet_trivializationAt F V x.1
  -- The fibre coordinates of `λ_α` on the standard basis vectors.
  have hg (α : I) (i : Fin α.val.rank) : ContMDiffAt IB 𝓘(ℝ, F) 1
      (fun b' ↦ (trivializationAt F V x.1 ⟨b', α.val.map b' (EuclideanSpace.single i 1)⟩).2)
      x.1 :=
    (contMDiffAt_totalSpace_iff.1 (((α.val.contMDiffOn_map _).contMDiffAt
      (α.val.isOpen_domain.mem_nhds (hx α))).of_le (mod_cast le_top))).2
  have h1 : ContMDiffAt (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val)) 𝓘(ℝ, F) 1
      (fun p : B × ((α : I) → Obstruction α.val) ↦ (trivializationAt F V x.1 ⟨p.1, s p.1⟩).2 +
        ∑ α : I, ∑ i, EuclideanSpace.proj i (p.2 α) •
          (trivializationAt F V x.1 ⟨p.1, α.val.map p.1 (EuclideanSpace.single i 1)⟩).2) x :=
    ((contMDiffAt_totalSpace_iff.1 hs).2.comp x contMDiffAt_fst).add
      (contMDiffAt_finsetSum fun α _ ↦ contMDiffAt_finsetSum fun i _ ↦
        ((((EuclideanSpace.proj i).comp (ContinuousLinearMap.proj α)).contMDiff.contMDiffAt.comp
          x contMDiffAt_snd).smul ((hg α i).comp x contMDiffAt_fst)))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.preimage_mem_nhds
    ((trivializationAt F V x.1).open_baseSet.mem_nhds hbe)] with p hp
  rw [trivialization_thickenedSection_snd _ hp]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin α.val.rank) ℝ).sum_repr (p.2 α)]
  simp only [map_sum, map_smul]
  simp [(trivializationAt F V x.1).continuousLinearMapAt_apply_of_mem (R := ℝ) hp]

end Derivative

/-! ### The regular loci -/

variable {d : ℕ} {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace (d + 1)) B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : B → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [∀ b, TopologicalSpace (V b)] [FiberBundle F V] [VectorBundle ℝ F V] (s : (b : B) → V b)

/-- The **regular locus** of the thickening `X_I`: the points `x = (b, e)` at which the
linearization `T_x(B × ∏_(α ∈ I) ℝ^{n_α}) → V b` of the thickened section `s_I` is onto, and, when
`b` lies in the boundary of `B`, its restriction to `T_b∂B × ∏_(α ∈ I) ℝ^{n_α}` is onto as well.

The first condition is Pardon's transversality of `s_I` (Definition 5.3.1). Pardon does not impose
the second one; without it, for `B = [0, 1]` and `s(t) = t`, the point `0` of `X_∅ = {0}` would
be regular, although it lies over `∂B` and a manifold of dimension `0` has no boundary. -/
def regLocus (I : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)) : Set (thickening s I) :=
  {x | Surjective (TauCeti.sectionLinearization (F := F)
      ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val)) Prod.fst (thickenedSection s I)
      x.val) ∧
    ∀ h : x.val.1 ∈ (𝓡∂ (d + 1)).boundary B,
      Surjective ((TauCeti.sectionLinearization (F := F)
        ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val)) Prod.fst (thickenedSection s I)
        x.val).comp
        ((TauCeti.boundaryTangentSpace (⟨x.val.1, h⟩ : (𝓡∂ (d + 1)).boundary B)).prod
          (⊤ : Submodule ℝ ((α : I) → Obstruction α.val))).subtypeL)}

variable {s}

/-- A point of `X_I` is regular when the linearization of the thickened section there is onto,
and, over the boundary of `B`, its restriction to `T_b∂B × ∏_(α ∈ I) ℝ^{n_α}` is onto. -/
theorem mem_regLocus {I : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)}
    {x : thickening s I} :
    x ∈ regLocus s I ↔ Surjective (TauCeti.sectionLinearization (F := F)
      ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val)) Prod.fst (thickenedSection s I)
      x.val) ∧
    ∀ h : x.val.1 ∈ (𝓡∂ (d + 1)).boundary B,
      Surjective ((TauCeti.sectionLinearization (F := F)
        ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val)) Prod.fst (thickenedSection s I)
        x.val).comp
        ((TauCeti.boundaryTangentSpace (⟨x.val.1, h⟩ : (𝓡∂ (d + 1)).boundary B)).prod
          (⊤ : Submodule ℝ ((α : I) → Obstruction α.val))).subtypeL) :=
  Iff.rfl

/-- **The regular locus in a trivialization.** If `e` is a trivialization of `V` over a
neighbourhood of `b`, and the fibre coordinate of the thickened section in `e` is differentiable at
the point `x = (b, v)` of `X_I`, then `x` is regular exactly when the derivative of that fibre
coordinate at `x` is onto `F`, and, when `b` lies in the boundary of `B`, its restriction to
`T_b∂B × ∏_(α ∈ I) ℝ^{n_α}` is onto as well. -/
theorem mem_regLocus_iff_of_mem_baseSet (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    {I : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)} {x : thickening s I}
    (he : x.val.1 ∈ e.baseSet)
    (hs : MDifferentiableAt ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val)) 𝓘(ℝ, F)
      (fun p ↦ (e ⟨p.1, thickenedSection s I p⟩).2) x.val) :
    x ∈ regLocus s I ↔ Surjective (mvfderiv ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val))
      (fun p ↦ (e ⟨p.1, thickenedSection s I p⟩).2) x.val) ∧
    ∀ h : x.val.1 ∈ (𝓡∂ (d + 1)).boundary B,
      Surjective ((mvfderiv ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val))
        (fun p ↦ (e ⟨p.1, thickenedSection s I p⟩).2) x.val).comp
        ((TauCeti.boundaryTangentSpace (⟨x.val.1, h⟩ : (𝓡∂ (d + 1)).boundary B)).prod
          (⊤ : Submodule ℝ ((α : I) → Obstruction α.val))).subtypeL) := by
  have hx0 := (mem_thickening.1 x.property).2
  rw [mem_regLocus, TauCeti.surjective_sectionLinearization_iff continuousAt_fst he hs hx0,
    TauCeti.sectionLinearization_eq_symmL_comp continuousAt_fst he hs hx0,
    ← e.symm_continuousLinearEquivAt_eq' he]
  exact and_congr Iff.rfl (forall_congr' fun h ↦
    Surjective.of_comp_iff' (e.continuousLinearEquivAt ℝ x.val.1 he).symm.bijective _)

/-! ### Regularity at a zero of `s` -/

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
  have key : ∀ w : F, ∃ v : (β : I) → Obstruction β.val,
      mvfderiv ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (β : I) → Obstruction β.val))
        (fun p ↦ (trivializationAt F V b ⟨p.1, thickenedSection s I p⟩).2)
        ((b, 0) : B × ((β : I) → Obstruction β.val)) ((0 : TangentSpace (𝓡∂ (d + 1)) b), v) =
        w := by
    intro w
    obtain ⟨y, hy⟩ := hα (((trivializationAt F V b).continuousLinearEquivAt ℝ b hbe).symm w)
    refine ⟨Pi.single α y, ?_⟩
    rw [mvfderiv_trivializationAt_thickenedSection_zero_apply hb hs, map_zero, zero_add,
      Finset.sum_eq_single α (fun β _ hβ ↦ by simp [Pi.single_eq_of_ne hβ]) (by simp),
      Pi.single_eq_same, hy, ← Trivialization.coe_continuousLinearEquivAt_eq _ hbe]
    exact ContinuousLinearEquiv.apply_symm_apply _ w
  rw [mem_regLocus_iff_of_mem_baseSet _ hbe
    (mdifferentiableAt_trivializationAt_thickenedSection_zero hb hs)]
  refine ⟨fun w ↦ let ⟨v, hv⟩ := key w; ⟨(0, v), hv⟩, fun h w ↦ ?_⟩
  obtain ⟨v, hv⟩ := key w
  exact ⟨⟨(0, v), Submodule.zero_mem _, Submodule.mem_top⟩, hv⟩

/-! ### Openness of the regular loci -/

/-- **The regular loci are open.** If the manifold `B` is `C¹` and the section `s` is `C¹`, the
regular locus of `X_I` is open in `X_I`. In the trivialization of `V` at a regular point `x`,
the derivatives of the fibre coordinate of `s_I`, read in the chart at `x`, depend continuously
on the point, and surjectivity onto the finite-dimensional fibre is an open condition. Over the
boundary of `B` the chart at `x` sends the tangent spaces of `∂B` at nearby boundary points into
the hyperplane `T_{x}∂B`, so the second condition persists as well; at points over the interior of
`B` it is empty. -/
theorem isOpen_regLocus [IsManifold (𝓡∂ (d + 1)) 1 B]
    (hs : ContMDiff (𝓡∂ (d + 1)) ((𝓡∂ (d + 1)).prod 𝓘(ℝ, F)) 1
      (fun b ↦ TotalSpace.mk' F b (s b)))
    (I : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)) :
    IsOpen (regLocus s I) := by
  refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
  set e := trivializationAt F V x.val.1
  set f : B × ((α : I) → Obstruction α.val) → F :=
    fun p ↦ (e ⟨p.1, thickenedSection s I p⟩).2 with hf_def
  have hf : ContMDiffAt ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val)) 𝓘(ℝ, F) 1 f
      x.val :=
    contMDiffAt_trivializationAt_thickenedSection (mem_thickening.1 x.property).1 (hs _)
  have hbe : x.val.1 ∈ e.baseSet := mem_baseSet_trivializationAt F V x.val.1
  have hdiff : ∀ᶠ p in 𝓝 x.val,
      MDifferentiableAt ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val)) 𝓘(ℝ, F) f p := by
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf] with p hp
    exact hp.mdifferentiableAt one_ne_zero
  have hbase : ∀ᶠ p : B × ((α : I) → Obstruction α.val) in 𝓝 x.val, p.1 ∈ e.baseSet :=
    continuousAt_fst.preimage_mem_nhds (e.open_baseSet.mem_nhds hbe)
  have hchart : ∀ᶠ p in 𝓝 x.val, p ∈ (chartAt (ModelProd (EuclideanHalfSpace (d + 1))
      ((α : I) → Obstruction α.val)) x.val).source :=
    (chartAt (ModelProd (EuclideanHalfSpace (d + 1)) ((α : I) → Obstruction α.val))
      x.val).open_source.mem_nhds (mem_chart_source _ x.val)
  rw [mem_regLocus_iff_of_mem_baseSet e hbe hdiff.self_of_nhds] at hx
  -- The fibre is finite-dimensional, as the image of the tangent space of `B × ∏ ℝ^{n_α}`.
  have : Module.Finite ℝ
      (TangentSpace ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val)) x.val) :=
    inferInstanceAs
      (Module.Finite ℝ (EuclideanSpace ℝ (Fin (d + 1)) × ((α : I) → Obstruction α.val)))
  have : FiniteDimensional ℝ F := Module.Finite.of_surjective
    (mvfderiv ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val)) f x.val).toLinearMap hx.1
  -- The derivatives of `f` in the chart at `x`.
  set T := tangentCoordChange ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val)) x.val
  let A := inTangentCoordinates ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val)) 𝓘(ℝ, F)
    id f (fun p ↦ mfderiv ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val)) 𝓘(ℝ, F) f p)
    x.val
  have hA : ContinuousAt A x.val := (hf.mfderiv_const (m := 0) (by simp)).continuousAt
  have hAeq (p) (hp : p ∈ (chartAt (ModelProd (EuclideanHalfSpace (d + 1))
      ((α : I) → Obstruction α.val)) x.val).source) (w) :
      A p w = mvfderiv ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val)) f p (T p p w) := by
    have h := inTangentCoordinates_eq (I := (𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val))
      (I' := 𝓘(ℝ, F)) id f
      (fun p ↦ mfderiv ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val)) 𝓘(ℝ, F) f p)
      (x₀ := x.val) (x := p) hp (by simp)
    rw [show A p = _ from h, TangentBundle.coordChange_model_space]
    rfl
  have hAx (w) : A x.val w =
      mvfderiv ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val)) f x.val w := by
    rw [hAeq _ (mem_chart_source _ _), tangentCoordChange_self (mem_extChartAt_source _)]
  -- The first condition persists.
  have hA0 : Surjective (A x.val) := fun w ↦
    let ⟨u, hu⟩ := hx.1 w
    ⟨u, (hAx u).trans hu⟩
  have hAn := hA.preimage_mem_nhds (TauCeti.isOpen_setOf_surjective.mem_nhds hA0)
  -- The second condition, over the boundary of `B`, persists.
  have hbd : ∀ᶠ p in 𝓝 x.val, ∀ h : p.1 ∈ (𝓡∂ (d + 1)).boundary B,
      p ∈ (chartAt (ModelProd (EuclideanHalfSpace (d + 1))
        ((α : I) → Obstruction α.val)) x.val).source →
      Surjective ((mvfderiv ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val)) f p).comp
        ((TauCeti.boundaryTangentSpace (⟨p.1, h⟩ : (𝓡∂ (d + 1)).boundary B)).prod
          (⊤ : Submodule ℝ ((α : I) → Obstruction α.val))).subtypeL) := by
    by_cases hxb : x.val.1 ∈ (𝓡∂ (d + 1)).boundary B
    · let K : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)) × ((α : I) → Obstruction α.val)) :=
        (TauCeti.boundaryTangentSpace (⟨x.val.1, hxb⟩ : (𝓡∂ (d + 1)).boundary B)).prod
          (⊤ : Submodule ℝ ((α : I) → Obstruction α.val))
      have hS : ContinuousAt (fun p ↦ (A p).comp K.subtypeL) x.val :=
        hA.clm_comp continuousAt_const
      have hS0 : Surjective ((A x.val).comp K.subtypeL) := by
        intro w
        obtain ⟨k, hk⟩ := hx.2 hxb w
        refine ⟨⟨k.val, k.property⟩, ?_⟩
        rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hAx]
        exact hk
      filter_upwards [hS.preimage_mem_nhds (TauCeti.isOpen_setOf_surjective.mem_nhds hS0)]
        with p hp h hpc w
      obtain ⟨k, hk⟩ := hp w
      have hp1 : p.1 ∈ (extChartAt (𝓡∂ (d + 1)) x.val.1).source := by
        simp only [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source, mem_prod] at hpc
        simpa [extChartAt_source] using hpc.1
      have hT : T p p k.val = (tangentCoordChange (𝓡∂ (d + 1)) x.val.1 p.1 p.1 k.val.1,
          tangentCoordChange 𝓘(ℝ, (α : I) → Obstruction α.val) x.val.2 p.2 p.2 k.val.2) :=
        congrArg (fun L ↦ L k.val) (TauCeti.Manifold.tangentCoordChange_prod
          (I := 𝓡∂ (d + 1)) (J := 𝓘(ℝ, (α : I) → Obstruction α.val)) (p := x.val) (q := p)
          (z := p) ⟨by rw [extChartAt_source]; exact hpc, mem_extChartAt_source _⟩)
      refine ⟨⟨T p p k.val, ?_, Submodule.mem_top⟩, (hAeq p hpc k.val).symm.trans hk⟩
      rw [hT]
      exact TauCeti.tangentCoordChange_mem_boundaryTangentSpace (p := ⟨x.val.1, hxb⟩)
        (q := ⟨p.1, h⟩) hp1 k.property.1
    · filter_upwards [continuousAt_fst.preimage_mem_nhds
        (((𝓡∂ (d + 1)).isClosed_boundary (M := B) one_ne_zero).isOpen_compl.mem_nhds hxb)]
        with p hp h
      exact absurd h hp
  have hev : ∀ᶠ p in 𝓝 x.val, ∀ hp : p ∈ thickening s I,
      (⟨p, hp⟩ : thickening s I) ∈ regLocus s I := by
    filter_upwards [hAn, hbd, hdiff, hbase, hchart] with p hp hpb hpd hpe hpc hpt
    refine (mem_regLocus_iff_of_mem_baseSet e (x := ⟨p, hpt⟩) hpe hpd).2
      ⟨fun w ↦ ?_, fun h ↦ hpb h hpc⟩
    obtain ⟨u, hu⟩ := hp w
    exact ⟨T p p u, (hAeq p hpc u).symm.trans hu⟩
  exact (mem_nhds_subtype _ _ _).2 ⟨_, hev, fun y hy ↦ hy y.property⟩

end SectionThickeningIndex

end SymplecticGeometry

end
