/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.Geometry.Manifold.Submersion.Basic
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.ZeroSet.Embedding

import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Linearization

/-!
# The zero set of a family of transverse sections in space-time

Let `E' → X` be a smooth vector bundle of finite rank over a boundaryless manifold `X` modelled
on a finite-dimensional space `V`, and let `s : ℝ → Π x, E' x` be a family of sections that is
jointly smooth as a map `ℝ × X → TotalSpace F' E'`, and such that each `s t` is transverse to
the zero section. Over space-time `ℝ × X`, the family is one section
`p ↦ s p.1 p.2` of the pull-back of `E'` along the second projection.

On a vector `(0, v)` tangent to the time slice, the linearization of this section at `(t, x)`
is that of `s t` at `x` (`SymplecticGeometry.sectionLinearization_pullback_snd_apply_zero_mk`),
so the section is transverse to the zero section
(`SymplecticGeometry.surjective_sectionLinearization_pullback_snd`). Its zero set
`P = {p | s p.1 p.2 = 0}` is then a manifold modelled on `ℝ × E`, with
`dim E + rank E' = dim V`, through `SymplecticGeometry.transverseZeroSetChartedSpace`; this atlas
is `SymplecticGeometry.spaceTimeZeroSetChartedSpace`, and the inclusion of `P` in `ℝ × X` is a
smooth embedding for it. For this atlas the time `P → ℝ` is a submersion
(`SymplecticGeometry.isSubmersion_fst_comp_coe_transverseZeroSet`): the tangent space of `P` is
the kernel of the linearization, and transversality in the `X` direction completes any time
component to a vector of that kernel. When `X` is compact, the time is also proper on `P`; that
needs only a continuous family, and is
`VectorBundle.isProperMap_fst_comp_coe_setOfPred_eq_zero`.

The linearization along the pull-back uses `TauCeti.sectionLinearization_id_pullback`, the form
of Tau Ceti's `TauCeti.sectionLinearization_pullback` for a section of a pull-back that is not
itself pulled back, followed by Tau Ceti's chain rule `TauCeti.sectionLinearization_comp` along
the inclusion `y ↦ (t, y)` of a time slice.

## Main results

* `SymplecticGeometry.contMDiff_totalSpace_pullback_snd`: the family is a smooth section of the
  pull-back of `E'` along the second projection.
* `SymplecticGeometry.sectionLinearization_pullback_snd_apply_zero_mk`: on a vector tangent to a
  time slice, its linearization is that of the section at that time.
* `SymplecticGeometry.surjective_sectionLinearization_pullback_snd`: it is transverse to the
  zero section.
* `SymplecticGeometry.spaceTimeZeroSetChartedSpace`,
  `SymplecticGeometry.isManifold_spaceTimeZeroSet`,
  `SymplecticGeometry.isSmoothEmbedding_coe_spaceTimeZeroSet`: the zero set in space-time as a
  smooth manifold, embedded in `ℝ × X`.
* `SymplecticGeometry.isImmersionOfComplement_coe_spaceTimeZeroSet`: the inclusion is an
  immersion with complement the fibre of `E'`.
* `SymplecticGeometry.range_mfderiv_coe_spaceTimeZeroSet`: its tangent space is the kernel of the
  linearization.
* `SymplecticGeometry.isSubmersion_fst_comp_coe_transverseZeroSet`: the time on the zero set is
  a smooth submersion.

## References

* [R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982], §6
* [D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix A.3
-/

public section

open Bundle Function Module Set
open scoped ContDiff Manifold Topology

open TauCeti

variable {V G X F' E : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace G] {J : ModelWithCorners ℝ V G}
  [TopologicalSpace X] [ChartedSpace G X] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {E' : X → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ x, AddCommGroup (E' x)]
  [∀ x, Module ℝ (E' x)] [∀ x, TopologicalSpace (E' x)] [FiberBundle F' E']
  [VectorBundle ℝ F' E'] [ContMDiffVectorBundle ∞ F' E' J]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : ℝ → Π x, E' x}

namespace SymplecticGeometry

omit [∀ x, Module ℝ (E' x)] [VectorBundle ℝ F' E'] [ContMDiffVectorBundle ∞ F' E' J] in
/-- **A smooth family of sections is a smooth section over space-time.** If
`(t, x) ↦ s t x` is smooth into the total space of `E'`, then `p ↦ s p.1 p.2` is a smooth
section of the pull-back of `E'` along the second projection `ℝ × X → X`. -/
theorem contMDiff_totalSpace_pullback_snd
    (hsm : ContMDiff (𝓘(ℝ, ℝ).prod J) (J.prod 𝓘(ℝ, F')) ∞
      fun p : ℝ × X ↦ TotalSpace.mk' F' p.2 (s p.1 p.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod J) ((𝓘(ℝ, ℝ).prod J).prod 𝓘(ℝ, F')) ∞ fun p : ℝ × X ↦
      TotalSpace.mk' F' (E := (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') p
        (s p.1 p.2) :=
  (Pullback.contMDiff_iff _ ContMDiffMap.snd.contMDiff).2 ⟨contMDiff_id, hsm⟩

/-- **The linearization of a family along a time slice.** For a smooth family `s` of sections
of `E'`, the linearization at `(t, x)` of the section `p ↦ s p.1 p.2` of the pull-back of `E'`
along the second projection, applied to a vector `(0, v)` tangent to the slice `{t} × X`, is
the linearization of `s t` at `x` applied to `v`. -/
theorem sectionLinearization_pullback_snd_apply_zero_mk
    (hsm : ContMDiff (𝓘(ℝ, ℝ).prod J) (J.prod 𝓘(ℝ, F')) ∞
      fun p : ℝ × X ↦ TotalSpace.mk' F' p.2 (s p.1 p.2)) (t : ℝ) (x : X)
    (v : TangentSpace J x) :
    sectionLinearization (F := F')
        (E := (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E')
        (𝓘(ℝ, ℝ).prod J) _root_.id (fun p : ℝ × X ↦ s p.1 p.2) (t, x) (0, v) =
      sectionLinearization (F := F') J _root_.id (s t) x v := by
  have hd : MDifferentiableAt J (𝓘(ℝ, ℝ).prod J) (fun y : X ↦ (t, y)) x :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have he := (trivializationAt F' E' x).contMDiffAt_iff (n := ∞) (IM := 𝓘(ℝ, ℝ).prod J)
    (IB := J) (f := fun p : ℝ × X ↦ TotalSpace.mk' F' p.2 (s p.1 p.2)) (x₀ := (t, x))
    ((trivializationAt F' E' x).mem_source.2 (mem_baseSet_trivializationAt F' E' x))
  have hcomp := DFunLike.congr_fun (sectionLinearization_comp
    (b := (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯))
    (s := fun p : ℝ × X ↦ s p.1 p.2) hd ((he.1 (hsm _)).2.mdifferentiableAt (by simp))) v
  rw [ContinuousLinearMap.comp_apply, mfderiv_prod_right] at hcomp
  have hpull := DFunLike.congr_fun (sectionLinearization_id_pullback (F := F') (E := E')
    (I := 𝓘(ℝ, ℝ).prod J) (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯)
    (fun p : ℝ × X ↦ s p.1 p.2) (t, x)) (0, v)
  -- `hcomp` is the claim read backwards, once the base map `ContMDiffMap.snd ∘ (t, ·)` and the
  -- section `fun y ↦ s (t, y).1 (t, y).2` along it are unfolded to `id` and `s t`.
  exact hpull.trans hcomp.symm

/-- **A family of transverse sections is transverse in space-time.** If `s` is a smooth family
of sections of `E'` and each `s t` is transverse to the zero section, then the section
`p ↦ s p.1 p.2` of the pull-back of `E'` along the second projection is transverse to the zero
section: its linearization is onto at each of its zeros. -/
theorem surjective_sectionLinearization_pullback_snd
    (hsm : ContMDiff (𝓘(ℝ, ℝ).prod J) (J.prod 𝓘(ℝ, F')) ∞
      fun p : ℝ × X ↦ TotalSpace.mk' F' p.2 (s p.1 p.2))
    (hs : ∀ t x, s t x = 0 → Surjective (sectionLinearization (F := F') J _root_.id (s t) x))
    (p : ℝ × X) (hp : s p.1 p.2 = 0) :
    Surjective (sectionLinearization (F := F')
      (E := (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E')
      (𝓘(ℝ, ℝ).prod J) _root_.id (fun p : ℝ × X ↦ s p.1 p.2) p) := by
  obtain ⟨t, x⟩ := p
  intro w
  obtain ⟨v, hv⟩ := hs t x hp w
  exact ⟨(0, v), (sectionLinearization_pullback_snd_apply_zero_mk hsm t x v).trans hv⟩

variable [FiniteDimensional ℝ V] [J.Boundaryless] [IsManifold J ∞ X] [FiniteDimensional ℝ F']
  [FiniteDimensional ℝ E]

/-- **The atlas of the zero set in space-time.** For a smooth family `s` of sections of `E'`,
each transverse to the zero section, and `E` of dimension `dim V - rank E'`, the atlas
`SymplecticGeometry.transverseZeroSetChartedSpace`, modelled on `ℝ × E`, of the zero set
`{(t, x) | s t x = 0}` of the section `p ↦ s p.1 p.2` of the pull-back of `E'` along the second
projection. -/
@[instance_reducible]
noncomputable def spaceTimeZeroSetChartedSpace
    (hsm : ContMDiff (𝓘(ℝ, ℝ).prod J) (J.prod 𝓘(ℝ, F')) ∞
      fun p : ℝ × X ↦ TotalSpace.mk' F' p.2 (s p.1 p.2))
    (hs : ∀ t x, s t x = 0 → Surjective (sectionLinearization (F := F') J _root_.id (s t) x))
    (hE : finrank ℝ E + finrank ℝ F' = finrank ℝ V) :
    ChartedSpace (ℝ × E) ↥{p : ℝ × X |
      (s p.1 p.2 : ((ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') p) = 0} :=
  transverseZeroSetChartedSpace
    (E' := (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') (by simp)
    (contMDiff_totalSpace_pullback_snd hsm) (surjective_sectionLinearization_pullback_snd hsm hs)
    (by rw [finrank_prod, finrank_prod, finrank_self]; omega)

variable (hsm : ContMDiff (𝓘(ℝ, ℝ).prod J) (J.prod 𝓘(ℝ, F')) ∞
    fun p : ℝ × X ↦ TotalSpace.mk' F' p.2 (s p.1 p.2))
  (hs : ∀ t x, s t x = 0 → Surjective (sectionLinearization (F := F') J _root_.id (s t) x))
  (hE : finrank ℝ E + finrank ℝ F' = finrank ℝ V)

/-- The atlas of the zero set in space-time is the atlas of the zero set of the section
`p ↦ s p.1 p.2` of the pull-back of `E'` along the second projection. -/
theorem spaceTimeZeroSetChartedSpace_def :
    spaceTimeZeroSetChartedSpace hsm hs hE = transverseZeroSetChartedSpace
      (E' := (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') (by simp)
      (contMDiff_totalSpace_pullback_snd hsm) (surjective_sectionLinearization_pullback_snd hsm hs)
      (by rw [finrank_prod, finrank_prod, finrank_self]; omega) :=
  (rfl)

/-- The zero set in space-time of a smooth family of transverse sections is a smooth manifold
for its atlas `SymplecticGeometry.spaceTimeZeroSetChartedSpace`. -/
theorem isManifold_spaceTimeZeroSet :
    letI := spaceTimeZeroSetChartedSpace hsm hs hE
    IsManifold 𝓘(ℝ, ℝ × E) ∞ ↥{p : ℝ × X |
      (s p.1 p.2 : ((ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') p) = 0} := by
  rw [spaceTimeZeroSetChartedSpace_def]
  exact isManifold_transverseZeroSet
    (E' := (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') _ _ _ _

/-- The inclusion of the zero set in space-time of a smooth family of transverse sections into
`ℝ × X` is a smooth immersion with complement `F'`, for the atlas
`SymplecticGeometry.spaceTimeZeroSetChartedSpace`. -/
theorem isImmersionOfComplement_coe_spaceTimeZeroSet :
    letI := spaceTimeZeroSetChartedSpace hsm hs hE
    Manifold.IsImmersionOfComplement F' 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod J) ∞
      (Subtype.val : ↥{p : ℝ × X |
        (s p.1 p.2 : ((ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') p) = 0} →
          ℝ × X) := by
  rw [spaceTimeZeroSetChartedSpace_def]
  exact isImmersionOfComplement_coe_transverseZeroSet
    (E' := (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') _ _ _ _

/-- The inclusion of the zero set in space-time of a smooth family of transverse sections into
`ℝ × X` is a smooth embedding, for the atlas `SymplecticGeometry.spaceTimeZeroSetChartedSpace`. -/
theorem isSmoothEmbedding_coe_spaceTimeZeroSet :
    letI := spaceTimeZeroSetChartedSpace hsm hs hE
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod J) ∞ (Subtype.val : ↥{p : ℝ × X |
      (s p.1 p.2 : ((ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') p) = 0} →
        ℝ × X) := by
  rw [spaceTimeZeroSetChartedSpace_def]
  exact isSmoothEmbedding_coe_transverseZeroSet
    (E' := (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') _ _ _ _

/-- **The tangent space of the zero set in space-time.** At a point `z = (t, x)` of the zero set
of a smooth family `s` of transverse sections, the range of the differential of the inclusion
into `ℝ × X`, for the atlas `SymplecticGeometry.spaceTimeZeroSetChartedSpace`, is the kernel of
the linearization at `z` of the section `p ↦ s p.1 p.2` of the pull-back of `E'` along the
second projection. -/
theorem range_mfderiv_coe_spaceTimeZeroSet (z : ↥{p : ℝ × X |
      (s p.1 p.2 : ((ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') p) = 0}) :
    letI := spaceTimeZeroSetChartedSpace hsm hs hE
    (mfderiv 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod J) (Subtype.val : ↥{p : ℝ × X |
      (s p.1 p.2 : ((ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') p) = 0} →
        ℝ × X) z).range =
      (sectionLinearization (F := F')
        (E := (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E')
        (𝓘(ℝ, ℝ).prod J) _root_.id (fun p : ℝ × X ↦ s p.1 p.2) z).ker := by
  rw [spaceTimeZeroSetChartedSpace_def]
  exact range_mfderiv_coe_transverseZeroSet
    (E' := (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') _ _ _ _ z

/-- **The time is a submersion on the zero set of a family.** Let `s` be a smooth family of
sections of `E'`, each transverse to the zero section, and let `E` have dimension
`dim V - rank E'`. With the atlas `SymplecticGeometry.spaceTimeZeroSetChartedSpace`, modelled on
`ℝ × E`, the time `(t, x) ↦ t` is a smooth submersion on the zero set `{(t, x) | s t x = 0}`. -/
theorem isSubmersion_fst_comp_coe_transverseZeroSet :
    letI := spaceTimeZeroSetChartedSpace hsm hs hE
    Manifold.IsSubmersion 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) ∞
      fun z : ↥{p : ℝ × X |
        (s p.1 p.2 : ((ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') p) = 0} ↦
        (z : ℝ × X).1 := by
  let _ := spaceTimeZeroSetChartedSpace hsm hs hE
  have := isManifold_spaceTimeZeroSet hsm hs hE
  have hval := (isSmoothEmbedding_coe_spaceTimeZeroSet hsm hs hE).contMDiff
  refine (ContMDiff.isSubmersionOfComplement_of_surjective_mfderiv (contMDiff_fst.comp hval)
    (by simp) fun z (τ : ℝ) ↦ ?_).isSubmersion
  obtain ⟨⟨t, x⟩, hz⟩ := z
  -- Complete `(τ, 0)` to a vector `(τ, v)` of the kernel of the linearization at `(t, x)`.
  obtain ⟨v, hv⟩ := hs t x hz (-sectionLinearization (F := F')
    (E := (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E')
    (𝓘(ℝ, ℝ).prod J) _root_.id (fun p : ℝ × X ↦ s p.1 p.2) (t, x) (τ, 0))
  have hker : sectionLinearization (F := F')
      (E := (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E')
      (𝓘(ℝ, ℝ).prod J) _root_.id (fun p : ℝ × X ↦ s p.1 p.2) (t, x) (τ, v) = 0 := by
    have h := (sectionLinearization (F := F')
      (E := (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E')
      (𝓘(ℝ, ℝ).prod J) _root_.id (fun p : ℝ × X ↦ s p.1 p.2) (t, x)).map_add (τ, 0) (0, v)
    rw [sectionLinearization_pullback_snd_apply_zero_mk hsm, hv, add_neg_cancel] at h
    refine (congrArg _ ?_).trans h
    refine Prod.ext ?_ ?_
    · exact (add_zero τ).symm
    · exact (zero_add v).symm
  obtain ⟨w, hw⟩ := (range_mfderiv_coe_spaceTimeZeroSet hsm hs hE ⟨(t, x), hz⟩).ge
    (LinearMap.mem_ker.2 hker)
  refine ⟨w, ?_⟩
  rw [mfderiv_comp_apply (I' := 𝓘(ℝ, ℝ).prod J) (f := Subtype.val) _ mdifferentiableAt_fst
    ((hval _).mdifferentiableAt (by simp)), mfderiv_fst]
  exact congrArg Prod.fst hw

end SymplecticGeometry

end
