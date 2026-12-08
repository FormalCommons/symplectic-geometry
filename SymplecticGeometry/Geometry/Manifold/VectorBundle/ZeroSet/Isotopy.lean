/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import TauCeti.Geometry.Manifold.SmoothIsotopy.Basic
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.ZeroSet.Embedding

import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Basic
import SymplecticGeometry.Geometry.Manifold.Submersion.ParallelTransport.Smooth
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.TransverseFamily
import SymplecticGeometry.Geometry.Manifold.VectorBundle.TimeExtension
import SymplecticGeometry.Geometry.Manifold.VectorBundle.ZeroSet.SpaceTime
import SymplecticGeometry.Topology.VectorBundle.ZeroSet
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.Basic
import TauCeti.Topology.Maps.Proper.Basic

/-!
# The isotopy of the zero sets of a family of transverse sections

Let `E' → X` be a smooth vector bundle with finite-dimensional fibre over a compact Hausdorff
boundaryless manifold `X` modelled on a finite-dimensional space `V`, and let `s` be a family
of sections over `unitInterval`, jointly smooth as a map `unitInterval × X → TotalSpace F' E'`,
with every `s t` transverse to the zero section. With the atlas
`SymplecticGeometry.transverseZeroSetChartedSpace`, modelled on a space `E` with
`dim E + rank E' = dim V`, the zero sets `{x | s t x = 0}` are then the images of the time slices
of one `TauCeti.SmoothIsotopy` that starts at the inclusion of `{x | s 0 x = 0}`
(`TauCeti.SmoothEmbedding.exists_smoothIsotopy_ofTransverseSection`).

The proof works in space-time. The family is first extended to `ℝ` by Seeley's operator
(`SymplecticGeometry.timeExtendSection`), which keeps it transverse on an open interval around
`[0, 1]` (`SymplecticGeometry.exists_pos_forall_surjective_sectionLinearization`), and is then
run at a time `c t` with `c` smooth, valued in that interval and the identity on `[0, 1]`.
For a family `σ` over `ℝ` that is transverse at every time, the zero set
`P = {(t, x) | σ t x = 0}` of `ℝ × X` is a manifold on which the time `P → ℝ` is a proper
submersion (`ZeroSet/SpaceTime.lean`). Parallel transport along the time axis for an Ehresmann
connection of that submersion carries the fibre over `0` onto the fibre over `t`, smoothly in
`t`; read in `X`, it is the isotopy
(`SymplecticGeometry.exists_contMDiff_forall_range_eq_setOf_eq_zero`). Each slice agrees with a
diffeomorphism of `P` on the fibre over `0`
(`TauCeti.IsEhresmannConnection.exists_diffeomorph_eqOn_parallelTransport`), so it is an
injective immersion, and a smooth embedding since its source is compact.

This is Ehresmann's argument for the local triviality of a proper submersion, run along the time
axis; Giroux uses its conclusion for the zero sets of a homotopy of sections in Remark 3 of
[Giroux2017].

## Main results

* `SymplecticGeometry.exists_contMDiff_forall_range_eq_setOf_eq_zero`: for a family over `ℝ`,
  transverse at every time, a smooth motion of the zero set at time `0` through smooth
  embeddings, whose slice at `t` has image the zero set at time `t`.
* `TauCeti.SmoothEmbedding.exists_smoothIsotopy_ofTransverseSection`: for a family over
  `unitInterval`, a smooth isotopy from the inclusion of the zero set at time `0` whose slices
  have images the zero sets.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Remark 3
* C. Ehresmann, *Les connexions infinitésimales dans un espace fibré différentiable*, Colloque de
  topologie (espaces fibrés), Bruxelles (1950), 29–55.
-/

public section

open Bundle Function Module Set
open scoped ContDiff Manifold

open TauCeti SymplecticGeometry

variable {V G X F' E : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace G]
  {J : ModelWithCorners ℝ V G} [J.Boundaryless]
  [TopologicalSpace X] [ChartedSpace G X] [IsManifold J ∞ X] [CompactSpace X] [T2Space X]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {E' : X → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ x, AddCommGroup (E' x)]
  [∀ x, Module ℝ (E' x)] [∀ x, TopologicalSpace (E' x)] [FiberBundle F' E']
  [VectorBundle ℝ F' E'] [ContMDiffVectorBundle ∞ F' E' J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace SymplecticGeometry

/-- **The zero sets of a transverse family over `ℝ` move by a smooth isotopy.** Let `σ` be a
family of sections of `E'` over `ℝ`, jointly smooth on `ℝ × X`, with each `σ t` transverse to
the zero section, and let `s₀ = σ 0`. For the atlas
`SymplecticGeometry.transverseZeroSetChartedSpace` of the zero set of `s₀`, modelled on `E` with
`dim E + rank E' = dim V`, there is a smooth map `Φ : ℝ × {x | s₀ x = 0} → X` with
`Φ (0, x) = x` whose every slice `Φ (t, ·)` is a smooth embedding with image `{x | σ t x = 0}`.
-/
theorem exists_contMDiff_forall_range_eq_setOf_eq_zero {σ : ℝ → Π x, E' x} {s₀ : Π x, E' x}
    (hσm : ContMDiff (𝓘(ℝ, ℝ).prod J) (J.prod 𝓘(ℝ, F')) ∞
      fun p : ℝ × X ↦ TotalSpace.mk' F' p.2 (σ p.1 p.2))
    (hσs : ∀ t x, σ t x = 0 → Surjective (sectionLinearization (F := F') J _root_.id (σ t) x))
    (hs₀m : ContMDiff J (J.prod 𝓘(ℝ, F')) ∞ fun x ↦ TotalSpace.mk' F' x (s₀ x))
    (hs₀ : ∀ x, s₀ x = 0 → Surjective (sectionLinearization (F := F') J _root_.id s₀ x))
    (h0 : σ 0 = s₀) (hE : finrank ℝ E + finrank ℝ F' = finrank ℝ V) :
    letI := transverseZeroSetChartedSpace (by simp) hs₀m hs₀ hE
    ∃ Φ : ℝ × ↥{x | s₀ x = 0} → X, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) J ∞ Φ ∧
      (∀ x, Φ (0, x) = x) ∧ (∀ t, Manifold.IsSmoothEmbedding 𝓘(ℝ, E) J ∞ fun x ↦ Φ (t, x)) ∧
      ∀ t, range (fun x ↦ Φ (t, x)) = {x | σ t x = 0} := by
  subst h0
  -- The zero set `P` in space-time, and an Ehresmann connection of the time on it.
  have hm : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hE' : finrank ℝ (ℝ × E) + finrank ℝ F' = finrank ℝ (ℝ × V) := by
    rw [finrank_prod, finrank_prod, finrank_self]
    omega
  have hσm' := contMDiff_totalSpace_pullback_snd hσm
  have hσs' := surjective_sectionLinearization_pullback_snd hσm hσs
  let _ : ChartedSpace (ℝ × E) ↥{p : ℝ × X |
      (σ p.1 p.2 : ((ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') p) = 0} :=
    transverseZeroSetChartedSpace
    (E' := (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') hm hσm' hσs' hE'
  have : IsManifold 𝓘(ℝ, ℝ × E) ∞ ↥{p : ℝ × X |
      (σ p.1 p.2 : ((ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') p) = 0} :=
    isManifold_transverseZeroSet
    (E' := (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') hm hσm' hσs' hE'
  have himm : Manifold.IsImmersionOfComplement F' 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod J) ∞
      (Subtype.val : ↥{p : ℝ × X |
      (σ p.1 p.2 : ((ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') p) = 0}
        → ℝ × X) :=
    isImmersionOfComplement_coe_transverseZeroSet
    (E' := (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') hm hσm' hσs' hE'
  have hfs : Manifold.IsSubmersion 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) ∞ fun z : ↥{p : ℝ × X |
      (σ p.1 p.2 : ((ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') p) = 0} ↦
        (z : ℝ × X).1 :=
    isSubmersion_fst_comp_coe_transverseZeroSet hσm hσs hE
  have hfp : IsProperMap fun z : ↥{p : ℝ × X |
      (σ p.1 p.2 : ((ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') p) = 0} ↦
        (z : ℝ × X).1 :=
    VectorBundle.isProperMap_fst_comp_coe_setOfPred_eq_zero (𝕜 := ℝ) hσm.continuous
  have := hfp.sigmaCompactSpace
  obtain ⟨D, hD⟩ := hfs.exists_isEhresmannConnection (m := ⊤) le_rfl
  have hn : (1 : ℕ∞) ≤ ⊤ := le_top
  have hn' : (1 : ℕ∞ω) ≤ ∞ := by simp
  have hf : ContMDiff 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) + 1)
      fun z : ↥{p : ℝ × X |
      (σ p.1 p.2 : ((ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') p) = 0}
        ↦ (z : ℝ × X).1 :=
    hfs.contMDiff.of_le (by simp)
  have hval : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod J) ∞
      (Subtype.val : ↥{p : ℝ × X |
      (σ p.1 p.2 : ((ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') p) = 0}
        → ℝ × X) :=
    ⟨himm.isImmersion, Topology.IsEmbedding.subtypeVal⟩
  -- The zero set at time `0`, and its inclusion `ι` in `P` as the fibre over `0`.
  let _ : ChartedSpace E ↥{x | σ 0 x = 0} := transverseZeroSetChartedSpace hm hs₀m hs₀ hE
  have : IsManifold 𝓘(ℝ, E) ∞ ↥{x | σ 0 x = 0} := isManifold_transverseZeroSet hm hs₀m hs₀ hE
  have hval₀ : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) J ∞ (Subtype.val : ↥{x | σ 0 x = 0} → X) :=
    ⟨(isImmersionOfComplement_coe_transverseZeroSet hm hs₀m hs₀ hE).isImmersion,
      Topology.IsEmbedding.subtypeVal⟩
  let ι : ↥{x | σ 0 x = 0} → ↥{p : ℝ × X |
      (σ p.1 p.2 : ((ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') p) = 0}
        := fun x ↦ ⟨(0, x), x.property⟩
  have hι : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) ∞ ι :=
    hval.contMDiff_iff_comp.2 (contMDiff_const.prodMk hval₀.contMDiff)
  have hιi : Manifold.IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) ∞ ι :=
    hι.isImmersion_of_isImmersion_comp hn' (g := fun z : ↥{p : ℝ × X |
      (σ p.1 p.2 : ((ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') p) = 0}
        ↦ (z : ℝ × X).2)
      (fun _ ↦ (contMDiff_snd.comp hval.contMDiff).mdifferentiableAt hm) hval₀.isImmersion
  have hι0 (x : ↥{x | σ 0 x = 0}) : ι x ∈ (fun z : ↥{p : ℝ × X |
      (σ p.1 p.2 : ((ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') p) = 0}
        ↦ (z : ℝ × X).1) ⁻¹' {0} :=
    mem_preimage.2 (mem_singleton _)
  -- Transport along the time axis.
  let Φ : ℝ × ↥{x | σ 0 x = 0} → X := fun p ↦
    (hD.parallelTransport (fun u ↦ u) 0 p.1 (ι p.2) : ℝ × X).2
  -- Transport from `0` to `t` agrees on the fibre over `0` with a diffeomorphism `Ψ t` of `P`.
  have hΨ (t : ℝ) := hD.exists_diffeomorph_eqOn_parallelTransport hn hf hfp (γ := fun u ↦ u)
    contMDiff_id 0 t
  choose Ψ hΨe hΨi using hΨ
  have hΦΨ (t : ℝ) (x : ↥{x | σ 0 x = 0}) : Φ (t, x) = (Ψ t (ι x) : ℝ × X).2 := by
    simp only [Φ, hΨe t (hι0 x)]
  have hΨt (t : ℝ) (x : ↥{x | σ 0 x = 0}) : (Ψ t (ι x) : ℝ × X).1 = t :=
    (hΨi t).subset (mem_image_of_mem _ (hι0 x))
  have hΦ (t : ℝ) : (fun x ↦ (t, Φ (t, x))) = Subtype.val ∘ Ψ t ∘ ι :=
    funext fun x ↦ Prod.ext (hΨt t x).symm (hΦΨ t x)
  have hΦsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) J ∞ Φ := by
    have h := hD.contMDiffOn_parallelTransport_param_endTime (IN := 𝓘(ℝ, ℝ)) (N := ℝ) hn hf hfp
      isOpen_univ
      (Γ := Prod.snd) (contMDiff_snd (M := ℝ) (N := ℝ)).contMDiffOn 0
    have hg : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ × E)) ∞
        fun q : ℝ × ↥{x | σ 0 x = 0} ↦ (((0 : ℝ), q.1), ι q.2) :=
      (contMDiff_const.prodMk contMDiff_fst).prodMk (hι.comp contMDiff_snd)
    have h2 := h.comp_contMDiff hg fun q ↦ ⟨mem_univ _, rfl⟩
    exact contMDiff_snd.comp (hval.contMDiff.comp h2)
  refine ⟨Φ, hΦsm, fun x ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · simp only [Φ, IsEhresmannConnection.parallelTransport_self]
    rfl
  · have hsl : ContMDiff 𝓘(ℝ, E) J ∞ fun x ↦ Φ (t, x) :=
      hΦsm.comp (contMDiff_const.prodMk contMDiff_id)
    have hΨι : Manifold.IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) ∞ (Ψ t ∘ ι) :=
      (Ψ t).isImmersion_comp hn' hιi
    have hcomp : Manifold.IsImmersion 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod J) ∞ (Subtype.val ∘ Ψ t ∘ ι) :=
      (hval.contMDiff.comp hΨι.contMDiff).isImmersion_of_injective_mfderiv hn' fun x ↦ by
        rw [mfderiv_comp x (hval.contMDiff.mdifferentiableAt hm)
          (hΨι.contMDiff.mdifferentiableAt hm), ContinuousLinearMap.coe_comp]
        exact (hval.isImmersion.mfderiv_injective hm _).comp (hΨι.mfderiv_injective hm x)
    have himm' : Manifold.IsImmersion 𝓘(ℝ, E) J ∞ fun x ↦ Φ (t, x) :=
      hsl.isImmersion_of_isImmersion_comp hn' (g := Prod.mk t)
        (fun _ ↦ mdifferentiableAt_const.prodMk mdifferentiableAt_id) (by
          rw [show (Prod.mk t ∘ fun x ↦ Φ (t, x)) = Subtype.val ∘ Ψ t ∘ ι from hΦ t]
          exact hcomp)
    have hinj : Injective fun x ↦ Φ (t, x) := fun x y hxy ↦ by
      have h := congrFun (hΦ t) x
      rw [show Φ (t, x) = Φ (t, y) from hxy, congrFun (hΦ t) y] at h
      have := (Ψ t).injective (Subtype.val_injective h.symm)
      exact Subtype.val_injective (congrArg (fun z : ↥{p : ℝ × X |
      (σ p.1 p.2 : ((ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') p) = 0}
        ↦ (z : ℝ × X).2) this)
    have : CompactSpace ↥{x | σ 0 x = 0} := isCompact_iff_compactSpace.1
      (VectorBundle.isClosed_setOfPred_eq_zero ℝ (b := _root_.id) hs₀m.continuous).isCompact
    exact himm'.isSmoothEmbedding_of_isProperMap hinj hsl.continuous.isProperMap
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      have h := (Ψ t (ι x)).property
      rw [mem_ofPred_eq, hΨt] at h
      simpa only [mem_ofPred_eq, hΦΨ] using h
    · intro hy
      obtain ⟨p, hp, hpq⟩ := (hΨi t).superset (show (⟨(t, y), hy⟩ : ↥{p : ℝ × X |
      (σ p.1 p.2 : ((ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') p) = 0}
        ) ∈ _ from mem_preimage.2 (mem_singleton t))
      have hp' : (p : ℝ × X).1 = 0 := mem_singleton_iff.1 (mem_preimage.1 hp)
      have hx : σ 0 (p : ℝ × X).2 = 0 := by
        have h := p.property
        rw [mem_ofPred_eq, hp'] at h
        exact h
      refine ⟨⟨(p : ℝ × X).2, hx⟩, ?_⟩
      have hιp : ι ⟨(p : ℝ × X).2, hx⟩ = p := Subtype.ext (Prod.ext hp'.symm rfl)
      simp only [hΦΨ, hιp, hpq]

end SymplecticGeometry

namespace TauCeti.SmoothEmbedding

/-- **The zero sets of a homotopy of transverse sections are isotopic.** Let `s` be a family of
sections of `E'` over `unitInterval`, jointly smooth on `unitInterval × X`, with each `s t`
transverse to the zero section. For the atlas `SymplecticGeometry.transverseZeroSetChartedSpace`
of the zero set of `s 0`, modelled on `E` with `dim E + rank E' = dim V`, there is a smooth
isotopy, starting at the inclusion `TauCeti.SmoothEmbedding.ofTransverseSection` of
`{x | s 0 x = 0}` in `X`, whose slice at each time `t` has image `{x | s t x = 0}`. -/
theorem exists_smoothIsotopy_ofTransverseSection {s : unitInterval → Π x, E' x}
    (hsm : ContMDiff ((𝓡∂ 1).prod J) (J.prod 𝓘(ℝ, F')) ∞
      fun p : unitInterval × X ↦ TotalSpace.mk' F' p.2 (s p.1 p.2))
    (hs : ∀ t x, s t x = 0 → Surjective (sectionLinearization (F := F') J _root_.id (s t) x))
    (hE : finrank ℝ E + finrank ℝ F' = finrank ℝ V) :
    letI := transverseZeroSetChartedSpace (s := s 0) (by simp)
      (hsm.comp (contMDiff_const.prodMk contMDiff_id)) (hs 0) hE
    ∃ (f₁ : C^∞⟮𝓘(ℝ, E), ↥{x | s 0 x = 0}; J, X⟯)
      (Φ : SmoothIsotopy (ofTransverseSection (s := s 0) (by simp)
        (hsm.comp (contMDiff_const.prodMk contMDiff_id)) (hs 0) hE).toContMDiffMap f₁),
      ∀ t, range (Φ.timeSlice t) = {x | s t x = 0} := by
  let _ : ChartedSpace E ↥{x | s 0 x = 0} := transverseZeroSetChartedSpace (s := s 0) (by simp)
    (hsm.comp (contMDiff_const.prodMk contMDiff_id)) (hs 0) hE
  -- Step 1: extend the family to `ℝ`, and run it at a time `c t` where it is transverse.
  set ŝ := timeExtendSection F' s
  have hŝ : ContMDiff (𝓘(ℝ, ℝ).prod J) (J.prod 𝓘(ℝ, F')) ∞
      fun p : ℝ × X ↦ TotalSpace.mk' F' p.2 (ŝ p.1 p.2) := hsm.timeExtendSection
  have hŝI (t : unitInterval) : ŝ t = s t := funext (timeExtendSection_coe s t)
  obtain ⟨δ, hδ, hδs⟩ := exists_pos_forall_surjective_sectionLinearization
    (hŝ.of_le (by simp)) (a := 0) (b := 1) fun t ht x hx ↦ by
      rw [show ŝ t = s ⟨t, ht⟩ from hŝI ⟨t, ht⟩] at hx ⊢
      exact hs _ x hx
  obtain ⟨c, hc, hcI, hcδ, -⟩ := exists_contDiff_eqOn_id_Icc_mem_Ioo zero_le_one hδ
  set σ : ℝ → Π x, E' x := fun t ↦ ŝ (c t)
  have hσm : ContMDiff (𝓘(ℝ, ℝ).prod J) (J.prod 𝓘(ℝ, F')) ∞
      fun p : ℝ × X ↦ TotalSpace.mk' F' p.2 (σ p.1 p.2) :=
    hŝ.comp ((hc.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hσs (t : ℝ) (x : X) (hx : σ t x = 0) :
      Surjective (sectionLinearization (F := F') J _root_.id (σ t) x) :=
    hδs (c t) (hcδ t) x hx
  have hσI (t : unitInterval) : σ t = s t := by
    simp only [σ, hcI ⟨t.property.1, t.property.2⟩, id_eq, hŝI]
  -- Step 2: transport along the time axis of the zero set in space-time.
  obtain ⟨Φ, hΦ, hΦ0, hemb, hrange⟩ := exists_contMDiff_forall_range_eq_setOf_eq_zero (s₀ := s 0)
    hσm hσs (hsm.comp (contMDiff_const.prodMk contMDiff_id)) (hs 0) (hσI 0) hE
  refine ⟨(⟨fun x ↦ Φ (1, x), (hemb 1).contMDiff⟩ : C^∞⟮𝓘(ℝ, E), ↥{x | s 0 x = 0}; J, X⟯),
    ⟨⟨fun p ↦ Φ (p.1, p.2), hΦ.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk
      contMDiff_snd)⟩, fun x ↦ ?_, fun x ↦ ?_, fun t ↦ hemb t⟩, fun t ↦ ?_⟩
  · simp [hΦ0]
  · simp
  · rw [← hσI t, ← hrange t]
    exact congrArg range (funext fun x ↦ SmoothIsotopy.timeSlice_apply _ t x)

end TauCeti.SmoothEmbedding

end
