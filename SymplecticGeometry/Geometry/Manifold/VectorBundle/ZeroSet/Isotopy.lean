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
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Comp
import SymplecticGeometry.Geometry.Manifold.Submersion.ParallelTransport.Immersion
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
`t`, through injective immersions
(`TauCeti.IsEhresmannConnection.exists_contMDiff_forall_range_eq_preimage_singleton`); read in
`X`, it is the isotopy (`SymplecticGeometry.exists_contMDiff_forall_range_eq_setOf_eq_zero`).
Each slice read in `X` is again an injective immersion, since its pairing with the time is the
slice in `P` followed by the inclusion of `P`, and a smooth embedding since its source is compact.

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
  have hm : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hE' : finrank ℝ (ℝ × E) + finrank ℝ F' = finrank ℝ (ℝ × V) := by
    rw [finrank_prod, finrank_prod, finrank_self]
    omega
  have hσm' := contMDiff_totalSpace_pullback_snd hσm
  have hσs' := surjective_sectionLinearization_pullback_snd hσm hσs
  -- The zero set `P` in space-time, its atlas, and the time on it.
  set P : Set (ℝ × X) :=
    {p | (σ p.1 p.2 : ((ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') p) = 0}
  let _ : ChartedSpace (ℝ × E) ↥P := transverseZeroSetChartedSpace
    (E' := (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') hm hσm' hσs' hE'
  have : IsManifold 𝓘(ℝ, ℝ × E) ∞ ↥P := isManifold_transverseZeroSet
    (E' := (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') hm hσm' hσs' hE'
  have himm : Manifold.IsImmersionOfComplement F' 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod J) ∞
      (Subtype.val : ↥P → ℝ × X) := isImmersionOfComplement_coe_transverseZeroSet
    (E' := (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod J, ℝ × X; J, X⟯) *ᵖ E') hm hσm' hσs' hE'
  have hval : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod J) ∞
      (Subtype.val : ↥P → ℝ × X) :=
    ⟨himm.isImmersion, Topology.IsEmbedding.subtypeVal⟩
  have hfs : Manifold.IsSubmersion 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) ∞ fun z : ↥P ↦ (z : ℝ × X).1 :=
    isSubmersion_fst_comp_coe_transverseZeroSet hσm hσs hE
  have hfp : IsProperMap fun z : ↥P ↦ (z : ℝ × X).1 :=
    VectorBundle.isProperMap_fst_comp_coe_setOfPred_eq_zero (𝕜 := ℝ) hσm.continuous
  have := hfp.sigmaCompactSpace
  obtain ⟨D, hD⟩ := hfs.exists_isEhresmannConnection (m := ⊤) le_rfl
  -- The zero set at time `0`, and its inclusion `ι` in `P` as the fibre over `0`.
  let _ : ChartedSpace E ↥{x | σ 0 x = 0} := transverseZeroSetChartedSpace hm hs₀m hs₀ hE
  have : IsManifold 𝓘(ℝ, E) ∞ ↥{x | σ 0 x = 0} := isManifold_transverseZeroSet hm hs₀m hs₀ hE
  have hval₀ : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) J ∞ (Subtype.val : ↥{x | σ 0 x = 0} → X) := by
    simpa using (SmoothEmbedding.ofTransverseSection hm hs₀m hs₀ hE).isSmoothEmbedding_toFun
  let ι : ↥{x | σ 0 x = 0} → ↥P := fun x ↦ ⟨(0, x), x.property⟩
  have hι : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) ∞ ι :=
    hval.contMDiff_iff_comp.2 (contMDiff_const.prodMk hval₀.contMDiff)
  have hιi : Manifold.IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) ∞ ι :=
    hι.isImmersion_of_isImmersion_comp (by simp) (g := fun z : ↥P ↦ (z : ℝ × X).2)
      (fun _ ↦ (contMDiff_snd.comp hval.contMDiff).mdifferentiableAt hm) hval₀.isImmersion
  have hιr : range ι = (fun z : ↥P ↦ (z : ℝ × X).1) ⁻¹' {0} := by
    refine (range_subset_iff.2 fun _ ↦ rfl).antisymm fun p hp ↦ ?_
    have hp' : (p : ℝ × X).1 = 0 := hp
    have hx : σ 0 (p : ℝ × X).2 = 0 := by
      have h := p.property
      rw [mem_ofPred_eq, hp'] at h
      exact h
    exact ⟨⟨(p : ℝ × X).2, hx⟩, Subtype.ext (Prod.ext hp'.symm rfl)⟩
  -- Transport along the time axis, read in `X`.
  obtain ⟨Ψ, hΨ, hΨ0, hΨt⟩ := hD.exists_contMDiff_forall_range_eq_preimage_singleton le_top
    (hfs.contMDiff.of_le (by simp)) hfp hιi
    (fun x y h ↦ Subtype.ext (congrArg (fun z : ↥P ↦ (z : ℝ × X).2) h)) hιr
  have hΨ1 (t : ℝ) (x : ↥{x | σ 0 x = 0}) : (Ψ (t, x) : ℝ × X).1 = t :=
    (hΨt t).2.2.subset (mem_range_self x)
  have hslice (t : ℝ) :
      (fun x ↦ (t, (Ψ (t, x) : ℝ × X).2)) = Subtype.val ∘ fun x ↦ Ψ (t, x) :=
    funext fun x ↦ Prod.ext (hΨ1 t x).symm rfl
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) J ∞ fun p ↦ (Ψ p : ℝ × X).2 :=
    contMDiff_snd.comp (hval.contMDiff.comp hΨ)
  refine ⟨fun p ↦ (Ψ p : ℝ × X).2, hΦ, fun x ↦ by simp [hΨ0, ι], fun t ↦ ?_, fun t ↦ ?_⟩
  · have hsl : ContMDiff 𝓘(ℝ, E) J ∞ fun x ↦ (Ψ (t, x) : ℝ × X).2 :=
      hΦ.comp (contMDiff_const.prodMk contMDiff_id)
    have himm : Manifold.IsImmersion 𝓘(ℝ, E) J ∞ fun x ↦ (Ψ (t, x) : ℝ × X).2 :=
      hsl.isImmersion_of_isImmersion_comp (by simp) (g := Prod.mk t)
        (fun _ ↦ mdifferentiableAt_const.prodMk mdifferentiableAt_id) <| by
          rw [show (Prod.mk t ∘ fun x ↦ (Ψ (t, x) : ℝ × X).2) = _ from hslice t]
          exact hval.isImmersion.comp_of_boundaryless (hΨt t).1 (by simp)
    have hinj : Injective fun x ↦ (Ψ (t, x) : ℝ × X).2 := fun x y hxy ↦ by
      have h := congrFun (hslice t) x
      rw [show (Ψ (t, x) : ℝ × X).2 = (Ψ (t, y) : ℝ × X).2 from hxy, congrFun (hslice t) y] at h
      exact (hΨt t).2.1 (Subtype.val_injective h.symm)
    have : CompactSpace ↥{x | σ 0 x = 0} := isCompact_iff_compactSpace.1
      (VectorBundle.isClosed_setOfPred_eq_zero ℝ (b := _root_.id) hs₀m.continuous).isCompact
    exact himm.isSmoothEmbedding_of_isProperMap hinj hsl.continuous.isProperMap
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      have h := (Ψ (t, x)).property
      rw [mem_ofPred_eq, hΨ1] at h
      exact h
    · intro hy
      obtain ⟨x, hx⟩ := (hΨt t).2.2.superset (show ((⟨(t, y), hy⟩ : ↥P) : ℝ × X).1 = t from rfl)
      exact ⟨x, by simp only [hx]⟩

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
