/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.TangentSubbundle
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Subbundle

/-!
# Maps into the tangent bundle of an embedded submanifold

Let `φ : M → N` be a `C^n` smooth embedding over `ℝ` or `ℂ`, with `M` modelled on a
finite-dimensional space, and let `m + 1 ≤ n`. This file shows that a map
`g : X → TangentBundle I M` is `C^m` exactly when `tangentMap I J φ ∘ g` is:

* `Manifold.IsSmoothEmbedding.contMDiffAt_iff_tangentMap_comp`, at a point;
* `Manifold.IsSmoothEmbedding.contMDiff_iff_tangentMap_comp`, everywhere.

These are the tangent-bundle counterparts of Tau Ceti's
`Manifold.IsSmoothEmbedding.contMDiffAt_iff_comp` and
`Manifold.IsSmoothEmbedding.contMDiff_iff_comp`. One direction is Mathlib's
`ContMDiffAt.contMDiffAt_tangentMap`. For the other, the base map of `g` is `C^m` by
`contMDiffAt_iff_comp`; the differential of `φ` along `g` is then a `C^m` map into the pull-back
of `TangentSpace J` by `φ` (`Bundle.Pullback.contMDiffAt_iff`) with values in the images of the
differential, hence a `C^m` map into that subbundle
(`HasLocalContMDiffSubbundleFrames.contMDiffAt_totalSpace_mk`, with Tau Ceti's
`TauCeti.SmoothEmbedding.hasLocalContMDiffSubbundleFrames_tangentRange`). Applying the inverse of
the fibrewise isomorphism `tangentSpaceEquivTangentRange` (`TauCeti.contMDiff_bundle_symm`) gives
back `g`. The smoothness of that isomorphism is proved as in Tau Ceti's private
`TauCeti.SmoothEmbedding.contMDiff_tangentSpaceEquivTangentRange`, which underlies
`TauCeti.SmoothEmbedding.tangentBundleDiffeomorphTangentRange`; that diffeomorphism is not used
directly, because the subbundle structures it is stated for are not exposed outside its file.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 5.
-/

public section

open Bundle TauCeti
open scoped Manifold ContDiff

namespace Manifold.IsSmoothEmbedding

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {E V EX H G HX M N X : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup EX] [NormedSpace 𝕜 EX]
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace HX]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 V G} {IX : ModelWithCorners 𝕜 EX HX}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  [TopologicalSpace X] [ChartedSpace HX X]
  {n m : ℕ∞ω} [IsManifold I 1 M] [IsManifold J 1 N] [IsManifold I (m + 1) M]
  [IsManifold J (m + 1) N]
  {φ : M → N} {g : X → TangentBundle I M}

omit [IsManifold I 1 M] in
/-- Along a map `g` whose composite with `tangentMap I J f` is `C^m` at `x`, the differential of
`f` is a `C^m` map at `x` into the subbundle of the images of the differentials. -/
private theorem contMDiffAt_mk_tangentRange
    (f : TauCeti.SmoothEmbedding I J n M N) (hn : n ≠ 0) (hm : m + 1 ≤ n) {x : X}
    (h : ContMDiffAt IX J.tangent m (tangentMap I J f ∘ g) x) :
    letI : TopologicalSpace
        (TotalSpace (Fin (Module.finrank 𝕜 E) → 𝕜) fun x ↦ f.isImmersion.tangentRange x hn) :=
      subbundleTopology V (E := (f : M → N) *ᵖ (TangentSpace J)) _
    letI : FiberBundle (Fin (Module.finrank 𝕜 E) → 𝕜) fun x ↦ f.isImmersion.tangentRange x hn :=
      (f.hasLocalContMDiffSubbundleFrames_tangentRange hn hm).fiberBundle
    ContMDiffAt IX (I.prod 𝓘(𝕜, Fin (Module.finrank 𝕜 E) → 𝕜)) m
      (fun y ↦ (⟨(g y).proj, ⟨mfderiv I J f (g y).proj (g y).snd, ⟨(g y).snd, rfl⟩⟩⟩ :
        TotalSpace (Fin (Module.finrank 𝕜 E) → 𝕜) fun x ↦ f.isImmersion.tangentRange x hn)) x := by
  have hmn : m ≤ n := (le_add_right le_rfl).trans hm
  let : ContMDiffVectorBundle m V (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  let := Pullback.contMDiffVectorBundle (F := V) (E := TangentSpace J) (f.contMDiff.of_le hmn)
  -- The base map of `g` is `C^m`.
  have hproj : ContMDiffAt IX I m (fun y ↦ (g y).proj) x :=
    ((f.isSmoothEmbedding.of_le hmn).contMDiffAt_iff_comp).2 <|
      ((contMDiffAt_proj (TangentSpace J)).comp x h).congr_of_eventuallyEq <|
        Filter.Eventually.of_forall fun y ↦ (tangentMap_proj (p := g y)).symm
  -- The differential of `f` along `g`, as a map into the pull-back of `TangentSpace J`.
  have hw : ContMDiffAt IX (I.prod 𝓘(𝕜, V)) m
      (fun y ↦ TotalSpace.mk' V (E := (f : M → N) *ᵖ (TangentSpace J)) (g y).proj
        (mfderiv I J f (g y).proj (g y).snd)) x :=
    (Pullback.contMDiffAt_iff f (f.contMDiff.of_le hmn).contMDiffAt).2 ⟨hproj,
      h.congr_of_eventuallyEq <| Filter.Eventually.of_forall fun y ↦
        (Pullback.lift_mk _ _ _).trans <| TotalSpace.ext (tangentMap_proj (p := g y)).symm
          (heq_of_eq (tangentMap_snd (f := (f : M → N)) (X := (g y).snd)).symm)⟩
  exact (f.hasLocalContMDiffSubbundleFrames_tangentRange hn hm).contMDiffAt_totalSpace_mk
    le_rfl hw fun y ↦ ⟨(g y).snd, rfl⟩

/-- For a `C^n` smooth embedding `φ` with finite-dimensional source model and `m + 1 ≤ n`, a map
into the tangent bundle of the source is `C^m` at a point if and only if its composite with the
tangent map of `φ` is. -/
theorem contMDiffAt_iff_tangentMap_comp (hφ : IsSmoothEmbedding I J n φ)
    (hm : m + 1 ≤ n) {x : X} :
    ContMDiffAt IX I.tangent m g x ↔ ContMDiffAt IX J.tangent m (tangentMap I J φ ∘ g) x := by
  refine ⟨fun h ↦ (hφ.contMDiff.contMDiffAt.contMDiffAt_tangentMap hm).comp x h, fun h ↦ ?_⟩
  have hn : n ≠ 0 := by
    rintro rfl
    exact absurd hm (by simp)
  have hmn : m ≤ n := (le_add_right le_rfl).trans hm
  -- The proof uses Tau Ceti's bundled embedding, whose coercion is `φ`.
  obtain ⟨f, rfl⟩ : ∃ f : TauCeti.SmoothEmbedding I J n M N, ⇑f = φ :=
    ⟨_, TauCeti.SmoothEmbedding.coe_ofIsSmoothEmbedding φ hφ⟩
  have hV := f.hasLocalContMDiffSubbundleFrames_tangentRange hn hm
  let : TopologicalSpace
      (TotalSpace (Fin (Module.finrank 𝕜 E) → 𝕜) fun x ↦ f.isImmersion.tangentRange x hn) :=
    subbundleTopology V (E := (f : M → N) *ᵖ (TangentSpace J)) _
  let : FiberBundle (Fin (Module.finrank 𝕜 E) → 𝕜) fun x ↦ f.isImmersion.tangentRange x hn :=
    hV.fiberBundle
  have : VectorBundle 𝕜 (Fin (Module.finrank 𝕜 E) → 𝕜)
      fun x ↦ f.isImmersion.tangentRange x hn :=
    hV.vectorBundle
  let : ContMDiffVectorBundle m V (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  let := Pullback.contMDiffVectorBundle (F := V) (E := TangentSpace J) (f.contMDiff.of_le hmn)
  have : ContMDiffVectorBundle m (Fin (Module.finrank 𝕜 E) → 𝕜)
      (fun x ↦ f.isImmersion.tangentRange x hn) I :=
    hV.contMDiffVectorBundle (𝕜 := 𝕜)
  have : CompleteSpace 𝕜 := by
    let := IsRCLikeNormedField.rclike 𝕜
    infer_instance
  let : ContMDiffVectorBundle m E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  -- The fibrewise isomorphism from `TangentSpace I` onto the subbundle is `C^m`, hence so is its
  -- inverse.
  have hsymm := TauCeti.contMDiff_bundle_symm
    (fun x : M ↦ f.isImmersion.tangentSpaceEquivTangentRange x hn) fun q ↦
      (contMDiffAt_mk_tangentRange f hn hm (g := id)
        ((f.contMDiff.contMDiff_tangentMap hm).contMDiffAt (x := q))).congr_of_eventuallyEq <|
        Filter.Eventually.of_forall fun q ↦ congrArg (TotalSpace.mk' _ q.proj) <|
          Subtype.ext (f.isImmersion.coe_tangentSpaceEquivTangentRange_apply q.proj hn q.snd)
  refine ((hsymm _).comp x (contMDiffAt_mk_tangentRange f hn hm h)).congr_of_eventuallyEq <|
    Filter.Eventually.of_forall fun y ↦ ?_
  exact TotalSpace.ext rfl (heq_of_eq (f.isImmersion.tangentSpaceEquivTangentRange_symm_mfderiv
    _ hn _).symm)

/-- For a `C^n` smooth embedding `φ` with finite-dimensional source model and `m + 1 ≤ n`, a map
into the tangent bundle of the source is `C^m` if and only if its composite with the tangent map
of `φ` is. -/
theorem contMDiff_iff_tangentMap_comp (hφ : IsSmoothEmbedding I J n φ)
    (hm : m + 1 ≤ n) :
    ContMDiff IX I.tangent m g ↔ ContMDiff IX J.tangent m (tangentMap I J φ ∘ g) :=
  forall_congr' fun _ ↦ hφ.contMDiffAt_iff_tangentMap_comp hm

end Manifold.IsSmoothEmbedding

end
