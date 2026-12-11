/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.LinearAlgebra.Symplectic.Extension
public import TauCeti.Geometry.Symplectic.Lagrangian.Manifold
public import TauCeti.Geometry.Symplectic.Manifold.Flat
public import TauCeti.Geometry.Manifold.VectorBundle.Subbundle
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Subbundle
import SymplecticGeometry.Geometry.Symplectic.Manifold.Flat
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Orthogonal
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Pullback
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Hom
import TauCeti.Geometry.Manifold.Distribution.VectorBundle
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Subbundle
import TauCeti.Geometry.Symplectic.Lagrangian.Presymplectic

/-!
# Smooth frames of the splitting along a submanifold

Let `f : Q → M` be a smooth map with injective derivatives, such as a smooth embedding or an
isotropic immersion, into a manifold with a smooth two-form `σ` and a smooth almost complex
structure `J` compatible with `σ`, and suppose that the pulled-back form `f^* σ` has kernels of
constant dimension `k`. At `q ∈ Q`, write `ω` for the symplectic form `σ_{f q}`,
`g = ω(·, J ·)` for the associated metric, `W = df_q(T_q Q)` for the tangent image and
`K = W ∩ W^ω` for its radical. The linear algebra of
`SymplecticGeometry/LinearAlgebra/Symplectic/Extension.lean` splits `T_{f q} M` into the pieces

* `W` and `J K`, with `W ⊕ J K` symplectic;
* `H = W ∩ K^{⊥g}` (`TauCeti.SymplecticForm.radicalComplement`), with `W = H ⊕ K`;
* `E = (W ⊕ J K)^ω` (`TauCeti.SymplecticForm.normalComplement`), with
  `T_{f q} M = (W ⊕ J K) ⊕ E`.

This file shows that, as `q` varies, each piece is a smooth subbundle of the pull-back
`f *ᵖ TM` over `Q`: it has `C^∞` local frames (`TauCeti.HasLocalContMDiffSubbundleFrames`) of the
expected size. It also shows that the projections along the splittings used by the formula
`TauCeti.SymplecticForm.Compatible.extendAlong_def` for the linear extension are smooth maps of
total spaces. These are the smoothness facts that the extension along a submanifold, in
`Neighborhood/Extension.lean`, is built from.

## Construction

* `W` is the range of the injective derivative of `f`; its frames are
  Tau Ceti's `ContMDiff.hasLocalContMDiffSubbundleFrames_range_mfderiv`.
* `K` is the image under `df` of the kernels of `f^* σ`, the preimages of `W^ω`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.ker_bilinFormAt_mpullback_eq_comap_orthogonal` of Tau
  Ceti), which form a smooth distribution by Tau Ceti's
  `TauCeti.SmoothForm.isContMDiffDistribution_ker_bilinFormAt`. Its image `J K` is the image
  under the smooth bundle map `J`. Images of frames under injective
  bundle maps are frames (`TauCeti.HasLocalContMDiffSubbundleFrames.map`), and so are frames of
  two summands meeting in `0` put together (`TauCeti.HasLocalContMDiffSubbundleFrames.sup_fin`).
* `E` and `K^{⊥g}` are orthogonal complements of smooth subbundles for smooth fields of
  bilinear forms, `σ` and `σ(J ·, ·)`. The kernel of `σ` is `0` in each fibre
  (`TauCeti.SmoothTwoForm.IsNondegenerate.ker_toLinearMap₁₂_flat_eq_bot`), so
  `TauCeti.HasLocalContMDiffSubbundleFrames.orthogonal_of_disjoint_ker` gives frames of `E`
  with no complement needed; `K` and `K^{⊥g}` are complementary, so
  `TauCeti.HasLocalContMDiffSubbundleFrames.orthogonal_of_disjoint` gives frames of `K^{⊥g}`.
  The orthogonal for
  `σ` is the symplectic complement, and that for `σ(J ·, ·)` is the `g`-orthogonal, by
  `TauCeti.SmoothTwoForm.IsNondegenerate.orthogonal_flat` and
  `TauCeti.SmoothTwoForm.Compatible.orthogonal_flatComp`
  (`SymplecticGeometry/Geometry/Symplectic/Manifold/Flat.lean`).
* `H` is the image of `W` under the projection onto `K^{⊥g}` along `K`
  (`TauCeti.SymplecticForm.Compatible.map_projection_orthogonal_eq_radicalComplement`), a smooth
  fibrewise map of constant rank: that projection is smooth by
  `TauCeti.HasLocalContMDiffSubbundleFrames.contMDiff_totalSpace_projection_of_isCompl`, applied
  to the frames of `K^{⊥g}` and `K` above.
* `W^ω` is the orthogonal of `W` for `σ`, so
  `TauCeti.HasLocalContMDiffSubbundleFrames.orthogonal_of_disjoint_ker` applies to it too, with no
  hypothesis on the kernels of `f^* σ`.
* The projections onto the pieces along complementary pieces are smooth by Tau Ceti's
  `TauCeti.HasLocalContMDiffSubbundleFrames.contMDiff_totalSpace_projectionOnto_of_isCompl`.

## Main results

The lemmas whose main hypothesis is the nondegeneracy of `σ` are in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`, and those that need the compatible `J` are in
`TauCeti.SmoothTwoForm.Compatible`. Each takes the map as `f : F` for a type `F` of continuous
maps, with its smoothness `hf` and the injectivity `hinj` of its derivatives.

* `IsNondegenerate.hasLocalContMDiffSubbundleFrames_radical`,
  `IsNondegenerate.hasLocalContMDiffSubbundleFrames_map_radical`: frames of `K` and `J K`.
* `Compatible.hasLocalContMDiffSubbundleFrames_sup_map_radical`: frames of `W ⊕ J K`.
* `Compatible.hasLocalContMDiffSubbundleFrames_radicalComplement`,
  `Compatible.hasLocalContMDiffSubbundleFrames_normalComplement`: frames of `H` and `E`.
* `Compatible.hasLocalContMDiffSubbundleFrames_orthogonal_radical`,
  `Compatible.hasLocalContMDiffSubbundleFrames_map_radical_sup_normalComplement`,
  `Compatible.hasLocalContMDiffSubbundleFrames_sup_normalComplement`: frames of
  `K^{⊥g}`, `J K ⊕ E` and `W ⊕ E`.
* `Compatible.contMDiff_totalSpace_projection_range_mfderiv`,
  `Compatible.contMDiff_totalSpace_projection_map_radical`,
  `Compatible.contMDiff_totalSpace_projection_normalComplement`,
  `Compatible.contMDiff_totalSpace_projection_radical`: the projections onto
  `W` along `J K ⊕ E`, onto `J K` along `W ⊕ E`, onto `E` along `W ⊕ J K`, and onto `K` along
  `K^{⊥g}` are smooth.
* `IsNondegenerate.hasLocalContMDiffSubbundleFrames_orthogonal_range_mfderiv`:
  frames of the symplectic complements `W^ω` of the tangent images, of size `dim M - dim Q`,
  with no hypothesis on the kernels of `f^* σ`.

For an isotropic map (`TauCeti.SmoothTwoForm.IsNondegenerate.IsIsotropicMap`), `K = W`, so the
kernels of `f^* σ` all have dimension `dim Q` and the hypothesis on them can be dropped. The
lemmas of the namespace `TauCeti.SmoothTwoForm.IsNondegenerate.IsIsotropicMap` state this case:

* `IsIsotropicMap.range_mfderiv_inf_orthogonal`, `IsIsotropicMap.finrank_ker_bilinFormAt_mpullback`:
  `W ∩ W^ω = W`, and the kernels of `f^* σ` have dimension `dim Q`.
* `IsIsotropicMap.hasLocalContMDiffSubbundleFrames_map_range_mfderiv`: frames of `J W`.
* `IsIsotropicMap.contMDiff_totalSpace_projection_orthogonal_range_mfderiv`,
  `IsIsotropicMap.contMDiff_totalSpace_projection_normalComplement`: the projections onto `W^ω`
  along `J W`, and onto `E` along `W ⊕ J W`, are smooth. So `J W` is a smooth complement of
  `W^ω` in `f *ᵖ TM`, and `E` one of `W` in `W^ω`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §3.4,
  where these splittings along a submanifold are used in the proofs of the neighbourhood
  theorems.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Lemma 10.32,
  the local frame criterion for subbundles.
-/

public section

open Bundle Module Set
open scoped Manifold ContDiff Bundle

namespace TauCeti.SmoothTwoForm

variable {E E' H H' M Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Q] [ChartedSpace H' Q]
  [IsManifold J ∞ Q] {F : Type*} [FunLike F Q M] [ContinuousMapClass F Q M]
  {σ : SmoothTwoForm I M} {Jc : SmoothAlmostComplexStructure I M} {k : ℕ} {f : F}

namespace IsNondegenerate

omit [FiniteDimensional ℝ E] in
/-- **Frames of the radical.** If the kernels of `f^* σ` all have dimension `k`, the radicals
`W ∩ W^ω` of the tangent images `W = df_q(T_q Q)`, for `ω = σ_{f q}`, have `C^∞` local frames of
size `k` in the pull-back `f *ᵖ TM`. -/
theorem hasLocalContMDiffSubbundleFrames_radical (hω : σ.IsNondegenerate)
    (hf : ContMDiff J I ∞ f) (hinj : ∀ q, Function.Injective (mfderiv J I f q))
    (hk : ∀ q, finrank ℝ (LinearMap.ker ((SmoothForm.mpullback f hf σ).bilinFormAt q)) =
      k) :
    HasLocalContMDiffSubbundleFrames J ∞ E (Fin k) (E := (f : Q → M) *ᵖ (TangentSpace I))
      fun q ↦ (mfderiv J I f q).range ⊓
        (hω.symplecticFormAt (f q)).orthogonal (mfderiv J I f q).range := by
  have h := ((SmoothForm.mpullback f hf σ).isContMDiffDistribution_ker_bilinFormAt
    (n := ∞) hk).hasLocalContMDiffSubbundleFrames.map (E₂ := (f : Q → M) *ᵖ (TangentSpace I))
    (P := fun q ↦ (mfderiv J I f q : TangentSpace J q →ₗ[ℝ] TangentSpace I (f q)))
    (Bundle.Pullback.contMDiff_totalSpace_mfderiv f hf) fun q ↦ by
      have h : LinearMap.ker (mfderiv J I f q : TangentSpace J q →ₗ[ℝ] TangentSpace I (f q)) = ⊥ :=
        LinearMap.ker_eq_bot.mpr (hinj q)
      exact h ▸ disjoint_bot_right
  convert h using 1
  refine funext fun q ↦ ?_
  -- `df` maps the kernel of `f^* σ`, the preimage of `W^ω`, onto `W ∩ W^ω`.
  rw [hω.ker_bilinFormAt_mpullback_eq_comap_orthogonal hf]
  exact (Submodule.map_comap_eq _ _).symm

omit [FiniteDimensional ℝ E] in
/-- **Frames of the image of the radical under `J`.** If the kernels of `f^* σ` all have
dimension `k`, the images `J (W ∩ W^ω)` of the radicals of the tangent images have `C^∞` local
frames of size `k` in the pull-back `f *ᵖ TM`. -/
theorem hasLocalContMDiffSubbundleFrames_map_radical (hω : σ.IsNondegenerate)
    (hf : ContMDiff J I ∞ f) (hinj : ∀ q, Function.Injective (mfderiv J I f q))
    (hk : ∀ q, finrank ℝ (LinearMap.ker ((SmoothForm.mpullback f hf σ).bilinFormAt q)) =
      k) :
    HasLocalContMDiffSubbundleFrames J ∞ E (Fin k) (E := (f : Q → M) *ᵖ (TangentSpace I))
      fun q ↦ ((mfderiv J I f q).range ⊓
        (hω.symplecticFormAt (f q)).orthogonal (mfderiv J I f q).range).map
          (Jc.almostComplexStructureAt (f q)).toLinearMap := by
  -- Applying `J` is a smooth map of the total space of the pull-back.
  have hJ : ContMDiff (J.prod 𝓘(ℝ, E)) (J.prod 𝓘(ℝ, E)) ∞
      (fun p : TotalSpace E ((f : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨p.proj, (Jc.almostComplexStructureAt (f p.proj)).toLinearMap p.snd⟩ :
          TotalSpace E ((f : Q → M) *ᵖ (TangentSpace I)))) := by
    simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
      ContinuousLinearMap.coe_coe]
    exact Bundle.Pullback.contMDiff_fiberwise (fun x v ↦ Jc x v)
      Jc.toEndomorphism.contMDiff_totalSpace_apply
      f hf
  refine (hω.hasLocalContMDiffSubbundleFrames_radical hf hinj hk).map
    (E := (f : Q → M) *ᵖ (TangentSpace I)) (E₂ := (f : Q → M) *ᵖ (TangentSpace I))
    (P := fun q ↦ (Jc.almostComplexStructureAt (f q)).toLinearMap) hJ fun q ↦ ?_
  have h : LinearMap.ker (Jc.almostComplexStructureAt (f q)).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr (Jc.almostComplexStructureAt (f q)).injective
  exact h ▸ disjoint_bot_right

/-- **Frames of the symplectic complements of the tangent images.** For a smooth map
`f : Q → M` with injective derivatives and a nondegenerate two-form `σ` on `M`, the
symplectic complements `W^ω` of the tangent images `W = df_q(T_q Q)`, for `ω = σ_{f q}`, have
`C^∞` local frames of size `dim M - dim Q` in the pull-back `f *ᵖ TM`. The map need not be
isotropic, so `W` may meet `W^ω`. -/
theorem hasLocalContMDiffSubbundleFrames_orthogonal_range_mfderiv (hσ : σ.IsNondegenerate)
    (hf : ContMDiff J I ∞ f) (hinj : ∀ q, Function.Injective (mfderiv J I f q)) :
    HasLocalContMDiffSubbundleFrames (E := (f : Q → M) *ᵖ (TangentSpace I)) J ∞ E
      (Fin (finrank ℝ E - finrank ℝ E'))
      fun q ↦ (hσ.symplecticFormAt (f q)).orthogonal (mfderiv J I f q).range := by
  have : ContMDiffVectorBundle ∞ E ((f : Q → M) *ᵖ (TangentSpace I)) J :=
    Bundle.Pullback.contMDiffVectorBundle (E := TangentSpace I) hf
  have h := (hf.hasLocalContMDiffSubbundleFrames_range_mfderiv (m := ∞) (by simp) hinj)
    |>.orthogonal_of_disjoint_ker (E := (f : Q → M) *ᵖ (TangentSpace I))
      (β := fun q ↦ σ.flat (f q)) (SmoothTwoForm.contMDiff_flat_pullback σ f hf)
      fun q ↦ eq_bot_iff.mpr (inf_le_right.trans (hσ.ker_toLinearMap₁₂_flat_eq_bot (f q)).le)
  -- As in `TauCeti.SmoothTwoForm.Compatible.hasLocalContMDiffSubbundleFrames_normalComplement`,
  -- the family is rewritten as that of `h`.
  have hfun : (fun q ↦ (hσ.symplecticFormAt (f q)).orthogonal (mfderiv J I f q).range) =
      fun q ↦ LinearMap.BilinForm.orthogonal (σ.flat (f q)).toLinearMap₁₂
        (mfderiv J I f q).range :=
    funext fun q ↦ (hσ.orthogonal_flat (f q) _).symm
  rw [hfun]
  exact h

end IsNondegenerate

namespace Compatible

omit [FiniteDimensional ℝ E] in
/-- **Frames of `W ⊕ J K`.** If the kernels of `f^* σ` all have dimension `k`, the sums
`W ⊕ J K` of the tangent images `W` and the images under `J` of their radicals `K` have `C^∞`
local frames of size `dim Q + k` in the pull-back `f *ᵖ TM`. -/
theorem hasLocalContMDiffSubbundleFrames_sup_map_radical (hc : σ.Compatible Jc)
    (hf : ContMDiff J I ∞ f) (hinj : ∀ q, Function.Injective (mfderiv J I f q))
    (hk : ∀ q, finrank ℝ (LinearMap.ker ((SmoothForm.mpullback f hf σ).bilinFormAt q)) =
      k) :
    HasLocalContMDiffSubbundleFrames J ∞ E (Fin (finrank ℝ E' + k))
      (E := (f : Q → M) *ᵖ (TangentSpace I))
      fun q ↦ (mfderiv J I f q).range ⊔ ((mfderiv J I f q).range ⊓
        (hc.isNondegenerate.symplecticFormAt (f q)).orthogonal (mfderiv J I f q).range).map
          (Jc.almostComplexStructureAt (f q)).toLinearMap :=
  (hf.hasLocalContMDiffSubbundleFrames_range_mfderiv (m := ∞) (by simp) hinj).sup_fin
    (hc.isNondegenerate.hasLocalContMDiffSubbundleFrames_map_radical hf hinj hk) fun q ↦
      (hc.compatibleAt (f q)).disjoint_map

/-- **Frames of the normal complement.** If the kernels of `f^* σ` all have dimension `k`, the
normal complements `E = (W ⊕ J K)^ω` of the tangent images `W`, for `ω = σ_{f q}`, have `C^∞`
local frames of size `dim M - (dim Q + k)` in the pull-back `f *ᵖ TM`. -/
theorem hasLocalContMDiffSubbundleFrames_normalComplement (hc : σ.Compatible Jc)
    (hf : ContMDiff J I ∞ f) (hinj : ∀ q, Function.Injective (mfderiv J I f q))
    (hk : ∀ q, finrank ℝ (LinearMap.ker ((SmoothForm.mpullback f hf σ).bilinFormAt q)) =
      k) :
    HasLocalContMDiffSubbundleFrames J ∞ E (Fin (finrank ℝ E - (finrank ℝ E' + k)))
      (E := (f : Q → M) *ᵖ (TangentSpace I))
      fun q ↦ (hc.isNondegenerate.symplecticFormAt (f q)).normalComplement
        (Jc.almostComplexStructureAt (f q)) (mfderiv J I f q).range := by
  have : ContMDiffVectorBundle ∞ E ((f : Q → M) *ᵖ (TangentSpace I)) J :=
    Bundle.Pullback.contMDiffVectorBundle (E := TangentSpace I) hf
  have h := (hc.hasLocalContMDiffSubbundleFrames_sup_map_radical hf hinj hk)
    |>.orthogonal_of_disjoint_ker
    (E := (f : Q → M) *ᵖ (TangentSpace I)) (β := fun q ↦ σ.flat (f q))
    (SmoothTwoForm.contMDiff_flat_pullback σ f hf) fun q ↦
      eq_bot_iff.mpr (inf_le_right.trans (hc.isNondegenerate.ker_toLinearMap₁₂_flat_eq_bot _).le)
  -- The fibres of the pull-back are the tangent spaces of `M` under another name, so the
  -- family is rewritten as the family of `h` before it is closed by `h`.
  have hfun : (fun q ↦ (hc.isNondegenerate.symplecticFormAt (f q)).normalComplement
      (Jc.almostComplexStructureAt (f q)) (mfderiv J I f q).range) = fun q ↦
      LinearMap.BilinForm.orthogonal (σ.flat (f q)).toLinearMap₁₂
        ((mfderiv J I f q).range ⊔ ((mfderiv J I f q).range ⊓
          (hc.isNondegenerate.symplecticFormAt (f q)).orthogonal (mfderiv J I f q).range).map
            (Jc.almostComplexStructureAt (f q)).toLinearMap) := funext fun q ↦ by
    rw [SymplecticForm.normalComplement_def, hc.isNondegenerate.orthogonal_flat]
  rw [hfun]
  exact h

/-- **Frames of the metric complement of the radical.** If the kernels of `f^* σ` all have
dimension `k`, the orthogonal complements `K^{⊥g}` of the radicals `K` of the tangent images,
for the metrics `g = σ(·, J ·)`, have `C^∞` local frames of size `dim M - k` in the pull-back
`f *ᵖ TM`. -/
theorem hasLocalContMDiffSubbundleFrames_orthogonal_radical (hc : σ.Compatible Jc)
    (hf : ContMDiff J I ∞ f) (hinj : ∀ q, Function.Injective (mfderiv J I f q))
    (hk : ∀ q, finrank ℝ (LinearMap.ker ((SmoothForm.mpullback f hf σ).bilinFormAt q)) =
      k) :
    HasLocalContMDiffSubbundleFrames J ∞ E (Fin (finrank ℝ E - k))
      (E := (f : Q → M) *ᵖ (TangentSpace I))
      fun q ↦ ((hc.isNondegenerate.symplecticFormAt (f q)).associatedBilinForm
        (Jc.almostComplexStructureAt (f q))).orthogonal ((mfderiv J I f q).range ⊓
          (hc.isNondegenerate.symplecticFormAt (f q)).orthogonal (mfderiv J I f q).range) := by
  have : ContMDiffVectorBundle ∞ E ((f : Q → M) *ᵖ (TangentSpace I)) J :=
    Bundle.Pullback.contMDiffVectorBundle (E := TangentSpace I) hf
  have h := (hc.isNondegenerate.hasLocalContMDiffSubbundleFrames_radical hf hinj hk)
    |>.orthogonal_of_disjoint
      (E := (f : Q → M) *ᵖ (TangentSpace I)) (β := fun q ↦ σ.flatComp Jc.toEndomorphism (f q))
      (SmoothTwoForm.contMDiff_flatComp_pullback σ Jc.toEndomorphism f
        hf) fun q ↦ by
        have h := (hc.compatibleAt (f q)).isCompl_orthogonal_associatedBilinForm
          ((mfderiv J I f q).range ⊓
            (hc.isNondegenerate.symplecticFormAt (f q)).orthogonal (mfderiv J I f q).range)
        rw [← hc.orthogonal_flatComp] at h
        exact h.disjoint
  -- As for `hasLocalContMDiffSubbundleFrames_normalComplement`, the family is rewritten as that
  -- of `h`.
  have hfun : (fun q ↦ ((hc.isNondegenerate.symplecticFormAt (f q)).associatedBilinForm
      (Jc.almostComplexStructureAt (f q))).orthogonal ((mfderiv J I f q).range ⊓
        (hc.isNondegenerate.symplecticFormAt (f q)).orthogonal (mfderiv J I f q).range)) =
      fun q ↦ LinearMap.BilinForm.orthogonal (σ.flatComp Jc.toEndomorphism (f q)).toLinearMap₁₂
        ((mfderiv J I f q).range ⊓
          (hc.isNondegenerate.symplecticFormAt (f q)).orthogonal (mfderiv J I f q).range) :=
    funext fun q ↦ (hc.orthogonal_flatComp _ _).symm
  rw [hfun]
  exact h

/-- **Frames of the radical complement.** If the kernels of `f^* σ` all have dimension `k`, the
radical complements `H = W ∩ K^{⊥g}` of the tangent images `W`, for `ω = σ_{f q}` and
`g = ω(·, J ·)`, have `C^∞` local frames of size `dim Q - k` in the pull-back `f *ᵖ TM`. -/
theorem hasLocalContMDiffSubbundleFrames_radicalComplement (hc : σ.Compatible Jc)
    (hf : ContMDiff J I ∞ f) (hinj : ∀ q, Function.Injective (mfderiv J I f q))
    (hk : ∀ q, finrank ℝ (LinearMap.ker ((SmoothForm.mpullback f hf σ).bilinFormAt q)) =
      k) :
    HasLocalContMDiffSubbundleFrames J ∞ E (Fin (finrank ℝ E' - k))
      (E := (f : Q → M) *ᵖ (TangentSpace I))
      fun q ↦ (hc.isNondegenerate.symplecticFormAt (f q)).radicalComplement
        (Jc.almostComplexStructureAt (f q)) (mfderiv J I f q).range := by
  have : ContMDiffVectorBundle ∞ E ((f : Q → M) *ᵖ (TangentSpace I)) J :=
    Bundle.Pullback.contMDiffVectorBundle (E := TangentSpace I) hf
  -- The radical `K` and its orthogonal `S = K^{⊥g}` for the metric `g = σ(·, J ·)`.
  let K : Π q, Submodule ℝ (TangentSpace I (f q)) := fun q ↦ (mfderiv J I f q).range ⊓
    (hc.isNondegenerate.symplecticFormAt (f q)).orthogonal (mfderiv J I f q).range
  let S : Π q, Submodule ℝ (TangentSpace I (f q)) := fun q ↦
    ((hc.isNondegenerate.symplecticFormAt (f q)).associatedBilinForm
      (Jc.almostComplexStructureAt (f q))).orthogonal (K q)
  have hKS (q : Q) : IsCompl (K q) (S q) :=
    (hc.compatibleAt (f q)).isCompl_orthogonal_associatedBilinForm (K q)
  -- The projection onto `S` along `K` is smooth, as both are smooth subbundles.
  have hQ := (hc.hasLocalContMDiffSubbundleFrames_orthogonal_radical hf hinj hk)
    |>.contMDiff_totalSpace_projection_of_isCompl
      (hc.isNondegenerate.hasLocalContMDiffSubbundleFrames_radical hf hinj hk) fun q ↦
        (hKS q).symm
  refine hasLocalContMDiffSubbundleFrames_of_contMDiff_totalSpace_range
    (E₂ := (f : Q → M) *ᵖ (TangentSpace I))
    (fun q ↦ (S q).projection (K q) (hKS q).symm ∘ₗ
      (mfderiv J I f q : TangentSpace J q →ₗ[ℝ] TangentSpace I (f q)))
    (hQ.comp (Pullback.contMDiff_totalSpace_mfderiv f hf)) (fun q ↦ ?_) fun q ↦ ?_
  · -- The ranges are stated as subspaces of the tangent spaces of `M`, of which the fibres of
    -- the pull-back are another name.
    have h : LinearMap.range ((S q).projection (K q) (hKS q).symm ∘ₗ
        (mfderiv J I f q : TangentSpace J q →ₗ[ℝ] TangentSpace I (f q))) =
        (hc.isNondegenerate.symplecticFormAt (f q)).radicalComplement
          (Jc.almostComplexStructureAt (f q)) (mfderiv J I f q).range := by
      rw [LinearMap.range_comp,
        (hc.compatibleAt (f q)).map_projection_orthogonal_eq_radicalComplement]
    exact h
  · -- `W = H ⊕ K`, with `dim W = dim Q` and `dim K = k`.
    have hW : finrank ℝ (mfderiv J I f q).range = finrank ℝ E' := by
      have h := (hf.hasLocalContMDiffSubbundleFrames_range_mfderiv (m := ∞)
        (by simp) hinj).hasLocalSubbundleFrames.finrank_eq q
      rw [Fintype.card_fin] at h
      exact h
    have hK : finrank ℝ (K q) = k := by
      have h := (hc.isNondegenerate.hasLocalContMDiffSubbundleFrames_radical hf hinj hk)
        |>.hasLocalSubbundleFrames.finrank_eq q
      rw [Fintype.card_fin] at h
      exact h
    have h := Submodule.finrank_sup_add_finrank_inf_eq
      ((hc.isNondegenerate.symplecticFormAt (f q)).radicalComplement
        (Jc.almostComplexStructureAt (f q)) (mfderiv J I f q).range) (K q)
    rw [(hc.compatibleAt (f q)).radicalComplement_sup_inf,
      (hc.compatibleAt (f q)).disjoint_radicalComplement_inf.eq_bot, finrank_bot] at h
    have h' : finrank ℝ ((hc.isNondegenerate.symplecticFormAt (f q)).radicalComplement
        (Jc.almostComplexStructureAt (f q)) (mfderiv J I f q).range) = finrank ℝ E' - k := by
      omega
    exact h'

/-- **Frames of `J K ⊕ E`.** If the kernels of `f^* σ` all have dimension `k`, the sums of the
images `J K` of the radicals of the tangent images and of the normal complements `E` have `C^∞`
local frames of size `k + (dim M - (dim Q + k))` in the pull-back `f *ᵖ TM`. -/
theorem hasLocalContMDiffSubbundleFrames_map_radical_sup_normalComplement (hc : σ.Compatible Jc)
    (hf : ContMDiff J I ∞ f) (hinj : ∀ q, Function.Injective (mfderiv J I f q))
    (hk : ∀ q, finrank ℝ (LinearMap.ker ((SmoothForm.mpullback f hf σ).bilinFormAt q)) =
      k) :
    HasLocalContMDiffSubbundleFrames J ∞ E (Fin (k + (finrank ℝ E - (finrank ℝ E' + k))))
      (E := (f : Q → M) *ᵖ (TangentSpace I))
      fun q ↦ ((mfderiv J I f q).range ⊓
        (hc.isNondegenerate.symplecticFormAt (f q)).orthogonal (mfderiv J I f q).range).map
          (Jc.almostComplexStructureAt (f q)).toLinearMap ⊔
        (hc.isNondegenerate.symplecticFormAt (f q)).normalComplement
          (Jc.almostComplexStructureAt (f q)) (mfderiv J I f q).range :=
  (hc.isNondegenerate.hasLocalContMDiffSubbundleFrames_map_radical hf hinj hk).sup_fin
    (hc.hasLocalContMDiffSubbundleFrames_normalComplement hf hinj hk) fun q ↦
      (hc.compatibleAt (f q)).isCompl_sup_map_normalComplement.disjoint.mono_left le_sup_right

/-- **Frames of `W ⊕ E`.** If the kernels of `f^* σ` all have dimension `k`, the sums of the
tangent images `W` and of their normal complements `E` have `C^∞` local frames of size
`dim Q + (dim M - (dim Q + k))` in the pull-back `f *ᵖ TM`. -/
theorem hasLocalContMDiffSubbundleFrames_sup_normalComplement (hc : σ.Compatible Jc)
    (hf : ContMDiff J I ∞ f) (hinj : ∀ q, Function.Injective (mfderiv J I f q))
    (hk : ∀ q, finrank ℝ (LinearMap.ker ((SmoothForm.mpullback f hf σ).bilinFormAt q)) =
      k) :
    HasLocalContMDiffSubbundleFrames J ∞ E (Fin (finrank ℝ E' + (finrank ℝ E - (finrank ℝ E' + k))))
      (E := (f : Q → M) *ᵖ (TangentSpace I))
      fun q ↦ (mfderiv J I f q).range ⊔
        (hc.isNondegenerate.symplecticFormAt (f q)).normalComplement
          (Jc.almostComplexStructureAt (f q)) (mfderiv J I f q).range :=
  (hf.hasLocalContMDiffSubbundleFrames_range_mfderiv (m := ∞) (by simp) hinj).sup_fin
    (hc.hasLocalContMDiffSubbundleFrames_normalComplement hf hinj hk) fun q ↦
      (hc.compatibleAt (f q)).isCompl_sup_map_normalComplement.disjoint.mono_left le_sup_left

/-- **The projection onto the tangent image along `J K ⊕ E` is smooth.** If the kernels of
`f^* σ` all have dimension `k`, the projection of the pull-back `f *ᵖ TM` onto the tangent
images `W` along `J K ⊕ E` is a smooth map from the total space of `f *ᵖ TM` to itself. -/
theorem contMDiff_totalSpace_projection_range_mfderiv (hc : σ.Compatible Jc)
    (hf : ContMDiff J I ∞ f) (hinj : ∀ q, Function.Injective (mfderiv J I f q))
    (hk : ∀ q, finrank ℝ (LinearMap.ker ((SmoothForm.mpullback f hf σ).bilinFormAt q)) =
      k) :
    ContMDiff (J.prod 𝓘(ℝ, E)) (J.prod 𝓘(ℝ, E)) ∞
      (fun w : TotalSpace E ((f : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨w.proj, (mfderiv J I f w.proj).range.projection _
          (hc.compatibleAt (f w.proj)).isCompl_map_sup_normalComplement w.snd⟩ :
          TotalSpace E ((f : Q → M) *ᵖ (TangentSpace I)))) := by
  have : ContMDiffVectorBundle ∞ E ((f : Q → M) *ᵖ (TangentSpace I)) J :=
    Bundle.Pullback.contMDiffVectorBundle (E := TangentSpace I) hf
  exact (hf.hasLocalContMDiffSubbundleFrames_range_mfderiv (m := ∞) (by simp) hinj)
    |>.contMDiff_totalSpace_projection_of_isCompl
      (hc.hasLocalContMDiffSubbundleFrames_map_radical_sup_normalComplement hf hinj hk) fun q ↦
        (hc.compatibleAt (f q)).isCompl_map_sup_normalComplement

/-- **The projection onto `J K` along `W ⊕ E` is smooth.** If the kernels of `f^* σ` all have
dimension `k`, the projection of the pull-back `f *ᵖ TM` onto the images `J K` of the radicals
of the tangent images `W`, along `W ⊕ E`, is a smooth map from the total space of `f *ᵖ TM` to
itself. -/
theorem contMDiff_totalSpace_projection_map_radical (hc : σ.Compatible Jc)
    (hf : ContMDiff J I ∞ f) (hinj : ∀ q, Function.Injective (mfderiv J I f q))
    (hk : ∀ q, finrank ℝ (LinearMap.ker ((SmoothForm.mpullback f hf σ).bilinFormAt q)) =
      k) :
    ContMDiff (J.prod 𝓘(ℝ, E)) (J.prod 𝓘(ℝ, E)) ∞
      (fun w : TotalSpace E ((f : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨w.proj, (((mfderiv J I f w.proj).range ⊓
          (hc.isNondegenerate.symplecticFormAt (f w.proj)).orthogonal
            (mfderiv J I f w.proj).range).map
              (Jc.almostComplexStructureAt (f w.proj)).toLinearMap).projection _
          (hc.compatibleAt (f w.proj)).isCompl_map_self_sup_normalComplement w.snd⟩ :
          TotalSpace E ((f : Q → M) *ᵖ (TangentSpace I)))) := by
  have : ContMDiffVectorBundle ∞ E ((f : Q → M) *ᵖ (TangentSpace I)) J :=
    Bundle.Pullback.contMDiffVectorBundle (E := TangentSpace I) hf
  exact (hc.isNondegenerate.hasLocalContMDiffSubbundleFrames_map_radical hf hinj hk)
    |>.contMDiff_totalSpace_projection_of_isCompl
      (hc.hasLocalContMDiffSubbundleFrames_sup_normalComplement hf hinj hk) fun q ↦
        (hc.compatibleAt (f q)).isCompl_map_self_sup_normalComplement

/-- **The projection onto the normal complement along `W ⊕ J K` is smooth.** If the kernels of
`f^* σ` all have dimension `k`, the projection of the pull-back `f *ᵖ TM` onto the normal
complements `E` of the tangent images `W`, along `W ⊕ J K`, is a smooth map from the total
space of `f *ᵖ TM` to itself. -/
theorem contMDiff_totalSpace_projection_normalComplement (hc : σ.Compatible Jc)
    (hf : ContMDiff J I ∞ f) (hinj : ∀ q, Function.Injective (mfderiv J I f q))
    (hk : ∀ q, finrank ℝ (LinearMap.ker ((SmoothForm.mpullback f hf σ).bilinFormAt q)) =
      k) :
    ContMDiff (J.prod 𝓘(ℝ, E)) (J.prod 𝓘(ℝ, E)) ∞
      (fun w : TotalSpace E ((f : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨w.proj, ((hc.isNondegenerate.symplecticFormAt (f w.proj)).normalComplement
          (Jc.almostComplexStructureAt (f w.proj)) (mfderiv J I f w.proj).range).projection _
          (hc.compatibleAt (f w.proj)).isCompl_sup_map_normalComplement.symm w.snd⟩ :
          TotalSpace E ((f : Q → M) *ᵖ (TangentSpace I)))) := by
  have : ContMDiffVectorBundle ∞ E ((f : Q → M) *ᵖ (TangentSpace I)) J :=
    Bundle.Pullback.contMDiffVectorBundle (E := TangentSpace I) hf
  exact (hc.hasLocalContMDiffSubbundleFrames_normalComplement hf hinj hk)
    |>.contMDiff_totalSpace_projection_of_isCompl
      (hc.hasLocalContMDiffSubbundleFrames_sup_map_radical hf hinj hk) fun q ↦
        (hc.compatibleAt (f q)).isCompl_sup_map_normalComplement.symm

/-- **The metric projection onto the radical is smooth.** If the kernels of `f^* σ` all have
dimension `k`, the projection of the pull-back `f *ᵖ TM` onto the radicals `K` of the tangent
images along their orthogonal complements `K^{⊥g}`, for the metrics `g = σ(·, J ·)`, is a smooth
map from the total space of `f *ᵖ TM` to itself. -/
theorem contMDiff_totalSpace_projection_radical (hc : σ.Compatible Jc)
    (hf : ContMDiff J I ∞ f) (hinj : ∀ q, Function.Injective (mfderiv J I f q))
    (hk : ∀ q, finrank ℝ (LinearMap.ker ((SmoothForm.mpullback f hf σ).bilinFormAt q)) =
      k) :
    ContMDiff (J.prod 𝓘(ℝ, E)) (J.prod 𝓘(ℝ, E)) ∞
      (fun w : TotalSpace E ((f : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨w.proj, ((mfderiv J I f w.proj).range ⊓
          (hc.isNondegenerate.symplecticFormAt (f w.proj)).orthogonal
            (mfderiv J I f w.proj).range).projection _
          ((hc.compatibleAt (f w.proj)).isCompl_orthogonal_associatedBilinForm _) w.snd⟩ :
          TotalSpace E ((f : Q → M) *ᵖ (TangentSpace I)))) := by
  have : ContMDiffVectorBundle ∞ E ((f : Q → M) *ᵖ (TangentSpace I)) J :=
    Bundle.Pullback.contMDiffVectorBundle (E := TangentSpace I) hf
  exact (hc.isNondegenerate.hasLocalContMDiffSubbundleFrames_radical hf hinj hk)
    |>.contMDiff_totalSpace_projection_of_isCompl
      (hc.hasLocalContMDiffSubbundleFrames_orthogonal_radical hf hinj hk) fun q ↦
        (hc.compatibleAt (f q)).isCompl_orthogonal_associatedBilinForm _

end Compatible

namespace IsNondegenerate.IsIsotropicMap

variable {hσ : σ.IsNondegenerate}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold J ∞ Q]
  [ContinuousMapClass F Q M] in
/-- The tangent images `W = df_q(T_q Q)` of an isotropic map are their own radicals:
`W ∩ W^ω = W` for `ω = σ_{f q}`. -/
theorem range_mfderiv_inf_orthogonal (h : hσ.IsIsotropicMap J f) (q : Q) :
    (mfderiv J I f q).range ⊓ (hσ.symplecticFormAt (f q)).orthogonal (mfderiv J I f q).range =
      (mfderiv J I f q).range :=
  inf_eq_left.2 (SymplecticForm.isIsotropic_iff_le.1 (isIsotropicMap_iff_forall.1 h q))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [ContinuousMapClass F Q M] in
/-- The pulled-back form `f^* σ` of a smooth isotropic map vanishes, so its kernels are the
whole tangent spaces of `Q`, of dimension `dim Q`. -/
theorem finrank_ker_bilinFormAt_mpullback (h : hσ.IsIsotropicMap J f) (hf : ContMDiff J I ∞ f)
    (q : Q) :
    finrank ℝ (LinearMap.ker ((SmoothForm.mpullback f hf σ).bilinFormAt q)) = finrank ℝ E' := by
  rw [hσ.ker_bilinFormAt_mpullback_eq_comap_orthogonal hf, LinearMap.range_le_iff_comap.1
    (SymplecticForm.isIsotropic_iff_le.1 (isIsotropicMap_iff_forall.1 h q)), finrank_top]
  -- The tangent space `TangentSpace J q` is the model space `E'` by definition.
  rfl

omit [FiniteDimensional ℝ E] in
/-- **Frames of `J W`.** For a smooth isotropic map `f` with injective derivatives and a
compatible `J`, the images `J W` of the tangent images `W = df_q(T_q Q)` have `C^∞` local
frames of size `dim Q` in the pull-back `f *ᵖ TM`. -/
theorem hasLocalContMDiffSubbundleFrames_map_range_mfderiv (h : hσ.IsIsotropicMap J f)
    (hc : σ.Compatible Jc) (hf : ContMDiff J I ∞ f)
    (hinj : ∀ q, Function.Injective (mfderiv J I f q)) :
    HasLocalContMDiffSubbundleFrames J ∞ E (Fin (finrank ℝ E'))
      (E := (f : Q → M) *ᵖ (TangentSpace I))
      fun q ↦ (mfderiv J I f q).range.map (Jc.almostComplexStructureAt (f q)).toLinearMap := by
  have hfun := funext fun q ↦ congrArg
    (Submodule.map (Jc.almostComplexStructureAt (f q)).toLinearMap)
    (h.range_mfderiv_inf_orthogonal q)
  exact hfun ▸ hc.isNondegenerate.hasLocalContMDiffSubbundleFrames_map_radical hf hinj
    (h.finrank_ker_bilinFormAt_mpullback hf)

/-- **The projection onto `W^ω` along `J W` is smooth.** For a smooth isotropic map `f` with
injective derivatives and a compatible `J`, the image `J W` of each tangent image
`W = df_q(T_q Q)` is a complement of its symplectic complement `W^ω`
(`TauCeti.SymplecticForm.Compatible.isCompl_orthogonal_map_of_isIsotropic`), and the
projection of the pull-back `f *ᵖ TM` onto the `W^ω` along the `J W` is a smooth map from the
total space of `f *ᵖ TM` to itself. -/
theorem contMDiff_totalSpace_projection_orthogonal_range_mfderiv (h : hσ.IsIsotropicMap J f)
    (hc : σ.Compatible Jc) (hf : ContMDiff J I ∞ f)
    (hinj : ∀ q, Function.Injective (mfderiv J I f q)) :
    ContMDiff (J.prod 𝓘(ℝ, E)) (J.prod 𝓘(ℝ, E)) ∞
      (fun w : TotalSpace E ((f : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨w.proj, ((hσ.symplecticFormAt (f w.proj)).orthogonal
          (mfderiv J I f w.proj).range).projection _
          ((hc.compatibleAt (f w.proj)).isCompl_orthogonal_map_of_isIsotropic
            (isIsotropicMap_iff_forall.1 h w.proj)) w.snd⟩ :
          TotalSpace E ((f : Q → M) *ᵖ (TangentSpace I)))) := by
  have : ContMDiffVectorBundle ∞ E ((f : Q → M) *ᵖ (TangentSpace I)) J :=
    Bundle.Pullback.contMDiffVectorBundle (E := TangentSpace I) hf
  exact (hσ.hasLocalContMDiffSubbundleFrames_orthogonal_range_mfderiv hf hinj)
    |>.contMDiff_totalSpace_projection_of_isCompl
      (h.hasLocalContMDiffSubbundleFrames_map_range_mfderiv hc hf hinj) fun q ↦
        (hc.compatibleAt (f q)).isCompl_orthogonal_map_of_isIsotropic
          (isIsotropicMap_iff_forall.1 h q)

/-- **The projection onto the normal complement along `W ⊕ J W` is smooth.** For a smooth
isotropic map `f` with injective derivatives and a compatible `J`, the pull-back `f *ᵖ TM` splits
as `(W ⊕ J W) ⊕ E` for the tangent images `W = df_q(T_q Q)` and their normal complements `E`
(`TauCeti.SymplecticForm.Compatible.isCompl_sup_map_normalComplement_of_isIsotropic`), and the
projection onto the `E` along the `W ⊕ J W` is a smooth map from the total space of `f *ᵖ TM` to
itself. On `W^ω` its kernel is `W`
(`TauCeti.SymplecticForm.Compatible.projection_normalComplement_eq_zero_iff_of_isIsotropic`). -/
theorem contMDiff_totalSpace_projection_normalComplement (h : hσ.IsIsotropicMap J f)
    (hc : σ.Compatible Jc) (hf : ContMDiff J I ∞ f)
    (hinj : ∀ q, Function.Injective (mfderiv J I f q)) :
    ContMDiff (J.prod 𝓘(ℝ, E)) (J.prod 𝓘(ℝ, E)) ∞
      (fun w : TotalSpace E ((f : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨w.proj, ((hσ.symplecticFormAt (f w.proj)).normalComplement
          (Jc.almostComplexStructureAt (f w.proj)) (mfderiv J I f w.proj).range).projection _
          ((hc.compatibleAt (f w.proj)).isCompl_sup_map_normalComplement_of_isIsotropic
            (isIsotropicMap_iff_forall.1 h w.proj)).symm w.snd⟩ :
          TotalSpace E ((f : Q → M) *ᵖ (TangentSpace I)))) := by
  have : ContMDiffVectorBundle ∞ E ((f : Q → M) *ᵖ (TangentSpace I)) J :=
    Bundle.Pullback.contMDiffVectorBundle (E := TangentSpace I) hf
  have hW := hf.hasLocalContMDiffSubbundleFrames_range_mfderiv (m := ∞) (by simp) hinj
  exact (hc.hasLocalContMDiffSubbundleFrames_normalComplement hf hinj
    (h.finrank_ker_bilinFormAt_mpullback hf)).contMDiff_totalSpace_projection_of_isCompl
      (hW.sup_fin (h.hasLocalContMDiffSubbundleFrames_map_range_mfderiv hc hf hinj) fun q ↦ by
        have hd := (hc.compatibleAt (f q)).disjoint_map (W := (mfderiv J I f q).range)
        rwa [h.range_mfderiv_inf_orthogonal q] at hd)
      fun q ↦ ((hc.compatibleAt (f q)).isCompl_sup_map_normalComplement_of_isIsotropic
        (isIsotropicMap_iff_forall.1 h q)).symm

end IsNondegenerate.IsIsotropicMap

end TauCeti.SmoothTwoForm

end
