/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Boundary.Collar.Double.Basic
public import TauCeti.Geometry.Manifold.Orientation.Preserving
import SymplecticGeometry.Geometry.Manifold.Boundary.Collar.Interior
import SymplecticGeometry.Geometry.Manifold.Instances.HalfLine.Basic
import SymplecticGeometry.Geometry.Manifold.Orientation.Diffeomorph
import SymplecticGeometry.Geometry.Manifold.Orientation.Glue
import TauCeti.Geometry.Manifold.Orientation.Pullback
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import SymplecticGeometry.Geometry.Manifold.Orientation.Sign
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Geometry.Manifold.Orientation.Glue
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.Algebra.Module.Determinant
import SymplecticGeometry.Geometry.Manifold.Boundary.Interior
import SymplecticGeometry.Geometry.Manifold.Boundary.Charts
import SymplecticGeometry.Geometry.Manifold.ModelTransport.Remodel
import TauCeti.Geometry.Manifold.ModelTransport.EuclideanSpace

/-!
# The orientation of the double

Let `W` be a manifold with boundary over the half-space `𝓡∂ (n + 1)`, `c` a smooth collar of its
boundary, and `o` an orientation of the interior of `W`, as Tau Ceti's charted interior
`(𝓡∂ (n + 1)).interior W` over `ℝⁿ⁺¹`. The double `c.Double` (`Collar/Double/Basic.lean`) has
exactly one orientation, `TauCeti.SmoothCollar.Double.orientation c o`, for which the first copy
`inlInterior c` of the interior preserves orientation from `o` and the second copy
`inrInterior c` preserves orientation from `-o`. The sign changes because the collar coordinate
is reflected from one copy to the other: the point `(x, t)` of Tau Ceti's seam collar
`TauCeti.BoundaryPushout.seamCollar` of the double is `c (x, t)` in the first copy for `t ≥ 0` and
`c (x, -t)` in the second for `t ≤ 0`. No orientation of `W` or of `∂W` is used, and the
construction holds in every dimension.

The orientation is glued by `TauCeti.Manifold.Orientation.glueFamily` from the seam collar, on
`∂W × (-1, 1)` re-modelled on `ℝⁿ⁺¹` along `EuclideanSpace.swapConsDiffeomorph` (a local
diffeomorphism by `TauCeti.BoundaryPushout.isLocalDiffeomorph_seamCollar`), and the two copies of
the interior. The band is oriented by pulling `o` back along the map `(x, t) ↦ c (x, 1/2 + t/4)`
into the interior, a local diffeomorphism since the collar is one. Where the band meets the first
copy, `t > 0`, the band parameters carry into the interior by `(x, t) ↦ c (x, t)`. That map is
`C¹` with invertible derivative, so its orientation sign takes one value on the connected slice
`{x} × (0, 1)` (`IsPreconnected.orientationSign_eq`).
At `t = 2/3` the two maps into the interior differ by `(x, t) ↦ (x, 4 t - 2)`, which fixes the
point with derivative of determinant `4`, so the sign is `1`
(`TauCeti.Manifold.Orientation.orientationSign_of_apply_eq`). On the second copy, `t < 0`, the
same argument at `t = -2/5`, with `(x, t) ↦ (x, -4 t - 2)` of determinant `-4`, gives the sign
`-1`. The two copies cover a dense subset of the double
(`TauCeti.SmoothCollar.Double.dense_range_inlInterior_union_range_inrInterior`), which is why their
two conditions determine the orientation (`TauCeti.Manifold.Orientation.eq_of_dense`).

The gluing follows that of `SymplecticGeometry.capDiscs.orientation` in
`Gluing/CapDiscs/Orientation.lean`.

## Main definitions

* `TauCeti.SmoothCollar.Double.orientation`: the orientation of the double.

## Main results

* `TauCeti.SmoothCollar.Double.isOrientationPreservingAt_inlInterior`,
  `TauCeti.SmoothCollar.Double.isOrientationPreservingAt_inrInterior`: the first copy of the
  interior preserves orientation from `o`, the second from `-o`.
* `TauCeti.SmoothCollar.Double.eq_orientation_iff`: these properties characterize the
  orientation.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §2.7 (the first Chern number of bundles over surfaces).
* M. W. Hirsch, *Differential Topology*, Springer GTM 33, 1976, Chapter 8, §2 (gluing manifolds
  along boundaries by collars).
* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer GTM 218, 2013,
  Chapter 15 (orientations and their pullbacks).
-/

public section

open Set Function Topology Manifold TopologicalSpace SymplecticGeometry Filter
open scoped Manifold ContDiff

noncomputable section

namespace TauCeti.SmoothCollar.Double
open _root_.TauCeti.EuclideanHalfSpace SymplecticGeometry.EuclideanHalfSpace
  _root_.TauCeti.Manifold.Orientation
open _root_.TauCeti.BoundaryPushout
  (signedDepth mem_signedDepth neg_one_lt_signedDepth signedDepth_lt_one neg_mem_signedDepth
    seamCollar isOpenEmbedding_seamCollar isLocalDiffeomorph_seamCollar)

universe u

variable {n : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] (c : SmoothCollar n ∞ W)

variable (n W) in
/-- The parameters `(x, t)` of the band, `x ∈ ∂W` and `t ∈ (-1, 1)`: the domain of Tau Ceti's seam
collar of the double. -/
private abbrev BandParam : Type u := (𝓡∂ (n + 1)).boundary W × signedDepth

/-! ### The depth map of the band -/

/-- The depth `1/2 + t/4 ∈ (1/4, 3/4)` of the collar at the parameter `t ∈ (-1, 1)`. -/
private def bandDepth (t : signedDepth) : normalIioOpens 1 :=
  normalIioRay ⟨1 / 2 + t / 4, by rw [mem_Iio]; have := signedDepth_lt_one t; linarith⟩

private theorem bandDepth_coe_apply (t : signedDepth) :
    (bandDepth t : EuclideanHalfSpace 1).val 0 = 1 / 2 + t / 4 :=
  normalIioRay_coe_apply_of_nonneg _
    (by have := neg_one_lt_signedDepth t; linarith)

private theorem bandDepth_pos (t : signedDepth) :
    0 < (bandDepth t : EuclideanHalfSpace 1).val 0 := by
  rw [bandDepth_coe_apply]
  have := neg_one_lt_signedDepth t
  linarith

private theorem bandDepth_eq {t : signedDepth} {r : ℝ} (hr : r < 1) (h : 1 / 2 + t / 4 = r) :
    bandDepth t = normalIioRay ⟨r, hr⟩ :=
  congrArg normalIioRay (Subtype.ext h)

private theorem isLocalDiffeomorph_bandDepth : IsLocalDiffeomorph 𝓘(ℝ) (𝓡∂ 1) ∞ bandDepth := by
  intro t
  have hg : IsLocalDiffeomorphAt (𝓡∂ 1) 𝓘(ℝ) ∞
      (fun r : normalIioOpens 1 ↦ (r : EuclideanHalfSpace 1).val 0) (bandDepth t) :=
    isLocalDiffeomorphAt_opens_val_zero (bandDepth_pos t)
  have hcont : Continuous bandDepth :=
    continuous_normalIioRay.comp (Continuous.subtype_mk (by fun_prop) _)
  refine (hg.comp_iff_left hcont.continuousAt).1 ?_
  have he : (fun r : normalIioOpens 1 ↦ (r : EuclideanHalfSpace 1).val 0) ∘ bandDepth =
      Diffeomorph.smulAdd ∞ (1 / 4 : ℝ) (1 / 2) (by norm_num) ∘ Subtype.val := by
    funext t
    rw [comp_apply, bandDepth_coe_apply, comp_apply, Diffeomorph.smulAdd_apply, smul_eq_mul]
    ring
  rw [he]
  exact (isLocalDiffeomorph_subtype_val t).comp (hg := Diffeomorph.isLocalDiffeomorph _ _)

/-! ### The orientation of the band -/

/-- The collar point `c (x, 1/2 + t/4)` of the interior of `W`, at the parameter `(x, t)` of the
band. -/
private def bandCollar (p : BandParam n W) : (𝓡∂ (n + 1)).interiorOpens W :=
  ⟨c (p.1, bandDepth p.2), by
    rw [← SetLike.mem_coe, ModelWithCorners.coe_interiorOpens, c.apply_mem_interior_iff_pos]
    exact bandDepth_pos p.2⟩

private theorem isLocalDiffeomorph_bandCollar :
    IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡∂ (n + 1)) ∞ (bandCollar c) := fun p ↦ by
  refine IsLocalDiffeomorphAt.subtypeVal_comp_iff.1 ?_
  have h : IsLocalDiffeomorphAt ((𝓡 n).prod 𝓘(ℝ)) ((𝓡 n).prod (𝓡∂ 1)) ∞
      (Prod.map id bandDepth : BandParam n W → _) p :=
    (isLocalDiffeomorph_id p.1).prodMap (isLocalDiffeomorph_bandDepth p.2)
  exact h.comp (hg := c.isLocalDiffeomorph _)

/-- The collar point `c (x, 1/2 + t/4)`, read in the copy of the interior of `W` over `ℝⁿ⁺¹`. -/
private def bandInterior (p : BandParam n W) : (𝓡∂ (n + 1)).interior W :=
  (𝓡∂ (n + 1)).interiorOpensDiffeomorph W ∞ (bandCollar c p)

private theorem isLocalDiffeomorph_bandInterior :
    IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) ∞ (bandInterior c) := fun p ↦
  (isLocalDiffeomorph_bandCollar c p).comp (hg := Diffeomorph.isLocalDiffeomorph _ _)

variable (o : Manifold.Orientation (𝓡 (n + 1)) ((𝓡∂ (n + 1)).interior W) (Fin (n + 1)))

/-- The orientation of the parameters of the band, pulled back from `o` along `bandInterior`. -/
private def bandParamOrientation :
    Manifold.Orientation ((𝓡 n).prod 𝓘(ℝ)) (BandParam n W) (Fin (n + 1)) :=
  o.pullback ((isLocalDiffeomorph_bandInterior c).contMDiff.of_le (by simp))
    (fun p ↦ (isLocalDiffeomorph_bandInterior c p).isInvertible_mfderiv (by simp))
    (by simp [Module.finrank_prod])

private theorem isOrientationPreservingAt_bandInterior (p : BandParam n W) :
    IsOrientationPreservingAt (bandParamOrientation c o) o (bandInterior c) p :=
  isOrientationPreservingAt_pullback _ _ _ _ p

variable (n W) in
/-- The parameters of the band, re-modelled on `ℝⁿ⁺¹` along
`EuclideanSpace.swapConsDiffeomorph`, as a piece of the gluing. -/
private abbrev SeamPiece : Type u :=
  Remodel (EuclideanSpace.swapConsDiffeomorph n ∞) (BandParam n W)

variable (n W) in
/-- The re-modelling of the parameters of the band. -/
private abbrev remodelBand : BandParam n W ≃ₘ^∞⟮(𝓡 n).prod 𝓘(ℝ), 𝓡 (n + 1)⟯ SeamPiece n W :=
  remodelDiffeomorph (EuclideanSpace.swapConsDiffeomorph n ∞) (BandParam n W)

/-- The orientation of the re-modelled band. -/
private def bandOrientation : Manifold.Orientation (𝓡 (n + 1)) (SeamPiece n W) (Fin (n + 1)) :=
  (bandParamOrientation c o).map (remodelBand n W) (by simp) (by simp)

private theorem isOrientationPreservingAt_remodelBand (p : BandParam n W) :
    IsOrientationPreservingAt (bandParamOrientation c o) (bandOrientation c o)
      (remodelBand n W) p :=
  isOrientationPreservingAt_map _ _ _ _ p

/-! ### An affine self-map of the band near a fixed point -/

/-- The map `t ↦ a + b t` of `(-1, 1)`, where it stays in `(-1, 1)`; elsewhere the identity. Only
its germ at a fixed point is used. -/
private def bandAffine (a b : ℝ) (s : signedDepth) : signedDepth :=
  if h : a + b * s ∈ Ioo (-1) 1 then ⟨a + b * s, mem_signedDepth.2 h⟩ else s

private theorem bandAffine_apply_of_mem {a b : ℝ} {s : signedDepth}
    (h : a + b * s ∈ Ioo (-1) 1) : (bandAffine a b s : ℝ) = a + b * s := by
  simp [bandAffine, h]

private theorem eventuallyEq_bandAffine {a b : ℝ} {s₀ : signedDepth} (h : a + b * s₀ = s₀) :
    Subtype.val ∘ bandAffine a b =ᶠ[𝓝 s₀] (fun r : ℝ ↦ a + b * r) ∘ Subtype.val := by
  have hmem : (fun s : signedDepth ↦ a + b * s) ⁻¹' Ioo (-1) 1 ∈ 𝓝 s₀ :=
    (isOpen_Ioo.preimage (by fun_prop)).mem_nhds (by
      rw [mem_preimage, h]; exact mem_signedDepth.1 s₀.property)
  filter_upwards [hmem] with s hs using bandAffine_apply_of_mem hs

private theorem bandAffine_of_eq {a b : ℝ} {s₀ : signedDepth} (h : a + b * s₀ = s₀) :
    bandAffine a b s₀ = s₀ :=
  have hm : a + b * s₀ ∈ Ioo (-1) 1 := by rw [h]; exact mem_signedDepth.1 s₀.property
  Subtype.ext ((bandAffine_apply_of_mem hm).trans h)

private theorem isLocalDiffeomorphAt_bandAffine {a b : ℝ} (hb : b ≠ 0) {s₀ : signedDepth}
    (h : a + b * s₀ = s₀) : IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ (bandAffine a b) s₀ := by
  have he : (fun r : ℝ ↦ a + b * r) = Diffeomorph.smulAdd ∞ b a hb :=
    funext fun r ↦ by rw [Diffeomorph.smulAdd_apply, smul_eq_mul, add_comm]
  have hA : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ fun r : ℝ ↦ a + b * r := by
    rw [he]
    exact (Diffeomorph.smulAdd ∞ b a hb).isLocalDiffeomorph
  exact IsLocalDiffeomorphAt.subtypeVal_comp_iff.1
    (((isLocalDiffeomorph_subtype_val s₀).comp (hg := hA _)).congr_of_eventuallyEq
      (eventuallyEq_bandAffine h))

private theorem mfderiv_bandAffine {a b : ℝ} {s₀ : signedDepth} (h : a + b * s₀ = s₀)
    (v : TangentSpace 𝓘(ℝ) s₀) : mfderiv 𝓘(ℝ) 𝓘(ℝ) (bandAffine a b) s₀ v = b • v := by
  have hd : HasFDerivAt (fun r : ℝ ↦ a + b * r) (b • ContinuousLinearMap.id ℝ ℝ) s₀ := by
    simpa [smul_eq_mul] using ((hasFDerivAt_id (s₀ : ℝ)).const_smul b).const_add a
  rw [mfderiv_apply_of_subtypeVal_comp_eventuallyEq
    (eventuallyEq_bandAffine h) v, mfderiv_eq_fderiv, hd.fderiv]
  rfl

/-- The map `(x, t) ↦ (x, a + b t)` of the parameters of the band, near a fixed point. -/
private def bandParamAffine (a b : ℝ) : BandParam n W → BandParam n W :=
  Prod.map id (bandAffine a b)

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
private theorem bandParamAffine_fst (a b : ℝ) (p : BandParam n W) :
    (bandParamAffine a b p).1 = p.1 :=
  (rfl)

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
private theorem det_mfderiv_bandParamAffine {a b : ℝ} (hb : b ≠ 0) {s₀ : signedDepth}
    (h : a + b * s₀ = s₀) (x : (𝓡∂ (n + 1)).boundary W) :
    (mfderiv ((𝓡 n).prod 𝓘(ℝ)) ((𝓡 n).prod 𝓘(ℝ)) (bandParamAffine a b) (x, s₀) :
      EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ).det = b := by
  have hD : (mfderiv ((𝓡 n).prod 𝓘(ℝ)) ((𝓡 n).prod 𝓘(ℝ)) (bandParamAffine a b) (x, s₀) :
      EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ) =
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prodMap
        (b • ContinuousLinearMap.id ℝ ℝ) := by
    rw [bandParamAffine, mfderiv_prodMap mdifferentiableAt_id
      ((isLocalDiffeomorphAt_bandAffine hb h).mdifferentiableAt (by simp)), mfderiv_id]
    ext v
    · rfl
    · exact mfderiv_bandAffine h v.2
  have hdet : ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prodMap
      (b • ContinuousLinearMap.id ℝ ℝ)).det = b := by simp
  rw [hD]
  exact hdet

/-! ### The band read in the copies of the interior -/

private theorem val_bandInterior (p : BandParam n W) :
    (bandInterior c p).val = c (p.1, bandDepth p.2) :=
  ModelWithCorners.coe_interiorOpensDiffeomorph_apply _

/-- The point of the double at the parameter `(x, t)` of the band: Tau Ceti's seam collar. -/
private def bandPoint (p : BandParam n W) : c.Double :=
  seamCollar c c (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞) p

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The seam-collar point `(x, t)` is the point `(-t, x)` of the band map. -/
private theorem bandPoint_eq_bandMap (p : BandParam n W) :
    bandPoint c p = bandMap c (-(p.2 : ℝ), p.1) := by
  rw [bandMap_eq_seamCollar c (mem_signedDepth.1 (neg_mem_signedDepth.2 p.2.property))]
  exact congrArg _ (Prod.ext rfl (Subtype.ext (neg_neg _).symm))

private theorem isLocalDiffeomorph_bandPoint :
    IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) ∞ (bandPoint c) :=
  isLocalDiffeomorph_seamCollar c c _

private theorem continuous_bandPoint : Continuous (bandPoint c) :=
  (isLocalDiffeomorph_bandPoint c).contMDiff.continuous

section Copy

variable {c} {j : (𝓡∂ (n + 1)).interior W → c.Double} (hj : IsOpenEmbedding j)

/-- The point of the copy `j` of the interior of `W` at the parameter `p` of the band, when the
band point lies on that copy. -/
private def copyParam (p : BandParam n W) : (𝓡∂ (n + 1)).interior W :=
  -- The inverse of `j` needs a point of the interior of `W`; `p` gives one.
  have : Nonempty ((𝓡∂ (n + 1)).interior W) := ⟨bandInterior c p⟩
  (hj.toOpenPartialHomeomorph j).symm (bandPoint c p)

private theorem copyParam_def (p : BandParam n W) :
    have : Nonempty ((𝓡∂ (n + 1)).interior W) := ⟨bandInterior c p⟩
    copyParam hj p = (hj.toOpenPartialHomeomorph j).symm (bandPoint c p) :=
  (rfl)

private theorem apply_copyParam {p : BandParam n W} (hp : bandPoint c p ∈ range j) :
    j (copyParam hj p) = bandPoint c p := by
  have : Nonempty ((𝓡∂ (n + 1)).interior W) := ⟨bandInterior c p⟩
  rw [copyParam_def]
  exact (hj.toOpenPartialHomeomorph j).right_inv (by rwa [hj.toOpenPartialHomeomorph_target])

private theorem copyParam_eq {p : BandParam n W} {q : (𝓡∂ (n + 1)).interior W}
    (h : j q = bandPoint c p) : copyParam hj p = q := by
  have : Nonempty ((𝓡∂ (n + 1)).interior W) := ⟨q⟩
  rw [copyParam_def, ← h]
  exact (hj.toOpenPartialHomeomorph j).left_inv (by simp)

private theorem eventuallyEq_copyParam {p : BandParam n W} (hp : bandPoint c p ∈ range j) :
    j ∘ copyParam hj =ᶠ[𝓝 p] bandPoint c :=
  Filter.eventually_of_mem
    ((continuous_bandPoint c).continuousAt.preimage_mem_nhds (hj.isOpen_range.mem_nhds hp))
    fun _ h ↦ apply_copyParam hj h

private theorem isLocalDiffeomorphAt_copyParam
    (hjd : IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ j) {p : BandParam n W}
    (hp : bandPoint c p ∈ range j) :
    IsLocalDiffeomorphAt ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) ∞ (copyParam hj) p := by
  have : Nonempty ((𝓡∂ (n + 1)).interior W) := ⟨bandInterior c p⟩
  have hcont : ContinuousAt (copyParam hj) p := by
    have he : copyParam hj = (hj.toOpenPartialHomeomorph j).symm ∘ bandPoint c :=
      funext fun p' ↦ copyParam_def hj p'
    rw [he]
    exact ((hj.toOpenPartialHomeomorph j).continuousAt_symm
      (by rwa [hj.toOpenPartialHomeomorph_target])).comp (continuous_bandPoint c).continuousAt
  exact ((hjd _).comp_iff_left hcont).1
    ((isLocalDiffeomorph_bandPoint c p).congr_of_eventuallyEq (eventuallyEq_copyParam hj hp))

/-- **The sign at a reference point.** If near a fixed point `(x, t₀)` of `(x, t) ↦ (x, a + b t)`
the band point is the point of the copy `j` at `bandInterior c (x, a + b t)`, then the band
parameters carry into the copy `j` with the sign of `b`, from the band orientation to `o`. -/
private theorem orientationSign_copyParam_of_eventuallyEq {a b : ℝ} (hb : b ≠ 0)
    {s₀ : signedDepth} (h : a + b * s₀ = s₀) (x : (𝓡∂ (n + 1)).boundary W)
    (hβ : ∀ᶠ p in 𝓝 (x, s₀), j (bandInterior c (bandParamAffine a b p)) = bandPoint c p) :
    orientationSign (bandParamOrientation c o) o (copyParam hj) (x, s₀) = SignType.sign b := by
  have hfix : bandParamAffine a b (x, s₀) = (x, s₀) := Prod.ext rfl (bandAffine_of_eq h)
  have heq : bandInterior c ∘ bandParamAffine a b =ᶠ[𝓝 (x, s₀)] copyParam hj :=
    hβ.mono fun _ hp ↦ (copyParam_eq hj hp).symm
  have hA : MDifferentiableAt ((𝓡 n).prod 𝓘(ℝ)) ((𝓡 n).prod 𝓘(ℝ)) (bandParamAffine a b)
      (x, s₀) :=
    mdifferentiableAt_id.prodMap
      ((isLocalDiffeomorphAt_bandAffine hb h).mdifferentiableAt (by simp))
  rw [← heq.orientationSign_eq, orientationSign_comp
      ((isLocalDiffeomorph_bandInterior c _).mdifferentiableAt (by simp)) hA,
    orientationSign_of_isOrientationPreservingAt (isOrientationPreservingAt_bandInterior c o _),
    one_mul, orientationSign_of_apply_eq _ hfix, det_mfderiv_bandParamAffine hb h]

/-- **The sign along a slice.** On a preconnected set `I ⊆ (-1, 1)` of parameters `t` whose band
points lie on the copy `j`, the sign of the map into the copy is constant along each slice
`{x} × I`. -/
private theorem orientationSign_copyParam_eq
    (hjd : IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ j) {I : Set ℝ} (hI : IsPreconnected I)
    (hIsub : I ⊆ Ioo (-1) 1) (hmem : ∀ p : BandParam n W, (p.2 : ℝ) ∈ I → bandPoint c p ∈ range j)
    (x : (𝓡∂ (n + 1)).boundary W) {s s' : signedDepth} (hs : (s : ℝ) ∈ I)
    (hs' : (s' : ℝ) ∈ I) :
    orientationSign (bandParamOrientation c o) o (copyParam hj) (x, s) =
      orientationSign (bandParamOrientation c o) o (copyParam hj) (x, s') := by
  have hpre : IsPreconnected (Subtype.val ⁻¹' I : Set signedDepth) := by
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.1
      (Eq.subst (motive := IsPreconnected) ?_ hI)
    ext r
    exact ⟨fun hr ↦ ⟨⟨r, mem_signedDepth.2 (hIsub hr)⟩, hr, rfl⟩, fun ⟨_, ht, h⟩ ↦ h ▸ ht⟩
  have hS := hpre.image (fun s : signedDepth ↦ (x, s)) (by fun_prop)
  refine hS.orientationSign_eq ?_ ?_ ⟨s, hs, rfl⟩ ⟨s', hs', rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact (isLocalDiffeomorphAt_copyParam hj hjd (hmem (x, t) ht)).contMDiffAt.of_le (by simp)
  · rintro _ ⟨t, ht, rfl⟩
    exact (isLocalDiffeomorphAt_copyParam hj hjd (hmem (x, t) ht)).isInvertible_mfderiv (by simp)

end Copy

/-! ### The two copies of the interior -/

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
private theorem bandPoint_mem_range_inlInterior_iff (p : BandParam n W) :
    bandPoint c p ∈ range (inlInterior c) ↔ 0 < (p.2 : ℝ) := by
  rw [bandPoint_eq_bandMap, bandMap_mem_range_inlInterior_iff c
    (mem_signedDepth.1 (neg_mem_signedDepth.2 p.2.property)) p.1, neg_lt_zero]

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
private theorem bandPoint_mem_range_inrInterior_iff (p : BandParam n W) :
    bandPoint c p ∈ range (inrInterior c) ↔ (p.2 : ℝ) < 0 := by
  rw [bandPoint_eq_bandMap, bandMap_mem_range_inrInterior_iff c
    (mem_signedDepth.1 (neg_mem_signedDepth.2 p.2.property)) p.1, neg_pos]

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- Near `(x, t₀)`, the parameter `t` lies in an open set `U` and the affine map `t ↦ a + b t`
has the value `a + b t`. -/
private theorem eventually_bandParamAffine {a b : ℝ} {s₀ : signedDepth} (h : a + b * s₀ = s₀)
    {U : Set ℝ} (hU : IsOpen U) (hs₀ : (s₀ : ℝ) ∈ U) (x : (𝓡∂ (n + 1)).boundary W) :
    ∀ᶠ p : BandParam n W in 𝓝 (x, s₀),
      (p.2 : ℝ) ∈ U ∧ ((bandParamAffine a b p).2 : ℝ) = a + b * p.2 := by
  have h₁ : ∀ᶠ s : signedDepth in 𝓝 s₀, (s : ℝ) ∈ U ∧ (bandAffine a b s : ℝ) = a + b * s :=
    (Filter.eventually_of_mem ((hU.preimage continuous_subtypeVal).mem_nhds hs₀)
      fun _ h ↦ h).and (eventuallyEq_bandAffine h)
  exact (continuous_snd.tendsto ((x, s₀) : BandParam n W)).eventually h₁

/-- The point `(·, 2/3)` of the band, a fixed point of `t ↦ 4 t - 2`. -/
private def inlRef : signedDepth := ⟨2 / 3, mem_signedDepth.2 ⟨by norm_num, by norm_num⟩⟩

/-- The point `(·, -2/5)` of the band, a fixed point of `t ↦ -4 t - 2`. -/
private def inrRef : signedDepth := ⟨-2 / 5, mem_signedDepth.2 ⟨by norm_num, by norm_num⟩⟩

/-- Near `(x, 2/3)`, the band point is `c (x, 1/2 + (4 t - 2)/4) = c (x, t)` of the first
copy. -/
private theorem eventually_inlInterior_bandInterior (x : (𝓡∂ (n + 1)).boundary W) :
    ∀ᶠ p in 𝓝 (x, inlRef),
      inlInterior c (bandInterior c (bandParamAffine (-2) 4 p)) = bandPoint c p := by
  filter_upwards [eventually_bandParamAffine (a := -2) (b := 4) (s₀ := inlRef)
    (by norm_num [inlRef]) isOpen_Ioi (show (inlRef : ℝ) ∈ Ioi 0 by norm_num [inlRef]) x]
    with p ⟨hp, hA⟩
  rw [inlInterior_apply, val_bandInterior, bandParamAffine_fst, bandPoint_eq_bandMap,
    bandMap_of_nonpos c (neg_nonpos.2 (le_of_lt hp))
      (by have := signedDepth_lt_one p.2; linarith),
    bandDepth_eq (r := -(-(p.2 : ℝ))) (by have := signedDepth_lt_one p.2; linarith)
      (by rw [hA]; ring)]

/-- Near `(x, -2/5)`, the band point is `c (x, 1/2 + (-4 t - 2)/4) = c (x, -t)` of the second
copy. -/
private theorem eventually_inrInterior_bandInterior (x : (𝓡∂ (n + 1)).boundary W) :
    ∀ᶠ p in 𝓝 (x, inrRef),
      inrInterior c (bandInterior c (bandParamAffine (-2) (-4) p)) = bandPoint c p := by
  filter_upwards [eventually_bandParamAffine (a := -2) (b := -4) (s₀ := inrRef)
    (by norm_num [inrRef]) isOpen_Iio (show (inrRef : ℝ) ∈ Iio 0 by norm_num [inrRef]) x]
    with p ⟨hp, hA⟩
  rw [inrInterior_apply, val_bandInterior, bandParamAffine_fst, bandPoint_eq_bandMap,
    bandMap_of_nonneg c (neg_nonneg.2 (le_of_lt hp))
      (by have := neg_one_lt_signedDepth p.2; linarith),
    bandDepth_eq (r := -(p.2 : ℝ)) (by have := neg_one_lt_signedDepth p.2; linarith)
      (by rw [hA]; ring)]

/-- The parameters `(x, t)` with `0 < t` carry into the first copy preserving orientation, from
the band orientation to `o`. -/
private theorem isOrientationPreservingAt_copyParam_inl {p : BandParam n W} (hp : 0 < (p.2 : ℝ)) :
    IsOrientationPreservingAt (bandParamOrientation c o) o
      (copyParam (isOpenEmbedding_inlInterior c)) p := by
  have hsub : Ioo (0 : ℝ) 1 ⊆ Ioo (-1) 1 := Ioo_subset_Ioo_left (by norm_num)
  rw [← orientationSign_eq_one_iff, orientationSign_copyParam_eq o _
      (isLocalDiffeomorph_inlInterior c) isPreconnected_Ioo hsub
      (fun q hq ↦ (bandPoint_mem_range_inlInterior_iff c q).2 hq.1) p.1
      ⟨hp, signedDepth_lt_one p.2⟩
      (show (inlRef : ℝ) ∈ Ioo 0 1 by norm_num [inlRef]),
    orientationSign_copyParam_of_eventuallyEq o _ (by norm_num) (by norm_num [inlRef]) p.1
      (eventually_inlInterior_bandInterior c p.1)]
  norm_num

/-- The parameters `(x, t)` with `t < 0` carry into the second copy preserving orientation, from
the band orientation to `-o`. -/
private theorem isOrientationPreservingAt_copyParam_inr {p : BandParam n W} (hp : (p.2 : ℝ) < 0) :
    IsOrientationPreservingAt (bandParamOrientation c o) (-o)
      (copyParam (isOpenEmbedding_inrInterior c)) p := by
  have hsub : Ioo (-1 : ℝ) 0 ⊆ Ioo (-1) 1 := Ioo_subset_Ioo_right zero_le_one
  rw [← orientationSign_eq_one_iff, orientationSign_neg_right, orientationSign_copyParam_eq o _
      (isLocalDiffeomorph_inrInterior c) isPreconnected_Ioo hsub
      (fun q hq ↦ (bandPoint_mem_range_inrInterior_iff c q).2 hq.2) p.1
      ⟨neg_one_lt_signedDepth p.2, hp⟩
      (show (inrRef : ℝ) ∈ Ioo (-1) 0 by norm_num [inrRef]),
    orientationSign_copyParam_of_eventuallyEq o _ (by norm_num) (by norm_num [inrRef]) p.1
      (eventually_inrInterior_bandInterior c p.1)]
  norm_num

/-! ### Gluing the orientation -/

/-- The seam collar, read on the re-modelled band. -/
private def seamIncl (q : SeamPiece n W) : c.Double :=
  bandPoint c ((remodelBand n W).symm q)

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
private theorem seamIncl_remodelBand (p : BandParam n W) :
    seamIncl c (remodelBand n W p) = bandPoint c p := by
  rw [seamIncl, Diffeomorph.symm_apply_apply]

private theorem isLocalDiffeomorph_seamIncl :
    IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (seamIncl c) := fun q ↦
  ((remodelBand n W).symm.isLocalDiffeomorph q).comp (hg := isLocalDiffeomorph_bandPoint c _)

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
private theorem injective_seamIncl : Injective (seamIncl c) :=
  (isOpenEmbedding_seamCollar c c _).injective.comp (remodelBand n W).symm.injective

/-- A copy `j` of the interior and the re-modelled band carry `oj` and the band orientation to the
same tangent orientation of the double wherever they meet, if the band parameters carry into `j`
preserving orientation, from the band orientation to `oj`. -/
private theorem map_orientationAt_eq_seamIncl
    {j : (𝓡∂ (n + 1)).interior W → c.Double} (hj : IsOpenEmbedding j)
    (hjd : IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ j)
    {oj : Manifold.Orientation (𝓡 (n + 1)) ((𝓡∂ (n + 1)).interior W) (Fin (n + 1))}
    (hpres : ∀ p, bandPoint c p ∈ range j →
      IsOrientationPreservingAt (bandParamOrientation c o) oj (copyParam hj) p)
    {x : (𝓡∂ (n + 1)).interior W} {y : SeamPiece n W} (h : j x = seamIncl c y) :
    _root_.Orientation.map (Fin (n + 1))
        ((hjd x).mfderivToContinuousLinearEquiv (NeZero.ne _)).toLinearEquiv
        (oj.orientationAt x) =
      _root_.Orientation.map (Fin (n + 1))
        ((isLocalDiffeomorph_seamIncl c y).mfderivToContinuousLinearEquiv
          (NeZero.ne _)).toLinearEquiv ((bandOrientation c o).orientationAt y) := by
  obtain ⟨p, rfl⟩ : ∃ p, remodelBand n W p = y := (remodelBand n W).surjective y
  rw [seamIncl_remodelBand] at h
  have hp : bandPoint c p ∈ range j := ⟨x, h⟩
  obtain rfl : copyParam hj p = x := copyParam_eq hj h
  have hρ₁ := hpres p hp
  have hρ₂ := isOrientationPreservingAt_remodelBand c o p
  exact map_orientationAt_eq_of_comp_eventuallyEq hjd (isLocalDiffeomorph_seamIncl c) hρ₁ hρ₂
    (mdifferentiableAt_of_isInvertible_mfderiv hρ₁.isInvertible_mfderiv)
    (mdifferentiableAt_of_isInvertible_mfderiv hρ₂.isInvertible_mfderiv)
    ((eventuallyEq_copyParam hj hp).trans
      (Eventually.of_forall fun p ↦ (seamIncl_remodelBand c p).symm))

/-- Each copy of the interior of `W` in the double, `inlInterior c` for `true` and
`inrInterior c` for `false`, is a local diffeomorphism. -/
private theorem isLocalDiffeomorph_cond_inlInterior_inrInterior :
    ∀ b, IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (cond b (inlInterior c) (inrInterior c))
  | true => isLocalDiffeomorph_inlInterior c
  | false => isLocalDiffeomorph_inrInterior c

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The band and the two copies of the interior cover the double. -/
private theorem range_seamIncl_union_iUnion_range_cond :
    range (seamIncl c) ∪ ⋃ b, range (cond b (inlInterior c) (inrInterior c)) = univ := by
  refine eq_univ_of_forall fun z ↦ ?_
  rcases (range_inlInterior_union_range_inrInterior_union c ▸ mem_univ z :
    z ∈ range (inlInterior c) ∪ range (inrInterior c) ∪ bandMap c '' (Ioo (-1) 1 ×ˢ univ))
    with (hz | hz) | ⟨⟨s, x⟩, ⟨hs, -⟩, rfl⟩
  · exact .inr (mem_iUnion.2 ⟨true, hz⟩)
  · exact .inr (mem_iUnion.2 ⟨false, hz⟩)
  · refine .inl ⟨remodelBand n W (x, ⟨-s, neg_mem_signedDepth.2 (mem_signedDepth.2 hs)⟩), ?_⟩
    rw [seamIncl_remodelBand, bandPoint_eq_bandMap]
    exact congrArg (bandMap c) (Prod.ext (neg_neg s) rfl)

/-- Where the band meets a copy of the interior, they carry the band orientation and `o` on the
first copy, `-o` on the second, to the same tangent orientation of the double. -/
private theorem map_orientationAt_seamIncl_cond (b : Bool) (x : SeamPiece n W)
    (y : (𝓡∂ (n + 1)).interior W) (h : seamIncl c x = cond b (inlInterior c) (inrInterior c) y) :
    _root_.Orientation.map (Fin (n + 1))
        ((isLocalDiffeomorph_seamIncl c x).mfderivToContinuousLinearEquiv
          (NeZero.ne _)).toLinearEquiv ((bandOrientation c o).orientationAt x) =
      _root_.Orientation.map (Fin (n + 1))
        ((isLocalDiffeomorph_cond_inlInterior_inrInterior c b y).mfderivToContinuousLinearEquiv
          (NeZero.ne _)).toLinearEquiv ((cond b o (-o)).orientationAt y) := by
  cases b
  · exact (map_orientationAt_eq_seamIncl c o (isOpenEmbedding_inrInterior c)
      (isLocalDiffeomorph_inrInterior c) (fun p hp ↦ isOrientationPreservingAt_copyParam_inr c o
        ((bandPoint_mem_range_inrInterior_iff c p).1 hp)) h.symm).symm
  · exact (map_orientationAt_eq_seamIncl c o (isOpenEmbedding_inlInterior c)
      (isLocalDiffeomorph_inlInterior c) (fun p hp ↦ isOrientationPreservingAt_copyParam_inl c o
        ((bandPoint_mem_range_inlInterior_iff c p).1 hp)) h.symm).symm

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The two copies of the interior of `W` in the double, `inlInterior c` for `true` and
`inrInterior c` for `false`, are injective. -/
private theorem injective_cond_inlInterior_inrInterior :
    ∀ b, Injective (cond b (inlInterior c) (inrInterior c))
  | true => (isOpenEmbedding_inlInterior c).injective
  | false => (isOpenEmbedding_inrInterior c).injective

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The two copies of the interior of `W` in the double have disjoint ranges. -/
private theorem pairwise_disjoint_range_cond_inlInterior_inrInterior :
    Pairwise fun b b' : Bool ↦ Disjoint (range (cond b (inlInterior c) (inrInterior c)))
      (range (cond b' (inlInterior c) (inrInterior c))) := by
  rintro (_ | _) (_ | _) h
  · exact absurd rfl h
  · exact (disjoint_range_inlInterior_inrInterior c).symm
  · exact disjoint_range_inlInterior_inrInterior c
  · exact absurd rfl h

/-! ### The orientation of the double -/

/-- **The orientation of the double.** For an orientation `o` of the interior of `W`, re-modelled
on `ℝⁿ⁺¹`, the orientation of the double `c.Double` for which the first copy of the interior
preserves orientation from `o` (`Double.isOrientationPreservingAt_inlInterior`) and the second
copy preserves orientation from `-o` (`Double.isOrientationPreservingAt_inrInterior`). -/
def orientation : Manifold.Orientation (𝓡 (n + 1)) c.Double (Fin (n + 1)) :=
  glueFamily (isLocalDiffeomorph_seamIncl c) (isLocalDiffeomorph_cond_inlInterior_inrInterior c)
    (range_seamIncl_union_iUnion_range_cond c)
    (map_orientationAt_eq_of_injective _ (bandOrientation c o)
      (injective_seamIncl c))
    (map_orientationAt_seamIncl_cond c o)
    (map_orientationAt_eq_of_injective_of_pairwise_disjoint _ (fun b ↦ cond b o (-o))
      (injective_cond_inlInterior_inrInterior c)
      (pairwise_disjoint_range_cond_inlInterior_inrInterior c))

private theorem orientation_def :
    orientation c o =
      glueFamily (isLocalDiffeomorph_seamIncl c)
        (isLocalDiffeomorph_cond_inlInterior_inrInterior c)
        (range_seamIncl_union_iUnion_range_cond c)
        (map_orientationAt_eq_of_injective _ (bandOrientation c o)
          (injective_seamIncl c))
        (map_orientationAt_seamIncl_cond c o)
        (map_orientationAt_eq_of_injective_of_pairwise_disjoint _ (fun b ↦ cond b o (-o))
          (injective_cond_inlInterior_inrInterior c)
          (pairwise_disjoint_range_cond_inlInterior_inrInterior c)) :=
  (rfl)

/-- The first copy of the interior of `W` preserves orientation, from `o` to the orientation of
the double. -/
theorem isOrientationPreservingAt_inlInterior (p : (𝓡∂ (n + 1)).interior W) :
    IsOrientationPreservingAt o (orientation c o) (inlInterior c) p := by
  rw [orientation_def]
  exact isOrientationPreservingAt_glueFamily_right (isLocalDiffeomorph_seamIncl c)
    (isLocalDiffeomorph_cond_inlInterior_inrInterior c) (range_seamIncl_union_iUnion_range_cond c)
    (map_orientationAt_eq_of_injective _ (bandOrientation c o)
      (injective_seamIncl c))
    (map_orientationAt_seamIncl_cond c o)
    (map_orientationAt_eq_of_injective_of_pairwise_disjoint _ (fun b ↦ cond b o (-o))
      (injective_cond_inlInterior_inrInterior c)
      (pairwise_disjoint_range_cond_inlInterior_inrInterior c)) true p

/-- The second copy of the interior of `W` preserves orientation, from `-o` to the orientation of
the double: the collar coordinate is reflected from one copy to the other. -/
theorem isOrientationPreservingAt_inrInterior (p : (𝓡∂ (n + 1)).interior W) :
    IsOrientationPreservingAt (-o) (orientation c o) (inrInterior c) p := by
  rw [orientation_def]
  exact isOrientationPreservingAt_glueFamily_right (isLocalDiffeomorph_seamIncl c)
    (isLocalDiffeomorph_cond_inlInterior_inrInterior c) (range_seamIncl_union_iUnion_range_cond c)
    (map_orientationAt_eq_of_injective _ (bandOrientation c o)
      (injective_seamIncl c))
    (map_orientationAt_seamIncl_cond c o)
    (map_orientationAt_eq_of_injective_of_pairwise_disjoint _ (fun b ↦ cond b o (-o))
      (injective_cond_inlInterior_inrInterior c)
      (pairwise_disjoint_range_cond_inlInterior_inrInterior c)) false p

/-- **The orientation of the double is characterized by the copies.** An orientation of the
double is `Double.orientation c o` exactly when the first copy of the interior of `W` preserves
orientation from `o` and the second from `-o`, at every point. -/
theorem eq_orientation_iff {o' : Manifold.Orientation (𝓡 (n + 1)) c.Double (Fin (n + 1))} :
    o' = orientation c o ↔
      (∀ p, IsOrientationPreservingAt o o' (inlInterior c) p) ∧
        ∀ p, IsOrientationPreservingAt (-o) o' (inrInterior c) p := by
  refine ⟨?_, fun ⟨hl, hr⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨isOrientationPreservingAt_inlInterior c o, isOrientationPreservingAt_inrInterior c o⟩
  refine eq_of_dense (dense_range_inlInterior_union_range_inrInterior c) ?_
  rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
  · exact (hl p).orientationAt_eq (isOrientationPreservingAt_inlInterior c o p)
  · exact (hr p).orientationAt_eq (isOrientationPreservingAt_inrInterior c o p)

end TauCeti.SmoothCollar.Double

end
