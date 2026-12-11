/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Quotient
public import TauCeti.Geometry.Symplectic.Lagrangian.Manifold
public import TauCeti.Geometry.Symplectic.LinearReduction
public import SymplecticGeometry.Geometry.Symplectic.Neighborhood.Frames
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Subbundle
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Subbundle
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Quotient
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import SymplecticGeometry.LinearAlgebra.Quotient.Basic
import SymplecticGeometry.LinearAlgebra.Symplectic.Reduction
import SymplecticGeometry.Geometry.Symplectic.Lagrangian.Manifold

/-!
# The symplectic normal bundle of an isotropic immersion

Fix a smooth isotropic map `f : Q → M` with injective derivatives, for a nondegenerate
two-form `σ` on `M`. At `q : Q` write `ω = σ_{f q}` and `W_q = df_q(T_q Q)` for the tangent
image, so that `W_q ⊆ W_q^ω`. The symplectic normal space of `f` at `q` is the reduced space
`W_q^ω ⧸ W_q` of `W_q^ω` (`TauCeti.SymplecticForm.ReducedSpace`), whose radical is `W_q`. This
file shows that these spaces form a smooth vector bundle over `Q`, of rank `dim M - 2 dim Q`,
that the reduced form on its fibres is smooth, and that smooth lifts of linear maps between the
pull-backs of the tangent bundles induce smooth maps of these bundles.

* The symplectic complements `W_q^ω` have smooth local frames in `f *ᵖ TM`
  (`hasLocalContMDiffSubbundleFrames_orthogonal_range_mfderiv`, in the same namespace), so they
  form a smooth vector bundle (`contMDiffVectorBundle_orthogonalRangeMFDeriv`).
* Inside it, the radicals of the `W_q^ω`, which are the tangent images read in `W_q^ω`, have
  smooth local frames (`IsIsotropicMap.hasLocalContMDiffSubbundleFrames_ker_restrict_orthogonal`):
  the tangent images have smooth local frames in `f *ᵖ TM` and lie in the `W_q^ω`, so
  `TauCeti.HasLocalContMDiffSubbundleFrames.comap_subtype` reads those frames in `W_q^ω`.
* The quotient is Tau Ceti's `TauCeti.HasLocalContMDiffSubbundleFrames.quotientPrebundle`
  (`IsIsotropicMap.symplecticNormalPrebundle`), a smooth vector bundle by
  `TauCeti.HasLocalContMDiffSubbundleFrames.contMDiffVectorBundle_quotientPrebundle`
  (`IsIsotropicMap.contMDiffVectorBundle_symplecticNormalPrebundle`).
* The fibrewise reduced form `ω.reduction (W_q^ω)` of two smooth sections is a smooth function
  (`IsIsotropicMap.contMDiffOn_reduction_symplecticNormal`): near each point the sections lift
  to smooth sections of the bundle of the `W_q^ω`
  (`TauCeti.HasLocalContMDiffSubbundleFrames.exists_contMDiffOn_mk_eq`), on which the reduced
  form is `σ` itself (`TauCeti.SymplecticForm.reduction_mk`), and `σ` evaluated on smooth
  vector fields along `f` is smooth (`TauCeti.SmoothBundleForm.contMDiffAt_eval₂`).
* A smooth family `L q : T_{f₀ q} M₀ → T_{f₁ (φ q)} M₁` of linear maps over a smooth map
  `φ : Q₀ → Q₁` that sends the `W^ω` of `f₀` into those of `f₁` induces a smooth map of
  symplectic normal bundles over `φ`
  (`IsIsotropicMap.contMDiff_totalSpace_symplecticNormal_of_lift`): restricted to the `W^ω`, `L`
  is a smooth map of these subbundles of the pull-backs of the tangent bundles
  (`contMDiff_totalSpace_orthogonalRangeMFDeriv_of_lift`), and Tau Ceti's
  `TauCeti.HasLocalContMDiffSubbundleFrames.contMDiff_totalSpace_mapQ` passes to the quotients.
* Conversely, over Hausdorff σ-compact `Q₀` and `Q₁`, every smooth map `Φ` of symplectic normal
  bundles over `φ` that is linear on the fibres is induced by such a lift
  (`IsIsotropicMap.exists_lift_of_contMDiff_totalSpace_symplecticNormal`), with no hypothesis on
  `M₀` and `M₁`. The lift projects onto `W₀^ω` along smooth complements, takes the class,
  applies `Φ`, and maps the result back into `W₁^ω` by a smooth linear splitting of the quotient
  map `W₁^ω → W₁^ω ⧸ W₁`. Both come from complements with smooth frames, which exist over the
  σ-compact bases
  (`TauCeti.HasLocalContMDiffSubbundleFrames.exists_isCompl_hasLocalContMDiffSubbundleFrames`):
  the projection is smooth by Tau Ceti's
  `TauCeti.HasLocalContMDiffSubbundleFrames.contMDiff_totalSpace_projectionOnto_of_isCompl`,
  and the splitting by
  `TauCeti.HasLocalContMDiffSubbundleFrames.contMDiff_totalSpace_quotientEquivOfIsCompl`.

The radicals are taken as the kernels of the restrictions of `ω` to the `W_q^ω`, so the fibres
of the quotient are the reduced spaces `ω.ReducedSpace (ω.orthogonal W_q)` themselves, with no
identification to make, and their classes are `Submodule.Quotient.mk`. Two classes agree exactly
when the vectors differ by an element of `W_q`
(`TauCeti.SymplecticForm.ReducedSpace.mk_eq_mk_iff_sub_mem`).

The rank count `dim Q + (dim M - 2 dim Q) = dim M - dim Q` needs `2 dim Q ≤ dim M`, which is a
hypothesis of the construction: it follows from any point of `Q` by Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.IsIsotropicMap.two_mul_finrank_le`, and for empty `Q`
it is a condition on the dimensions alone. In the Lagrangian case the bundle has rank `0`.

The construction follows Tau Ceti's conformal symplectic normal bundle of a contact isotropic
immersion (`TauCeti/Geometry/Contact/ConformalSymplecticNormal/Bundle.lean`):
`orthogonalRangeMFDeriv` and `mem_orthogonalRangeMFDeriv_iff` adapt
`TauCeti.leviOrthogonalPullback` and `TauCeti.mem_leviOrthogonalPullback_iff`, the proof of
`contMDiffVectorBundle_orthogonalRangeMFDeriv` adapts that of
`TauCeti.contMDiffVectorBundle_leviOrthogonalPullback`, and the definition and the smoothness
theorem adapt `TauCeti.conformalSymplecticNormalPrebundle`,
`TauCeti.conformalSymplecticNormalPrebundle_eq` and
`TauCeti.contMDiffVectorBundle_conformalSymplecticNormalPrebundle`. The proof of
`IsIsotropicMap.contMDiffOn_reduction_symplecticNormal` adapts that of
`TauCeti.contMDiffOn_conformalSymplecticNormalForm`
(`TauCeti/Geometry/Contact/ConformalSymplecticNormal/Smooth.lean`), with the real-valued form
`σ` in place of the line-valued Levi form, and with no nonemptiness hypothesis on `Q`.
The proofs of `contMDiff_totalSpace_orthogonalRangeMFDeriv_of_lift` and
`IsIsotropicMap.contMDiff_totalSpace_symplecticNormal_of_lift` follow those of
`TauCeti.contMDiff_totalSpace_leviOrthogonalPullbackMap` and
`TauCeti.contMDiff_totalSpace_csnEquiv` respectively
(`TauCeti/Geometry/Contact/ConformalSymplecticNormal/Diffeomorph.lean`), with a smooth section
of the bundle of linear maps over a base map `φ` in place of the tangent map of a diffeomorphism
over the identity.

## Main definitions

* `TauCeti.SmoothTwoForm.IsNondegenerate.orthogonalRangeMFDeriv`: the symplectic complements
  `W_q^ω` of the tangent images, as subspaces of the fibres of `f *ᵖ TM`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.IsIsotropicMap.symplecticNormalPrebundle`: the
  symplectic normal bundle `W^ω ⧸ W` of a smooth isotropic immersion, as a vector prebundle
  with fibres `ω.ReducedSpace (ω.orthogonal W_q)`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.IsIsotropicMap.ContMDiffSymplecticNormalMap`: a family
  of maps of the fibres over `φ : Q₀ → Q₁` is smooth as a map of symplectic normal bundles.

## Main results

All in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `mem_orthogonalRangeMFDeriv_iff`: membership in `orthogonalRangeMFDeriv`.
* `contMDiffVectorBundle_orthogonalRangeMFDeriv`: the symplectic complements of the tangent
  images form a smooth vector bundle.
* `IsIsotropicMap.hasLocalContMDiffSubbundleFrames_ker_restrict_orthogonal`: the tangent images
  have smooth local frames inside it.
* `IsIsotropicMap.symplecticNormalPrebundle_eq`: the symplectic normal bundle is the quotient
  prebundle of the bundle of the `W_q^ω` by the tangent images.
* `IsIsotropicMap.contMDiffVectorBundle_symplecticNormalPrebundle`: it is a smooth vector bundle
  of rank `dim M - 2 dim Q`.
* `IsIsotropicMap.contMDiffOn_reduction_symplecticNormal`: the reduced form of two smooth
  sections of the symplectic normal bundle is a smooth function.
* `contMDiff_totalSpace_orthogonalRangeMFDeriv_of_lift`: a smooth lift `L` over `φ` that maps
  the symplectic complements into each other is a smooth map of their bundles.
* `IsIsotropicMap.contMDiff_totalSpace_symplecticNormal_of_lift`: a smooth lift `L` over `φ`
  induces a smooth map of symplectic normal bundles.
* `IsIsotropicMap.exists_lift_of_contMDiff_totalSpace_symplecticNormal`: a smooth map of
  symplectic normal bundles over `φ`, linear on the fibres, is induced by a smooth lift `L`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §3.4,
  where the symplectic normal bundle `(TQ)^ω ⧸ TQ` of an isotropic submanifold is the normal
  data of the isotropic neighbourhood theorem.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 10
  (local frame criteria for subbundles and quotient bundles).
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff Topology

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E H M EQ HQ Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [FiniteDimensional ℝ EQ]
  [TopologicalSpace HQ] {J : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q]
  [IsManifold J ∞ Q] {K : Type*} [FunLike K Q M] [ContinuousMapClass K Q M]
  {σ : SmoothTwoForm I M}

variable (J) in
/-- The symplectic complements `W_q^ω` of the tangent images `W_q = df_q(T_q Q)` of a map
`f : Q → M`, for `ω = σ_{f q}`, as subspaces of the fibres of the pull-back `f *ᵖ TM`. -/
abbrev orthogonalRangeMFDeriv (hσ : σ.IsNondegenerate) (f : Q → M) (q : Q) :
    Submodule ℝ ((f *ᵖ (TangentSpace I)) q) :=
  (hσ.symplecticFormAt (f q)).orthogonal (mfderiv J I f q).range

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ EQ] [IsManifold J ∞ Q] in
/-- A vector `w` of the fibre of `f *ᵖ TM` at `q` lies in `orthogonalRangeMFDeriv J hσ f q`
exactly when `σ_{f q} v w = 0` for every `v` in the tangent image `df_q(T_q Q)`. -/
theorem mem_orthogonalRangeMFDeriv_iff (hσ : σ.IsNondegenerate) {f : Q → M} {q : Q}
    {w : (f *ᵖ (TangentSpace I)) q} :
    w ∈ orthogonalRangeMFDeriv J hσ f q ↔
      ∀ v ∈ (mfderiv J I f q).range, hσ.symplecticFormAt (f q) v w = 0 :=
  SymplecticForm.mem_orthogonal_iff (V := TangentSpace I (f q))

/-- **The bundle of symplectic complements is a smooth vector bundle.** For a smooth map
`f : Q → M` with injective derivatives and a nondegenerate two-form `σ`, the symplectic
complements `W_q^ω` of the tangent images, with the subspace topology of `f *ᵖ TM` and the atlas
of their smooth local frames
(`TauCeti.SmoothTwoForm.IsNondegenerate.hasLocalContMDiffSubbundleFrames_orthogonal_range_mfderiv`),
form a smooth vector bundle of rank `dim M - dim Q`. -/
theorem contMDiffVectorBundle_orthogonalRangeMFDeriv (hσ : σ.IsNondegenerate) {f : K}
    (hf : ContMDiff J I ∞ f) (hinj : ∀ q, Function.Injective (mfderiv J I f q)) :
    letI := subbundleTopology E (E := (f : Q → M) *ᵖ (TangentSpace I))
      (F' := Fin (finrank ℝ E - finrank ℝ EQ) → ℝ)
      (orthogonalRangeMFDeriv J hσ f)
    letI := (hσ.hasLocalContMDiffSubbundleFrames_orthogonal_range_mfderiv hf hinj).fiberBundle
    letI := (hσ.hasLocalContMDiffSubbundleFrames_orthogonal_range_mfderiv hf hinj).vectorBundle
    ContMDiffVectorBundle ∞ (Fin (finrank ℝ E - finrank ℝ EQ) → ℝ)
      (fun q ↦ orthogonalRangeMFDeriv J hσ f q) J := by
  have := Bundle.Pullback.contMDiffVectorBundle (n := ∞) (F := E) (E := TangentSpace I)
    (IB := I) (IB' := J) hf
  exact (hσ.hasLocalContMDiffSubbundleFrames_orthogonal_range_mfderiv hf hinj).contMDiffVectorBundle

/-- **The tangent images form a smooth subbundle of the symplectic complements.** For a smooth
isotropic map `f : Q → M` with injective derivatives, the radicals of the symplectic complements
`W_q^ω` of the tangent images, that is the kernels of the restrictions of `ω = σ_{f q}` to the
`W_q^ω`, have smooth local frames of size `dim Q` in the bundle of the `W_q^ω`
(`TauCeti.SmoothTwoForm.IsNondegenerate.contMDiffVectorBundle_orthogonalRangeMFDeriv`). These
radicals are the tangent images `W_q`, read in `W_q^ω`. -/
theorem IsIsotropicMap.hasLocalContMDiffSubbundleFrames_ker_restrict_orthogonal
    {hσ : σ.IsNondegenerate} {f : K} (h : hσ.IsIsotropicMap J f) (hf : ContMDiff J I ∞ f)
    (hinj : ∀ q, Function.Injective (mfderiv J I f q)) :
    letI := subbundleTopology E (E := (f : Q → M) *ᵖ (TangentSpace I))
      (F' := Fin (finrank ℝ E - finrank ℝ EQ) → ℝ)
      (orthogonalRangeMFDeriv J hσ f)
    letI := (hσ.hasLocalContMDiffSubbundleFrames_orthogonal_range_mfderiv hf hinj).fiberBundle
    HasLocalContMDiffSubbundleFrames J ∞ (Fin (finrank ℝ E - finrank ℝ EQ) → ℝ)
      (Fin (finrank ℝ EQ))
      (E := fun q ↦ orthogonalRangeMFDeriv J hσ f q)
      fun q ↦ LinearMap.ker ((hσ.symplecticFormAt (f q)).toBilinForm.restrict
        ((hσ.symplecticFormAt (f q)).orthogonal (mfderiv J I f q).range)) := by
  have := Bundle.Pullback.contMDiffVectorBundle (n := ∞) (F := E) (E := TangentSpace I)
    (IB := I) (IB' := J) hf
  have hW := hσ.hasLocalContMDiffSubbundleFrames_orthogonal_range_mfderiv hf hinj
  let := subbundleTopology E (E := (f : Q → M) *ᵖ (TangentSpace I))
    (F' := Fin (finrank ℝ E - finrank ℝ EQ) → ℝ)
    (orthogonalRangeMFDeriv J hσ f)
  let := hW.fiberBundle
  -- The radicals are the tangent images, read in their symplectic complements.
  have hker (q : Q) : (mfderiv J I f q).range.comap
      ((hσ.symplecticFormAt (f q)).orthogonal (mfderiv J I f q).range).subtype =
      LinearMap.ker ((hσ.symplecticFormAt (f q)).toBilinForm.restrict
        ((hσ.symplecticFormAt (f q)).orthogonal (mfderiv J I f q).range)) := by
    rw [SymplecticForm.ker_restrict_orthogonal, h.range_mfderiv_inf_orthogonal q]
  exact funext hker ▸ hW.comap_subtype
    (ContMDiff.hasLocalContMDiffSubbundleFrames_range_mfderiv (m := ∞) hf (by simp) hinj)
    h.range_mfderiv_le_orthogonal

/-- **The symplectic normal bundle of an isotropic immersion.** Let `f : Q → M` be a smooth
isotropic map with injective derivatives into a manifold with a nondegenerate two-form `σ`, and
suppose `2 dim Q ≤ dim M`, as holds when `Q` is nonempty
(`TauCeti.SmoothTwoForm.IsNondegenerate.IsIsotropicMap.two_mul_finrank_le`). The symplectic
normal spaces `ω.ReducedSpace (ω.orthogonal W_q) = W_q^ω ⧸ W_q`, for `ω = σ_{f q}` and the
tangent image `W_q`, form a vector prebundle over `Q` of rank `dim M - 2 dim Q`: the quotient of
the bundle of the `W_q^ω` by the tangent images (`IsIsotropicMap.symplecticNormalPrebundle_eq`).
It is a smooth vector bundle (`IsIsotropicMap.contMDiffVectorBundle_symplecticNormalPrebundle`).

The class of `v : W_q^ω` in its fibre is `Submodule.Quotient.mk v`; two classes agree exactly
when the vectors differ by an element of `W_q`
(`TauCeti.SymplecticForm.ReducedSpace.mk_eq_mk_iff_sub_mem`). -/
def IsIsotropicMap.symplecticNormalPrebundle {hσ : σ.IsNondegenerate} {f : K}
    (h : hσ.IsIsotropicMap J f) (hf : ContMDiff J I ∞ f)
    (hinj : ∀ q, Function.Injective (mfderiv J I f q))
    (hdim : 2 * finrank ℝ EQ ≤ finrank ℝ E) :
    VectorPrebundle ℝ (Fin (finrank ℝ E - 2 * finrank ℝ EQ) → ℝ) fun q ↦
      (hσ.symplecticFormAt (f q)).ReducedSpace
        ((hσ.symplecticFormAt (f q)).orthogonal (mfderiv J I f q).range) :=
  letI := subbundleTopology E (E := (f : Q → M) *ᵖ (TangentSpace I))
    (F' := Fin (finrank ℝ E - finrank ℝ EQ) → ℝ)
    (orthogonalRangeMFDeriv J hσ f)
  letI := (hσ.hasLocalContMDiffSubbundleFrames_orthogonal_range_mfderiv hf hinj).fiberBundle
  letI := (hσ.hasLocalContMDiffSubbundleFrames_orthogonal_range_mfderiv hf hinj).vectorBundle
  have := contMDiffVectorBundle_orthogonalRangeMFDeriv hσ hf hinj
  (h.hasLocalContMDiffSubbundleFrames_ker_restrict_orthogonal hf hinj).quotientPrebundle
    (by simp only [Fintype.card_fin, finrank_fin_fun]; omega)

/-- **The symplectic normal bundle is a quotient bundle.** The prebundle
`IsIsotropicMap.symplecticNormalPrebundle` is the quotient prebundle of the bundle of the
symplectic complements `W_q^ω` by the smooth subbundle of the tangent images
(`IsIsotropicMap.hasLocalContMDiffSubbundleFrames_ker_restrict_orthogonal`).
So Tau Ceti's smoothness criteria for the quotient map and for local lifts of sections
(`TauCeti.HasLocalContMDiffSubbundleFrames.contMDiff_totalSpace_mkQ`,
`TauCeti.HasLocalContMDiffSubbundleFrames.exists_contMDiffOn_mk_eq`) apply to it. -/
theorem IsIsotropicMap.symplecticNormalPrebundle_eq {hσ : σ.IsNondegenerate} {f : K}
    (h : hσ.IsIsotropicMap J f) (hf : ContMDiff J I ∞ f)
    (hinj : ∀ q, Function.Injective (mfderiv J I f q))
    (hdim : 2 * finrank ℝ EQ ≤ finrank ℝ E) :
    letI := subbundleTopology E (E := (f : Q → M) *ᵖ (TangentSpace I))
      (F' := Fin (finrank ℝ E - finrank ℝ EQ) → ℝ)
      (orthogonalRangeMFDeriv J hσ f)
    letI := (hσ.hasLocalContMDiffSubbundleFrames_orthogonal_range_mfderiv hf hinj).fiberBundle
    letI := (hσ.hasLocalContMDiffSubbundleFrames_orthogonal_range_mfderiv hf hinj).vectorBundle
    haveI := contMDiffVectorBundle_orthogonalRangeMFDeriv hσ hf hinj
    h.symplecticNormalPrebundle hf hinj hdim =
      (h.hasLocalContMDiffSubbundleFrames_ker_restrict_orthogonal hf hinj).quotientPrebundle
        (by simp only [Fintype.card_fin, finrank_fin_fun]; omega) :=
  (rfl)

/-- **The symplectic normal bundle is a smooth vector bundle.** For a smooth isotropic map
`f : Q → M` with injective derivatives into a manifold with a nondegenerate two-form, with
`2 dim Q ≤ dim M`, the symplectic normal spaces `ω.ReducedSpace (ω.orthogonal W_q)`, with the
topology and atlas of `IsIsotropicMap.symplecticNormalPrebundle`, form a smooth vector
bundle of rank `dim M - 2 dim Q` over `Q`. -/
theorem IsIsotropicMap.contMDiffVectorBundle_symplecticNormalPrebundle
    {hσ : σ.IsNondegenerate} {f : K} (h : hσ.IsIsotropicMap J f) (hf : ContMDiff J I ∞ f)
    (hinj : ∀ q, Function.Injective (mfderiv J I f q))
    (hdim : 2 * finrank ℝ EQ ≤ finrank ℝ E) :
    letI := (h.symplecticNormalPrebundle hf hinj hdim).totalSpaceTopology
    letI := (h.symplecticNormalPrebundle hf hinj hdim).toFiberBundle
    letI := (h.symplecticNormalPrebundle hf hinj hdim).toVectorBundle
    ContMDiffVectorBundle ∞ (Fin (finrank ℝ E - 2 * finrank ℝ EQ) → ℝ)
      (fun q ↦ (hσ.symplecticFormAt (f q)).ReducedSpace
        ((hσ.symplecticFormAt (f q)).orthogonal (mfderiv J I f q).range)) J := by
  let := subbundleTopology E (E := (f : Q → M) *ᵖ (TangentSpace I))
    (F' := Fin (finrank ℝ E - finrank ℝ EQ) → ℝ)
    (orthogonalRangeMFDeriv J hσ f)
  let := (hσ.hasLocalContMDiffSubbundleFrames_orthogonal_range_mfderiv hf hinj).fiberBundle
  let := (hσ.hasLocalContMDiffSubbundleFrames_orthogonal_range_mfderiv hf hinj).vectorBundle
  have := contMDiffVectorBundle_orthogonalRangeMFDeriv hσ hf hinj
  rw [h.symplecticNormalPrebundle_eq hf hinj hdim]
  exact (h.hasLocalContMDiffSubbundleFrames_ker_restrict_orthogonal hf hinj
    ).contMDiffVectorBundle_quotientPrebundle _

/-- **The reduced form on the symplectic normal bundle is smooth.** Let `f : Q → M` be a smooth
isotropic map with injective derivatives into a manifold with a nondegenerate two-form `σ`, with
`2 dim Q ≤ dim M`, and let `s`, `t` be sections of its symplectic normal bundle
(`IsIsotropicMap.symplecticNormalPrebundle`) that are smooth on an open set `U`, as maps into its
total space. Then `q ↦ ω_q.reduction (W_q^ω) (s q) (t q)`, for `ω_q = σ_{f q}` and the tangent
image `W_q`, is a smooth real function on `U`. -/
theorem IsIsotropicMap.contMDiffOn_reduction_symplecticNormal {hσ : σ.IsNondegenerate} {f : K}
    (h : hσ.IsIsotropicMap J f) (hf : ContMDiff J I ∞ f)
    (hinj : ∀ q, Function.Injective (mfderiv J I f q))
    (hdim : 2 * finrank ℝ EQ ≤ finrank ℝ E) {U : Set Q} (hU : IsOpen U)
    {s t : Π q, (hσ.symplecticFormAt (f q)).ReducedSpace
      ((hσ.symplecticFormAt (f q)).orthogonal (mfderiv J I f q).range)}
    (hs : letI := (h.symplecticNormalPrebundle hf hinj hdim).totalSpaceTopology
      letI := (h.symplecticNormalPrebundle hf hinj hdim).toFiberBundle
      ContMDiffOn J (J.prod 𝓘(ℝ, Fin (finrank ℝ E - 2 * finrank ℝ EQ) → ℝ)) ∞
        (fun q ↦ TotalSpace.mk' (Fin (finrank ℝ E - 2 * finrank ℝ EQ) → ℝ)
          (E := fun q ↦ (hσ.symplecticFormAt (f q)).ReducedSpace
            ((hσ.symplecticFormAt (f q)).orthogonal (mfderiv J I f q).range)) q (s q)) U)
    (ht : letI := (h.symplecticNormalPrebundle hf hinj hdim).totalSpaceTopology
      letI := (h.symplecticNormalPrebundle hf hinj hdim).toFiberBundle
      ContMDiffOn J (J.prod 𝓘(ℝ, Fin (finrank ℝ E - 2 * finrank ℝ EQ) → ℝ)) ∞
        (fun q ↦ TotalSpace.mk' (Fin (finrank ℝ E - 2 * finrank ℝ EQ) → ℝ)
          (E := fun q ↦ (hσ.symplecticFormAt (f q)).ReducedSpace
            ((hσ.symplecticFormAt (f q)).orthogonal (mfderiv J I f q).range)) q (t q)) U) :
    ContMDiffOn J 𝓘(ℝ) ∞ (fun q ↦ ((hσ.symplecticFormAt (f q)).reduction
      ((hσ.symplecticFormAt (f q)).orthogonal (mfderiv J I f q).range)) (s q) (t q)) U := by
  let := subbundleTopology E (E := (f : Q → M) *ᵖ (TangentSpace I))
    (F' := Fin (finrank ℝ E - finrank ℝ EQ) → ℝ)
    (orthogonalRangeMFDeriv J hσ f)
  have hW := hσ.hasLocalContMDiffSubbundleFrames_orthogonal_range_mfderiv hf hinj
  let := hW.fiberBundle
  let := hW.vectorBundle
  have := contMDiffVectorBundle_orthogonalRangeMFDeriv hσ hf hinj
  have := Bundle.Pullback.contMDiffVectorBundle (n := ∞) (F := E) (E := TangentSpace I)
    (IB := I) (IB' := J) hf
  have hV := h.hasLocalContMDiffSubbundleFrames_ker_restrict_orthogonal hf hinj
  rw [h.symplecticNormalPrebundle_eq hf hinj hdim] at hs ht
  -- A point of the bundle of the `W_q^ω` is a tangent vector of `M` at `f q`.
  have hlift := (Bundle.Pullback.contMDiff_lift f hf).comp hW.contMDiff_totalSpace_inclusion
  intro q₀ hq₀
  -- Near `q₀`, `s` and `t` are classes of smooth sections `a` and `b` of the bundle of the `W^ω`.
  obtain ⟨U₁, hU₁, hq₁, -, a, ha, has⟩ := hV.exists_contMDiffOn_mk_eq _ hU hs hq₀
  obtain ⟨U₂, hU₂, hq₂, -, b, hb, hbt⟩ := hV.exists_contMDiffOn_mk_eq _ hU ht hq₀
  have hnhds : U₁ ∩ U₂ ∈ 𝓝 q₀ := (hU₁.inter hU₂).mem_nhds ⟨hq₁, hq₂⟩
  -- The form `σ` evaluated on the lifts is smooth at `q₀`.
  have hab := σ.contMDiffAt_eval₂ (b := fun q ↦ f q)
    (U := fun q ↦ ((a q : (f *ᵖ (TangentSpace I)) q) : TangentSpace I (f q)))
    (W := fun q ↦ ((b q : (f *ᵖ (TangentSpace I)) q) : TangentSpace I (f q)))
    (hlift.contMDiffAt.comp q₀ (ha.contMDiffAt (hU₁.mem_nhds hq₁)))
    (hlift.contMDiffAt.comp q₀ (hb.contMDiffAt (hU₂.mem_nhds hq₂)))
  -- On `U₁ ∩ U₂` the reduced form of `s` and `t` is `σ` of the lifts.
  have hval {q : Q} (hq : q ∈ U₁ ∩ U₂) :
      (hσ.symplecticFormAt (f q)).reduction
          ((hσ.symplecticFormAt (f q)).orthogonal (mfderiv J I f q).range) (s q) (t q) =
        σ.eval₂ (f q) (a q : (f *ᵖ (TangentSpace I)) q) (b q : (f *ᵖ (TangentSpace I)) q) := by
    rw [← has q hq.1, ← hbt q hq.2]
    exact (SymplecticForm.reduction_mk _ _ _ _).trans (hσ.symplecticFormAt_apply _ _ _)
  refine ((Trivial.contMDiffAt_mk_iff.1 hab).2.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hnhds] with q hq
  exact hval hq

section Map

variable {E₀ H₀ M₀ EQ₀ HQ₀ Q₀ E₁ H₁ M₁ EQ₁ HQ₁ Q₁ : Type*}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace M₀]
  [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
  [NormedAddCommGroup EQ₀] [NormedSpace ℝ EQ₀] [FiniteDimensional ℝ EQ₀]
  [TopologicalSpace HQ₀] {J₀ : ModelWithCorners ℝ EQ₀ HQ₀} [TopologicalSpace Q₀]
  [ChartedSpace HQ₀ Q₀] [IsManifold J₀ ∞ Q₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁]
  [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  [NormedAddCommGroup EQ₁] [NormedSpace ℝ EQ₁] [FiniteDimensional ℝ EQ₁]
  [TopologicalSpace HQ₁] {J₁ : ModelWithCorners ℝ EQ₁ HQ₁} [TopologicalSpace Q₁]
  [ChartedSpace HQ₁ Q₁] [IsManifold J₁ ∞ Q₁]
  {K₀ K₁ K : Type*} [FunLike K₀ Q₀ M₀] [ContinuousMapClass K₀ Q₀ M₀]
  [FunLike K₁ Q₁ M₁] [ContinuousMapClass K₁ Q₁ M₁] [FunLike K Q₀ M₁] [ContinuousMapClass K Q₀ M₁]
  {σ₀ : SmoothTwoForm I₀ M₀} {σ₁ : SmoothTwoForm I₁ M₁}

/-- **A smooth lift maps symplectic complements smoothly.** Let `f₀ : Q₀ → M₀` and
`f₁ : Q₁ → M₁` be smooth maps with injective derivatives, for nondegenerate two-forms `σ₀` and
`σ₁`, and let `φ : Q₀ → Q₁` be smooth. Let `L q : T_{f₀ q} M₀ →L[ℝ] T_{f₁ (φ q)} M₁` be a smooth
section over `Q₀` of the bundle of linear maps from `f₀ *ᵖ TM₀` to `g *ᵖ TM₁`, for any map `g`
equal to `f₁ ∘ φ`, that maps the symplectic complement `W₀^ω` of the tangent image of `f₀` at
`q` into that `W₁^ω` of `f₁` at `φ q`. Then `⟨q, v⟩ ↦ ⟨φ q, L q v⟩` is a smooth map from the
bundle of the `W₀^ω` to that of the `W₁^ω`, both with the structures of
`TauCeti.SmoothTwoForm.IsNondegenerate.contMDiffVectorBundle_orthogonalRangeMFDeriv`. -/
theorem contMDiff_totalSpace_orthogonalRangeMFDeriv_of_lift (hσ₀ : σ₀.IsNondegenerate)
    (hσ₁ : σ₁.IsNondegenerate) {f₀ : K₀} {f₁ : K₁} (hf₀ : ContMDiff J₀ I₀ ∞ f₀)
    (hinj₀ : ∀ q, Function.Injective (mfderiv J₀ I₀ f₀ q)) (hf₁ : ContMDiff J₁ I₁ ∞ f₁)
    (hinj₁ : ∀ q, Function.Injective (mfderiv J₁ I₁ f₁ q))
    {φ : Q₀ → Q₁} (hφ : ContMDiff J₀ J₁ ∞ φ) {g : K} (hg : ∀ q, g q = f₁ (φ q))
    (L : ∀ q, TangentSpace I₀ (f₀ q) →L[ℝ] TangentSpace I₁ (f₁ (φ q)))
    (hLs : ContMDiff J₀ (J₀.prod 𝓘(ℝ, E₀ →L[ℝ] E₁)) ∞ (fun q ↦ TotalSpace.mk' (E₀ →L[ℝ] E₁)
      (E := fun q ↦ ((f₀ : Q₀ → M₀) *ᵖ (TangentSpace I₀)) q →L[ℝ]
        ((g : Q₀ → M₁) *ᵖ (TangentSpace I₁)) q) q (L q)))
    (hL : ∀ q, ∀ v ∈ orthogonalRangeMFDeriv J₀ hσ₀ f₀ q,
      L q v ∈ orthogonalRangeMFDeriv J₁ hσ₁ f₁ (φ q)) :
    letI := subbundleTopology E₀ (E := (f₀ : Q₀ → M₀) *ᵖ (TangentSpace I₀))
      (F' := Fin (finrank ℝ E₀ - finrank ℝ EQ₀) → ℝ) (orthogonalRangeMFDeriv J₀ hσ₀ f₀)
    letI := (hσ₀.hasLocalContMDiffSubbundleFrames_orthogonal_range_mfderiv hf₀ hinj₀).fiberBundle
    letI := subbundleTopology E₁ (E := (f₁ : Q₁ → M₁) *ᵖ (TangentSpace I₁))
      (F' := Fin (finrank ℝ E₁ - finrank ℝ EQ₁) → ℝ) (orthogonalRangeMFDeriv J₁ hσ₁ f₁)
    letI := (hσ₁.hasLocalContMDiffSubbundleFrames_orthogonal_range_mfderiv hf₁ hinj₁).fiberBundle
    ContMDiff (J₀.prod 𝓘(ℝ, Fin (finrank ℝ E₀ - finrank ℝ EQ₀) → ℝ))
      (J₁.prod 𝓘(ℝ, Fin (finrank ℝ E₁ - finrank ℝ EQ₁) → ℝ)) ∞
      (fun p : TotalSpace (Fin (finrank ℝ E₀ - finrank ℝ EQ₀) → ℝ)
          (fun q ↦ orthogonalRangeMFDeriv J₀ hσ₀ f₀ q) ↦
        (⟨φ p.proj, ⟨L p.proj p.snd.val, hL p.proj _ p.snd.property⟩⟩ :
          TotalSpace (Fin (finrank ℝ E₁ - finrank ℝ EQ₁) → ℝ)
            fun q ↦ orthogonalRangeMFDeriv J₁ hσ₁ f₁ q)) := by
  have hgs : ContMDiff J₀ I₁ ∞ g := (hf₁.comp hφ).congr fun q ↦ hg q
  have := Bundle.Pullback.contMDiffVectorBundle (n := ∞) (F := E₀) (E := TangentSpace I₀)
    (IB := I₀) (IB' := J₀) hf₀
  have := Bundle.Pullback.contMDiffVectorBundle (n := ∞) (F := E₁) (E := TangentSpace I₁)
    (IB := I₁) (IB' := J₁) hf₁
  let := subbundleTopology E₀ (E := (f₀ : Q₀ → M₀) *ᵖ (TangentSpace I₀))
    (F' := Fin (finrank ℝ E₀ - finrank ℝ EQ₀) → ℝ) (orthogonalRangeMFDeriv J₀ hσ₀ f₀)
  have hW₀ := hσ₀.hasLocalContMDiffSubbundleFrames_orthogonal_range_mfderiv hf₀ hinj₀
  let := hW₀.fiberBundle
  let := hW₀.vectorBundle
  have := contMDiffVectorBundle_orthogonalRangeMFDeriv hσ₀ hf₀ hinj₀
  let := subbundleTopology E₁ (E := (f₁ : Q₁ → M₁) *ᵖ (TangentSpace I₁))
    (F' := Fin (finrank ℝ E₁ - finrank ℝ EQ₁) → ℝ) (orthogonalRangeMFDeriv J₁ hσ₁ f₁)
  have hW₁ := hσ₁.hasLocalContMDiffSubbundleFrames_orthogonal_range_mfderiv hf₁ hinj₁
  let := hW₁.fiberBundle
  -- Apply the section `L` to the inclusion of the `W₀^ω` into `f₀ *ᵖ TM₀`.
  have hLp : ContMDiff (J₀.prod 𝓘(ℝ, Fin (finrank ℝ E₀ - finrank ℝ EQ₀) → ℝ))
      (J₀.prod 𝓘(ℝ, E₀ →L[ℝ] E₁)) ∞
      (fun p : TotalSpace (Fin (finrank ℝ E₀ - finrank ℝ EQ₀) → ℝ)
          (fun q ↦ orthogonalRangeMFDeriv J₀ hσ₀ f₀ q) ↦ TotalSpace.mk' (E₀ →L[ℝ] E₁)
        (E := fun q ↦ ((f₀ : Q₀ → M₀) *ᵖ (TangentSpace I₀)) q →L[ℝ]
          ((g : Q₀ → M₁) *ᵖ (TangentSpace I₁)) q) p.proj (L p.proj)) :=
    hLs.comp (contMDiff_proj _)
  have happ := ContMDiff.clm_bundle_apply (F₂ := E₁)
    (E₂ := (g : Q₀ → M₁) *ᵖ (TangentSpace I₁)) (b := TotalSpace.proj)
    (ϕ := fun p ↦ L p.proj) hLp hW₀.contMDiff_totalSpace_inclusion
  -- Push the result into `TM₁` along `g` and read it in `f₁ *ᵖ TM₁` over `φ`.
  have hw : ContMDiff (J₀.prod 𝓘(ℝ, Fin (finrank ℝ E₀ - finrank ℝ EQ₀) → ℝ))
      (J₁.prod 𝓘(ℝ, E₁)) ∞
      (fun p : TotalSpace (Fin (finrank ℝ E₀ - finrank ℝ EQ₀) → ℝ)
          (fun q ↦ orthogonalRangeMFDeriv J₀ hσ₀ f₀ q) ↦
        (⟨φ p.proj, L p.proj p.snd.val⟩ :
          TotalSpace E₁ ((f₁ : Q₁ → M₁) *ᵖ (TangentSpace I₁)))) := by
    refine (Bundle.Pullback.contMDiff_iff f₁ hf₁).2 ⟨hφ.comp (contMDiff_proj _), ?_⟩
    refine ((Bundle.Pullback.contMDiff_lift g hgs).comp happ).congr fun p ↦ ?_
    exact congrArg (fun x ↦ (⟨x, L p.proj p.snd.val⟩ : TangentBundle I₁ M₁))
      (hg p.proj).symm
  -- Restrict to the `W₁^ω`.
  exact hW₁.contMDiff_totalSpace_mk le_rfl hw fun p ↦ hL p.proj _ p.snd.property

/-- **Smooth maps of symplectic normal bundles.** Let `f₀ : Q₀ → M₀` and `f₁ : Q₁ → M₁` be
smooth isotropic maps with injective derivatives, for nondegenerate two-forms `σ₀` and `σ₁`,
with `2 dim Qⱼ ≤ dim Mⱼ`, let `φ : Q₀ → Q₁` be a map, and let `Φ q` be maps from the symplectic
normal space of `f₀` at `q` to that of `f₁` at `φ q`. The family `Φ` is a smooth map of
symplectic normal bundles over `φ` when the map of total spaces `⟨q, x⟩ ↦ ⟨φ q, Φ q x⟩` is
smooth for the bundle structures `IsIsotropicMap.symplecticNormalPrebundle` of `f₀` and `f₁`.
Neither linearity of the `Φ q` nor smoothness of `φ` is part of the definition. -/
def IsIsotropicMap.ContMDiffSymplecticNormalMap
    {hσ₀ : σ₀.IsNondegenerate} {hσ₁ : σ₁.IsNondegenerate} {f₀ : K₀} {f₁ : K₁}
    (h₀ : hσ₀.IsIsotropicMap J₀ f₀) (hf₀ : ContMDiff J₀ I₀ ∞ f₀)
    (hinj₀ : ∀ q, Function.Injective (mfderiv J₀ I₀ f₀ q))
    (hdim₀ : 2 * finrank ℝ EQ₀ ≤ finrank ℝ E₀)
    (h₁ : hσ₁.IsIsotropicMap J₁ f₁) (hf₁ : ContMDiff J₁ I₁ ∞ f₁)
    (hinj₁ : ∀ q, Function.Injective (mfderiv J₁ I₁ f₁ q))
    (hdim₁ : 2 * finrank ℝ EQ₁ ≤ finrank ℝ E₁) (φ : Q₀ → Q₁)
    (Φ : ∀ q, (hσ₀.symplecticFormAt (f₀ q)).ReducedSpace
        ((hσ₀.symplecticFormAt (f₀ q)).orthogonal (mfderiv J₀ I₀ f₀ q).range) →
      (hσ₁.symplecticFormAt (f₁ (φ q))).ReducedSpace
        ((hσ₁.symplecticFormAt (f₁ (φ q))).orthogonal (mfderiv J₁ I₁ f₁ (φ q)).range)) : Prop :=
  letI := (h₀.symplecticNormalPrebundle hf₀ hinj₀ hdim₀).totalSpaceTopology
  letI := (h₀.symplecticNormalPrebundle hf₀ hinj₀ hdim₀).toFiberBundle
  letI := (h₁.symplecticNormalPrebundle hf₁ hinj₁ hdim₁).totalSpaceTopology
  letI := (h₁.symplecticNormalPrebundle hf₁ hinj₁ hdim₁).toFiberBundle
  ContMDiff (J₀.prod 𝓘(ℝ, Fin (finrank ℝ E₀ - 2 * finrank ℝ EQ₀) → ℝ))
    (J₁.prod 𝓘(ℝ, Fin (finrank ℝ E₁ - 2 * finrank ℝ EQ₁) → ℝ)) ∞
    (fun p : TotalSpace (Fin (finrank ℝ E₀ - 2 * finrank ℝ EQ₀) → ℝ)
        (fun q ↦ (hσ₀.symplecticFormAt (f₀ q)).ReducedSpace
          ((hσ₀.symplecticFormAt (f₀ q)).orthogonal (mfderiv J₀ I₀ f₀ q).range)) ↦
      TotalSpace.mk' (Fin (finrank ℝ E₁ - 2 * finrank ℝ EQ₁) → ℝ)
        (E := fun q ↦ (hσ₁.symplecticFormAt (f₁ q)).ReducedSpace
          ((hσ₁.symplecticFormAt (f₁ q)).orthogonal (mfderiv J₁ I₁ f₁ q).range))
        (φ p.proj) (Φ p.proj p.snd))

theorem IsIsotropicMap.contMDiffSymplecticNormalMap_def
    {hσ₀ : σ₀.IsNondegenerate} {hσ₁ : σ₁.IsNondegenerate} {f₀ : K₀} {f₁ : K₁}
    (h₀ : hσ₀.IsIsotropicMap J₀ f₀) (hf₀ : ContMDiff J₀ I₀ ∞ f₀)
    (hinj₀ : ∀ q, Function.Injective (mfderiv J₀ I₀ f₀ q))
    (hdim₀ : 2 * finrank ℝ EQ₀ ≤ finrank ℝ E₀)
    (h₁ : hσ₁.IsIsotropicMap J₁ f₁) (hf₁ : ContMDiff J₁ I₁ ∞ f₁)
    (hinj₁ : ∀ q, Function.Injective (mfderiv J₁ I₁ f₁ q))
    (hdim₁ : 2 * finrank ℝ EQ₁ ≤ finrank ℝ E₁) (φ : Q₀ → Q₁)
    (Φ : ∀ q, (hσ₀.symplecticFormAt (f₀ q)).ReducedSpace
        ((hσ₀.symplecticFormAt (f₀ q)).orthogonal (mfderiv J₀ I₀ f₀ q).range) →
      (hσ₁.symplecticFormAt (f₁ (φ q))).ReducedSpace
        ((hσ₁.symplecticFormAt (f₁ (φ q))).orthogonal (mfderiv J₁ I₁ f₁ (φ q)).range)) :
    h₀.ContMDiffSymplecticNormalMap hf₀ hinj₀ hdim₀ h₁ hf₁ hinj₁ hdim₁ φ Φ ↔
      letI := (h₀.symplecticNormalPrebundle hf₀ hinj₀ hdim₀).totalSpaceTopology
      letI := (h₀.symplecticNormalPrebundle hf₀ hinj₀ hdim₀).toFiberBundle
      letI := (h₁.symplecticNormalPrebundle hf₁ hinj₁ hdim₁).totalSpaceTopology
      letI := (h₁.symplecticNormalPrebundle hf₁ hinj₁ hdim₁).toFiberBundle
      ContMDiff (J₀.prod 𝓘(ℝ, Fin (finrank ℝ E₀ - 2 * finrank ℝ EQ₀) → ℝ))
        (J₁.prod 𝓘(ℝ, Fin (finrank ℝ E₁ - 2 * finrank ℝ EQ₁) → ℝ)) ∞
        (fun p : TotalSpace (Fin (finrank ℝ E₀ - 2 * finrank ℝ EQ₀) → ℝ)
            (fun q ↦ (hσ₀.symplecticFormAt (f₀ q)).ReducedSpace
              ((hσ₀.symplecticFormAt (f₀ q)).orthogonal (mfderiv J₀ I₀ f₀ q).range)) ↦
          TotalSpace.mk' (Fin (finrank ℝ E₁ - 2 * finrank ℝ EQ₁) → ℝ)
            (E := fun q ↦ (hσ₁.symplecticFormAt (f₁ q)).ReducedSpace
              ((hσ₁.symplecticFormAt (f₁ q)).orthogonal (mfderiv J₁ I₁ f₁ q).range))
            (φ p.proj) (Φ p.proj p.snd)) :=
  Iff.rfl

/-- **A smooth lift induces a smooth map of symplectic normal bundles.** Let `f₀ : Q₀ → M₀` and
`f₁ : Q₁ → M₁` be smooth isotropic maps with injective derivatives, for nondegenerate two-forms
`σ₀` and `σ₁`, with `2 dim Qⱼ ≤ dim Mⱼ`, and let `φ : Q₀ → Q₁` be smooth. Write `Wⱼ` for the
tangent images. Let `L q : T_{f₀ q} M₀ →L[ℝ] T_{f₁ (φ q)} M₁` be a smooth section over `Q₀` of
the bundle of linear maps from `f₀ *ᵖ TM₀` to `g *ᵖ TM₁`, for any map `g` equal to `f₁ ∘ φ`,
that maps `W₀^ω` into `W₁^ω`, and let `Φ q` be maps from the symplectic normal space of `f₀` at
`q` to that of `f₁` at `φ q` with `Φ q [v] = [L q v]` for `v ∈ W₀^ω`. Then the map of total
spaces `⟨q, x⟩ ↦ ⟨φ q, Φ q x⟩` is smooth for the bundle structures
`IsIsotropicMap.symplecticNormalPrebundle` of `f₀` and `f₁`
(`IsIsotropicMap.ContMDiffSymplecticNormalMap`).

The hypotheses on `L` are those of
`TauCeti.SmoothTwoForm.IsNondegenerate.IsIsotropicMap.exists_symplectomorphism_opens_of_lift`,
with `g` the composite `f₁.compDiffeomorphOfBoundaryless φ _`. The maps `Φ q` need not
be given as linear maps, since `L q` determines them; they preserve the reduced forms when `L q`
preserves the forms on `W₀^ω` (`TauCeti.SymplecticForm.reduction_apply_apply_of_forall_mk_eq`). -/
theorem IsIsotropicMap.contMDiff_totalSpace_symplecticNormal_of_lift
    {hσ₀ : σ₀.IsNondegenerate} {hσ₁ : σ₁.IsNondegenerate} {f₀ : K₀} {f₁ : K₁}
    (h₀ : hσ₀.IsIsotropicMap J₀ f₀) (hf₀ : ContMDiff J₀ I₀ ∞ f₀)
    (hinj₀ : ∀ q, Function.Injective (mfderiv J₀ I₀ f₀ q))
    (hdim₀ : 2 * finrank ℝ EQ₀ ≤ finrank ℝ E₀)
    (h₁ : hσ₁.IsIsotropicMap J₁ f₁) (hf₁ : ContMDiff J₁ I₁ ∞ f₁)
    (hinj₁ : ∀ q, Function.Injective (mfderiv J₁ I₁ f₁ q))
    (hdim₁ : 2 * finrank ℝ EQ₁ ≤ finrank ℝ E₁)
    {φ : Q₀ → Q₁} (hφ : ContMDiff J₀ J₁ ∞ φ) {g : K} (hg : ∀ q, g q = f₁ (φ q))
    (L : ∀ q, TangentSpace I₀ (f₀ q) →L[ℝ] TangentSpace I₁ (f₁ (φ q)))
    (hLs : ContMDiff J₀ (J₀.prod 𝓘(ℝ, E₀ →L[ℝ] E₁)) ∞ (fun q ↦ TotalSpace.mk' (E₀ →L[ℝ] E₁)
      (E := fun q ↦ ((f₀ : Q₀ → M₀) *ᵖ (TangentSpace I₀)) q →L[ℝ]
        ((g : Q₀ → M₁) *ᵖ (TangentSpace I₁)) q) q (L q)))
    (hL : ∀ q, ∀ v ∈ (hσ₀.symplecticFormAt (f₀ q)).orthogonal (mfderiv J₀ I₀ f₀ q).range,
      L q v ∈ (hσ₁.symplecticFormAt (f₁ (φ q))).orthogonal (mfderiv J₁ I₁ f₁ (φ q)).range)
    (Φ : ∀ q, (hσ₀.symplecticFormAt (f₀ q)).ReducedSpace
        ((hσ₀.symplecticFormAt (f₀ q)).orthogonal (mfderiv J₀ I₀ f₀ q).range) →
      (hσ₁.symplecticFormAt (f₁ (φ q))).ReducedSpace
        ((hσ₁.symplecticFormAt (f₁ (φ q))).orthogonal (mfderiv J₁ I₁ f₁ (φ q)).range))
    (hLΦ : ∀ q v (hv : v ∈ (hσ₀.symplecticFormAt (f₀ q)).orthogonal (mfderiv J₀ I₀ f₀ q).range),
      Φ q (Submodule.Quotient.mk ⟨v, hv⟩) = Submodule.Quotient.mk ⟨L q v, hL q v hv⟩) :
    h₀.ContMDiffSymplecticNormalMap hf₀ hinj₀ hdim₀ h₁ hf₁ hinj₁ hdim₁ φ Φ := by
  rw [contMDiffSymplecticNormalMap_def]
  let := subbundleTopology E₀ (E := (f₀ : Q₀ → M₀) *ᵖ (TangentSpace I₀))
    (F' := Fin (finrank ℝ E₀ - finrank ℝ EQ₀) → ℝ) (orthogonalRangeMFDeriv J₀ hσ₀ f₀)
  have hW₀ := hσ₀.hasLocalContMDiffSubbundleFrames_orthogonal_range_mfderiv hf₀ hinj₀
  let := hW₀.fiberBundle
  let := hW₀.vectorBundle
  have := contMDiffVectorBundle_orthogonalRangeMFDeriv hσ₀ hf₀ hinj₀
  let := subbundleTopology E₁ (E := (f₁ : Q₁ → M₁) *ᵖ (TangentSpace I₁))
    (F' := Fin (finrank ℝ E₁ - finrank ℝ EQ₁) → ℝ) (orthogonalRangeMFDeriv J₁ hσ₁ f₁)
  have hW₁ := hσ₁.hasLocalContMDiffSubbundleFrames_orthogonal_range_mfderiv hf₁ hinj₁
  let := hW₁.fiberBundle
  let := hW₁.vectorBundle
  have := contMDiffVectorBundle_orthogonalRangeMFDeriv hσ₁ hf₁ hinj₁
  have hV₀ := h₀.hasLocalContMDiffSubbundleFrames_ker_restrict_orthogonal hf₀ hinj₀
  have hV₁ := h₁.hasLocalContMDiffSubbundleFrames_ker_restrict_orthogonal hf₁ hinj₁
  -- The restriction of `L q` to the symplectic complements.
  let ϕ (q : Q₀) : orthogonalRangeMFDeriv J₀ hσ₀ f₀ q →ₗ[ℝ]
      orthogonalRangeMFDeriv J₁ hσ₁ f₁ (φ q) :=
    (L q).toLinearMap.restrict (hL q)
  have hϕ_apply (q : Q₀) (u : orthogonalRangeMFDeriv J₀ hσ₀ f₀ q) :
      ϕ q u = ⟨L q u.val, hL q _ u.property⟩ :=
    LinearMap.restrict_apply (hL q) u
  -- Since `Φ q` is well defined on classes, `L q` maps the radical `W₀` into `W₁`.
  have hϕV (q : Q₀) := Submodule.le_comap_of_forall_mk_eq (f := ϕ q) (c := Φ q)
    fun u ↦ (hLΦ q u.val u.property).trans (congrArg _ (hϕ_apply q u).symm)
  -- The map of the bundles of symplectic complements is smooth.
  have hϕ := (contMDiff_totalSpace_orthogonalRangeMFDeriv_of_lift hσ₀ hσ₁ hf₀ hinj₀ hf₁ hinj₁
    hφ hg L hLs hL).congr fun p ↦ congrArg (TotalSpace.mk (φ p.proj)) (hϕ_apply p.proj p.snd)
  have hκ₀ : Fintype.card (Fin (finrank ℝ EQ₀)) +
      Fintype.card (Fin (finrank ℝ E₀ - 2 * finrank ℝ EQ₀)) =
        finrank ℝ (Fin (finrank ℝ E₀ - finrank ℝ EQ₀) → ℝ) := by
    simp only [Fintype.card_fin, finrank_fin_fun]; omega
  have hκ₁ : Fintype.card (Fin (finrank ℝ EQ₁)) +
      Fintype.card (Fin (finrank ℝ E₁ - 2 * finrank ℝ EQ₁)) =
        finrank ℝ (Fin (finrank ℝ E₁ - finrank ℝ EQ₁) → ℝ) := by
    simp only [Fintype.card_fin, finrank_fin_fun]; omega
  have hmap := hV₀.contMDiff_totalSpace_mapQ hκ₀ hV₁ hκ₁ (f := φ) ϕ hϕV hϕ
  rw [h₀.symplecticNormalPrebundle_eq hf₀ hinj₀ hdim₀,
    h₁.symplecticNormalPrebundle_eq hf₁ hinj₁ hdim₁]
  let := (hV₀.quotientPrebundle hκ₀).totalSpaceTopology
  let := (hV₀.quotientPrebundle hκ₀).toFiberBundle
  let := (hV₁.quotientPrebundle hκ₁).totalSpaceTopology
  let := (hV₁.quotientPrebundle hκ₁).toFiberBundle
  refine hmap.congr fun ⟨q, a⟩ ↦ ?_
  induction a using Submodule.Quotient.induction_on with
  | H u => exact congrArg (TotalSpace.mk (φ q)) (hLΦ q u.val u.property)

/-- **A smooth map of symplectic normal bundles has a smooth lift.** Let `f₀ : Q₀ → M₀` and
`f₁ : Q₁ → M₁` be smooth isotropic maps with injective derivatives from Hausdorff σ-compact
manifolds, for nondegenerate two-forms `σ₀` and `σ₁`, with `2 dim Qⱼ ≤ dim Mⱼ`, and let
`φ : Q₀ → Q₁` be smooth. Write `Wⱼ` for the tangent images. Let `Φ q` be linear maps from the
symplectic normal space of `f₀` at `q` to that of `f₁` at `φ q` whose map of total spaces
`⟨q, x⟩ ↦ ⟨φ q, Φ q x⟩` is smooth for the bundle structures
`IsIsotropicMap.symplecticNormalPrebundle` of `f₀` and `f₁`
(`IsIsotropicMap.ContMDiffSymplecticNormalMap`). Then there is a smooth section `L` over `Q₀`
of the bundle of linear maps from `f₀ *ᵖ TM₀` to `g *ᵖ TM₁`, for any map `g` equal to `f₁ ∘ φ`,
that maps `W₀^ω` into `W₁^ω` and induces `Φ`: `Φ q [v] = [L q v]` for `v ∈ W₀^ω`.
Nothing is assumed of the topologies of `M₀` and `M₁`.

These are the hypotheses on `L` of
`TauCeti.SmoothTwoForm.IsNondegenerate.IsIsotropicMap.exists_symplectomorphism_opens_of_lift`,
with `g` the composite `f₁.compDiffeomorphOfBoundaryless φ _`. The lift is
`L q = s₁ ∘ Φ q ∘ [·] ∘ P₀`, for the projection `P₀` of `f₀ *ᵖ TM₀` onto the `W₀^ω` along smooth
complements and a smooth linear splitting `s₁` of the quotient map `W₁^ω → W₁^ω ⧸ W₁` along
complements, where the complements have smooth frames and exist over the σ-compact bases
(`TauCeti.HasLocalContMDiffSubbundleFrames.exists_isCompl_hasLocalContMDiffSubbundleFrames`,
`TauCeti.HasLocalContMDiffSubbundleFrames.contMDiff_totalSpace_projectionOnto_of_isCompl`,
`TauCeti.HasLocalContMDiffSubbundleFrames.contMDiff_totalSpace_quotientEquivOfIsCompl`). The
converse is `IsIsotropicMap.contMDiff_totalSpace_symplecticNormal_of_lift`. -/
theorem IsIsotropicMap.exists_lift_of_contMDiff_totalSpace_symplecticNormal
    [T2Space Q₀] [SigmaCompactSpace Q₀] [T2Space Q₁] [SigmaCompactSpace Q₁]
    {hσ₀ : σ₀.IsNondegenerate} {hσ₁ : σ₁.IsNondegenerate} {f₀ : K₀} {f₁ : K₁}
    (h₀ : hσ₀.IsIsotropicMap J₀ f₀) (hf₀ : ContMDiff J₀ I₀ ∞ f₀)
    (hinj₀ : ∀ q, Function.Injective (mfderiv J₀ I₀ f₀ q))
    (hdim₀ : 2 * finrank ℝ EQ₀ ≤ finrank ℝ E₀)
    (h₁ : hσ₁.IsIsotropicMap J₁ f₁) (hf₁ : ContMDiff J₁ I₁ ∞ f₁)
    (hinj₁ : ∀ q, Function.Injective (mfderiv J₁ I₁ f₁ q))
    (hdim₁ : 2 * finrank ℝ EQ₁ ≤ finrank ℝ E₁)
    {φ : Q₀ → Q₁} (hφ : ContMDiff J₀ J₁ ∞ φ) {g : K} (hg : ∀ q, g q = f₁ (φ q))
    (Φ : ∀ q, (hσ₀.symplecticFormAt (f₀ q)).ReducedSpace
        ((hσ₀.symplecticFormAt (f₀ q)).orthogonal (mfderiv J₀ I₀ f₀ q).range) →ₗ[ℝ]
      (hσ₁.symplecticFormAt (f₁ (φ q))).ReducedSpace
        ((hσ₁.symplecticFormAt (f₁ (φ q))).orthogonal (mfderiv J₁ I₁ f₁ (φ q)).range))
    (hΦ : h₀.ContMDiffSymplecticNormalMap hf₀ hinj₀ hdim₀ h₁ hf₁ hinj₁ hdim₁ φ fun q ↦ Φ q) :
    ∃ L : ∀ q, TangentSpace I₀ (f₀ q) →L[ℝ] TangentSpace I₁ (f₁ (φ q)),
      ContMDiff J₀ (J₀.prod 𝓘(ℝ, E₀ →L[ℝ] E₁)) ∞ (fun q ↦ TotalSpace.mk' (E₀ →L[ℝ] E₁)
        (E := fun q ↦ ((f₀ : Q₀ → M₀) *ᵖ (TangentSpace I₀)) q →L[ℝ]
          ((g : Q₀ → M₁) *ᵖ (TangentSpace I₁)) q) q (L q)) ∧
      ∃ hL : ∀ q, ∀ v ∈ (hσ₀.symplecticFormAt (f₀ q)).orthogonal (mfderiv J₀ I₀ f₀ q).range,
        L q v ∈ (hσ₁.symplecticFormAt (f₁ (φ q))).orthogonal (mfderiv J₁ I₁ f₁ (φ q)).range,
      ∀ q v (hv : v ∈ (hσ₀.symplecticFormAt (f₀ q)).orthogonal (mfderiv J₀ I₀ f₀ q).range),
        Φ q (Submodule.Quotient.mk ⟨v, hv⟩) = Submodule.Quotient.mk ⟨L q v, hL q v hv⟩ := by
  rw [contMDiffSymplecticNormalMap_def] at hΦ
  have := Bundle.Pullback.contMDiffVectorBundle (n := ∞) (F := E₀) (E := TangentSpace I₀)
    (IB := I₀) (IB' := J₀) hf₀
  have := Bundle.Pullback.contMDiffVectorBundle (n := ∞) (F := E₁) (E := TangentSpace I₁)
    (IB := I₁) (IB' := J₁) hf₁
  let := subbundleTopology E₀ (E := (f₀ : Q₀ → M₀) *ᵖ (TangentSpace I₀))
    (F' := Fin (finrank ℝ E₀ - finrank ℝ EQ₀) → ℝ) (orthogonalRangeMFDeriv J₀ hσ₀ f₀)
  have hW₀ := hσ₀.hasLocalContMDiffSubbundleFrames_orthogonal_range_mfderiv hf₀ hinj₀
  let := hW₀.fiberBundle
  let := hW₀.vectorBundle
  have := contMDiffVectorBundle_orthogonalRangeMFDeriv hσ₀ hf₀ hinj₀
  let := subbundleTopology E₁ (E := (f₁ : Q₁ → M₁) *ᵖ (TangentSpace I₁))
    (F' := Fin (finrank ℝ E₁ - finrank ℝ EQ₁) → ℝ) (orthogonalRangeMFDeriv J₁ hσ₁ f₁)
  have hW₁ := hσ₁.hasLocalContMDiffSubbundleFrames_orthogonal_range_mfderiv hf₁ hinj₁
  let := hW₁.fiberBundle
  let := hW₁.vectorBundle
  have := contMDiffVectorBundle_orthogonalRangeMFDeriv hσ₁ hf₁ hinj₁
  have hV₀ := h₀.hasLocalContMDiffSubbundleFrames_ker_restrict_orthogonal hf₀ hinj₀
  have hV₁ := h₁.hasLocalContMDiffSubbundleFrames_ker_restrict_orthogonal hf₁ hinj₁
  have hκ₀ : Fintype.card (Fin (finrank ℝ EQ₀)) +
      Fintype.card (Fin (finrank ℝ E₀ - 2 * finrank ℝ EQ₀)) =
        finrank ℝ (Fin (finrank ℝ E₀ - finrank ℝ EQ₀) → ℝ) := by
    simp only [Fintype.card_fin, finrank_fin_fun]; omega
  have hκ₁ : Fintype.card (Fin (finrank ℝ EQ₁)) +
      Fintype.card (Fin (finrank ℝ E₁ - 2 * finrank ℝ EQ₁)) =
        finrank ℝ (Fin (finrank ℝ E₁ - finrank ℝ EQ₁) → ℝ) := by
    simp only [Fintype.card_fin, finrank_fin_fun]; omega
  -- Smooth complements `C₀` of the `W₀^ω`, and a smooth splitting of `W₁^ω → W₁^ω ⧸ W₁`.
  obtain ⟨C₀, hC₀, hC₀f⟩ := hW₀.exists_isCompl_hasLocalContMDiffSubbundleFrames
  obtain ⟨C₁, hC₁, hC₁f⟩ := hV₁.exists_isCompl_hasLocalContMDiffSubbundleFrames
  have hP₀ := hW₀.contMDiff_totalSpace_projectionOnto_of_isCompl hC₀f hC₀
  have hS₁ := hV₁.contMDiff_totalSpace_quotientEquivOfIsCompl hC₁f hC₁ hκ₁
  let P₀ (q : Q₀) := (orthogonalRangeMFDeriv J₀ hσ₀ f₀ q).projectionOnto _ (hC₀ q)
  let S₁ (q : Q₁) := Submodule.quotientEquivOfIsCompl _ _ (hC₁ q)
  let L (q : Q₀) : TangentSpace I₀ (f₀ q) →L[ℝ] TangentSpace I₁ (f₁ (φ q)) :=
    LinearMap.toContinuousLinearMap ((orthogonalRangeMFDeriv J₁ hσ₁ f₁ (φ q)).subtype ∘ₗ
      (C₁ (φ q)).subtype ∘ₗ (S₁ (φ q)).toLinearMap ∘ₗ Φ q ∘ₗ Submodule.mkQ _ ∘ₗ P₀ q)
  have hL_apply (q : Q₀) (v : TangentSpace I₀ (f₀ q)) :
      L q v = ((S₁ (φ q) (Φ q (Submodule.Quotient.mk (P₀ q v))) :
        orthogonalRangeMFDeriv J₁ hσ₁ f₁ (φ q)) : ((f₁ : Q₁ → M₁) *ᵖ (TangentSpace I₁)) (φ q)) :=
    rfl
  have hLmem (q : Q₀) (v : TangentSpace I₀ (f₀ q)) :
      L q v ∈ (hσ₁.symplecticFormAt (f₁ (φ q))).orthogonal (mfderiv J₁ I₁ f₁ (φ q)).range :=
    hL_apply q v ▸ (S₁ (φ q) _ : orthogonalRangeMFDeriv J₁ hσ₁ f₁ (φ q)).property
  refine ⟨L, ?_, fun q v _ ↦ hLmem q v, fun q v hv ↦ ?_⟩
  swap
  · -- On `W₀^ω`, `P₀` is the identity, and `s₁` splits the quotient map.
    have hP : P₀ q v = ⟨v, hv⟩ := Submodule.projectionOnto_apply_left (hC₀ q) ⟨v, hv⟩
    refine (Submodule.mk_quotientEquivOfIsCompl_apply (hC₁ (φ q)) _).symm.trans
      (congrArg _ (Subtype.ext ((hL_apply q v).trans ?_).symm))
    exact congrArg (fun y ↦ ((S₁ (φ q) (Φ q (Submodule.Quotient.mk y)) :
      orthogonalRangeMFDeriv J₁ hσ₁ f₁ (φ q)) : ((f₁ : Q₁ → M₁) *ᵖ (TangentSpace I₁)) (φ q))) hP
  -- `L` is smooth: its map of total spaces is a composite of smooth maps.
  have hgs : ContMDiff J₀ I₁ ∞ g := (hf₁.comp hφ).congr fun q ↦ hg q
  have := Bundle.Pullback.contMDiffVectorBundle (n := ∞) (F := E₁) (E := TangentSpace I₁)
    (IB := I₁) (IB' := J₀) hgs
  refine (TauCeti.contMDiff_hom_bundle_iff (E₁ := (f₀ : Q₀ → M₀) *ᵖ (TangentSpace I₀))
    (E₂ := (g : Q₀ → M₁) *ᵖ (TangentSpace I₁)) L).2 ?_
  let := (hV₀.quotientPrebundle hκ₀).totalSpaceTopology
  let := (hV₀.quotientPrebundle hκ₀).toFiberBundle
  let := (hV₁.quotientPrebundle hκ₁).totalSpaceTopology
  let := (hV₁.quotientPrebundle hκ₁).toFiberBundle
  -- `⟨q, v⟩ ↦ ⟨q, [P₀ v]⟩`, into the symplectic normal bundle of `f₀`.
  have hP := (hV₀.contMDiff_totalSpace_mkQ hκ₀).comp hP₀
  let := (h₀.symplecticNormalPrebundle hf₀ hinj₀ hdim₀).totalSpaceTopology
  let := (h₀.symplecticNormalPrebundle hf₀ hinj₀ hdim₀).toFiberBundle
  let := (h₁.symplecticNormalPrebundle hf₁ hinj₁ hdim₁).totalSpaceTopology
  let := (h₁.symplecticNormalPrebundle hf₁ hinj₁ hdim₁).toFiberBundle
  -- Then `Φ`, then `s₁`, read in `TM₁`.
  have hS := (Bundle.Pullback.contMDiff_lift f₁ hf₁).comp
    (hW₁.contMDiff_totalSpace_inclusion.comp (hS₁.comp (hΦ.comp hP)))
  refine (Bundle.Pullback.contMDiff_iff g hgs).2 ⟨contMDiff_proj _, hS.congr fun p ↦ ?_⟩
  exact congrArg (fun x ↦ (⟨x, L p.proj p.snd⟩ : TangentBundle I₁ M₁)) (hg p.proj)

end Map

end TauCeti.SmoothTwoForm.IsNondegenerate

end
