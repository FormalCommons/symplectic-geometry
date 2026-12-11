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
import SymplecticGeometry.Geometry.Symplectic.Lagrangian.Manifold
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar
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
* Conversely, given compatible smooth almost complex structures, every smooth map `Φ` of
  symplectic normal bundles over `φ` that is linear on the fibres is induced by such a lift
  (`IsIsotropicMap.exists_lift_of_contMDiff_totalSpace_symplecticNormal_of_compatible`, and
  `IsIsotropicMap.exists_lift_of_contMDiff_totalSpace_symplecticNormal` on Hausdorff σ-compact
  manifolds, where such structures exist). The lift projects onto `W₀^ω` along `J W₀`, takes
  the class, applies `Φ`, and maps the result to its representative in the normal complement
  `E₁` of `W₁` (`TauCeti.SymplecticForm.Compatible.normalComplementEquiv`). These
  representatives depend smoothly on the class
  (`IsIsotropicMap.contMDiff_totalSpace_normalComplementEquiv_symm`): locally a class is that of
  a smooth family of vectors of `W^ω`
  (`TauCeti.HasLocalContMDiffSubbundleFrames.exists_contMDiffAt_mk_eq`), whose projections onto
  `E` along `W ⊕ J W` are smooth
  (`TauCeti.SmoothTwoForm.Compatible.contMDiff_totalSpace_projection_normalComplement`).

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
* `IsIsotropicMap.contMDiff_totalSpace_normalComplementEquiv_symm`: the representatives of the
  classes in the normal complements form a smooth map out of the symplectic normal bundle.
* `IsIsotropicMap.exists_lift_of_contMDiff_totalSpace_symplecticNormal_of_compatible`,
  `IsIsotropicMap.exists_lift_of_contMDiff_totalSpace_symplecticNormal`: a smooth map of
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
  -- The tangent image lies in its symplectic complement, since it is isotropic.
  have hiso (q : Q) : (mfderiv J I f q).range ≤
      (hσ.symplecticFormAt (f q)).orthogonal (mfderiv J I f q).range :=
    SymplecticForm.isIsotropic_iff_le.1 (isIsotropicMap_iff_forall.1 h q)
  -- The radicals are the tangent images, read in their symplectic complements.
  have hker (q : Q) : (mfderiv J I f q).range.comap
      ((hσ.symplecticFormAt (f q)).orthogonal (mfderiv J I f q).range).subtype =
      LinearMap.ker ((hσ.symplecticFormAt (f q)).toBilinForm.restrict
        ((hσ.symplecticFormAt (f q)).orthogonal (mfderiv J I f q).range)) := by
    rw [SymplecticForm.ker_restrict_orthogonal, h.range_mfderiv_inf_orthogonal q]
  exact funext hker ▸ hW.comap_subtype
    (ContMDiff.hasLocalContMDiffSubbundleFrames_range_mfderiv (m := ∞) hf (by simp) hinj) hiso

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

/-- **The normal complements split the symplectic normal bundle smoothly.** Let `f : Q → M` be
a smooth isotropic map with injective derivatives, with `2 dim Q ≤ dim M`, and `Jc` a smooth
almost complex structure compatible with `σ`. The inverses of the identifications
`TauCeti.SymplecticForm.Compatible.normalComplementEquiv` of the normal complements `E_q` with
the symplectic normal spaces `W_q^ω ⧸ W_q` form a smooth map from the total space of the
symplectic normal bundle (`IsIsotropicMap.symplecticNormalPrebundle`) to that of `f *ᵖ TM`.
On the class of `v ∈ W_q^ω`, it is the projection of `v` onto `E_q` along `W_q ⊕ J W_q`. -/
theorem IsIsotropicMap.contMDiff_totalSpace_normalComplementEquiv_symm
    {hσ : σ.IsNondegenerate} {Jc : SmoothAlmostComplexStructure I M} {f : K}
    (h : hσ.IsIsotropicMap J f) (hc : σ.Compatible Jc) (hf : ContMDiff J I ∞ f)
    (hinj : ∀ q, Function.Injective (mfderiv J I f q))
    (hdim : 2 * finrank ℝ EQ ≤ finrank ℝ E) :
    letI := (h.symplecticNormalPrebundle hf hinj hdim).totalSpaceTopology
    letI := (h.symplecticNormalPrebundle hf hinj hdim).toFiberBundle
    ContMDiff (J.prod 𝓘(ℝ, Fin (finrank ℝ E - 2 * finrank ℝ EQ) → ℝ)) (J.prod 𝓘(ℝ, E)) ∞
      (fun p : TotalSpace (Fin (finrank ℝ E - 2 * finrank ℝ EQ) → ℝ)
          (fun q ↦ (hσ.symplecticFormAt (f q)).ReducedSpace
            ((hσ.symplecticFormAt (f q)).orthogonal (mfderiv J I f q).range)) ↦
        (⟨p.proj, (((hc.compatibleAt (f p.proj)).normalComplementEquiv
          (mfderiv J I f p.proj).range).symm p.snd : TangentSpace I (f p.proj))⟩ :
          TotalSpace E ((f : Q → M) *ᵖ (TangentSpace I)))) := by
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
  have hκ : Fintype.card (Fin (finrank ℝ EQ)) +
      Fintype.card (Fin (finrank ℝ E - 2 * finrank ℝ EQ)) =
        finrank ℝ (Fin (finrank ℝ E - finrank ℝ EQ) → ℝ) := by
    simp only [Fintype.card_fin, finrank_fin_fun]; omega
  let := (h.symplecticNormalPrebundle hf hinj hdim).totalSpaceTopology
  let := (h.symplecticNormalPrebundle hf hinj hdim).toFiberBundle
  intro p₀
  -- Near `p₀`, classes are classes of a smooth family `s` of vectors of the `W^ω`; project those
  -- onto the normal complements.
  obtain ⟨s, hs, hsp⟩ := hV.exists_contMDiffAt_mk_eq hκ p₀
  have hP := (hc.contMDiff_totalSpace_projection_normalComplement hf hinj
    (h.finrank_ker_bilinFormAt_mpullback hf)).contMDiffAt.comp p₀
      (hW.contMDiff_totalSpace_inclusion.contMDiffAt.comp p₀ hs)
  refine hP.congr_of_eventuallyEq ?_
  filter_upwards [hsp] with p hp
  rw [← hp]
  exact congrArg (TotalSpace.mk p.proj)
    ((hc.compatibleAt (f p.proj)).coe_normalComplementEquiv_symm_mk (s p).property)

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

/-- **A smooth lift induces a smooth map of symplectic normal bundles.** Let `f₀ : Q₀ → M₀` and
`f₁ : Q₁ → M₁` be smooth isotropic maps with injective derivatives, for nondegenerate two-forms
`σ₀` and `σ₁`, with `2 dim Qⱼ ≤ dim Mⱼ`, and let `φ : Q₀ → Q₁` be smooth. Write `Wⱼ` for the
tangent images. Let `L q : T_{f₀ q} M₀ →L[ℝ] T_{f₁ (φ q)} M₁` be a smooth section over `Q₀` of
the bundle of linear maps from `f₀ *ᵖ TM₀` to `g *ᵖ TM₁`, for any map `g` equal to `f₁ ∘ φ`,
that maps `W₀^ω` into `W₁^ω`, and let `Φ q` be maps from the symplectic normal space of `f₀` at
`q` to that of `f₁` at `φ q` with `Φ q [v] = [L q v]` for `v ∈ W₀^ω`. Then the map of total
spaces `⟨q, x⟩ ↦ ⟨φ q, Φ q x⟩` is smooth for the bundle structures
`IsIsotropicMap.symplecticNormalPrebundle` of `f₀` and `f₁`.

The hypotheses on `L` are those of
`TauCeti.SmoothTwoForm.IsNondegenerate.IsIsotropicMap.exists_symplectomorphism_opens`, with `g`
the composite `f₁.compDiffeomorphOfBoundaryless φ _`. The maps `Φ q` need not be given as linear
maps, since `L q` determines them; they preserve the reduced forms when `L q` preserves the forms
on `W₀^ω` (`TauCeti.SymplecticForm.reduction_apply_apply_of_forall_mk_eq`). -/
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
          (φ p.proj) (Φ p.proj p.snd)) := by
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
`f₁ : Q₁ → M₁` be smooth isotropic maps with injective derivatives, for nondegenerate two-forms
`σ₀` and `σ₁` with compatible smooth almost complex structures `Jc₀` and `Jc₁`, with
`2 dim Qⱼ ≤ dim Mⱼ`, and let `φ : Q₀ → Q₁` be smooth. Write `Wⱼ` for the tangent images. Let
`Φ q` be linear maps from the symplectic normal space of `f₀` at `q` to that of `f₁` at `φ q`
whose map of total spaces `⟨q, x⟩ ↦ ⟨φ q, Φ q x⟩` is smooth for the bundle structures
`IsIsotropicMap.symplecticNormalPrebundle` of `f₀` and `f₁`. Then there is a smooth section
`L` over `Q₀` of the bundle of linear maps from `f₀ *ᵖ TM₀` to `g *ᵖ TM₁`, for any map `g`
equal to `f₁ ∘ φ`, that maps `W₀^ω` into `W₁^ω` and induces `Φ`: `Φ q [v] = [L q v]` for
`v ∈ W₀^ω`.

These are the hypotheses on `L` of
`TauCeti.SmoothTwoForm.IsNondegenerate.IsIsotropicMap.exists_symplectomorphism_opens`, with `g`
the composite `f₁.compDiffeomorphOfBoundaryless φ _`. The lift is
`L q = s₁ ∘ Φ q ∘ [·] ∘ P₀`, for the projection `P₀` onto `W₀^ω` along `J W₀` and the inverse
`s₁` of the identification of the normal complements of `W₁` with the symplectic normal spaces
(`TauCeti.SymplecticForm.Compatible.normalComplementEquiv`). The converse is
`IsIsotropicMap.contMDiff_totalSpace_symplecticNormal_of_lift`. -/
theorem IsIsotropicMap.exists_lift_of_contMDiff_totalSpace_symplecticNormal_of_compatible
    {hσ₀ : σ₀.IsNondegenerate} {hσ₁ : σ₁.IsNondegenerate} {Jc₀ : SmoothAlmostComplexStructure I₀ M₀}
    {Jc₁ : SmoothAlmostComplexStructure I₁ M₁} {f₀ : K₀} {f₁ : K₁}
    (h₀ : hσ₀.IsIsotropicMap J₀ f₀) (hc₀ : σ₀.Compatible Jc₀) (hf₀ : ContMDiff J₀ I₀ ∞ f₀)
    (hinj₀ : ∀ q, Function.Injective (mfderiv J₀ I₀ f₀ q))
    (hdim₀ : 2 * finrank ℝ EQ₀ ≤ finrank ℝ E₀)
    (h₁ : hσ₁.IsIsotropicMap J₁ f₁) (hc₁ : σ₁.Compatible Jc₁) (hf₁ : ContMDiff J₁ I₁ ∞ f₁)
    (hinj₁ : ∀ q, Function.Injective (mfderiv J₁ I₁ f₁ q))
    (hdim₁ : 2 * finrank ℝ EQ₁ ≤ finrank ℝ E₁)
    {φ : Q₀ → Q₁} (hφ : ContMDiff J₀ J₁ ∞ φ) {g : K} (hg : ∀ q, g q = f₁ (φ q))
    (Φ : ∀ q, (hσ₀.symplecticFormAt (f₀ q)).ReducedSpace
        ((hσ₀.symplecticFormAt (f₀ q)).orthogonal (mfderiv J₀ I₀ f₀ q).range) →ₗ[ℝ]
      (hσ₁.symplecticFormAt (f₁ (φ q))).ReducedSpace
        ((hσ₁.symplecticFormAt (f₁ (φ q))).orthogonal (mfderiv J₁ I₁ f₁ (φ q)).range))
    (hΦ : letI := (h₀.symplecticNormalPrebundle hf₀ hinj₀ hdim₀).totalSpaceTopology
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
            (φ p.proj) (Φ p.proj p.snd))) :
    ∃ L : ∀ q, TangentSpace I₀ (f₀ q) →L[ℝ] TangentSpace I₁ (f₁ (φ q)),
      ContMDiff J₀ (J₀.prod 𝓘(ℝ, E₀ →L[ℝ] E₁)) ∞ (fun q ↦ TotalSpace.mk' (E₀ →L[ℝ] E₁)
        (E := fun q ↦ ((f₀ : Q₀ → M₀) *ᵖ (TangentSpace I₀)) q →L[ℝ]
          ((g : Q₀ → M₁) *ᵖ (TangentSpace I₁)) q) q (L q)) ∧
      ∃ hL : ∀ q, ∀ v ∈ (hσ₀.symplecticFormAt (f₀ q)).orthogonal (mfderiv J₀ I₀ f₀ q).range,
        L q v ∈ (hσ₁.symplecticFormAt (f₁ (φ q))).orthogonal (mfderiv J₁ I₁ f₁ (φ q)).range,
      ∀ q v (hv : v ∈ (hσ₀.symplecticFormAt (f₀ q)).orthogonal (mfderiv J₀ I₀ f₀ q).range),
        Φ q (Submodule.Quotient.mk ⟨v, hv⟩) = Submodule.Quotient.mk ⟨L q v, hL q v hv⟩ := by
  -- The projection onto `W₀^ω` along `J W₀`, and the inverse of `E₁ ≃ W₁^ω ⧸ W₁`.
  let P₀ (q : Q₀) := ((hσ₀.symplecticFormAt (f₀ q)).orthogonal
    (mfderiv J₀ I₀ f₀ q).range).projectionOnto _
      ((hc₀.compatibleAt (f₀ q)).isCompl_orthogonal_map_of_isIsotropic
        (isIsotropicMap_iff_forall.1 h₀ q))
  let S₁ (q : Q₁) :=
    ((hc₁.compatibleAt (f₁ q)).normalComplementEquiv (mfderiv J₁ I₁ f₁ q).range).symm
  let L (q : Q₀) : TangentSpace I₀ (f₀ q) →L[ℝ] TangentSpace I₁ (f₁ (φ q)) :=
    LinearMap.toContinuousLinearMap (Submodule.subtype _ ∘ₗ (S₁ (φ q)).toLinearMap ∘ₗ Φ q ∘ₗ
      Submodule.mkQ _ ∘ₗ P₀ q)
  have hL_apply (q : Q₀) (v : TangentSpace I₀ (f₀ q)) :
      L q v = (S₁ (φ q) (Φ q (Submodule.Quotient.mk (P₀ q v))) : TangentSpace I₁ (f₁ (φ q))) :=
    rfl
  have hLmem (q : Q₀) (v : TangentSpace I₀ (f₀ q)) :
      L q v ∈ (hσ₁.symplecticFormAt (f₁ (φ q))).orthogonal (mfderiv J₁ I₁ f₁ (φ q)).range :=
    hL_apply q v ▸ SymplecticForm.normalComplement_le_orthogonal (S₁ (φ q) _).property
  refine ⟨L, ?_, fun q v _ ↦ hLmem q v, fun q v hv ↦ ?_⟩
  swap
  · -- On `W₀^ω`, `P₀` is the identity, and `[s₁ x] = x`.
    have hP : P₀ q v = ⟨v, hv⟩ := Submodule.projectionOnto_apply_of_mem_left _ hv
    have := (hc₁.compatibleAt (f₁ (φ q))).normalComplementEquiv_apply
      (S₁ (φ q) (Φ q (Submodule.Quotient.mk ⟨v, hv⟩)))
    rw [LinearEquiv.apply_symm_apply] at this
    exact this.trans (congrArg _ (Subtype.ext (show _ = L q v by rw [hL_apply, hP])))
  -- `L` is smooth: its map of total spaces is a composite of smooth maps.
  have hgs : ContMDiff J₀ I₁ ∞ g := (hf₁.comp hφ).congr fun q ↦ hg q
  have := Bundle.Pullback.contMDiffVectorBundle (n := ∞) (F := E₀) (E := TangentSpace I₀)
    (IB := I₀) (IB' := J₀) hf₀
  have := Bundle.Pullback.contMDiffVectorBundle (n := ∞) (F := E₁) (E := TangentSpace I₁)
    (IB := I₁) (IB' := J₀) hgs
  refine (TauCeti.contMDiff_hom_bundle_iff (E₁ := (f₀ : Q₀ → M₀) *ᵖ (TangentSpace I₀))
    (E₂ := (g : Q₀ → M₁) *ᵖ (TangentSpace I₁)) L).2 ?_
  let := subbundleTopology E₀ (E := (f₀ : Q₀ → M₀) *ᵖ (TangentSpace I₀))
    (F' := Fin (finrank ℝ E₀ - finrank ℝ EQ₀) → ℝ) (orthogonalRangeMFDeriv J₀ hσ₀ f₀)
  have hW₀ := hσ₀.hasLocalContMDiffSubbundleFrames_orthogonal_range_mfderiv hf₀ hinj₀
  let := hW₀.fiberBundle
  let := hW₀.vectorBundle
  have := contMDiffVectorBundle_orthogonalRangeMFDeriv hσ₀ hf₀ hinj₀
  have hV₀ := h₀.hasLocalContMDiffSubbundleFrames_ker_restrict_orthogonal hf₀ hinj₀
  have hκ₀ : Fintype.card (Fin (finrank ℝ EQ₀)) +
      Fintype.card (Fin (finrank ℝ E₀ - 2 * finrank ℝ EQ₀)) =
        finrank ℝ (Fin (finrank ℝ E₀ - finrank ℝ EQ₀) → ℝ) := by
    simp only [Fintype.card_fin, finrank_fin_fun]; omega
  let := (hV₀.quotientPrebundle hκ₀).totalSpaceTopology
  let := (hV₀.quotientPrebundle hκ₀).toFiberBundle
  -- `⟨q, v⟩ ↦ ⟨q, [P₀ v]⟩`, into the symplectic normal bundle of `f₀`.
  have hP := (hV₀.contMDiff_totalSpace_mkQ hκ₀).comp (hW₀.contMDiff_totalSpace_mk le_rfl
    (h₀.contMDiff_totalSpace_projection_orthogonal_range_mfderiv hc₀ hf₀ hinj₀)
    fun p ↦ Submodule.projection_apply_mem _ _)
  let := (h₀.symplecticNormalPrebundle hf₀ hinj₀ hdim₀).totalSpaceTopology
  let := (h₀.symplecticNormalPrebundle hf₀ hinj₀ hdim₀).toFiberBundle
  let := (h₁.symplecticNormalPrebundle hf₁ hinj₁ hdim₁).totalSpaceTopology
  let := (h₁.symplecticNormalPrebundle hf₁ hinj₁ hdim₁).toFiberBundle
  -- Then `Φ`, then `s₁`, read in `TM₁`.
  have hS := (Bundle.Pullback.contMDiff_lift f₁ hf₁).comp
    ((h₁.contMDiff_totalSpace_normalComplementEquiv_symm hc₁ hf₁ hinj₁ hdim₁).comp
      (hΦ.comp hP))
  refine (Bundle.Pullback.contMDiff_iff g hgs).2 ⟨contMDiff_proj _, hS.congr fun p ↦ ?_⟩
  exact congrArg (fun x ↦ (⟨x, L p.proj p.snd⟩ : TangentBundle I₁ M₁)) (hg p.proj)

/-- **A smooth map of symplectic normal bundles has a smooth lift.** Let `f₀ : Q₀ → M₀` and
`f₁ : Q₁ → M₁` be smooth isotropic maps with injective derivatives into Hausdorff σ-compact
manifolds, for nondegenerate two-forms `σ₀` and `σ₁`, with `2 dim Qⱼ ≤ dim Mⱼ`, and let
`φ : Q₀ → Q₁` be smooth. Write `Wⱼ` for the tangent images. Let `Φ q` be linear maps from the
symplectic normal space of `f₀` at `q` to that of `f₁` at `φ q` whose map of total spaces
`⟨q, x⟩ ↦ ⟨φ q, Φ q x⟩` is smooth for the bundle structures
`IsIsotropicMap.symplecticNormalPrebundle` of `f₀` and `f₁`. Then there is a smooth section `L`
over `Q₀` of the bundle of linear maps from `f₀ *ᵖ TM₀` to `g *ᵖ TM₁`, for any map `g` equal to
`f₁ ∘ φ`, that maps `W₀^ω` into `W₁^ω` and induces `Φ`: `Φ q [v] = [L q v]` for `v ∈ W₀^ω`.

This is
`IsIsotropicMap.exists_lift_of_contMDiff_totalSpace_symplecticNormal_of_compatible`, with the
compatible almost complex structures of Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_compatible`. -/
theorem IsIsotropicMap.exists_lift_of_contMDiff_totalSpace_symplecticNormal
    [T2Space M₀] [SigmaCompactSpace M₀] [T2Space M₁] [SigmaCompactSpace M₁]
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
    (hΦ : letI := (h₀.symplecticNormalPrebundle hf₀ hinj₀ hdim₀).totalSpaceTopology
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
            (φ p.proj) (Φ p.proj p.snd))) :
    ∃ L : ∀ q, TangentSpace I₀ (f₀ q) →L[ℝ] TangentSpace I₁ (f₁ (φ q)),
      ContMDiff J₀ (J₀.prod 𝓘(ℝ, E₀ →L[ℝ] E₁)) ∞ (fun q ↦ TotalSpace.mk' (E₀ →L[ℝ] E₁)
        (E := fun q ↦ ((f₀ : Q₀ → M₀) *ᵖ (TangentSpace I₀)) q →L[ℝ]
          ((g : Q₀ → M₁) *ᵖ (TangentSpace I₁)) q) q (L q)) ∧
      ∃ hL : ∀ q, ∀ v ∈ (hσ₀.symplecticFormAt (f₀ q)).orthogonal (mfderiv J₀ I₀ f₀ q).range,
        L q v ∈ (hσ₁.symplecticFormAt (f₁ (φ q))).orthogonal (mfderiv J₁ I₁ f₁ (φ q)).range,
      ∀ q v (hv : v ∈ (hσ₀.symplecticFormAt (f₀ q)).orthogonal (mfderiv J₀ I₀ f₀ q).range),
        Φ q (Submodule.Quotient.mk ⟨v, hv⟩) = Submodule.Quotient.mk ⟨L q v, hL q v hv⟩ := by
  obtain ⟨Jc₀, hc₀⟩ := hσ₀.exists_compatible
  obtain ⟨Jc₁, hc₁⟩ := hσ₁.exists_compatible
  exact h₀.exists_lift_of_contMDiff_totalSpace_symplecticNormal_of_compatible hc₀ hf₀ hinj₀ hdim₀
    h₁ hc₁ hf₁ hinj₁ hdim₁ hφ hg Φ hΦ

end Map

end TauCeti.SmoothTwoForm.IsNondegenerate

end
