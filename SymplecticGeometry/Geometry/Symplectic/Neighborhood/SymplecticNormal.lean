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
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import SymplecticGeometry.LinearAlgebra.Symplectic.Reduction

/-!
# The symplectic normal bundle of an isotropic immersion

Fix a smooth isotropic map `f : Q → M` with injective derivatives, for a nondegenerate
two-form `σ` on `M`. At `q : Q` write `ω = σ_{f q}` and `W_q = df_q(T_q Q)` for the tangent
image, so that `W_q ⊆ W_q^ω`. The symplectic normal space of `f` at `q` is the reduced space
`W_q^ω ⧸ W_q` of `W_q^ω` (`TauCeti.SymplecticForm.ReducedSpace`), whose radical is `W_q`. This
file shows that these spaces form a smooth vector bundle over `Q`, of rank `dim M - 2 dim Q`,
and that the reduced form on its fibres is smooth.

* The symplectic complements `W_q^ω` have smooth local frames in `f *ᵖ TM`
  (`hasLocalContMDiffSubbundleFrames_orthogonal_range_mfderiv`, in the same namespace), so they
  form a smooth vector bundle (`contMDiffVectorBundle_orthogonalRangeMFDeriv`).
* Inside it, the radicals of the `W_q^ω`, which are the tangent images read in `W_q^ω`, have
  smooth local frames (`IsIsotropicMap.hasLocalContMDiffSubbundleFrames_ker_restrict_orthogonal`):
  a smooth local frame of the tangent images is a frame of them in `W_q^ω`, and it is smooth
  there by `TauCeti.HasLocalContMDiffSubbundleFrames.contMDiffOn_totalSpace_mk`.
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
`TauCeti.contMDiffVectorBundle_leviOrthogonalPullback`, the proof of
`IsIsotropicMap.hasLocalContMDiffSubbundleFrames_ker_restrict_orthogonal` adapts that of
`TauCeti.hasLocalContMDiffSubbundleFrames_comap_range`, and the definition and the smoothness
theorem adapt `TauCeti.conformalSymplecticNormalPrebundle`,
`TauCeti.conformalSymplecticNormalPrebundle_eq` and
`TauCeti.contMDiffVectorBundle_conformalSymplecticNormalPrebundle`. The proof of
`IsIsotropicMap.contMDiffOn_reduction_symplecticNormal` adapts that of
`TauCeti.contMDiffOn_conformalSymplecticNormalForm`
(`TauCeti/Geometry/Contact/ConformalSymplecticNormal/Smooth.lean`), with the real-valued form
`σ` in place of the line-valued Levi form, and with no nonemptiness hypothesis on `Q`.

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

open Classical in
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
  refine hasLocalContMDiffSubbundleFrames_iff.2 fun q₀ ↦ ?_
  obtain ⟨U, hU, hq₀, T, hT, hTs⟩ := hasLocalContMDiffSubbundleFrames_iff.1
    (ContMDiff.hasLocalContMDiffSubbundleFrames_range_mfderiv (m := ∞) hf (by simp) hinj) q₀
  -- The frame of the tangent images, read in the symplectic complements; it is zero off `U`.
  let Z (i) (q : Q) : orthogonalRangeMFDeriv J hσ f q :=
    if hq : T i q ∈ (mfderiv J I f q).range then ⟨T i q, hiso q hq⟩ else 0
  have hZ {q : Q} (hq : q ∈ U) (i) : (Z i q).val = T i q := by
    exact congrArg Subtype.val (dite_eq_left (hT.apply_mem i hq))
  have hsmooth (i) : ContMDiffOn J (J.prod 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ EQ) → ℝ)) ∞
      (fun q ↦ TotalSpace.mk' (Fin (finrank ℝ E - finrank ℝ EQ) → ℝ)
        (E := fun q ↦ orthogonalRangeMFDeriv J hσ f q) q
        (Z i q)) U :=
    hW.contMDiffOn_totalSpace_mk (b := id) (w := fun q ↦ (Z i q).val) le_rfl
      ((hTs i).congr fun q hq ↦ by simp only [hZ hq i, id]) fun q ↦ (Z i q).property
  have hbasis {q : Q} (hq : q ∈ U) : LinearIndependent ℝ (Z · q) ∧
      Submodule.span ℝ (Set.range (Z · q)) =
        LinearMap.ker ((hσ.symplecticFormAt (f q)).toBilinForm.restrict
          ((hσ.symplecticFormAt (f q)).orthogonal (mfderiv J I f q).range)) := by
    -- Both sides are compared through the injective inclusion of `W_q^ω`.
    let S := (orthogonalRangeMFDeriv J hσ f q).subtype
    have hLz : S ∘ (Z · q) = (T · q) := funext (hZ hq)
    refine ⟨LinearIndependent.of_comp S (hLz ▸ hT.linearIndependent hq),
      Submodule.map_injective_of_injective (Submodule.injective_subtype _) ?_⟩
    rw [Submodule.map_span, ← Set.range_comp, hLz, hT.span_eq hq,
      SymplecticForm.ker_restrict_orthogonal, inf_eq_left.2 (hiso q)]
    exact ((Submodule.map_comap_subtype _ _).trans (inf_eq_right.2 (hiso q))).symm
  exact ⟨U, hU, hq₀, Z, ⟨fun i ↦ (hsmooth i).continuousOn, fun hq ↦ (hbasis hq).1,
    fun hq ↦ (hbasis hq).2⟩, hsmooth⟩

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

end TauCeti.SmoothTwoForm.IsNondegenerate

end
