/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Complementary.Subbundle
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Subbundle
public import SymplecticGeometry.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.Geometry.Manifold.ContMDiff.ContinuousLinearEquiv
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Geometry.Manifold.VectorBundle.ConstantRank
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Orthogonal complements of smooth subbundles for a smooth field of bilinear forms

Let `E` be a `C^n` vector bundle with finite-dimensional model fibre `F` over a complete
nontrivially normed field `𝕜`, let `β` be a `C^n` field of bilinear forms on `E`, that is a `C^n`
section of the bundle with fibres `E x →L[𝕜] E x →L[𝕜] 𝕜`, and let `V` be a family of subspaces of
the fibres with `C^n` local frames of size `r`. Write `V^β x` for the `β x`-orthogonal of `V x`,
the vectors `w` with `β x v w = 0` for every `v ∈ V x`. If every `V x` meets the kernel of
`v ↦ β x v` only in `0`, this file shows that `V^β` has `C^n` local frames of size
`finrank 𝕜 F - r`, so it is a `C^n` subbundle of `E` too. This holds when `β` is a symplectic
form, even where `V x` meets `V^β x`, and it holds when `V x` and `V^β x` meet only in `0`, in
particular when they are complementary, by the dimension count
`LinearMap.BilinForm.finrank_add_finrank_orthogonal'`
(`LinearMap.BilinForm.inf_ker_eq_bot_of_disjoint_orthogonal`). By Tau Ceti's
`LinearMap.BilinForm.restrict_separatingRight_iff_disjoint_orthogonal`, applied to the
right-separating half of nondegeneracy, they meet only in `0` whenever every `β x` is
nondegenerate on `V x`, reflexive or not.

Near a point, with a `C^n` frame `D₁, …, D_r` of `V`, the subspace `V^β y` is the kernel of the
pairings `w ↦ (β y (D j y) w)_j`, a `C^n` bundle map to the trivial bundle with fibre
`Fin r → 𝕜`. By the hypothesis on the kernels, Mathlib's
`LinearMap.BilinForm.finrank_add_finrank_orthogonal'` gives that kernel dimension
`finrank 𝕜 F - r`, so the map is onto, and Tau Ceti's
`TauCeti.exists_isSubbundleFrameOn_ker_of_surjective` gives the frames. This follows the proof of
Tau Ceti's `TauCeti.hasLocalContMDiffSubbundleFrames_leviOrthogonal`, where the bundle map is
built from a contact form and its exterior derivative.

When `V x` and `V^β x` are complementary, the projection of `E` onto `V` along `V^β` is a `C^n`
map of total spaces. Near a point, take a `C^n` frame `D₁, …, D_r` of `V` on an open set `U`, and
let `G y` be the Gram operator `c ↦ (β y (D j y) (∑ i, c i • D i y))_j` on `Fin r → 𝕜`. It is a
`C^n` family of invertible operators on `U`, and the projection of `v ∈ E y` onto `V y` along
`V^β y` is `∑ i, c i • D i y` with `c = (G y)⁻¹ (β y (D j y) v)_j`
(`LinearMap.BilinForm.projection_orthogonal_eq_iff`). This follows the proof of Tau Ceti's
`Bundle.ContMDiffRiemannianMetric.hasLocalContMDiffSubbundleFrames_orthogonalSpanFamily`, where
the family is orthonormal for a Hermitian metric and the Gram operator is the identity.

## Main results

* `TauCeti.HasLocalContMDiffSubbundleFrames.contMDiff_totalSpace_projection_orthogonal`: the
  projection of `E` onto `V` along `V^β` is a `C^n` map from the total space of `E` to itself.
* `TauCeti.HasLocalContMDiffSubbundleFrames.orthogonal_of_disjoint_ker`: `V^β` has `C^n` local
  frames of size `finrank 𝕜 F - r` when every `V x` meets the kernel of `v ↦ β x v` only in `0`,
  whether or not `V x` and `V^β x` are complementary.
* `TauCeti.HasLocalContMDiffSubbundleFrames.orthogonal_of_disjoint`,
  `TauCeti.HasLocalContMDiffSubbundleFrames.orthogonal`: the same frames when `V x` and `V^β x`
  meet only in `0`, for instance for a form nondegenerate on `V x`.
* `TauCeti.HasLocalContMDiffSubbundleFrames.contMDiff_totalSpace_projectionOnto_orthogonal`,
  `TauCeti.HasLocalContMDiffSubbundleFrames.contMDiff_totalSpace_orthogonal_projectionOnto`: when
  `V x` and `V^β x` meet only in `0`, so that they are complementary
  (`LinearMap.BilinForm.isCompl_orthogonal_of_disjoint`), the projections onto `V` along `V^β`
  and onto `V^β` along `V` are `C^n` maps from the total space of `E` to those of the
  subbundles.
* `Bundle.hasLocalContMDiffSubbundleFrames_orthogonal_span_singleton`: in a real `C^n` Riemannian
  bundle, the orthogonal complements `(ℝ ∙ s x)ᗮ` of a nowhere-zero `C^n` section `s` have `C^n`
  local frames. This is the case where `β` is the metric and `V` is spanned by `s`.
* `ContMDiff.contMDiff_totalSpace_projection_range_mfderiv`: for a `C^n` map `f` with injective
  derivatives and a `C^m` field of bilinear forms on `f *ᵖ TN` whose orthogonals complement the
  tangent images, the projection onto the tangent images along those orthogonals is `C^m`. This
  is the case where `V` is the image of `df`, with Tau Ceti's frames
  `ContMDiff.hasLocalContMDiffSubbundleFrames_range_mfderiv`.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Springer GTM 218 (2013), Lemma
  10.32 and Proposition 10.34, for the local frame criterion that Tau Ceti proves.
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §3.4,
  where symplectic orthogonal complements of subbundles along a submanifold are used.
-/

public section

open Bundle Module Set Filter
open scoped Manifold ContDiff Topology

namespace TauCeti.HasLocalContMDiffSubbundleFrames

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {B : Type*} {E : B → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]
  {β : Π x, E x →L[𝕜] E x →L[𝕜] 𝕜} {V : Π x, Submodule 𝕜 (E x)} {r : ℕ}

/-- The Gram operator of a frame `D` for `β` at `y`: it sends `c : Fin r → 𝕜` to the family
`(β y (D j y) (∑ i, c i • D i y))_j`. -/
private noncomputable def gram (β : Π x, E x →L[𝕜] E x →L[𝕜] 𝕜) (D : Fin r → Π x, E x) (y : B) :
    (Fin r → 𝕜) →L[𝕜] (Fin r → 𝕜) :=
  ∑ i, ∑ j, β y (D j y) (D i y) • (ContinuousLinearMap.proj i).smulRight (Pi.single j 1)

private theorem gram_apply (D : Fin r → Π x, E x) (y : B) (c : Fin r → 𝕜) (j : Fin r) :
    gram β D y c j = β y (D j y) (∑ i, c i • D i y) := by
  simp [gram, Finset.sum_apply, Pi.single_apply, map_sum, mul_comm]

variable [TopologicalSpace B] {F : Type*} [TopologicalSpace (TotalSpace F E)]

/-- A vector of `E y` pairs with every vector of `V y` as another one does, if it does so with
the members of a frame. -/
private theorem apply_eq_of_forall_apply_eq {D : Fin r → Π x, E x} {U : Set B}
    (hD : IsSubbundleFrameOn F V D U) {y : B} (hy : y ∈ U) {v w : E y}
    (h : ∀ j, β y (D j y) w = β y (D j y) v) : ∀ u ∈ V y, β y u w = β y u v := by
  intro u hu
  rw [← hD.span_eq hy] at hu
  simpa using LinearMap.eqOn_span (f := (β y).toLinearMap₁₂.flip w)
    (g := (β y).toLinearMap₁₂.flip v) (s := range (D · y)) (by rintro _ ⟨j, rfl⟩; simp [h j]) hu

variable [CompleteSpace 𝕜]

/-- On the domain of a frame of `V`, the Gram operator is invertible when `V` and `V^β` are
complementary. -/
private theorem exists_gram_eq {D : Fin r → Π x, E x} {U : Set B}
    (hD : IsSubbundleFrameOn F V D U)
    (hc : ∀ x, IsCompl (V x) (LinearMap.BilinForm.orthogonal (β x).toLinearMap₁₂ (V x)))
    {y : B} (hy : y ∈ U) :
    ∃ e : (Fin r → 𝕜) ≃L[𝕜] (Fin r → 𝕜), (e : (Fin r → 𝕜) →L[𝕜] (Fin r → 𝕜)) = gram β D y := by
  have hinj : Function.Injective (gram β D y) := by
    refine (injective_iff_map_eq_zero (gram β D y)).mpr fun c hc0 ↦ ?_
    have horth : ∑ i, c i • D i y ∈ LinearMap.BilinForm.orthogonal (β y).toLinearMap₁₂ (V y) := by
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro u hu
      simpa using apply_eq_of_forall_apply_eq (β := β) hD hy (v := 0) (w := ∑ i, c i • D i y)
        (fun j ↦ by rw [map_zero, ← gram_apply, hc0, Pi.zero_apply]) u hu
    have h0 : ∑ i, c i • D i y = 0 :=
      (Submodule.disjoint_def.mp (hc y).disjoint) _
        (Submodule.sum_smul_mem _ c fun i _ ↦ hD.apply_mem i hy) horth
    exact funext (Fintype.linearIndependent_iff.mp (hD.linearIndependent hy) c h0)
  let e := LinearEquiv.ofInjectiveEndo (gram β D y : (Fin r → 𝕜) →ₗ[𝕜] (Fin r → 𝕜)) hinj
  refine ⟨e.toContinuousLinearEquiv, ContinuousLinearMap.ext fun c ↦ ?_⟩
  simp only [e, ContinuousLinearEquiv.coe_coe, LinearEquiv.coe_toContinuousLinearEquiv',
    LinearEquiv.coe_ofInjectiveEndo, ContinuousLinearMap.coe_coe]

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [ChartedSpace HB B]
  {n : ℕ∞ω} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiberBundle F E] [VectorBundle 𝕜 F E]

/-- **The `β`-orthogonal projection onto a smooth subbundle is smooth.** Let `β` be a `C^n` field
of bilinear forms on `E`, and `V` a family of subspaces of the fibres with `C^n` local frames, such
that `V x` and its `β x`-orthogonal are complementary in every fibre. Then the projection of `E`
onto `V` along the `β`-orthogonal of `V` is a `C^n` map from the total space of `E` to itself. -/
theorem contMDiff_totalSpace_projection_orthogonal
    (hV : HasLocalContMDiffSubbundleFrames IB n F (Fin r) V)
    (hβ : ContMDiff IB (IB.prod 𝓘(𝕜, F →L[𝕜] F →L[𝕜] 𝕜)) n
      (fun x ↦ TotalSpace.mk' (F →L[𝕜] F →L[𝕜] 𝕜) x (β x)))
    (hc : ∀ x, IsCompl (V x) (LinearMap.BilinForm.orthogonal (β x).toLinearMap₁₂ (V x))) :
    ContMDiff (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n
      (fun p : TotalSpace F E ↦ (⟨p.proj, (V p.proj).projection _ (hc p.proj) p.snd⟩ :
        TotalSpace F E)) := by
  intro p₀
  obtain ⟨U, hU, hp₀, D, hD, hDs⟩ := hasLocalContMDiffSubbundleFrames_iff.mp hV p₀.proj
  have hUn : U ∈ 𝓝 p₀.proj := hU.mem_nhds hp₀
  have hpr := contMDiffAt_proj E (IB := IB) (n := n) (p := p₀)
  -- The frame, the form and the Gram operator, read along the projection of the total space.
  have hDp (i : Fin r) : ContMDiffAt (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n
      (fun p : TotalSpace F E ↦ TotalSpace.mk' F p.proj (D i p.proj)) p₀ :=
    ((hDs i).contMDiffAt hUn).comp p₀ hpr
  have hβp := (hβ p₀.proj).comp p₀ hpr
  have hG : ContMDiffOn IB 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] (Fin r → 𝕜)) n (gram β D) U :=
    contMDiffOn_finsetSum fun i _ ↦ contMDiffOn_finsetSum fun j _ ↦
      (hβ.contMDiffOn.clm_bundle_apply₂_trivial (hDs j) (hDs i)).smul contMDiffOn_const
  obtain ⟨e, he⟩ := exists_gram_eq hD hc hp₀
  have hinv : ContMDiffAt (IB.prod 𝓘(𝕜, F)) 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] (Fin r → 𝕜)) n
      (fun p : TotalSpace F E ↦ (gram β D p.proj).inverse) p₀ :=
    contMDiffWithinAt_univ.1 <|
      ((hG.contMDiffAt hUn).comp p₀ hpr).contMDiffWithinAt.clm_inverse ⟨e, he⟩
  -- The pairings of a vector with the frame.
  have hb : ContMDiffAt (IB.prod 𝓘(𝕜, F)) 𝓘(𝕜, Fin r → 𝕜) n
      (fun p : TotalSpace F E ↦ fun j ↦ β p.proj (D j p.proj) p.snd) p₀ :=
    contMDiffAt_pi_module_iff.mpr fun j ↦
      hβp.clm_bundle_apply₂_trivial (hDp j) contMDiffAt_id
  -- The coefficients of the projection in the frame.
  let a : TotalSpace F E → Fin r → 𝕜 := fun p ↦
    (gram β D p.proj).inverse fun j ↦ β p.proj (D j p.proj) p.snd
  have ha : ∀ i, ContMDiffAt (IB.prod 𝓘(𝕜, F)) 𝓘(𝕜, 𝕜) n (fun p ↦ a p i) p₀ :=
    contMDiffAt_pi_module_iff.mp (hinv.clm_apply hb)
  have hsum := ContMDiffAt.sum_sectionAlong (b := TotalSpace.proj) Finset.univ
    (fun i p ↦ a p i • D i p.proj) hpr fun i _ ↦ (ha i).smul_totalSpace (hDp i)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [(FiberBundle.continuous_proj F E).continuousAt.preimage_mem_nhds hUn] with p hp
  obtain ⟨e', he'⟩ := exists_gram_eq hD hc hp
  refine congrArg (TotalSpace.mk p.proj) ?_
  refine (LinearMap.BilinForm.projection_orthogonal_eq_iff (β p.proj).toLinearMap₁₂ (hc p.proj)
    _ _).mpr ⟨?_, fun u hu ↦ ?_⟩
  · exact Submodule.sum_smul_mem _ (a p) fun i _ ↦ hD.apply_mem i hp
  · refine apply_eq_of_forall_apply_eq hD hp (fun j ↦ ?_) u hu
    have hGa : gram β D p.proj (a p) = fun j ↦ β p.proj (D j p.proj) p.snd := by
      simp only [a, ← he', ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]
    simpa [gram_apply] using congrFun hGa j

variable [ContMDiffVectorBundle n F E IB]

/-- **Smooth frames of the `β`-orthogonal of a smooth subbundle.** Let `β` be a `C^n` field of
bilinear forms on a `C^n` vector bundle `E` with finite-dimensional model fibre `F`, and `V` a
family of subspaces of the fibres with `C^n` local frames of size `r`, such that in every fibre
`V x` meets the kernel of `v ↦ β x v` only in `0`. Then the `β`-orthogonal of `V` has `C^n`
local frames of size `finrank 𝕜 F - r`. Unlike
`TauCeti.HasLocalContMDiffSubbundleFrames.orthogonal_of_disjoint`, `V` may meet its orthogonal, as
an isotropic subspace does for a nondegenerate form. -/
theorem orthogonal_of_disjoint_ker [FiniteDimensional 𝕜 F]
    (hV : HasLocalContMDiffSubbundleFrames IB n F (Fin r) V)
    (hβ : ContMDiff IB (IB.prod 𝓘(𝕜, F →L[𝕜] F →L[𝕜] 𝕜)) n
      (fun x ↦ TotalSpace.mk' (F →L[𝕜] F →L[𝕜] 𝕜) x (β x)))
    (hdisj : ∀ x, V x ⊓ LinearMap.ker (β x).toLinearMap₁₂ = ⊥) :
    HasLocalContMDiffSubbundleFrames IB n F (Fin (finrank 𝕜 F - r))
      fun x ↦ LinearMap.BilinForm.orthogonal (β x).toLinearMap₁₂ (V x) := by
  refine hasLocalContMDiffSubbundleFrames_iff.mpr fun x₀ ↦ ?_
  obtain ⟨U, hU, hx₀, D, hD, hDs⟩ := hasLocalContMDiffSubbundleFrames_iff.mp hV x₀
  -- Near `x₀`, the orthogonal is the kernel of the pairings `w ↦ (β y (D j y) w)_j` with the
  -- frame, a bundle map to the trivial bundle with fibre `Fin r → 𝕜`.
  let φ (y : B) : E y →L[𝕜] Bundle.Trivial B (Fin r → 𝕜) y :=
    ContinuousLinearMap.pi fun j ↦ β y (D j y)
  have hker {y : B} (hy : y ∈ U) :
      (φ y).ker = LinearMap.BilinForm.orthogonal (β y).toLinearMap₁₂ (V y) := by
    ext w
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, φ, ContinuousLinearMap.pi_apply,
      funext_iff, Pi.zero_apply, LinearMap.BilinForm.mem_orthogonal_iff,
      ContinuousLinearMap.toLinearMap₁₂_apply]
    refine ⟨fun h u hu ↦ ?_, fun h j ↦ h _ (hD.apply_mem j hy)⟩
    simpa using apply_eq_of_forall_apply_eq (β := β) hD hy (v := 0) (w := w) (by simpa using h)
      u hu
  -- The pairings are onto: their kernel has dimension `finrank 𝕜 F - r`, as `V y` meets the
  -- kernel of `β y` only in `0`.
  have hsurj {y : B} (hy : y ∈ U) : Function.Surjective (φ y) := by
    have := VectorBundle.finiteDimensional 𝕜 F E y
    have hE := VectorBundle.finrank_eq 𝕜 F E y
    have hVr : finrank 𝕜 (V y) = r := by simpa using hD.finrank_eq hy
    have hk := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := (β y).toLinearMap₁₂)
      (V y)
    rw [hdisj y, finrank_bot, ← hker hy] at hk
    have hr := LinearMap.finrank_range_add_finrank_ker (φ y).toLinearMap
    have hF : finrank 𝕜 (Bundle.Trivial B (Fin r → 𝕜) y) = r := Module.finrank_fin_fun 𝕜
    refine LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq ?_)
    omega
  -- The pairings are a `C^n` bundle map on `U`.
  have hφ : ContMDiffOn IB (IB.prod 𝓘(𝕜, F →L[𝕜] (Fin r → 𝕜))) n
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] (Fin r → 𝕜))
        (E := fun y ↦ E y →L[𝕜] Bundle.Trivial B (Fin r → 𝕜) y) y (φ y)) U := fun y hy ↦ by
    refine ((contMDiffAt_hom_bundle_iff φ y).2 fun v ↦ ?_).contMDiffWithinAt
    have hpr := contMDiffAt_proj E (IB := IB) (n := n) (F := F) (p := ⟨y, v⟩)
    refine (Bundle.Trivial.contMDiffAt_mk_iff (b := fun p : TotalSpace F E ↦ p.proj)
      (f := fun p ↦ φ p.proj p.snd)).2 ⟨hpr, contMDiffAt_pi_module_iff.mpr fun j ↦ ?_⟩
    have hβp := (hβ y).comp _ hpr
    have hDp : ContMDiffAt (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n
        (fun p : TotalSpace F E ↦ TotalSpace.mk' F p.proj (D j p.proj)) ⟨y, v⟩ :=
      ((hDs j).contMDiffAt (hU.mem_nhds hy)).comp _ hpr
    exact hβp.clm_bundle_apply₂_trivial hDp contMDiffAt_id
  obtain ⟨U', hU'U, hU', hx₀', X, hX, hXs⟩ :=
    exists_isSubbundleFrameOn_ker_of_surjective hU hφ (fun y hy ↦ hsurj hy) hx₀
  have hr : finrank 𝕜 F - finrank 𝕜 (Fin r → 𝕜) = finrank 𝕜 F - r := by
    rw [Module.finrank_fin_fun]
  have hX' := hX.comp_equiv (finCongr hr).symm
  exact ⟨U', hU', hx₀', _, ⟨hX'.continuousOn, hX'.linearIndependent,
    fun hy ↦ (hX'.span_eq hy).trans (hker (hU'U hy))⟩, fun i ↦ hXs _⟩

/-- **Smooth frames of the `β`-orthogonal of a smooth subbundle.** Let `β` be a `C^n` field of
bilinear forms on a `C^n` vector bundle `E` with finite-dimensional model fibre `F`, and `V` a
family of subspaces of the fibres with `C^n` local frames of size `r`, such that `V x` and its
`β x`-orthogonal meet only in `0` in every fibre. Then the `β`-orthogonal of `V` has `C^n`
local frames of size `finrank 𝕜 F - r`, and it is complementary to `V` in every fibre
(`LinearMap.BilinForm.isCompl_orthogonal_of_disjoint`). -/
theorem orthogonal_of_disjoint [FiniteDimensional 𝕜 F]
    (hV : HasLocalContMDiffSubbundleFrames IB n F (Fin r) V)
    (hβ : ContMDiff IB (IB.prod 𝓘(𝕜, F →L[𝕜] F →L[𝕜] 𝕜)) n
      (fun x ↦ TotalSpace.mk' (F →L[𝕜] F →L[𝕜] 𝕜) x (β x)))
    (hc : ∀ x, Disjoint (V x) (LinearMap.BilinForm.orthogonal (β x).toLinearMap₁₂ (V x))) :
    HasLocalContMDiffSubbundleFrames IB n F (Fin (finrank 𝕜 F - r))
      fun x ↦ LinearMap.BilinForm.orthogonal (β x).toLinearMap₁₂ (V x) :=
  hV.orthogonal_of_disjoint_ker hβ fun x ↦
    have := VectorBundle.finiteDimensional 𝕜 F E x
    LinearMap.BilinForm.inf_ker_eq_bot_of_disjoint_orthogonal (hc x)

/-- **Smooth frames of the orthogonal of a smooth subbundle for a form nondegenerate on it.**
Let `β` be a `C^n` field of bilinear forms on a `C^n` vector bundle `E` with finite-dimensional
model fibre `F`, and `V` a family of subspaces of the fibres with `C^n` local frames of size `r`, on
which every `β x` is nondegenerate. Then the `β`-orthogonal of `V` has `C^n` local frames of size
`finrank 𝕜 F - r`. No reflexivity is needed: nondegeneracy on `V x` makes `V x` meet its
orthogonal only in `0` (`LinearMap.BilinForm.restrict_separatingRight_iff_disjoint_orthogonal`,
applied to the right-separating half of nondegeneracy), so the two are complementary in every
fibre. -/
theorem orthogonal [FiniteDimensional 𝕜 F]
    (hV : HasLocalContMDiffSubbundleFrames IB n F (Fin r) V)
    (hβ : ContMDiff IB (IB.prod 𝓘(𝕜, F →L[𝕜] F →L[𝕜] 𝕜)) n
      (fun x ↦ TotalSpace.mk' (F →L[𝕜] F →L[𝕜] 𝕜) x (β x)))
    (hnd : ∀ x, (LinearMap.BilinForm.restrict (β x).toLinearMap₁₂ (V x)).Nondegenerate) :
    HasLocalContMDiffSubbundleFrames IB n F (Fin (finrank 𝕜 F - r))
      fun x ↦ LinearMap.BilinForm.orthogonal (β x).toLinearMap₁₂ (V x) :=
  hV.orthogonal_of_disjoint hβ fun x ↦
    LinearMap.BilinForm.restrict_separatingRight_iff_disjoint_orthogonal.mp (hnd x).2

variable [IsRCLikeNormedField 𝕜] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul 𝕜 (E x)]

/-- **The `β`-orthogonal projection onto a smooth subbundle is smooth.** Under the hypotheses of
`TauCeti.HasLocalContMDiffSubbundleFrames.orthogonal_of_disjoint`, `V x` and its `β x`-orthogonal
are complementary (`LinearMap.BilinForm.isCompl_orthogonal_of_disjoint`), and the projection of
`E` onto `V` along its `β`-orthogonal is a `C^n` map from the total space of `E` to that of the
subbundle `V`. -/
theorem contMDiff_totalSpace_projectionOnto_orthogonal [FiniteDimensional 𝕜 F]
    (hV : HasLocalContMDiffSubbundleFrames IB n F (Fin r) V)
    (hβ : ContMDiff IB (IB.prod 𝓘(𝕜, F →L[𝕜] F →L[𝕜] 𝕜)) n
      (fun x ↦ TotalSpace.mk' (F →L[𝕜] F →L[𝕜] 𝕜) x (β x)))
    (hc : ∀ x, Disjoint (V x) (LinearMap.BilinForm.orthogonal (β x).toLinearMap₁₂ (V x))) :
    letI := subbundleTopology F (F' := Fin r → 𝕜) V
    letI := hV.fiberBundle
    let hc' (x : B) :
        IsCompl (V x) (LinearMap.BilinForm.orthogonal (β x).toLinearMap₁₂ (V x)) :=
      have := VectorBundle.finiteDimensional 𝕜 F E x
      LinearMap.BilinForm.isCompl_orthogonal_of_disjoint (hc x)
    ContMDiff (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, Fin r → 𝕜)) n
      (fun w : TotalSpace F E ↦ (⟨w.proj, (V w.proj).projectionOnto _ (hc' w.proj) w.snd⟩ :
        TotalSpace (Fin r → 𝕜) fun x ↦ V x)) := by
  intro hc'
  exact hV.contMDiff_totalSpace_projectionOnto_of_isCompl (hV.orthogonal_of_disjoint hβ hc) hc'

/-- **The projection onto the `β`-orthogonal of a smooth subbundle is smooth.** Under the
hypotheses of `TauCeti.HasLocalContMDiffSubbundleFrames.orthogonal_of_disjoint`, `V x` and its
`β x`-orthogonal are complementary (`LinearMap.BilinForm.isCompl_orthogonal_of_disjoint`), and
the projection of `E` onto the `β`-orthogonal of `V` along `V` is a `C^n` map from the total
space of `E` to that of the subbundle given by the frames of
`TauCeti.HasLocalContMDiffSubbundleFrames.orthogonal_of_disjoint`. -/
theorem contMDiff_totalSpace_orthogonal_projectionOnto [FiniteDimensional 𝕜 F]
    (hV : HasLocalContMDiffSubbundleFrames IB n F (Fin r) V)
    (hβ : ContMDiff IB (IB.prod 𝓘(𝕜, F →L[𝕜] F →L[𝕜] 𝕜)) n
      (fun x ↦ TotalSpace.mk' (F →L[𝕜] F →L[𝕜] 𝕜) x (β x)))
    (hc : ∀ x, Disjoint (V x) (LinearMap.BilinForm.orthogonal (β x).toLinearMap₁₂ (V x))) :
    letI := subbundleTopology F (F' := Fin (finrank 𝕜 F - r) → 𝕜)
      fun x ↦ LinearMap.BilinForm.orthogonal (β x).toLinearMap₁₂ (V x)
    letI := (hV.orthogonal_of_disjoint hβ hc).fiberBundle
    let hc' (x : B) :
        IsCompl (V x) (LinearMap.BilinForm.orthogonal (β x).toLinearMap₁₂ (V x)) :=
      have := VectorBundle.finiteDimensional 𝕜 F E x
      LinearMap.BilinForm.isCompl_orthogonal_of_disjoint (hc x)
    ContMDiff (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, Fin (finrank 𝕜 F - r) → 𝕜)) n
      (fun w : TotalSpace F E ↦ (⟨w.proj, Submodule.projectionOnto _ (V w.proj)
          (hc' w.proj).symm w.snd⟩ :
        TotalSpace (Fin (finrank 𝕜 F - r) → 𝕜)
          fun x ↦ LinearMap.BilinForm.orthogonal (β x).toLinearMap₁₂ (V x))) := by
  intro hc'
  exact (hV.orthogonal_of_disjoint hβ hc).contMDiff_totalSpace_projectionOnto_of_isCompl hV
    fun x ↦ (hc' x).symm

end TauCeti.HasLocalContMDiffSubbundleFrames

namespace Bundle

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle n F E IB] [IsContMDiffRiemannianBundle IB n F E]

/-- **Smooth frames of the orthogonal complement of a nowhere-zero section.** In a real `C^n`
Riemannian bundle `E` of rank `k + 1`, the orthogonal complements `(ℝ ∙ s x)ᗮ` of a nowhere-zero
`C^n` section `s` have `C^n` local frames of size `k`, so they form a `C^n` subbundle of `E`
(`TauCeti.HasLocalContMDiffSubbundleFrames.contMDiffVectorBundle`). -/
theorem hasLocalContMDiffSubbundleFrames_orthogonal_span_singleton [FiniteDimensional ℝ F]
    {k : ℕ} {s : ∀ x, E x} (hs : ContMDiff IB (IB.prod 𝓘(ℝ, F)) n fun x ↦ TotalSpace.mk' F x (s x))
    (hne : ∀ x, s x ≠ 0) (hk : finrank ℝ F = k + 1) :
    TauCeti.HasLocalContMDiffSubbundleFrames IB n F (Fin k) fun x ↦ (ℝ ∙ s x)ᗮ := by
  obtain ⟨g, hg, hgi⟩ := IsContMDiffRiemannianBundle.exists_contMDiff (IB := IB) (n := n)
    (F := F) (E := E)
  -- `s` is a global frame of the lines it spans.
  have hV : TauCeti.HasLocalContMDiffSubbundleFrames IB n F (Fin 1) fun x ↦ ℝ ∙ s x :=
    TauCeti.hasLocalContMDiffSubbundleFrames_iff.mpr fun x ↦
    ⟨univ, isOpen_univ, mem_univ x, fun _ ↦ s,
      ⟨fun _ ↦ hs.continuous.continuousOn, fun _ ↦ linearIndependent_unique_iff.mpr (hne _),
        fun _ ↦ by rw [range_const]⟩, fun _ ↦ hs.contMDiffOn⟩
  -- The orthogonal of `ℝ ∙ s x` for the metric, as a bilinear form, is `(ℝ ∙ s x)ᗮ`.
  have hβ (x : B) :
      LinearMap.BilinForm.orthogonal (g x).toLinearMap₁₂ (ℝ ∙ s x) = (ℝ ∙ s x)ᗮ := by
    ext w
    simp only [LinearMap.BilinForm.mem_orthogonal_iff,
      ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, ← hgi, Submodule.mem_span_singleton,
      forall_exists_index, forall_apply_eq_imp_iff, real_inner_smul_left, mul_eq_zero,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact ⟨fun h ↦ (h 1).resolve_left one_ne_zero, fun h _ ↦ Or.inr h⟩
  have h := hV.orthogonal_of_disjoint hg fun x ↦ by
    rw [hβ]
    exact (Submodule.isCompl_orthogonal _).disjoint
  simp only [hβ, hk, Nat.add_sub_cancel] at h
  exact h

end Bundle

namespace ContMDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E E' H H' M N K : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  [FunLike K M N] [ContinuousMapClass K M N] {f : K} {n m : ℕ∞ω}
  [IsManifold I' 1 N] [IsManifold I (m + 1) M]

/-- **The projection onto the tangent images of a map along a `β`-orthogonal is smooth.**
Let `f : M → N` be a `C^n` map of a finite-dimensional manifold whose derivative is injective at
every point, `m + 1 ≤ n`, and `β` a `C^m` field of bilinear forms on the pull-back `f *ᵖ TN`.
If at each point the tangent image `df_x(T_x M)` is complementary to a subspace `W x` that is its
`β x`-orthogonal, then the projection of `f *ᵖ TN` onto the tangent images along `W` is a `C^m`
map from the total space of `f *ᵖ TN` to itself. -/
theorem contMDiff_totalSpace_projection_range_mfderiv (hf : ContMDiff I I' n f)
    (hinj : ∀ x, Function.Injective (mfderiv I I' (f : M → N) x)) (hm : m + 1 ≤ n)
    {β : Π x, ((f : M → N) *ᵖ (TangentSpace I')) x →L[𝕜]
      ((f : M → N) *ᵖ (TangentSpace I')) x →L[𝕜] 𝕜}
    (hβ : ContMDiff I (I.prod 𝓘(𝕜, E' →L[𝕜] E' →L[𝕜] 𝕜)) m
      (fun x ↦ TotalSpace.mk' (E' →L[𝕜] E' →L[𝕜] 𝕜)
        (E := fun x ↦ ((f : M → N) *ᵖ (TangentSpace I')) x →L[𝕜]
          ((f : M → N) *ᵖ (TangentSpace I')) x →L[𝕜] 𝕜) x (β x)))
    {W : Π x, Submodule 𝕜 (TangentSpace I' (f x))}
    (hW : ∀ x, LinearMap.BilinForm.orthogonal (β x).toLinearMap₁₂
      (LinearMap.range (mfderiv I I' (f : M → N) x).toLinearMap) = W x)
    (hc : ∀ x, IsCompl (LinearMap.range (mfderiv I I' (f : M → N) x).toLinearMap) (W x)) :
    ContMDiff (I.prod 𝓘(𝕜, E')) (I.prod 𝓘(𝕜, E')) m
      (fun p : TotalSpace E' ((f : M → N) *ᵖ (TangentSpace I')) ↦
        TotalSpace.mk' E' (E := (f : M → N) *ᵖ (TangentSpace I')) p.proj
          ((LinearMap.range (mfderiv I I' (f : M → N) p.proj).toLinearMap).projection (W p.proj)
            (hc p.proj) p.snd)) := by
  have hc' (x : M) : IsCompl (LinearMap.range (mfderiv I I' (f : M → N) x).toLinearMap)
      (LinearMap.BilinForm.orthogonal (β x).toLinearMap₁₂
        (LinearMap.range (mfderiv I I' (f : M → N) x).toLinearMap)) :=
    (hW x).symm ▸ hc x
  refine ((hf.hasLocalContMDiffSubbundleFrames_range_mfderiv hm hinj)
    |>.contMDiff_totalSpace_projection_orthogonal hβ hc').congr fun p ↦ ?_
  refine congrArg (TotalSpace.mk p.proj) ?_
  congr 2
  exact (hW p.proj).symm

end ContMDiff

end
