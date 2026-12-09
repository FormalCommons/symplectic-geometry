/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.IntegralCurve.ForwardComplete
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.DiscBundle.Embedding
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Liouville.Pullback
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Liouville.TruncatedCompletion
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Opens
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Basic
import SymplecticGeometry.Geometry.Manifold.Flow.Basic
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod
import SymplecticGeometry.Geometry.Manifold.RegularValue.SublevelInterior
import SymplecticGeometry.Geometry.Symplectic.Manifold.SymplecticMap
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import TauCeti.Geometry.Manifold.Flow.Covering
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Symplectic.Liouville.Collar.Basic
import TauCeti.Geometry.Symplectic.Liouville.Flow.Basic

/-!
# The disc bundle embedding is symplectic

This file is for Giroux's Corollary 8, continuing `Complement/DiscBundle/Embedding.lean`.

Let `(W, σ_W, Y)` be a strong filling with a smooth map `ι : W → nonzeroOpens hs`, as in
`Complement/Liouville/Pullback.lean`, and let `Ψ' = truncationInteriorDiffeomorph` be the
diffeomorphism from the charted interior of the truncation `W' = {completionHeight ≤ T}`,
`T = -log (1 - π k ε²)`, of the completion of `W` onto `nonzeroOpens hs`. Then `Ψ'` carries the
completion field `Ŷ`, read on that interior, to the Liouville field `X' = correctedLiouvilleField`
of the corrected primitive `λ' = zeroSetPrimitive α k hα hs - dh`
(`PowerBundle.mfderiv_truncationInteriorDiffeomorph_completionField`).

The proof: `Ψ'` pulls the restriction of `σ` back to the form of `W'` on the interior
(`PowerBundle.isSymplecticMap_truncationInteriorDiffeomorph`) and `λ'` back to the contraction of
`Ŷ` with that form (`PowerBundle.mpullback_truncationInteriorDiffeomorph_correctedPrimitive`).
The field `X'` contracts with `σ` to `λ'` by its definition, and the restriction of `σ` to
`nonzeroOpens hs` is nondegenerate, so Tau Ceti's
`IsLocalDiffeomorph.mfderiv_apply_eq_of_interior_eq` gives the statement.

When `Y` is Liouville on all of `W` and `W` is compact, the corrected primitive behaves along
the flow-out map `flowOutMap` of `Complement/DiscBundle/Embedding.lean` as the model primitive
does along the radial coordinates (`spherePrimitive_apply_mfderiv_radialRadius`): at `(φ, u)` with
`u < T`, it pulls `λ'` back to `e^u` times the pull-back of `λ'` along the slice
`φ ↦ Ψ (discBundlePolar (φ, ε))`, evaluated on the `S`-component of the tangent vector
(`PowerBundle.correctedPrimitive_apply_mfderiv_flowOutMap`). The proof: `flowOutMap` is
`completionMap` after the flow-out `(φ, u) ↦ ψ_u (0, e φ)` of the boundary of the completion,
`ψ` the flow of `Ŷ`. Below the height `T`, `completionMap` pulls `λ'` back to minus the
primitive `λ̂` of the completion (`PowerBundle.correctedPrimitive_apply_mfderiv_completionMap`),
and the flow-out pulls `-λ̂` back to `e^u` times its restriction to the boundary, by Tau Ceti's
`mpullback_flowOf_comp_apply_eq_symplectization`, since `Ŷ` is the Liouville field of `-λ̂`
(`IsStrongFilling.interior_completionField_completionForm`). At `u = 0`, `flowOutMap` is the
slice (`flowOutMap_of_nonneg`), which identifies that restriction with the pull-back of `λ'`
along the slice.

On the punctured part of the disc bundle the two descriptions meet: at `(φ, r)` with `0 < r` and
`π k r² < 1`, the map `Θ ∘ discBundlePolar`, `Θ = discBundleEmbedding`, pulls `λ'` back to the
model primitive `spherePrimitive`
(`PowerBundle.correctedPrimitive_apply_mfderiv_discBundleEmbedding_discBundlePolar`). Near
`(φ, r)`, `Θ ∘ discBundlePolar` is `flowOutMap` after the radial time `u = radialTime k ε r`
(`discBundleEmbedding_discBundlePolar`), so `λ'` pulls back to `e^u` times its pull-back along the
slice, and so does `spherePrimitive` along the radius `radialRadius k ε`
(`spherePrimitive_apply_mfderiv_radialRadius`); on the slice the two agree by the tube hypothesis
`hprim`.

From this, the disc bundle embedding `Θ = discBundleEmbedding`, as a map from the disc bundle of
area `1/k` to `M`, is symplectic, from the model form to `σ`
(`PowerBundle.isSymplecticMap_discBundleEmbedding`). The check is pointwise. Where
the vector has norm `< ε`, `Θ` is the tube `Ψ` on a neighbourhood, and the tube is symplectic.
Elsewhere the point is `discBundlePolar (φ, r)` with `0 < r`, and the differential of
`discBundlePolar` there is onto, so it suffices to compare the two pull-backs along
`discBundlePolar`. The model form pulls back to `d spherePrimitive`
(`mpullback_sphereScale_modelForm_eq_mextDerivₗ_spherePrimitive`). On `nonzeroOpens hs` the
form `σ` is `dλ'` (`mextDeriv_zeroSetPrimitive_sub_mextDerivₗ`), and near `(φ, r)` the pull-back
of `λ'` along `Θ ∘ discBundlePolar` is `spherePrimitive`, so the exterior derivative, which
commutes with pull-backs, gives `d spherePrimitive` on that side too
(`mextDerivₗ_apply_eq_of_eventuallyEq_mpullback`). When `ι` is injective and misses the image of
the open band `0 < r < ε`, the same holds for the diffeomorphism
`discBundleEmbeddingDiffeomorph` of the disc bundle onto the range `V` of `Θ`, with the
restriction of `σ` to `V` (`PowerBundle.isSymplecticMap_discBundleEmbeddingDiffeomorph`).

Finally, the points of `nonzeroOpens hs` outside `V` are those from which an integral curve of
`X'` starts that is defined for all times `t ≥ 0`
(`PowerBundle.notMem_image_discBundleEmbedding_iff`). All is compared in the completion, through
the inclusion `j` of the charted interior of the truncation, a local diffeomorphism
(`TauCeti.isLocalDiffeomorph_coe_interior_scalarRegularSublevel`) that carries the restriction of
the completion field to that field. A point `x` of `nonzeroOpens hs` is in `V` exactly when the
point `z = j (Ψ'⁻¹ x)` is `ψ_u (0, e φ)` for some `u < T`
(`PowerBundle.mem_range_discBundleEmbedding_iff`). If it is not,
then `z` is not in the flow-out of the boundary of the completion at all, since the points
`ψ_u (0, e φ)` with `u ≥ T` lie at height `u`; so the forward orbit of `z` stays in the image of
`W` (`IsStrongFilling.range_flowOf_completionField_completionEnd_zero`), below the height `T`, and
it lifts through `j` (Tau Ceti's `IsLocalDiffeomorph.isMIntegralCurveOn_of_comp`) and `Ψ'` to a
forward curve of `X'`. Conversely, a forward curve of `X'` from `x`, carried to the completion, is
the forward orbit of `z` by uniqueness (Tau Ceti's `IsMIntegralCurveOn.eqOn_of_isPreconnected`),
and stays below `T`; if `z = ψ_u (0, e φ)` with `u < T`, then at the time `T - u` that orbit is at
the height `T`.

Under the hypotheses of `exists_isStrongFilling_interior_diffeomorph_nonzeroOpens`, the
region outside a thin tube that `exists_isStrongFilling_tubeExterior` gives satisfies all the
hypotheses above, so the truncated completion of that theorem comes with the diffeomorphism
`discBundleEmbeddingDiffeomorph` onto its range `V`, for the same function `h`
(`PowerBundle.exists_isStrongFilling_and_discBundleOpens_diffeomorph_nonzeroOpens`).

## Main definitions

* `SymplecticGeometry.PowerBundle.IsSymplecticDiscBundleDiffeomorph`: a diffeomorphism of the
  disc bundle onto an open set of `M` that is a given map on the zero section and symplectic
  from the model form.
* `SymplecticGeometry.PowerBundle.HasDiscBundleEmbedding`: the conclusions on the disc bundle
  map `Θ` of Giroux's Corollary 8, for a given primitive, vector field and zero section map.

## Main results

* `SymplecticGeometry.PowerBundle.mfderiv_truncationInteriorDiffeomorph_completionField`: the
  interior diffeomorphism of the truncation carries the completion field to the corrected
  Liouville field.
* `SymplecticGeometry.PowerBundle.correctedPrimitive_apply_mfderiv_flowOutMap`: along the
  flow-out map, the corrected primitive is `e^u` times its pull-back along the slice `r = ε`.
* `PowerBundle.correctedPrimitive_apply_mfderiv_discBundleEmbedding_discBundlePolar`:
  on the punctured part, the disc bundle embedding pulls the corrected primitive back to the
  model primitive.
* `SymplecticGeometry.PowerBundle.isSymplecticMap_discBundleEmbedding`: the disc bundle
  embedding, as a map to `M`, is a symplectic map from the model form to `σ`.
* `SymplecticGeometry.PowerBundle.isSymplecticMap_discBundleEmbeddingDiffeomorph`: so is the
  diffeomorphism of the disc bundle onto the range of the embedding, into the restriction of `σ`.
* `SymplecticGeometry.PowerBundle.notMem_image_discBundleEmbedding_iff`: a point off the zero set
  of `s` lies outside the range of the disc bundle embedding exactly when an integral curve of the
  corrected Liouville field on `[0, ∞)` starts there.
* `PowerBundle.exists_isStrongFilling_and_discBundleOpens_diffeomorph_nonzeroOpens`:
  the conclusion of `exists_isStrongFilling_interior_diffeomorph_nonzeroOpens` together with the
  diffeomorphism `Θ` of the disc bundle onto `V`, with the properties above, for the same `h`
  (`HasDiscBundleEmbedding`).

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section A,
  Corollary 8.
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §3.5.
-/

public section

open Bundle Set TauCeti TauCeti.OrthonormalFrameBundle Real
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

attribute [local instance] finrank_real_complex_fact'
attribute [local instance] SymplecticGeometry.Bundle.contMDiffFiberBundle_circleFiber

universe u

namespace PowerBundle

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [FiniteDimensional ℝ EB] [IB.Boundaryless] {k : ℤ}
  {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
  {s : Π x, PowerBundle P k x} {σ : SmoothTwoForm I M}
  (f : C^∞⟮IB, B; I, M⟯)
  {Ψ : PartialDiffeomorph (IB.prod 𝓘(ℝ, PowerModel k)) I
      (discBundleOpens ((f : B → M) *ᵖ P) k) M ∞}
  {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W]
  {σW : SmoothTwoForm (𝓡∂ (n + 1)) W} {U : Set W} {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x}

/-! ### The disc bundle embedding, as a predicate -/

section DiscBundleEmbeddingPredicate

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

/-- A diffeomorphism `Θ` from the disc bundle of area `1/k` of `PowerBundle (f *ᵖ P) k` onto an
open set `V` of `M` is a symplectic disc bundle diffeomorphism over `g : B → M` if
* `Θ` sends the point of the zero section over `b` to `g b`;
* `Θ` is a symplectic map from the restriction of the model form `modelForm k τ _` to the disc
  bundle to the restriction of `σ` to `V`, where the model form is built from the pull-back of the
  connection form `α` along `f`. -/
structure IsSymplecticDiscBundleDiffeomorph (k : ℤ) (σ : SmoothTwoForm I M)
    (hα : IsCircleConnectionForm α) (τ : SmoothForm IB B ℝ 2) {V : TopologicalSpace.Opens M}
    (Θ : discBundleOpens ((f : B → M) *ᵖ P) k ≃ₘ⟮IB.prod 𝓘(ℝ, PowerModel k), I⟯ V)
    (g : B → M) : Prop where
  /-- `Θ` sends the point of the zero section over `b` to `g b`. -/
  apply_discBundleZeroSection :
    ∀ b, (Θ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b) : M) = g b
  /-- `Θ` pulls the restriction of `σ` back to the restriction of the model form. -/
  isSymplecticMap :
    SmoothTwoForm.IsSymplecticMap
      (SmoothForm.mpullback (Subtype.val : discBundleOpens ((f : B → M) *ᵖ P) k → _)
        contMDiff_subtypeVal
        (modelForm k τ (isConnectionForm_mapCoeff_iff.2 (hα.mpullback_pullbackLift f f.contMDiff))))
      (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ) Θ

variable {f} in
/-- `IsSymplecticDiscBundleDiffeomorph` as a conjunction. -/
theorem isSymplecticDiscBundleDiffeomorph_iff {hα : IsCircleConnectionForm α}
    {τ : SmoothForm IB B ℝ 2} {V : TopologicalSpace.Opens M}
    {Θ : discBundleOpens ((f : B → M) *ᵖ P) k ≃ₘ⟮IB.prod 𝓘(ℝ, PowerModel k), I⟯ V}
    {g : B → M} :
    IsSymplecticDiscBundleDiffeomorph f k σ hα τ Θ g ↔
      (∀ b, (Θ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b) : M) = g b) ∧
        SmoothTwoForm.IsSymplecticMap
          (SmoothForm.mpullback (Subtype.val : discBundleOpens ((f : B → M) *ᵖ P) k → _)
            contMDiff_subtypeVal
            (modelForm k τ (isConnectionForm_mapCoeff_iff.2 (hα.mpullback_pullbackLift f
              f.contMDiff))))
          (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ) Θ :=
  ⟨fun h ↦ ⟨h.apply_discBundleZeroSection, h.isSymplecticMap⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- The conclusions on the disc bundle map `Θ` in Giroux's Corollary 8 (applied to the corrected
primitive `η = λ'` and its Liouville field `X = X'`, with `O` the complement of the zero set).
For a connection form `α` on `P` with pull-back along `f : B → M`, a form `τ` on `B`, an open set
`O` of `M` with a one-form `η` and a vector field `X` on it, and a map `g : B → M`: there are an
open set `V` of `M` and a diffeomorphism `Θ` from the disc bundle of area `1/k` of
`PowerBundle (f *ᵖ P) k` onto `V` such that
* `Θ` sends the zero section to `g` and is symplectic from the restriction of the model form
  `modelForm k τ _` to that of `σ` (`IsSymplecticDiscBundleDiffeomorph`);
* at `(φ, r)` with `0 < r` and `π k r² < 1`, the point `Θ (discBundlePolar (φ, r))` lies in `O`,
  and `Θ ∘ discBundlePolar` pulls `η` back to the model primitive `spherePrimitive` there;
* a point `x` of `O` lies outside `V` exactly when it lies in the forward-complete set
  `forwardCompleteSet I X`: some integral curve of `X`, defined on `[0, ∞)`, starts at `x`. -/
def HasDiscBundleEmbedding (k : ℤ) (σ : SmoothTwoForm I M) (hα : IsCircleConnectionForm α)
    (τ : SmoothForm IB B ℝ 2) (O : TopologicalSpace.Opens M) (η : SmoothForm I O ℝ 1)
    (X : Π x : O, TangentSpace I x) (g : B → M) : Prop :=
  ∃ (V : TopologicalSpace.Opens M)
    (Θ : discBundleOpens ((f : B → M) *ᵖ P) k ≃ₘ⟮IB.prod 𝓘(ℝ, PowerModel k), I⟯ V),
    IsSymplecticDiscBundleDiffeomorph f k σ hα τ Θ g ∧
    (∀ φ r, 0 < r → π * k * r ^ 2 < 1 →
      ∃ hx : (Θ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)) : M) ∈ O,
        ∀ v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (φ, r),
          η.val ⟨_, hx⟩
              ![mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I
                (fun p ↦ (Θ (discBundlePolar ((f : B → M) *ᵖ P) k p) : M)) (φ, r) v] =
            (spherePrimitive k (hα.mpullback_pullbackLift f f.contMDiff)).val (φ, r) ![v]) ∧
    ∀ x : O, (x : M) ∉ V ↔ x ∈ forwardCompleteSet I X

variable {f} in
/-- The defining property of `HasDiscBundleEmbedding`. -/
theorem hasDiscBundleEmbedding_def {hα : IsCircleConnectionForm α} {τ : SmoothForm IB B ℝ 2}
    {O : TopologicalSpace.Opens M} {η : SmoothForm I O ℝ 1} {X : Π x : O, TangentSpace I x}
    {g : B → M} :
    HasDiscBundleEmbedding f k σ hα τ O η X g ↔
      ∃ (V : TopologicalSpace.Opens M)
        (Θ : discBundleOpens ((f : B → M) *ᵖ P) k ≃ₘ⟮IB.prod 𝓘(ℝ, PowerModel k), I⟯ V),
        IsSymplecticDiscBundleDiffeomorph f k σ hα τ Θ g ∧
        (∀ φ r, 0 < r → π * k * r ^ 2 < 1 →
          ∃ hx : (Θ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)) : M) ∈ O,
            ∀ v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (φ, r),
              η.val ⟨_, hx⟩
                  ![mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I
                    (fun p ↦ (Θ (discBundlePolar ((f : B → M) *ᵖ P) k p) : M)) (φ, r) v] =
                (spherePrimitive k (hα.mpullback_pullbackLift f f.contMDiff)).val (φ, r) ![v]) ∧
        ∀ x : O, (x : M) ∉ V ↔ x ∈ forwardCompleteSet I X :=
  Iff.rfl

variable {f} in
/-- `HasDiscBundleEmbedding` depends on the map `g` only through its values: it passes to a
map `g'` equal to `g` at every point. -/
theorem HasDiscBundleEmbedding.congr {hα : IsCircleConnectionForm α} {τ : SmoothForm IB B ℝ 2}
    {O : TopologicalSpace.Opens M} {η : SmoothForm I O ℝ 1} {X : Π x : O, TangentSpace I x}
    {g g' : B → M} (hΘ : HasDiscBundleEmbedding f k σ hα τ O η X g) (hg : ∀ b, g b = g' b) :
    HasDiscBundleEmbedding f k σ hα τ O η X g' :=
  funext hg ▸ hΘ

end DiscBundleEmbeddingPredicate

/-! ### The tube hypotheses

The rest of this file shares the following hypotheses, section variables that each statement
includes as it needs them:
* `hn`: `E` has dimension `n + 1`;
* `hk`: `0 < k`;
* `hα`, `hασ`: `α` is a connection form on `P` with curvature `-2π σ`;
* `hcurv`, `hτ`: `τ` is a nondegenerate form on `B`, and `k` times the curvature of the
  pulled-back connection is `-2π k τ`;
* `hΨ`: the tube `Ψ` is symplectic on its source, from the model form to `σ`;
* `hs`, `h0`: the section `s` is smooth and vanishes on the image under `Ψ` of the zero
  section, and `hzero`: it vanishes nowhere else;
* `hσ`: `σ` is nondegenerate on `nonzeroOpens hs`;
* `hh`: the function `h` is smooth on `nonzeroOpens hs`;
* `hr₁`: `0 < r₁`;
* `hbandr`, `hprim`: the pairs `(φ, r)` with `|r| < r₁` lie in `polarQuotientOpens`, and at
  those with `0 < r < r₁` the map `tubePolarMap` pulls `λ' = zeroSetPrimitive α k hα hs - dh`
  back to `spherePrimitive`. -/

section Tube

variable (hn : Module.finrank ℝ E = n + 1)
  (hk : 0 < k) (hα : IsCircleConnectionForm α) (hασ : hα.curvature = -(2 * π) • σ)
  {τ : SmoothForm IB B ℝ 2}
  (hcurv : (k : ℝ) • (hα.mpullback_pullbackLift f f.contMDiff).curvature = -(2 * π * k) • τ)
  (hτ : SmoothTwoForm.IsNondegenerate τ)
  (hΨ : SmoothTwoForm.IsSymplecticMapOn
      (SmoothForm.mpullback (Subtype.val : discBundleOpens ((f : B → M) *ᵖ P) k → _)
        contMDiff_subtypeVal
        (modelForm k τ (isConnectionForm_mapCoeff_iff.2 (hα.mpullback_pullbackLift f f.contMDiff))))
          σ Ψ
      Ψ.source)
  (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
    fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
  (h0 : ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
  (hzero : ∀ x, s x = 0 → ∃ b, Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b) = x)
  (hσ : SmoothTwoForm.IsNondegenerate
    (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ))
  {h : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs)) {r₁ : ℝ} (hr₁ : 0 < r₁)
  (hbandr : {p : ManifoldTotalSpace Circle
          (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ | |p.2| < r₁} ⊆
        polarQuotientOpens Ψ hs h0)
  (hprim : ∀ (p : polarQuotientOpens Ψ hs h0) (hp : 0 < p.val.2), p.val.2 < r₁ →
        ∀ v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p,
          (zeroSetPrimitive α k hα hs).val
              ⟨tubePolarMap Ψ hs h0 p, tubePolarMap_mem_nonzeroOpens hs h0 hp.ne'⟩
              ![mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v] -
            (show ℝ from mfderiv I 𝓘(ℝ) h (tubePolarMap Ψ hs h0 p)
              (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v)) =
          (spherePrimitive k (hα.mpullback_pullbackLift f f.contMDiff)).val p ![v])

/-! ### The gluing data

The rest of this section, apart from `section Compact`, shares the following hypotheses on the
gluing data `ι`, `ε` and `e`, as section variables:
* `hε`, `hkε`, `hsrc`, `he`, `hι`, `hpq`: `0 < ε`, `π k ε² < 1`,
  `discBundlePolar (φ, r) ∈ Ψ.source` for `r ∈ [0, ε]`, `ι (e φ) = Ψ (discBundlePolar (φ, ε))`,
  `ι` lands in `nonzeroOpens hs`, and `(φ, r) ∈ polarQuotientOpens` for `0 < r ≤ ε`;
* `hεr`: `ε < r₁`;
* `hιs`, `hισ`, `hιY`: `ι`, as a map into `nonzeroOpens hs`, is smooth, pulls `σ` back to
  `σ_W`, and sends `Y` to `correctedLiouvilleField`.

The strong filling `hW`, and with it the collar hypothesis `hcollar`, which mentions its collar,
are not among them: `mfderiv_truncationInteriorDiffeomorph_completionField` holds for a filling
`IsStrongFilling σW U Y` with any `U`, while `section DiscBundleEmbedding` needs `U = univ`. -/

section Gluing

variable (ι : C(W, M))
  {ε : ℝ} (hε : 0 < ε) (hkε : π * k * ε ^ 2 < 1)
  (hsrc :
    ∀ φ, ∀ r ∈ Icc 0 ε, discBundlePolar ((f : B → M) *ᵖ P) k (φ, r) ∈ Ψ.source)
  (e :
    ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ)
      ≃ₘ⟮IB.prod (𝓡 1), 𝓡 n⟯ (𝓡∂ (n + 1)).boundary W)
  (he : ∀ φ, ι (e φ) = Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε)))
  (hι : ∀ p, ι p ∈ nonzeroOpens hs)
  (hpq : ∀ φ, ∀ r ∈ Ioc 0 ε, (φ, r) ∈ polarQuotientOpens Ψ hs h0)
  (hεr : ε < r₁)
  (hιs : ContMDiff (𝓡∂ (n + 1)) I ∞ fun p ↦ (⟨ι p, hι p⟩ : nonzeroOpens hs))
  (hισ : SmoothForm.mpullback _ hιs
    (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ) = σW)
  (hιY : ∀ p, mfderiv (𝓡∂ (n + 1)) I (fun p ↦ (⟨ι p, hι p⟩ : nonzeroOpens hs)) p (Y p) =
    correctedLiouvilleField k α hα hs hσ hh ⟨ι p, hι p⟩)

section

variable [CompactSpace ((𝓡∂ (n + 1)).boundary W)]

include hn hk hα hασ hcurv hτ hΨ hs h0 hσ hh hbandr hprim ι hε hkε hsrc e he hι hpq hεr hιs hισ
  hιY in
/-- **The interior diffeomorphism of the truncation carries the completion field to the corrected
Liouville field.** In the setting of `isSymplecticMap_truncationInteriorDiffeomorph`, at each point
`z` of the charted interior of the truncation `W' = {completionHeight ≤ T}`,
`T = -log (1 - π k ε²)`, the differential of `truncationInteriorDiffeomorph` at `z` sends the
completion field, read on that interior, to the Liouville field `X' = correctedLiouvilleField` of
`λ' = zeroSetPrimitive α k hα hs - dh` at the image of `z`. -/
theorem mfderiv_truncationInteriorDiffeomorph_completionField (hW : IsStrongFilling σW U Y)
    (hcollar : ∀ φ, ∀ t ∈ Ioc (-hW.collarWidth) 0, radialRadius k ε t < r₁ →
        ι (hW.collarFlow (t, e φ)) =
          Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, radialRadius k ε t)))
    (hιinj : Function.Injective ι)
    (hband :
      ∀ p φ, ∀ r ∈ Ioo 0 ε, ι p ≠ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)))
    (hcover : ∀ y : nonzeroOpens hs, (y : M) ∈ range ι ∨
        ∃ φ, ∃ r ∈ Ioo 0 ε, Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)) = y) :
    letI := hW.truncationChartedSpace (neg_log_one_sub_pi_mul_sq_pos (Int.cast_pos.2 hk) hε hkε).le
    haveI := hW.isManifold_truncationChartedSpace
      (neg_log_one_sub_pi_mul_sq_pos (Int.cast_pos.2 hk) hε hkε).le
    ∀ z, mfderiv (𝓡 (n + 1)) I
        (truncationInteriorDiffeomorph f hW ι hk hkε hsrc e he hs h0 hι hpq hε
          (isLocalDiffeomorphAt_of_mpullback_nonzeroOpens hn hW hι hιs hισ) hεr hcollar hιinj
          hband hcover) z
        (VectorField.mpullback (𝓡 (n + 1)) (𝓡∂ (n + 1)) Subtype.val
          (VectorField.mpullback (𝓡∂ (n + 1)) (𝓡 (n + 1)) Subtype.val hW.completionField) z) =
      correctedLiouvilleField k α hα hs hσ hh
        (truncationInteriorDiffeomorph f hW ι hk hkε hsrc e he hs h0 hι hpq hε
          (isLocalDiffeomorphAt_of_mpullback_nonzeroOpens hn hW hι hιs hισ) hεr hcollar hιinj
          hband hcover z) := by
  have hT := neg_log_one_sub_pi_mul_sq_pos (Int.cast_pos.2 hk) hε hkε
  let _ := hW.truncationChartedSpace hT.le
  have _ := hW.isManifold_truncationChartedSpace hT.le
  set q := truncationInteriorDiffeomorph f hW ι hk hkε hsrc e he hs h0 hι hpq hε
    (isLocalDiffeomorphAt_of_mpullback_nonzeroOpens hn hW hι hιs hισ) hεr hcollar hιinj hband
    hcover
  -- The form of the truncation, and the completion field read on the truncation.
  set σT := SmoothForm.mpullback Subtype.val
    (contMDiff_subtypeVal_scalarRegularSublevel
      (IsStrongFilling.isRegularValue_completionHeight (h := hW) hT.le)
      finrank_euclideanSpace_fin (by simp) hW.contMDiff_completionHeight) hW.completionForm
  set Y' := VectorField.mpullback (𝓡∂ (n + 1)) (𝓡 (n + 1))
    (Subtype.val : {z | hW.completionHeight z ≤ -log (1 - π * k * ε ^ 2)} → hW.Completion)
    hW.completionField
  have hval := (𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior
    (M := {z | hW.completionHeight z ≤ -log (1 - π * k * ε ^ 2)}) (n := ∞)
  -- The field on the interior contracts with the form of the interior to the pull-back of
  -- `ι_{Y'} σT`.
  have hZ : RoughForm.interior (VectorField.mpullback (𝓡 (n + 1)) (𝓡∂ (n + 1)) Subtype.val Y')
      (SmoothForm.mpullback Subtype.val hval.contMDiff σT).val =
      mpullback (𝓡 (n + 1)) (𝓡∂ (n + 1)) Subtype.val (RoughForm.interior Y' σT.val) := by
    rw [SmoothForm.coe_mpullback]
    exact (mpullback_interior _ _ _ _ fun z ↦ (hval z).mfderiv_apply_mpullback (by simp) Y').symm
  have hq := (SmoothTwoForm.isSymplecticMap_iff_mpullback_eq q.contMDiff).1
    (isSymplecticMap_truncationInteriorDiffeomorph f f.contMDiff hn hk hα hασ hcurv hτ hΨ hs h0 hσ
      hh hbandr hprim hW ι hε hkε hsrc e he hι hιs hισ hιY hεr hcollar hpq hιinj hband hcover)
  exact q.isLocalDiffeomorph.mfderiv_apply_eq_of_interior_eq hσ hq
    (mpullback_truncationInteriorDiffeomorph_correctedPrimitive f f.contMDiff hn hk hα hασ hcurv hτ
      hΨ hs h0 hσ hh hbandr hprim hW ι hε hkε hsrc e he hι hιs hισ hιY hεr hcollar hpq hιinj hband
      hcover)
    hZ (interior_correctedLiouvilleField hα hs hσ hh)

include hα hs h0 hh hprim hε hεr in
omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- On the slice `r = ε` inside `polarQuotientOpens`, with `0 < ε < r₁`, the tube hypothesis
`hprim` says that the slice `φ ↦ Ψ (discBundlePolar (φ, ε))` pulls the corrected primitive
`λ' = zeroSetPrimitive α k hα hs - dh` back to the pull-back of `spherePrimitive` along
`φ ↦ (φ, ε)`. -/
private theorem correctedPrimitive_apply_mfderiv_slice
    (φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ))
    (hφ : (φ, ε) ∈ polarQuotientOpens Ψ hs h0) (x : TangentSpace (IB.prod (𝓡 1)) φ) :
    (zeroSetPrimitive α k hα hs - mextDerivₗ I 0 (SmoothForm.ofFunction
        ⟨h ∘ Subtype.val, hh.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property⟩)).val
        ⟨_, tubePolarMap_mem_nonzeroOpens hs h0 (p := ⟨(φ, ε), hφ⟩) hε.ne'⟩
        ![mfderiv (IB.prod (𝓡 1)) I (fun φ ↦ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε))) φ
          x] =
      (SmoothForm.mpullback (fun φ ↦ (φ, ε)) (contMDiff_id.prodMk contMDiff_const)
        (spherePrimitive k (hα.mpullback_pullbackLift f f.contMDiff))).val φ ![x] := by
  set q : polarQuotientOpens Ψ hs h0 := ⟨(φ, ε), hφ⟩
  set G := fun p : ManifoldTotalSpace Circle
    (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ ↦
      Ψ (discBundlePolar ((f : B → M) *ᵖ P) k p)
  have hGd : MDifferentiableAt ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I G (φ, ε) :=
    (contMDiffAt_comp_discBundlePolar (mem_polarQuotientOpens.1 hφ).1
      (mem_polarQuotientOpens.1 hφ).2.1).mdifferentiableAt (by simp)
  set y := mfderiv (IB.prod (𝓡 1)) ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (fun φ ↦ (φ, ε)) φ x
  have hdy : mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) q y =
      mfderiv (IB.prod (𝓡 1)) I (fun φ ↦ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε))) φ
        x :=
    (mfderiv_tubePolarMap_apply q y).trans
      (mfderiv_comp_apply (x := φ) hGd (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
        x).symm
  have h1 := hprim q hε hεr y
  rw [hdy] at h1
  refine (zeroSetPrimitive_sub_mextDerivₗ_apply hα hs hh _ _).trans (h1.trans ?_)
  rw [SmoothForm.coe_mpullback, mpullback_apply]
  congr 1
  funext i
  fin_cases i
  rfl

end

/-! ### The setting of the disc bundle embedding

The results from here up to `section Compact` are about `flowOutMap` and `discBundleEmbedding`
for a compact `W` whose field `Y` is Liouville on all of `W`. Each of their statements includes
the tube hypotheses `hn`, `hk`, `hα`, `hασ`, `hcurv`, `hτ`, `hΨ`, `hs`, `h0`, `hσ`, `hh`,
`hbandr` and `hprim` (not `hzero` or `hr₁`), all the gluing hypotheses of `section Gluing`,
and the following section variables:
* `hW`: `(W, σ_W, Y)` is a strong filling with `Y` Liouville on all of `W`;
* `hcollar`: `ι` sends the collar point `Φ (t, e φ)` to
  `Ψ (discBundlePolar (φ, radialRadius k ε t))` where that radius is `< r₁`. -/

section DiscBundleEmbedding

variable [CompactSpace W] (hW : IsStrongFilling σW univ Y)
  (hcollar : ∀ φ, ∀ t ∈ Ioc (-hW.collarWidth) 0, radialRadius k ε t < r₁ →
      ι (hW.collarFlow (t, e φ)) =
        Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, radialRadius k ε t)))

include hn hk hα hασ hcurv hτ hΨ hs h0 hσ hh hbandr hprim ι hε hkε hsrc e he hι hpq hεr hιs
  hισ hιY hW hcollar

/-- Along the flow-out `(φ, u) ↦ ψ_u (0, e φ)` of the boundary of the completion, where `ψ` is
the flow of the completion field, the map `flowOutMap` pulls the corrected primitive `λ'` back to
`e^u` times the pull-back of `-λ̂` to the frames along `φ ↦ (0, e φ)`, evaluated on the
`S`-component of the tangent vector. -/
private theorem correctedPrimitive_apply_mfderiv_flowOutMap_eq_exp_mul
    (φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ))
    {u : ℝ} (hu : u < -log (1 - π * k * ε ^ 2))
    (v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (φ, u)) :
    (zeroSetPrimitive α k hα hs - mextDerivₗ I 0 (SmoothForm.ofFunction
        ⟨h ∘ Subtype.val, hh.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property⟩)).val
        ⟨_, flowOutMap_mem_nonzeroOpens f hW ι e hk hε hkε hsrc he hs h0 hι hpq φ hu⟩
        ![mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (flowOutMap f hW ι e hk hε hkε hsrc he) (φ, u) v] =
      exp u * (SmoothForm.mpullback (fun φ ↦ hW.completionEnd (0, e φ))
        ((hW.contMDiff_completionEnd_mk (neg_lt_zero.2 hW.collarWidth_pos)).comp e.contMDiff)
        (-hW.completionPrimitive)).val φ ![v.1] := by
  have hT := neg_log_one_sub_pi_mul_sq_pos (Int.cast_pos.2 hk) hε hkε
  let _ := hW.truncationChartedSpace hT.le
  have hιW := isLocalDiffeomorphAt_of_mpullback_nonzeroOpens hn hW hι hιs hισ
  set G := completionMap f hW ι e.toHomeomorph hk hε.le hkε hsrc he
  set ι₁ := fun φ ↦ hW.completionEnd (0, e φ)
  have hι₁ : ContMDiff (IB.prod (𝓡 1)) (𝓡 (n + 1)) ∞ ι₁ :=
    (hW.contMDiff_completionEnd_mk (neg_lt_zero.2 hW.collarWidth_pos)).comp e.contMDiff
  -- The flow-out `Fl (t, φ) = ψ_t (ι₁ φ)`; `flowOutMap` is `G ∘ Fl` after the swap.
  set Fl := fun q : ℝ × _ ↦ flowOf hW.completionField q.1 (ι₁ q.2)
  have hc := hW.isCompleteVectorField_completionField
  have hFl : MDifferentiableAt (𝓘(ℝ).prod (IB.prod (𝓡 1))) (𝓡 (n + 1)) Fl (u, φ) :=
    ((hW.isLocalDiffeomorph_flowOf_completionField_completionEnd_zero (u, e φ)).mdifferentiableAt
      (by simp)).comp (u, φ)
      ((contMDiff_fst.prodMk (e.contMDiff.comp contMDiff_snd)).mdifferentiableAt (by simp))
  have hGd := (isLocalDiffeomorphAt_completionMap_of_mem_interior f hW ι hk hε.le hkε hsrc e he
    hT.le le_rfl hιW hεr hcollar (flowOutInteriorPoint f hW e hk hε hkε φ hu)).mdifferentiableAt
      (by simp)
  rw [coe_flowOutInteriorPoint] at hGd
  have hmem := flowOutMap_mem_nonzeroOpens f hW ι e hk hε hkε hsrc he hs h0 hι hpq φ hu
  have hG : G (Fl (u, φ)) ∈ nonzeroOpens hs := by
    rwa [flowOutMap_def] at hmem
  -- The differential of `flowOutMap` by the chain rule.
  set sw := (Prod.swap : ManifoldTotalSpace Circle
    (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ → _)
  have hsw : MDifferentiableAt ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (𝓘(ℝ).prod (IB.prod (𝓡 1))) sw
      (φ, u) :=
    mdifferentiableAt_snd.prodMk mdifferentiableAt_fst
  have hF : flowOutMap f hW ι e hk hε hkε hsrc he = G ∘ (Fl ∘ sw) :=
    funext fun p ↦ flowOutMap_def f hW ι e hk hε hkε hsrc he p
  set w := mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (𝓘(ℝ).prod (IB.prod (𝓡 1))) sw (φ, u) v
  have hd : mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (flowOutMap f hW ι e hk hε hkε hsrc he) (φ, u) v =
      mfderiv (𝓡 (n + 1)) I G (Fl (u, φ))
        (mfderiv (𝓘(ℝ).prod (IB.prod (𝓡 1))) (𝓡 (n + 1)) Fl (u, φ) w) := by
    rw [hF, mfderiv_comp_apply (x := (φ, u)) (f := Fl ∘ sw) hGd (hFl.comp (φ, u) hsw),
      mfderiv_comp_apply (x := (φ, u)) hFl hsw]
    -- `(Fl ∘ sw) (φ, u)` is `Fl (u, φ)`.
    rfl
  have hw : (Manifold.tangentSpaceProdEquiv (u, φ) w).2 = v.1 := by
    simp only [w, sw]
    rw [mfderiv_swap, Manifold.tangentSpaceProdEquiv_apply]
    -- The tangent spaces of the products are those of the factors, as type synonyms.
    rfl
  have hpt : (⟨_, hmem⟩ : nonzeroOpens hs) = ⟨_, hG⟩ :=
    Subtype.ext (flowOutMap_def f hW ι e hk hε hkε hsrc he (φ, u))
  -- The completion map pulls `λ'` back to `-λ̂` below the height `T`.
  have h1 := correctedPrimitive_apply_mfderiv_completionMap f f.contMDiff hk hα hασ hcurv hτ hΨ hs
    h0 hσ hh hbandr hprim hW ι hε hkε hsrc e he hι hιs hισ hιY hεr hcollar
    (hW.completionHeight_flowOf_completionField_completionEnd_zero_lt hT hu (e φ)) hGd hG
    ![mfderiv (𝓘(ℝ).prod (IB.prod (𝓡 1))) (𝓡 (n + 1)) Fl (u, φ) w]
  -- The flow-out pulls `-λ̂` back to `e^u` times its pull-back along `ι₁`.
  have hZα : (mextDeriv (-hW.completionPrimitive).val).interior hW.completionField =
      (-hW.completionPrimitive).val := by
    rw [hW.isLiouvilleCompletion_completion.mextDeriv_eq]
    exact hW.interior_completionField_completionForm
  have h2 := DFunLike.congr_fun (mpullback_flowOf_comp_apply_eq_symplectization
    hW.contMDiff_completionField hι₁ hZα (hc.mem_flowDomain _ _) (p := (u, φ))) ![w]
  rw [mpullback_apply, SmoothForm.symplectization_apply, hw, NegMemClass.coe_neg, Pi.neg_apply,
    ContinuousAlternatingMap.neg_apply] at h2
  simp only at h2
  have hv : ∀ x : TangentSpace (𝓡 (n + 1)) (Fl (u, φ)),
      (![mfderiv (𝓡 (n + 1)) I G (Fl (u, φ)) x] : Fin 1 → TangentSpace I (G (Fl (u, φ)))) =
        fun i ↦ mfderiv (𝓡 (n + 1)) I G (Fl (u, φ)) (![x] i) := fun x ↦ by
    funext i
    fin_cases i
    simp
  rw [hd, hpt]
  refine Eq.trans ?_ (h1.trans (Eq.trans ?_ h2))
  · congr 1
    exact hv _
  · congr 2
    funext i
    fin_cases i
    -- `Fl` is the flow-out written out in `h2`.
    rfl

/-- **The corrected primitive along the flow-out map.** Under the hypotheses of
this section, let `T = -log (1 - π k ε²)`. At a pair `p = (φ, u)` with `u < T`, the map
`flowOutMap` pulls the corrected primitive `λ' = zeroSetPrimitive α k hα hs - dh` back to `e^u`
times its pull-back along the slice `φ ↦ Ψ (discBundlePolar (φ, ε))`, evaluated on the
`S`-component of the tangent vector. This is the counterpart in `M` of
`spherePrimitive_apply_mfderiv_radialRadius` for the model primitive. -/
theorem correctedPrimitive_apply_mfderiv_flowOutMap
    {p : ManifoldTotalSpace Circle
      (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ}
    (hp : p.2 < -log (1 - π * k * ε ^ 2))
    (v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p) :
    (zeroSetPrimitive α k hα hs - mextDerivₗ I 0 (SmoothForm.ofFunction
        ⟨h ∘ Subtype.val, hh.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property⟩)).val
        ⟨_, flowOutMap_mem_nonzeroOpens f hW ι e hk hε hkε hsrc he hs h0 hι hpq p.1 hp⟩
        ![mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (flowOutMap f hW ι e hk hε hkε hsrc he) p v] =
      exp p.2 * (zeroSetPrimitive α k hα hs - mextDerivₗ I 0 (SmoothForm.ofFunction
        ⟨h ∘ Subtype.val, hh.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property⟩)).val
        ⟨_, he p.1 ▸ hι (e p.1)⟩
        ![mfderiv (IB.prod (𝓡 1)) I (fun φ ↦ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε))) p.1
          v.1] := by
  have hT := neg_log_one_sub_pi_mul_sq_pos (Int.cast_pos.2 hk) hε hkε
  have hιW := isLocalDiffeomorphAt_of_mpullback_nonzeroOpens hn hW hι hιs hισ
  -- The slice `r = ε` is the flow-out map at time `0`.
  set j := fun φ : ManifoldTotalSpace Circle
    (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) ↦ (φ, (0 : ℝ))
  have hslice : (fun φ ↦ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε))) =
      flowOutMap f hW ι e hk hε hkε hsrc he ∘ j := by
    funext φ
    rw [Function.comp_apply, flowOutMap_of_nonneg f hW ι e hk hε hkε hsrc he φ le_rfl,
      radialRadius_zero (Int.cast_pos.2 hk) hε.le]
  have hd : mfderiv (IB.prod (𝓡 1)) I (fun φ ↦ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε)))
      p.1 v.1 = mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (flowOutMap f hW ι e hk hε hkε hsrc he)
        (p.1, 0) (mfderiv (IB.prod (𝓡 1)) ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) j p.1 v.1) :=
    (congrArg (fun F ↦ (mfderiv (IB.prod (𝓡 1)) I F p.1 v.1 : E)) hslice).trans
      (mfderiv_comp_apply (x := p.1)
        ((isLocalDiffeomorphAt_flowOutMap f hW ι e hk hε hkε hsrc he hιW hεr hcollar p.1
          hT).mdifferentiableAt (by simp)) (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
        v.1)
  have hj : (mfderiv (IB.prod (𝓡 1)) ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) j p.1 v.1).1 = v.1 := by
    have h := Manifold.tangentSpaceProdEquiv_mfderiv_prodMk_left (I := IB.prod (𝓡 1))
      (I' := 𝓘(ℝ)) (x := p.1) (y := (0 : ℝ)) v.1
    rw [Manifold.tangentSpaceProdEquiv_apply] at h
    -- `j` is the slice `z ↦ (z, 0)` of `h`, as a local definition.
    exact (congrArg Prod.fst h :)
  have hpt : (⟨_, he p.1 ▸ hι (e p.1)⟩ : nonzeroOpens hs) =
      ⟨_, flowOutMap_mem_nonzeroOpens f hW ι e hk hε hkε hsrc he hs h0 hι hpq p.1 hT⟩ :=
    Subtype.ext (congrFun hslice p.1)
  have h0' := correctedPrimitive_apply_mfderiv_flowOutMap_eq_exp_mul f hn hk hα hασ hcurv hτ hΨ hs
    h0 hσ hh hbandr hprim ι hε hkε hsrc e he hι hpq hεr hιs hισ hιY hW hcollar p.1 hT
    (mfderiv (IB.prod (𝓡 1)) ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) j p.1 v.1)
  rw [correctedPrimitive_apply_mfderiv_flowOutMap_eq_exp_mul f hn hk hα hασ hcurv hτ hΨ hs h0 hσ hh
    hbandr hprim ι hε hkε hsrc e he hι hpq hεr hιs hισ hιY hW hcollar p.1 hp v, hd, hpt, h0',
    exp_zero, one_mul, hj]

/-- **The disc bundle embedding pulls the corrected primitive back to the model primitive.** Under
the hypotheses of this section, at a pair `(φ, r)` with `0 < r` and `π k r² < 1`, the map
`Θ ∘ discBundlePolar`, with `Θ = discBundleEmbedding`, pulls the corrected primitive
`λ' = zeroSetPrimitive α k hα hs - dh` back to the model primitive `spherePrimitive`. -/
theorem correctedPrimitive_apply_mfderiv_discBundleEmbedding_discBundlePolar
    (φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ))
    {r : ℝ} (hr : 0 < r) (hkr : π * k * r ^ 2 < 1)
    (v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (φ, r)) :
    (zeroSetPrimitive α k hα hs - mextDerivₗ I 0 (SmoothForm.ofFunction
        ⟨h ∘ Subtype.val, hh.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property⟩)).val
        ⟨_, discBundleEmbedding_discBundlePolar_mem_nonzeroOpens f hW ι e hk hε hkε hsrc he hs h0
          hι hpq φ hr hkr⟩
        ![mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I
          (fun p ↦ discBundleEmbedding f hW ι e hk hε hkε hsrc he
            (discBundlePolar ((f : B → M) *ᵖ P) k p)) (φ, r) v] =
      (spherePrimitive k (hα.mpullback_pullbackLift f f.contMDiff)).val (φ, r) ![v] := by
  have hk' : (0 : ℝ) < k := Int.cast_pos.2 hk
  have hιW := isLocalDiffeomorphAt_of_mpullback_nonzeroOpens hn hW hι hιs hισ
  set u := radialTime k ε r
  have hu : u < -log (1 - π * k * ε ^ 2) := radialTime_lt_neg_log hk' hkε hr hkr
  -- The radial time and the radius, on the second factor of `S × ℝ`.
  set tm := Prod.map (id : ManifoldTotalSpace Circle
    (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) → _) (radialTime k ε)
  set rm := Prod.map (id : ManifoldTotalSpace Circle
    (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) → _) (radialRadius k ε)
  have htd := mdifferentiableAt_radialTime hkε hkr
  have hrd := mdifferentiableAt_radialRadius hk' hkε hu
  have htm : MDifferentiableAt ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) tm (φ, r) :=
    mdifferentiableAt_id.prodMap htd
  have hrm : MDifferentiableAt ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) rm (φ, u) :=
    mdifferentiableAt_id.prodMap hrd
  -- Near `(φ, r)` the radius inverts the radial time, and `Θ ∘ discBundlePolar` is `flowOutMap`
  -- after the radial time.
  have hO : {q : ManifoldTotalSpace Circle
      (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ |
        0 < q.2 ∧ π * k * q.2 ^ 2 < 1} ∈ 𝓝 (φ, r) :=
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_const.mul (continuous_snd.pow 2)) continuous_const)).mem_nhds ⟨hr, hkr⟩
  have hΘ : (fun p ↦ discBundleEmbedding f hW ι e hk hε hkε hsrc he
      (discBundlePolar ((f : B → M) *ᵖ P) k p)) =ᶠ[𝓝 (φ, r)]
        flowOutMap f hW ι e hk hε hkε hsrc he ∘ tm :=
    Filter.eventually_of_mem hO fun q hq ↦
      discBundleEmbedding_discBundlePolar f hW ι e hk hε hkε hsrc he q.1 hq.1 hq.2
  have hrt : rm ∘ tm =ᶠ[𝓝 (φ, r)] id :=
    Filter.eventually_of_mem hO fun q hq ↦
      Prod.ext rfl (radialRadius_radialTime hk' hkε hq.1.le hq.2)
  set w := mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) tm (φ, r) v
  have hd : mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I
      (fun p ↦ discBundleEmbedding f hW ι e hk hε hkε hsrc he
        (discBundlePolar ((f : B → M) *ᵖ P) k p)) (φ, r) v =
      mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (flowOutMap f hW ι e hk hε hkε hsrc he) (φ, u) w := by
    rw [hΘ.mfderiv_eq]
    refine (tangentSpaceCast_apply _ _ _).trans ?_
    exact mfderiv_comp_apply (x := (φ, r))
      ((isLocalDiffeomorphAt_flowOutMap f hW ι e hk hε hkε hsrc he hιW hεr hcollar φ
        hu).mdifferentiableAt (by simp)) htm v
  have hv : mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) rm (φ, u) w = v := by
    refine (mfderiv_comp_apply (x := (φ, r)) hrm htm v).symm.trans ?_
    rw [hrt.mfderiv_eq, mfderiv_id]
    exact tangentSpaceCast_apply _ _ v
  have hpt : (⟨_, discBundleEmbedding_discBundlePolar_mem_nonzeroOpens f hW ι e hk hε hkε hsrc he
      hs h0 hι hpq φ hr hkr⟩ : nonzeroOpens hs) =
      ⟨_, flowOutMap_mem_nonzeroOpens f hW ι e hk hε hkε hsrc he hs h0 hι hpq (φ, u).1 hu⟩ :=
    Subtype.ext (discBundleEmbedding_discBundlePolar f hW ι e hk hε hkε hsrc he φ hr hkr)
  -- The slice `r = ε`, where the tube hypothesis `hprim` identifies the two primitives.
  have hslice := correctedPrimitive_apply_mfderiv_slice f hα hs h0 hh hprim hε hεr φ
    (hpq φ ε ⟨hε, le_rfl⟩) w.1
  have h3 := spherePrimitive_apply_mfderiv_radialRadius hk hkε (hα.mpullback_pullbackLift f
    f.contMDiff)
    (p := (φ, u)) hu w
  rw [hv] at h3
  have hru : rm (φ, u) = (φ, r) := Prod.ext rfl (radialRadius_radialTime hk' hkε hr.le hkr)
  rw [hd, hpt, correctedPrimitive_apply_mfderiv_flowOutMap f hn hk hα hασ hcurv hτ hΨ hs h0 hσ hh
    hbandr hprim ι hε hkε hsrc e he hι hpq hεr hιs hισ hιY hW hcollar (p := (φ, u)) hu w]
  refine (congrArg (fun t ↦ exp u * t) hslice).trans (h3.symm.trans ?_)
  exact apply_eq_of_tangentSpaceCast (I := (IB.prod (𝓡 1)).prod 𝓘(ℝ))
    (fun y x ↦ (spherePrimitive k (hα.mpullback_pullbackLift f f.contMDiff)).val y ![x])
      hru (v₁ := v) rfl

/-- On the punctured part of the disc bundle, `Θ ∘ discBundlePolar`, `Θ = discBundleEmbedding`,
pulls `σ` back to the exterior derivative of the model primitive `spherePrimitive`. -/
private theorem mpullback_discBundleEmbedding_discBundlePolar_apply
    (φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ))
    {r : ℝ} (hr : 0 < r) (hkr : π * k * r ^ 2 < 1) :
    TauCeti.mpullback ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I
        (fun p ↦ discBundleEmbedding f hW ι e hk hε hkε hsrc he
          (discBundlePolar ((f : B → M) *ᵖ P) k p)) σ.val (φ, r) =
      (mextDerivₗ _ 1 (spherePrimitive k (hα.mpullback_pullbackLift f f.contMDiff))).val
        (φ, r) := by
  have hιW := isLocalDiffeomorphAt_of_mpullback_nonzeroOpens hn hW hι hιs hισ
  set g := fun p ↦ discBundleEmbedding f hW ι e hk hε hkε hsrc he
    (discBundlePolar ((f : B → M) *ᵖ P) k p)
  set D := discBundlePolarPartialDiffeomorph IB ((f : B → M) *ᵖ P) k
  have hgO (q) (hq : q ∈ D.source) : g q ∈ nonzeroOpens hs := by
    rw [discBundlePolarPartialDiffeomorph_source] at hq
    exact discBundleEmbedding_discBundlePolar_mem_nonzeroOpens f hW ι e hk hε hkε hsrc he hs h0
      hι hpq q.1 hq.1 hq.2
  have hx : (φ, r) ∈ D.source := by
    rw [discBundlePolarPartialDiffeomorph_source]
    exact ⟨hr, hkr⟩
  have hgs : ContMDiffAt ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I ∞ g (φ, r) :=
    (isLocalDiffeomorph_discBundleEmbedding f hW ι e hk hε hkε hsrc he hιW hεr hcollar
      _).contMDiffAt.comp (φ, r) (contMDiffAt_discBundlePolar IB hkr)
  -- The map `g` with values in `nonzeroOpens hs`, which is all that matters near `(φ, r)`.
  obtain ⟨g', hg's, hg'⟩ := hgs.exists_subtypeVal_comp_eventuallyEq (hgO _ hx)
  -- Near `(φ, r)`, the model primitive is the pull-back of `λ'` along `g'`.
  have hθ : ∀ᶠ y in 𝓝 (φ, r), (spherePrimitive k (hα.mpullback_pullbackLift f f.contMDiff)).val y =
      TauCeti.mpullback ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I g'
        (zeroSetPrimitive α k hα hs - mextDerivₗ I 0 (SmoothForm.ofFunction
          ⟨h ∘ Subtype.val, hh.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property⟩)).val y := by
    filter_upwards [D.open_source.mem_nhds hx, hg'.eventuallyEq_nhds] with y hy hgy
    obtain ⟨φ', r'⟩ := y
    have hy' := hy
    rw [discBundlePolarPartialDiffeomorph_source] at hy'
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    conv_lhs => rw [show v = ![v 0] from (FinVec.etaExpand_eq v).symm]
    rw [TauCeti.mpullback_apply,
      ← correctedPrimitive_apply_mfderiv_discBundleEmbedding_discBundlePolar f hn hk hα hασ hcurv hτ
        hΨ hs h0 hσ hh hbandr hprim ι hε hkε hsrc e he hι hpq hεr hιs hισ hιY hW hcollar φ'
        hy'.1 hy'.2 (v 0)]
    have hpt : g' (φ', r') = ⟨g (φ', r'), hgO _ hy⟩ := Subtype.ext hgy.eq_of_nhds
    rw [hpt]
    congr 1
    funext i
    fin_cases i
    exact ((Manifold.mfderiv_subtype_val_comp_apply _).symm.trans (by
      rw [hgy.mfderiv_eq, ContinuousLinearMap.comp_apply]
      exact tangentSpaceCast_apply _ _ _)).symm
  rw [mextDerivₗ_apply_eq_of_eventuallyEq_mpullback (hg's.of_le (by simp)) hθ,
    mextDerivₗ_apply, mextDeriv_zeroSetPrimitive_sub_mextDerivₗ α hα hασ hk.ne' hs,
    ← mpullback_apply_eq_compContinuousLinearMap, SmoothForm.coe_mpullback,
    ← mpullback_comp_at (hg's.mdifferentiableAt (by simp))
      ((contMDiff_subtypeVal (n := 1)).mdifferentiableAt one_ne_zero),
    hg'.mpullback_eq]

/-- **The disc bundle embedding is symplectic into `M`.** Under the hypotheses
of this section, the disc bundle embedding `Θ = discBundleEmbedding`, as a map from the disc
bundle of area `1/k` to `M`, is a symplectic map from the restriction of the model form
`modelForm k τ _` to the disc bundle to `σ`. -/
theorem isSymplecticMap_discBundleEmbedding :
    SmoothTwoForm.IsSymplecticMap
      (SmoothForm.mpullback (Subtype.val : discBundleOpens ((f : B → M) *ᵖ P) k → _)
        contMDiff_subtypeVal
        (modelForm k τ (isConnectionForm_mapCoeff_iff.2 (hα.mpullback_pullbackLift f f.contMDiff))))
      σ (discBundleEmbedding f hW ι e hk hε hkε hsrc he) := by
  have hιW := isLocalDiffeomorphAt_of_mpullback_nonzeroOpens hn hW hι hιs hισ
  have hΘ := isLocalDiffeomorph_discBundleEmbedding f hW ι e hk hε hkε hsrc he hιW hεr hcollar
  rw [SmoothTwoForm.isSymplecticMap_iff_mpullback_eq hΘ.contMDiff, SmoothForm.mpullback_eq_iff]
  funext y
  have hν := continuous_norm_snd_discBundleOpens ((f : B → M) *ᵖ P) k
  by_cases hy : ‖((ManifoldTotalSpace.homeomorph (PowerModel k)
      (PowerBundle ((f : B → M) *ᵖ P) k)).symm y).snd‖ < ε
  · -- Near the zero section, `Θ` is the tube `Ψ`.
    have hev : discBundleEmbedding f hW ι e hk hε hkε hsrc he =ᶠ[𝓝 y] Ψ :=
      (hν.continuousAt.eventually_lt_const hy).mono fun z hz ↦
        discBundleEmbedding_of_norm_lt f hW ι e hk hε hkε hsrc he hz
    rw [hev.mpullback_eq]
    exact hΨ.mpullback_apply (mem_of_forall_discBundlePolar_mem hsrc hy.le)
  · -- On the punctured part, compare the pull-backs along the polar coordinates.
    obtain ⟨φ, hφ⟩ := exists_discBundlePolar_norm_eq y
    have hr : 0 < ‖((ManifoldTotalSpace.homeomorph (PowerModel k)
        (PowerBundle ((f : B → M) *ᵖ P) k)).symm y).snd‖ := hε.trans_le (not_lt.1 hy)
    have hkr := mem_discBundleOpens.1 y.property
    have hmem : (φ, ‖((ManifoldTotalSpace.homeomorph (PowerModel k)
        (PowerBundle ((f : B → M) *ᵖ P) k)).symm y).snd‖) ∈
        (discBundlePolarPartialDiffeomorph IB ((f : B → M) *ᵖ P) k).source := by
      rw [discBundlePolarPartialDiffeomorph_source]
      exact ⟨hr, hkr⟩
    have hD : IsLocalDiffeomorphAt ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k)) ∞
        (discBundlePolar ((f : B → M) *ᵖ P) k) (φ, ‖((ManifoldTotalSpace.homeomorph
          (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k)).symm y).snd‖) :=
      coe_discBundlePolarPartialDiffeomorph IB ((f : B → M) *ᵖ P) k ▸
        (discBundlePolarPartialDiffeomorph IB ((f : B → M) *ᵖ P) k).isLocalDiffeomorphAt _ _ _ hmem
    have hsurj : Function.Surjective (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ))
        (IB.prod 𝓘(ℝ, PowerModel k)) (discBundlePolar ((f : B → M) *ᵖ P) k) _) := fun w ↦
      ⟨_, hD.mfderiv_mfderivToContinuousLinearEquiv_symm_apply (by simp) w⟩
    have hDd := hD.mdifferentiableAt (by simp)
    -- Read in the total space, the polar map is `Bundle.sphereScale` where `π k r² < 1`.
    have hev : Subtype.val ∘ discBundlePolar ((f : B → M) *ᵖ P) k =ᶠ[𝓝 (φ,
        ‖((ManifoldTotalSpace.homeomorph (PowerModel k)
          (PowerBundle ((f : B → M) *ᵖ P) k)).symm y).snd‖)]
        fun p ↦ ManifoldTotalSpace.homeomorph (PowerModel k)
          (PowerBundle ((f : B → M) *ᵖ P) k) (Bundle.sphereScale p) := by
      filter_upwards [(continuous_const.mul (continuous_snd.pow 2)).continuousAt.eventually_lt_const
        hkr] with q hq using val_discBundlePolar hq
    rw [← hφ]
    refine (mpullback_apply_eq_mpullback_apply_iff hsurj).1 ?_
    rw [← mpullback_comp_at hDd ((hΘ _).mdifferentiableAt (by simp)), SmoothForm.coe_mpullback,
      ← mpullback_comp_at hDd ((contMDiff_subtypeVal (n := 1)).mdifferentiableAt one_ne_zero),
      hev.mpullback_eq]
    refine (mpullback_discBundleEmbedding_discBundlePolar_apply f hn hk hα hασ hcurv hτ hΨ hs h0 hσ
      hh hbandr hprim ι hε hkε hsrc e he hι hpq hεr hιs hισ hιY hW hcollar φ hr hkr).trans ?_
    rw [← mpullback_sphereScale_modelForm_eq_mextDerivₗ_spherePrimitive hk.ne'
      (hα.mpullback_pullbackLift f f.contMDiff) hcurv, SmoothForm.coe_mpullback]

/-- **The disc bundle embedding is symplectic.** Under the hypotheses of
this section, with `ι` injective and missing the image under `Ψ` of the open band `0 < r < ε`,
the diffeomorphism
`Θ = discBundleEmbeddingDiffeomorph` from the disc bundle of area `1/k` onto its range `V` is a
symplectic map from the restriction of the model form `modelForm k τ _` to the disc bundle to
the restriction of `σ` to `V`. -/
theorem isSymplecticMap_discBundleEmbeddingDiffeomorph
    (hιinj : Function.Injective ι)
    (hband :
      ∀ p φ, ∀ r ∈ Ioo 0 ε, ι p ≠ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r))) :
    SmoothTwoForm.IsSymplecticMap
      (SmoothForm.mpullback (Subtype.val : discBundleOpens ((f : B → M) *ᵖ P) k → _)
        contMDiff_subtypeVal
        (modelForm k τ (isConnectionForm_mapCoeff_iff.2 (hα.mpullback_pullbackLift f f.contMDiff))))
      (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ)
      (discBundleEmbeddingDiffeomorph f hW ι e hk hε hkε hsrc he hs h0 hι hpq
        (isLocalDiffeomorphAt_of_mpullback_nonzeroOpens hn hW hι hιs hισ) hεr hcollar hιinj
        hband) := by
  set Θ := discBundleEmbeddingDiffeomorph f hW ι e hk hε hkε hsrc he hs h0 hι hpq
    (isLocalDiffeomorphAt_of_mpullback_nonzeroOpens hn hW hι hιs hισ) hεr hcollar hιinj hband
  have hΘ : Subtype.val ∘ ⇑Θ = discBundleEmbedding f hW ι e hk hε hkε hsrc he :=
    funext (coe_discBundleEmbeddingDiffeomorph_apply f hW ι e hk hε hkε hsrc he hs h0 hι hpq _
      hεr hcollar hιinj hband)
  rw [SmoothTwoForm.isSymplecticMap_mpullback_iff_comp contMDiff_subtypeVal Θ.contMDiff, hΘ]
  exact isSymplecticMap_discBundleEmbedding f hn hk hα hασ hcurv hτ hΨ hs h0 hσ hh hbandr hprim ι hε
    hkε hsrc e he hι hpq hεr hιs hισ hιY hW hcollar

/-- **The complement of the disc bundle embedding is the forward-complete set of the corrected
field.** Under the hypotheses of this section, with `ι` injective and missing the image under
`Ψ` of the open band `0 < r < ε`, and with every point off the zero set of `s` either in the
range of `ι` or of the form `Ψ (discBundlePolar (φ, r))` with `0 < r < ε`, a point `x`
of `nonzeroOpens hs` lies outside the open range `V` of the disc bundle embedding
`Θ = discBundleEmbedding` exactly when some integral curve `γ` of the corrected Liouville field
`X' = correctedLiouvilleField`, defined on `[0, ∞)`, starts at `x`. -/
theorem notMem_image_discBundleEmbedding_iff
    (hιinj : Function.Injective ι)
    (hband :
      ∀ p φ, ∀ r ∈ Ioo 0 ε, ι p ≠ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)))
    (hcover : ∀ y : nonzeroOpens hs, (y : M) ∈ range ι ∨
        ∃ φ, ∃ r ∈ Ioo 0 ε, Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)) = y)
    (x : nonzeroOpens hs) :
    (x : M) ∉ (isLocalDiffeomorph_discBundleEmbedding f hW ι e hk hε hkε hsrc he
        (isLocalDiffeomorphAt_of_mpullback_nonzeroOpens hn hW hι hιs hισ) hεr hcollar).image ↔
      x ∈ forwardCompleteSet I (correctedLiouvilleField k α hα hs hσ hh) := by
  have hT := neg_log_one_sub_pi_mul_sq_pos (Int.cast_pos.2 hk) hε hkε
  let _ := hW.truncationChartedSpace hT.le
  have _ := hW.isManifold_truncationChartedSpace hT.le
  have hιW := isLocalDiffeomorphAt_of_mpullback_nonzeroOpens hn hW hι hιs hισ
  set q := truncationInteriorDiffeomorph f hW ι hk hkε hsrc e he hs h0 hι hpq hε hιW hεr hcollar
    hιinj hband hcover
  have hw := hW.collarWidth_pos
  have hc := hW.isCompleteVectorField_completionField
  have hv : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent 1
      (fun y ↦ (⟨y, hW.completionField y⟩ : TangentBundle (𝓡 (n + 1)) hW.Completion)) :=
    hW.contMDiff_completionField.of_le (by simp)
  -- The inclusion `j` of the charted interior of the truncation into the completion, a local
  -- diffeomorphism relating the restriction `Z` of the completion field to that field.
  set j : (𝓡∂ (n + 1)).interior {z | hW.completionHeight z ≤ -log (1 - π * k * ε ^ 2)} →
      hW.Completion := fun w ↦ ((w : {z | hW.completionHeight z ≤ -log (1 - π * k * ε ^ 2)}) :
        hW.Completion)
  have hj : IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ j :=
    isLocalDiffeomorph_coe_interior_scalarRegularSublevel
      (IsStrongFilling.isRegularValue_completionHeight (h := hW) hT.le)
      finrank_euclideanSpace_fin (by simp) hW.contMDiff_completionHeight
  have hjinj : Function.Injective j := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  set Z := VectorField.mpullback (𝓡 (n + 1)) (𝓡∂ (n + 1))
    (Subtype.val : (𝓡∂ (n + 1)).interior {z | hW.completionHeight z ≤ -log (1 - π * k * ε ^ 2)} →
      {z | hW.completionHeight z ≤ -log (1 - π * k * ε ^ 2)})
    (VectorField.mpullback (𝓡∂ (n + 1)) (𝓡 (n + 1))
      (Subtype.val : {z | hW.completionHeight z ≤ -log (1 - π * k * ε ^ 2)} → hW.Completion)
      hW.completionField)
  have hZ (w) : mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) j w (Z w) = hW.completionField (j w) :=
    mfderiv_coe_interior_scalarRegularSublevel_mpullback
      (IsStrongFilling.isRegularValue_completionHeight (h := hW) hT.le)
      finrank_euclideanSpace_fin (by simp) hW.contMDiff_completionHeight _ w
  have hqZ (w) : mfderiv (𝓡 (n + 1)) I q w (Z w) = correctedLiouvilleField k α hα hs hσ hh (q w) :=
    mfderiv_truncationInteriorDiffeomorph_completionField f hn hk hα hασ hcurv hτ hΨ hs h0 hσ hh
      hbandr hprim ι hε hkε hsrc e he hι hpq hεr hιs hισ hιY hW hcollar hιinj hband hcover w
  -- The trajectory of a point of the completion is an integral curve of the completion field.
  have hflow (z : hW.Completion) :
      IsMIntegralCurve (fun t ↦ flowOf hW.completionField t z) hW.completionField :=
    isMIntegralCurve_flowOf hv hc z
  -- The points of the range of `Θ` off the zero set are the images of the flow-out below `T`.
  have hrange : (x : M) ∈ range (discBundleEmbedding f hW ι e hk hε hkε hsrc he) ↔
      ∃ φ u, ∃ hu : u < -log (1 - π * k * ε ^ 2),
        q.symm x = flowOutInteriorPoint f hW e hk hε hkε φ hu := by
    have hq (φ) {u} (hu : u < -log (1 - π * k * ε ^ 2)) :
        q.symm x = flowOutInteriorPoint f hW e hk hε hkε φ hu ↔
          flowOutMap f hW ι e hk hε hkε hsrc he (φ, u) = x := by
      rw [flowOutMap_eq_truncationInteriorDiffeomorph f hW ι e hk hε hkε hsrc he hs h0 hι hpq hιW
        hεr hcollar hιinj hband hcover φ hu]
      exact ⟨fun h ↦ by rw [← h, q.apply_symm_apply],
        fun h ↦ by rw [← Subtype.ext h, q.symm_apply_apply]⟩
    simp only [hq, exists_prop]
    exact mem_range_discBundleEmbedding_iff f hW ι e hk hε hkε hsrc he h0
      (mem_nonzeroOpens.1 x.property)
  -- The point `z` of the completion that corresponds to `x`, below the height `T`.
  set z := j (q.symm x)
  have hlt (w) : hW.completionHeight (j w) < -log (1 - π * k * ε ^ 2) :=
    (IsStrongFilling.mem_interior_setOf_completionHeight_le_iff hT.le _).1 w.property
  -- A point of the end at a height `u ≥ T` is not below `T`.
  have hend (b : (𝓡∂ (n + 1)).boundary W) {u : ℝ} (hu : -log (1 - π * k * ε ^ 2) ≤ u) :
      ¬ hW.completionHeight (flowOf hW.completionField u (hW.completionEnd (0, b))) <
        -log (1 - π * k * ε ^ 2) := by
    rw [hW.completionHeight_flowOf_completionField_completionEnd_zero (by linarith), not_lt]
    exact hu
  have hqx := q.apply_mem_forwardCompleteSet_iff (by simp) hqZ (x := q.symm x)
  rw [q.apply_symm_apply] at hqx
  rw [IsLocalDiffeomorph.mem_image_iff, hrange, hqx, mem_forwardCompleteSet_iff]
  constructor
  · intro hx
    -- The forward orbit of `z` stays in the image of `W`, by the description of the flow-out.
    have hz : ∀ t, 0 ≤ t → flowOf hW.completionField t z ∈ range hW.toCompletion := by
      by_contra hz
      obtain ⟨⟨u, b⟩, hub⟩ : z ∈ range fun p : ℝ × (𝓡∂ (n + 1)).boundary W ↦
          flowOf hW.completionField p.1 (hW.completionEnd (0, p.2)) := by
        rw [hW.range_flowOf_completionField_completionEnd_zero]
        exact hz
      simp only at hub
      rcases lt_or_ge u (-log (1 - π * k * ε ^ 2)) with hu | hu
      · refine hx ⟨e.symm b, u, hu, hjinj ?_⟩
        exact hub.symm.trans
          (by simp only [j, coe_flowOutInteriorPoint, Diffeomorph.apply_symm_apply])
      · exact hend b hu (hub ▸ hlt _)
    have hlt' (t : ℝ) : hW.completionHeight (flowOf hW.completionField (max t 0) z) <
        -log (1 - π * k * ε ^ 2) := by
      obtain ⟨p, hp⟩ := hz (max t 0) (le_max_right _ _)
      rw [← hp]
      exact (IsStrongFilling.completionHeight_toCompletion_nonpos p).trans_lt hT
    -- The forward orbit of `z`, frozen at negative times, as a curve in the interior.
    set L : ℝ → (𝓡∂ (n + 1)).interior {z | hW.completionHeight z ≤ -log (1 - π * k * ε ^ 2)} :=
      fun t ↦ ⟨⟨flowOf hW.completionField (max t 0) z, (hlt' t).le⟩,
        (IsStrongFilling.mem_interior_setOf_completionHeight_le_iff hT.le _).2 (hlt' t)⟩
    have hjL : j ∘ L = fun t ↦ flowOf hW.completionField (max t 0) z := rfl
    have hLc : Continuous L :=
      ((((hflow z).continuous.comp (continuous_id.max continuous_const)).subtype_mk _).subtype_mk _)
    have hL0 : L 0 = q.symm x := hjinj (by simp [j, L, z])
    refine ⟨L, hL0, ?_⟩
    refine hj.isMIntegralCurveOn_of_comp (by simp) (fun t _ ↦ hZ _) hLc.continuousOn ?_
    rw [hjL]
    exact ((hflow z).isMIntegralCurveOn _).congr fun t ht ↦ by
      simp only [max_eq_left (mem_Ici.1 ht)]
  · rintro ⟨γ, hγ0, hγ⟩ ⟨φ, u, hu, hxu⟩
    -- The curve `j ∘ γ` is the forward orbit of `z`, which stays below `T`.
    have hc' := hγ.map_of_mfderiv_eq (fun t _ ↦ (hj _).mdifferentiableAt (by simp))
      (fun t _ ↦ hZ _)
    have heq := hc'.eqOn_of_isPreconnected ((hflow z).isMIntegralCurveOn _) isPreconnected_Ici
      self_mem_Ici (fun _ _ ↦ hv _)
      (by rw [Function.comp_apply, hγ0, flowOf_zero])
    have hzu : z = flowOf hW.completionField u (hW.completionEnd (0, e φ)) := by
      simp only [z, hxu, j, coe_flowOutInteriorPoint]
    have ht : (0 : ℝ) ≤ -log (1 - π * k * ε ^ 2) - u := by linarith
    have hh' := hlt (γ (-log (1 - π * k * ε ^ 2) - u))
    rw [show j (γ _) = (j ∘ γ) _ from rfl, heq ht] at hh'
    beta_reduce at hh'
    rw [hzu, hW.isLiouvilleCompletion_completion.flowOf_flowOf
      hW.interior_completionField_completionForm, sub_add_cancel] at hh'
    exact hend (e φ) le_rfl hh'

end DiscBundleEmbedding

end Gluing

/-! The theorem below quantifies over fillings in the universe of `M` and needs `B` and `M`
compact. It includes all the tube hypotheses. -/

section Compact

variable [CompactSpace B] [CompactSpace M]

include hn hk hα hασ hcurv hτ hΨ hs h0 hzero hσ hh hr₁ hbandr hprim

/-- **The truncated completion and the disc bundle embedding.** Under the tube hypotheses of this
section, with `λ' = zeroSetPrimitive α k hα hs - dh` and `X' = correctedLiouvilleField` its
Liouville field, the conclusion of `exists_isStrongFilling_interior_diffeomorph_nonzeroOpens`
holds (`HasCollapsingFilling`), and so does `HasDiscBundleEmbedding` for `nonzeroOpens hs`, `λ'`,
`X'` and the map `b ↦ Ψ (discBundleZeroSection b)`: there are an open set `V` of `M` and a
diffeomorphism `Θ` from the disc bundle of area `1/k` onto `V` such that
* `Θ` sends each point of the zero section to its image under `Ψ`;
* `Θ` is a symplectic map from the restriction of the model form `modelForm k τ _` to the disc
  bundle to the restriction of `σ` to `V`;
* at `(φ, r)` with `0 < r` and `π k r² < 1`, the point `Θ (discBundlePolar (φ, r))` lies off the
  zero set of `s`, and `Θ ∘ discBundlePolar` pulls `λ'` back to the model primitive
  `spherePrimitive` there;
* a point `x` off the zero set of `s` lies outside `V` exactly when some integral curve of `X'`,
  defined on `[0, ∞)`, starts at `x`. -/
theorem exists_isStrongFilling_and_discBundleOpens_diffeomorph_nonzeroOpens :
    HasCollapsingFilling n σ (nonzeroOpens hs)
        (zeroSetPrimitive α k hα hs - mextDerivₗ I 0 (SmoothForm.ofFunction
          ⟨h ∘ Subtype.val, hh.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property⟩))
        (IB.prod (𝓡 1)) (fun φ ↦ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, 0))) ∧
      HasDiscBundleEmbedding f k σ hα τ (nonzeroOpens hs)
        (zeroSetPrimitive α k hα hs - mextDerivₗ I 0 (SmoothForm.ofFunction
          ⟨h ∘ Subtype.val, hh.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property⟩))
        (correctedLiouvilleField k α hα hs hσ hh)
        fun b ↦ Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b) := by
  refine ⟨exists_isStrongFilling_interior_diffeomorph_nonzeroOpens f f.contMDiff hn hk hα hασ hcurv
    hτ hΨ hs h0 hzero hσ hh hr₁ hbandr hprim, ?_⟩
  obtain ⟨W, _, _, _, _, _, σW, Y, hW, ι, ε, hε, hkε, hsrc, e, he, hι, hpq, hεr, hcollar,
    hιinj, hband, hcover, hιs, hισ, hιY⟩ := exists_isStrongFilling_tubeExterior f f.contMDiff hn hk
    hα hασ hcurv hτ hΨ hs h0 hzero hσ hh hr₁ hbandr hprim
  have hιW := isLocalDiffeomorphAt_of_mpullback_nonzeroOpens hn hW hι hιs hισ
  set Θ := discBundleEmbeddingDiffeomorph f hW ι e hk hε hkε hsrc he hs h0 hι hpq hιW hεr hcollar
    hιinj hband
  have hΘ (y) : (Θ y : M) = discBundleEmbedding f hW ι e hk hε hkε hsrc he y :=
    coe_discBundleEmbeddingDiffeomorph_apply f hW ι e hk hε hkε hsrc he hs h0 hι hpq hιW hεr
      hcollar hιinj hband y
  refine hasDiscBundleEmbedding_def.2 ⟨_, Θ, ⟨fun b ↦ ?_,
    isSymplecticMap_discBundleEmbeddingDiffeomorph f hn hk hα hασ hcurv hτ hΨ hs h0 hσ hh hbandr
      hprim ι hε hkε hsrc e he hι hpq hεr hιs hισ hιY hW hcollar hιinj hband⟩,
    fun φ r hr hkr ↦ ?_,
    notMem_image_discBundleEmbedding_iff f hn hk hα hασ hcurv hτ hΨ hs h0 hσ hh hbandr hprim ι hε
      hkε hsrc e he hι hpq hεr hιs hισ hιY hW hcollar hιinj hband hcover⟩
  · rw [hΘ, discBundleEmbedding_discBundleZeroSection]
  · have hx := discBundleEmbedding_discBundlePolar_mem_nonzeroOpens f hW ι e hk hε hkε hsrc he hs
      h0 hι hpq φ hr hkr
    refine ⟨hΘ _ ▸ hx, fun v ↦ ?_⟩
    have hpt : (⟨_, hΘ _ ▸ hx⟩ : nonzeroOpens hs) = ⟨_, hx⟩ := Subtype.ext (hΘ _)
    rw [hpt, show (fun p ↦ (Θ (discBundlePolar ((f : B → M) *ᵖ P) k p) : M)) =
      fun p ↦ discBundleEmbedding f hW ι e hk hε hkε hsrc he
        (discBundlePolar ((f : B → M) *ᵖ P) k p) from funext fun p ↦ hΘ _]
    exact correctedPrimitive_apply_mfderiv_discBundleEmbedding_discBundlePolar f hn hk hα hασ hcurv
      hτ hΨ hs h0 hσ hh hbandr hprim ι hε hkε hsrc e he hι hpq hεr hιs hισ hιY hW hcollar φ hr
      hkr v

end Compact

end Tube

end PowerBundle

end SymplecticGeometry

end
