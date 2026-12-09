/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.VectorBundle.ZeroSet.NormalSpace
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Basic
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Normal
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
public import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.NormalSpace.DualClass.FundamentalClass
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
public import SymplecticGeometry.Topology.VectorBundle.ZeroSet
public import SymplecticGeometry.Topology.VectorBundle.LineBundle
public import SymplecticGeometry.LinearAlgebra.Complex.Finrank
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.CauchyRiemann.OneZeroPart
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.Linearization
import SymplecticGeometry.Geometry.Symplectic.Manifold.TwoForm
import SymplecticGeometry.LinearAlgebra.Complex.DominantLinearPart.Symplectic
import SymplecticGeometry.Geometry.Manifold.Orientation.DualClass
import SymplecticGeometry.Geometry.Manifold.VectorBundle.ZeroSet.DualClass
import SymplecticGeometry.Geometry.Manifold.Orientation.Reindex

/-!
# Transverse symplectic zero sets and their class

Let `σ` be a smooth two-form on `M` compatible with a smooth almost complex structure `J`, with
metric `g_J(u, v) = σ(u, J v)` (Tau Ceti's `TauCeti.SmoothTwoForm.Compatible.metric`), and let
`L → M` be a smooth real vector bundle whose fibres are complex lines with a norm. For a smooth
section `s` of `L` and a covariant derivative `D` on `L`, split `D s(x) : T_x M → L_x` into its
complex-linear part `∂s(x)` and its complex-antilinear part `∂̄s(x)`, for `J_x` and
multiplication by `i` on `L_x` (Tau Ceti's `TauCeti.complexLinearPart` and
`TauCeti.complexAntilinearPart`). If `‖∂̄s(x)‖ < ‖∂s(x)‖` at every zero `x` of `s`, operator norms
taken for `g_J` and the norm of `L_x`, then

* `s` is transverse to the zero section: its intrinsic linearization
  `TauCeti.sectionLinearization` is onto at every zero (`isTransverse_of_norm_dbar_lt`, which
  holds for operator norms taken for any Riemannian metric on `M`, with no `σ`);
* its zero set, with the atlas of `SymplecticGeometry.zeroSetChartedSpaceOfNormDbarLt`, is a
  symplectic submanifold: the inclusion `TauCeti.SmoothEmbedding.ofNormDbarLt` is a
  symplectic submanifold embedding for `σ`
  (`isSymplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt`);
* its normal symplectic form `TauCeti.SmoothEmbedding.symplecticNormalForm` is positive on each
  pair `(N⁻¹ ℓ, N⁻¹ (i • ℓ))` with `ℓ ≠ 0` in `L_z`, for `N` the isomorphism
  `SymplecticGeometry.normalSpaceEquivOfNormDbarLt` of the normal space at `z` with `L_z`
  (`symplecticNormalForm_zeroSet_pos_of_norm_dbar_lt`);
* if `L` is moreover a complex line bundle, the normal orientation of the zero set `Z` induced
  by the symplectic orientations of `M` and of `Z` (`TauCeti.SmoothEmbedding.normalOrientation`)
  is the one carried from the canonical orientation of `L` by the linearization of `s`
  (`SymplecticGeometry.normalOrientationOfNormDbarLt`)
  (`normalOrientation_zeroSet_eq_normalOrientationOfNormDbarLt`);
* for such `L`, the dual class of `Z` with this normal orientation is the Euler class
  `TauCeti.complexEulerClass` of `L` (`dualClass_zeroSet_of_norm_dbar_lt`), and, if `M` is
  compact, the push-forward of the fundamental class `[Z]` is the cap product of that Euler class
  with `[M]`, for the homological orientations of the symplectic orientations
  (`singularCap_complexEulerClass_fundamentalClass_of_norm_dbar_lt`, and its form
  `singularCap_complexEulerClass_fundamentalClass_of_norm_dbar_lt_of_finrank_eq_zero` for a
  surface `M`, whose zero sets are points).

At a zero, `D s(x)` is the intrinsic linearization of `s` for every covariant derivative `D`
(`CovariantDerivative.apply_eq_sectionLinearization`), so no result asks `D` to be complex
linear or metric. Each norm on a fibre `L_x` is Hermitian, since `L_x` is a normed complex line,
but the norms need not vary smoothly or even continuously with `x`. The pointwise
statements are `TauCeti.AlmostComplexStructure.surjective_of_norm_complexAntilinearPart_lt`,
`TauCeti.SymplecticForm.isSymplectic_ker_of_norm_complexAntilinearPart_lt` and
`TauCeti.SymplecticForm.orientation_ker_eq_of_norm_complexAntilinearPart_lt`, applied on
`(T_x M, σ_x, J_x, g_J)`, after
`SymplecticGeometry.norm_complexAntilinearPart_sectionLinearization_lt_iff` has moved the
hypothesis on `D s(x)` to the linearization and `J_x`, and with
`TauCeti.SmoothTwoForm.Compatible.symplecticFormAt_almostComplexStructureAt` for
`σ_x(u, J_x v) = g_J(u, v)`; the tangent space of the zero set at `x` is the kernel of the
linearization (`SymplecticGeometry.range_mfderiv_coe_transverseZeroSet`). The results up to the
dual class are local: `M` need not be compact, and `σ` need not be closed.

The orientations are compared fibre by fibre, by
`SymplecticGeometry.normalOrientation_ofTransverseSection_eq_normalOrientationOfSection_iff`: it
reduces the claim to the sequence `0 → ker → T_z M → L_z → 0` at each `z ∈ Z`, with `T_z Z`
carried onto the kernel by the differential of the inclusion
(`SymplecticGeometry.tangentSpaceEquivKerOfTransverseSection`). That map is a symplectomorphism
for the pulled-back form, so it carries the symplectic orientation of `Z` to that of the kernel,
and `TauCeti.SymplecticForm.ofExact_orientation_ker_of_norm_complexAntilinearPart_lt` concludes.
Both normal orientations put the tangent directions of `Z` first, so no sign appears, and `Z` may
have dimension zero.

The class of `Z` follows from the normal orientation. The dual class of the zero set of a
transverse section, with the normal orientation carried from the canonical orientation of `L`, is
`TauCeti.complexEulerClass`
(`TauCeti.SmoothEmbedding.dualClass_ofTransverseSection_eq_complexEulerClass`), and the cap
product of a dual class with `[M]` is the push-forward of `[Z]`
(`TauCeti.SmoothEmbedding.dualClass_cap_fundamentalClass` and its zero-dimensional form). These
cap product results put every class of the zero set and of `M` in the universe `Type`, so the
cap identities of the last section do too; the dual class identity does not need this.

## Main results

* `SymplecticGeometry.oneZeroPart_ne_zero_of_norm_dbar_lt`: at a zero where `‖∂̄s(x)‖ < ‖∂s(x)‖`
  for one covariant derivative, the `(1,0)`-part of `D' s(x)` is nonzero for every `D'`.
* `SymplecticGeometry.isTransverse_of_norm_dbar_lt`: the linearization of `s` is onto at its
  zeros.
* `SymplecticGeometry.zeroSetChartedSpaceOfNormDbarLt`,
  `SymplecticGeometry.isManifold_zeroSetOfNormDbarLt` and
  `TauCeti.SmoothEmbedding.ofNormDbarLt`: the atlas, manifold structure and inclusion of the zero
  set of such a smooth section, for the transversality of `isTransverse_of_norm_dbar_lt`, with
  `TauCeti.SmoothEmbedding.isClosed_range_ofNormDbarLt`,
  `SymplecticGeometry.normalSpaceEquivOfNormDbarLt` and
  `SymplecticGeometry.normalOrientationOfNormDbarLt`: its closed range, normal spaces and normal
  orientations.
* `SymplecticGeometry.isSymplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt`: the zero set is a
  symplectic submanifold.
* `SymplecticGeometry.symplecticNormalForm_zeroSet_pos_of_norm_dbar_lt`: its normal symplectic form
  is positive on `(N⁻¹ ℓ, N⁻¹ (i • ℓ))`.
* `SymplecticGeometry.normalOrientation_zeroSet_eq_normalOrientationOfNormDbarLt`:
  for a complex line bundle, the normal orientation of the zero set induced by the symplectic
  orientations is the one carried from the complex orientation of `L`.
* `SymplecticGeometry.dualClass_zeroSet_of_norm_dbar_lt`: its dual class is the Euler class of
  `L`.
* `SymplecticGeometry.dualClass_zeroSet_eq_complexEulerClass_of_norm_dbar_lt`: on a closed
  manifold, the four results together; the last is that `[Z]` is Poincaré dual to the Euler
  class of `L`.
* `SymplecticGeometry.exists_symplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt`: on a closed
  manifold, the zero set as a compact manifold `Z` with a symplectic embedding onto it that
  pushes `[Z]` forward to the cap product of the Euler class of `L` with `[M]`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
  (Lemma 7.4.2).
* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996].
* [R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982], §6 (the Poincaré
  dual of the zero set of a transverse section).
-/

public section

noncomputable section

open Bundle Function Module
open scoped Manifold ContDiff

namespace SymplecticGeometry

open TauCeti

section General

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {L : M → Type*} [TopologicalSpace (TotalSpace F L)] [∀ x, NormedAddCommGroup (L x)]
  [∀ x, NormedSpace ℝ (L x)] [∀ x, NormedSpace ℂ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
  [FiberBundle F L] [VectorBundle ℝ F L] [ContMDiffVectorBundle ∞ F L I]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M} {s : Π x, L x}

/-- At a zero `x` of a section `s` that is differentiable at `x`, the complex-antilinear part of
`D s(x)` with respect to `J x` has smaller operator norm than its complex-linear part if and only
if the same holds for the intrinsic linearization of `s` at `x` with respect to the pointwise almost
complex structure `J.almostComplexStructureAt x`. The norms are those of `L_x` and of a Riemannian
metric `g` on `T_x M`. -/
theorem norm_complexAntilinearPart_sectionLinearization_lt_iff
    [g : RiemannianBundle (fun x : M ↦ TangentSpace I x)] (D : CovariantDerivative I F L) {x : M}
    (hsx : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (s x)) x)
    (hx : s x = 0) :
    ‖complexAntilinearPartContinuousLinearMap
          (J.almostComplexStructureAt x).toLinearMap.toContinuousLinearMap
          (Complex.smulIEquiv (L x) : L x →L[ℝ] L x) (sectionLinearization (F := F) I id s x)‖ <
        ‖complexLinearPartContinuousLinearMap
          (J.almostComplexStructureAt x).toLinearMap.toContinuousLinearMap
          (Complex.smulIEquiv (L x) : L x →L[ℝ] L x) (sectionLinearization (F := F) I id s x)‖ ↔
      ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (L x) : L x →L[ℝ] L x) (D s x)‖ <
        ‖complexLinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (L x) : L x →L[ℝ] L x) (D s x)‖ := by
  rw [J.toContinuousLinearMap_almostComplexStructureAt, D.apply_eq_sectionLinearization hsx hx]

omit [FiniteDimensional ℝ E] in
/-- **`∂ s` does not vanish at a zero with dominant complex-linear part.** Let `x` be a zero of
a section `s` that is differentiable at `x`, and `D` a covariant derivative on `L` for which the
complex-antilinear part of `D s(x)` has smaller operator norm than its complex-linear part, for
the norm of `L_x` and that of a Riemannian metric on `T_x M`. Then, for every covariant
derivative `D'` on `L`, the `(1,0)`-part of `D' s(x)` is nonzero: at a zero, `D s(x)` and
`D' s(x)` are both the intrinsic linearization of `s`. -/
theorem oneZeroPart_ne_zero_of_norm_dbar_lt
    [g : RiemannianBundle (fun x : M ↦ TangentSpace I x)] (D D' : CovariantDerivative I F L)
    {x : M} (hsx : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (s x)) x)
    (hx : s x = 0)
    (hdom : ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (L x) : L x →L[ℝ] L x) (D s x)‖ <
        ‖complexLinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (L x) : L x →L[ℝ] L x) (D s x)‖) :
    J.oneZeroPart (D' s x) ≠ 0 := by
  rw [D.apply_eq_sectionLinearization hsx hx, ← D'.apply_eq_sectionLinearization hsx hx,
    ← J.oneZeroPart_eq_complexLinearPartContinuousLinearMap] at hdom
  intro h0
  rw [h0, norm_zero] at hdom
  exact (norm_nonneg _).not_gt hdom

/-- **Sections with dominant holomorphic derivative are transverse.** Let the fibres of `L` be
complex lines, and let `D` be a covariant derivative on `L`. If a section `s`, differentiable at
each of its zeros `x`, has there a complex-antilinear part of `D s(x)` of smaller operator norm
than its complex-linear part, for the norm of `L_x` and that of a Riemannian metric `g` on
`T_x M`, then the intrinsic linearization of `s` is onto at each zero. The metric `g` need not
be related to `J`. -/
theorem isTransverse_of_norm_dbar_lt [g : RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hL : ∀ x, finrank ℂ (L x) = 1) (D : CovariantDerivative I F L)
    (hs : ∀ x, s x = 0 →
      MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (s x)) x)
    (hdom : ∀ x, s x = 0 →
      ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (L x) : L x →L[ℝ] L x) (D s x)‖ <
        ‖complexLinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (L x) : L x →L[ℝ] L x) (D s x)‖) :
    ∀ x, s x = 0 → Surjective (sectionLinearization (F := F) I _root_.id s x) := by
  intro x hx
  exact AlmostComplexStructure.surjective_of_norm_complexAntilinearPart_lt
    (J := J.almostComplexStructureAt x) (hL x)
    ((norm_complexAntilinearPart_sectionLinearization_lt_iff D (hs x hx) hx).2 (hdom x hx))

section ZeroSetOfNormDbarLt

/-! ### The zero set of a section with dominant holomorphic derivative

For a smooth section `s` whose derivative has, at each zero, a complex-antilinear part smaller
than its complex-linear part for the metric of `(σ, J)`, the atlas, the manifold structure, the
inclusion and its closed range, the normal-space equivalence and the normal orientation of the
zero set that `isTransverse_of_norm_dbar_lt` gives, named so that a statement can refer to them
without restating the transversality proof. -/

variable [I.Boundaryless] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] (hc : σ.Compatible J) (hL : ∀ x, finrank ℂ (L x) = 1)
  (D : CovariantDerivative I F L)
  (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x))
  (hdom : ∀ x, s x = 0 →
      letI := hc.riemannianBundle
      ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (L x) : L x →L[ℝ] L x) (D s x)‖ <
        ‖complexLinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (L x) : L x →L[ℝ] L x) (D s x)‖)
  (hE : finrank ℝ E' + finrank ℝ F = finrank ℝ E)

/-- The atlas, modelled on `E'` with `dim E' + dim F = dim E`, of the zero set of a smooth
section `s` whose derivative has, at each zero, a complex-antilinear part of smaller operator norm
than its complex-linear part, for the metric of `(σ, J)`: the atlas
`transverseZeroSetChartedSpace` of the transverse section `s`. -/
-- Exposed for the statement of `TauCeti.SmoothEmbedding.ofNormDbarLt_def`, whose two sides are
-- embeddings for this atlas and for `transverseZeroSetChartedSpace`: they have the same type only
-- once this atlas unfolds. The body of `TauCeti.SmoothEmbedding.ofNormDbarLt` needs the same
-- unfolding, since that body is exposed. `AsymptoticallyHolomorphic/HamiltonianIsotopy.lean`
-- needs it too: with `transverseZeroSetChartedSpace` as a local instance, it applies lemmas stated
-- over this atlas, such as `TauCeti.SmoothEmbedding.coe_ofNormDbarLt`.
@[expose, instance_reducible]
noncomputable def zeroSetChartedSpaceOfNormDbarLt : ChartedSpace E' ↥{x : M | s x = 0} :=
  transverseZeroSetChartedSpace (by simp) hs
    (isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle) hL D
      (fun x _ ↦ (hs x).mdifferentiableAt (by simp)) hdom) hE

theorem zeroSetChartedSpaceOfNormDbarLt_def :
    zeroSetChartedSpaceOfNormDbarLt hc hL D hs hdom hE =
      transverseZeroSetChartedSpace (by simp) hs
        (isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle) hL D
          (fun x _ ↦ (hs x).mdifferentiableAt (by simp)) hdom) hE :=
  (rfl)

/-- The zero set of a smooth section with dominant holomorphic derivative at its zeros is a
smooth manifold for the atlas `zeroSetChartedSpaceOfNormDbarLt`. -/
theorem isManifold_zeroSetOfNormDbarLt :
    letI := zeroSetChartedSpaceOfNormDbarLt hc hL D hs hdom hE
    IsManifold 𝓘(ℝ, E') ∞ ↥{x : M | s x = 0} :=
  isManifold_transverseZeroSet (by simp) hs _ hE

/-- **The zero set of a section with dominant holomorphic derivative is an embedded
submanifold.** The inclusion of the zero set of `s`, with the atlas
`SymplecticGeometry.zeroSetChartedSpaceOfNormDbarLt`, as a smooth embedding into `M`: the
embedding `TauCeti.SmoothEmbedding.ofTransverseSection` of the transverse section `s`. -/
-- Exposed for the statements of `normalSpaceEquivOfNormDbarLt_def` and
-- `normalOrientationOfNormDbarLt_def`, whose two sides have the same type only once this
-- embedding unfolds to `SmoothEmbedding.ofTransverseSection`. Outside this file, only the proof
-- of `totalSpaceMk_hadamardQuotient_discBundlePolar_zero_of_norm_dbar_lt` in
-- `Liouville/PolarQuotient.lean` needs the unfolding, in two places: its rewrite with
-- `normalSpaceEquivOfNormDbarLt_def`, and its last step, which passes a hypothesis stated over
-- this embedding to a lemma stated over `SmoothEmbedding.ofTransverseSection`.
@[expose]
noncomputable def _root_.TauCeti.SmoothEmbedding.ofNormDbarLt :
    letI := zeroSetChartedSpaceOfNormDbarLt hc hL D hs hdom hE
    SmoothEmbedding 𝓘(ℝ, E') I ∞ ↥{x : M | s x = 0} M :=
  SmoothEmbedding.ofTransverseSection (by simp) hs
    (isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle) hL D
      (fun x _ ↦ (hs x).mdifferentiableAt (by simp)) hdom) hE

theorem _root_.TauCeti.SmoothEmbedding.ofNormDbarLt_def :
    SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE =
      SmoothEmbedding.ofTransverseSection (by simp) hs
        (isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle) hL D
          (fun x _ ↦ (hs x).mdifferentiableAt (by simp)) hdom) hE :=
  (rfl)

/-- The inclusion `TauCeti.SmoothEmbedding.ofNormDbarLt` of the zero set is `Subtype.val`. -/
@[simp]
theorem _root_.TauCeti.SmoothEmbedding.coe_ofNormDbarLt :
    letI := zeroSetChartedSpaceOfNormDbarLt hc hL D hs hdom hE
    ⇑(SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE) = Subtype.val :=
  SmoothEmbedding.coe_ofTransverseSection (by simp) hs _ hE

/-- The range of the inclusion `TauCeti.SmoothEmbedding.ofNormDbarLt` of the zero set is
closed. -/
theorem _root_.TauCeti.SmoothEmbedding.isClosed_range_ofNormDbarLt :
    letI := zeroSetChartedSpaceOfNormDbarLt hc hL D hs hdom hE
    IsClosed (Set.range (SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE)) :=
  SmoothEmbedding.isClosed_range_ofTransverseSection (by simp) hs _ hE

/-- **The normal space of the zero set of a section with dominant holomorphic derivative.** At a
point `z` of the zero set, the continuous linear equivalence from the normal space of the
embedding `TauCeti.SmoothEmbedding.ofNormDbarLt` at `z` onto the fibre of `L` at `z` induced by
the linearization of `s`: the equivalence `SymplecticGeometry.normalSpaceEquivOfTransverseSection`
of the transverse section `s`. -/
noncomputable def normalSpaceEquivOfNormDbarLt (z : ↥{x : M | s x = 0}) :
    letI := zeroSetChartedSpaceOfNormDbarLt hc hL D hs hdom hE
    (SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE).isImmersion.NormalSpace z (by simp) ≃L[ℝ]
      L (SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE z) :=
  normalSpaceEquivOfTransverseSection (by simp) hs
    (isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle) hL D
      (fun x _ ↦ (hs x).mdifferentiableAt (by simp)) hdom) hE z

theorem normalSpaceEquivOfNormDbarLt_def :
    normalSpaceEquivOfNormDbarLt hc hL D hs hdom hE =
      normalSpaceEquivOfTransverseSection (by simp) hs
        (isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle) hL D
          (fun x _ ↦ (hs x).mdifferentiableAt (by simp)) hdom) hE :=
  (rfl)

/-- **The normal isomorphism of the zero set of a section with dominant holomorphic derivative is
smooth.** With the vector bundle structure of Tau Ceti's
`TauCeti.SmoothEmbedding.normalSpaceFiberBundle` on the normal spaces of the embedding
`TauCeti.SmoothEmbedding.ofNormDbarLt`, the map of total spaces induced by
`SymplecticGeometry.normalSpaceEquivOfNormDbarLt`, into the pull-back of `L` to the zero set, is
smooth. -/
theorem contMDiff_normalSpaceEquivOfNormDbarLt :
    letI := zeroSetChartedSpaceOfNormDbarLt hc hL D hs hdom hE
    haveI := isManifold_zeroSetOfNormDbarLt hc hL D hs hdom hE
    letI := (SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE).normalSpaceFiberBundle (P := F)
      (by simp) (Nat.eq_sub_of_add_eq' hE)
    ContMDiff (𝓘(ℝ, E').prod 𝓘(ℝ, F)) (𝓘(ℝ, E').prod 𝓘(ℝ, F)) ∞
      fun v : TotalSpace F fun z ↦
          (SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE).isImmersion.NormalSpace z
            (WithTop.coe_ne_zero.2 ENat.top_ne_zero) ↦
        TotalSpace.mk' F
          (E := (SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE : ↥{x : M | s x = 0} → M) *ᵖ L)
          v.proj (normalSpaceEquivOfNormDbarLt hc hL D hs hdom hE v.proj v.snd) :=
  contMDiff_normalSpaceEquivOfTransverseSection (by simp) hs _ hE (k := ∞) (by simp)

/-- **The inverse normal isomorphism of the zero set of a section with dominant holomorphic
derivative is smooth.** With the vector bundle structure of Tau Ceti's
`TauCeti.SmoothEmbedding.normalSpaceFiberBundle` on the normal spaces of the embedding
`TauCeti.SmoothEmbedding.ofNormDbarLt`, the map of total spaces induced by the inverse of
`SymplecticGeometry.normalSpaceEquivOfNormDbarLt`, from the pull-back of `L` to the zero set, is
smooth. -/
theorem contMDiff_normalSpaceEquivOfNormDbarLt_symm :
    letI := zeroSetChartedSpaceOfNormDbarLt hc hL D hs hdom hE
    haveI := isManifold_zeroSetOfNormDbarLt hc hL D hs hdom hE
    letI := (SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE).normalSpaceFiberBundle (P := F)
      (by simp) (Nat.eq_sub_of_add_eq' hE)
    ContMDiff (𝓘(ℝ, E').prod 𝓘(ℝ, F)) (𝓘(ℝ, E').prod 𝓘(ℝ, F)) ∞
      fun w : TotalSpace F
          ((SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE : ↥{x : M | s x = 0} → M) *ᵖ L) ↦
        TotalSpace.mk' F
          (E := fun z ↦ (SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE).isImmersion.NormalSpace
            z (WithTop.coe_ne_zero.2 ENat.top_ne_zero))
          w.proj ((normalSpaceEquivOfNormDbarLt hc hL D hs hdom hE w.proj).symm w.snd) :=
  contMDiff_normalSpaceEquivOfTransverseSection_symm (by simp) hs _ hE (k := ∞) (by simp)

/-- **The normal orientation of the zero set of a section with dominant holomorphic
derivative.** For an orientation `o'` of `L`, the orientation of the normal bundle of the
embedding `TauCeti.SmoothEmbedding.ofNormDbarLt` whose fibre at `z` is carried to `o'` at `z` by
the normal-space equivalence: the orientation `SymplecticGeometry.normalOrientationOfSection` of
the transverse section `s`. -/
noncomputable def normalOrientationOfNormDbarLt {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = finrank ℝ F) (o' : VectorBundleOrientation F L ι) :
    letI := zeroSetChartedSpaceOfNormDbarLt hc hL D hs hdom hE
    haveI := isManifold_zeroSetOfNormDbarLt hc hL D hs hdom hE
    letI := (SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE).normalSpaceFiberBundle (P := F)
      (by simp) (Nat.eq_sub_of_add_eq' hE)
    letI := (SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE).normalSpaceVectorBundle (P := F)
      (by simp) (Nat.eq_sub_of_add_eq' hE)
    -- A proof term, not `by simp`: the topology on the total space is found by instance search,
    -- which runs before a tactic proof here would be elaborated.
    VectorBundleOrientation F
      (fun z ↦ (SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE).isImmersion.NormalSpace z
        (WithTop.coe_ne_zero.2 ENat.top_ne_zero)) ι :=
  normalOrientationOfSection (by simp) hs
    (isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle) hL D
      (fun x _ ↦ (hs x).mdifferentiableAt (by simp)) hdom) hE hι o'

theorem normalOrientationOfNormDbarLt_def {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = finrank ℝ F) (o' : VectorBundleOrientation F L ι) :
    normalOrientationOfNormDbarLt hc hL D hs hdom hE hι o' =
      normalOrientationOfSection (by simp) hs
        (isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle) hL D
          (fun x _ ↦ (hs x).mdifferentiableAt (by simp)) hdom) hE hι o' :=
  (rfl)

/-- The normal-space equivalence `SymplecticGeometry.normalSpaceEquivOfNormDbarLt` sends the
normal class of an ambient tangent vector `v` at `z` to the linearization of `s` at `z` applied to
`v`. -/
@[simp]
theorem normalSpaceEquivOfNormDbarLt_normalClass (z : ↥{x : M | s x = 0})
    (v : TangentSpace I (SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE z)) :
    letI := zeroSetChartedSpaceOfNormDbarLt hc hL D hs hdom hE
    normalSpaceEquivOfNormDbarLt hc hL D hs hdom hE z
        ((SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE).isImmersion.normalClass z (by simp)
          v) =
      sectionLinearization (F := F) I _root_.id s
        (SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE z) v :=
  normalSpaceEquivOfTransverseSection_normalClass (by simp) hs _ hE z v

/-- The inverse of the normal-space equivalence `SymplecticGeometry.normalSpaceEquivOfNormDbarLt`
sends the linearization of `s` at `z` applied to `v` to the normal class of `v`. -/
@[simp]
theorem normalSpaceEquivOfNormDbarLt_symm_apply (z : ↥{x : M | s x = 0})
    (v : TangentSpace I (SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE z)) :
    letI := zeroSetChartedSpaceOfNormDbarLt hc hL D hs hdom hE
    (normalSpaceEquivOfNormDbarLt hc hL D hs hdom hE z).symm
        (sectionLinearization (F := F) I _root_.id s
          (SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE z) v) =
      (SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE).isImmersion.normalClass z (by simp) v :=
  normalSpaceEquivOfTransverseSection_symm_apply (by simp) hs _ hE z v

/-- The normal-space equivalence `SymplecticGeometry.normalSpaceEquivOfNormDbarLt` carries the
normal orientation `SymplecticGeometry.normalOrientationOfNormDbarLt` at `z` to the orientation
`o'` at `z`. -/
@[simp]
theorem map_normalOrientationOfNormDbarLt_apply {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = finrank ℝ F) (o' : VectorBundleOrientation F L ι)
    (z : ↥{x : M | s x = 0}) :
    letI := zeroSetChartedSpaceOfNormDbarLt hc hL D hs hdom hE
    haveI := isManifold_zeroSetOfNormDbarLt hc hL D hs hdom hE
    letI := (SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE).normalSpaceFiberBundle (P := F)
      (by simp) (Nat.eq_sub_of_add_eq' hE)
    letI := (SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE).normalSpaceVectorBundle (P := F)
      (by simp) (Nat.eq_sub_of_add_eq' hE)
    Orientation.map ι (normalSpaceEquivOfNormDbarLt hc hL D hs hdom hE z).toLinearEquiv
        (normalOrientationOfNormDbarLt hc hL D hs hdom hE hι o' z) =
      o' (SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE z) :=
  map_normalOrientationOfSection_apply (by simp) hs _ hE hι o' z

/-- Reindexing the orientation of `L` reindexes the normal orientation
`SymplecticGeometry.normalOrientationOfNormDbarLt`. -/
@[simp]
theorem normalOrientationOfNormDbarLt_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι ≃ ι') (hι' : Fintype.card ι' = finrank ℝ F) (o' : VectorBundleOrientation F L ι) :
    letI := zeroSetChartedSpaceOfNormDbarLt hc hL D hs hdom hE
    haveI := isManifold_zeroSetOfNormDbarLt hc hL D hs hdom hE
    letI := (SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE).normalSpaceFiberBundle (P := F)
      (by simp) (Nat.eq_sub_of_add_eq' hE)
    letI := (SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE).normalSpaceVectorBundle (P := F)
      (by simp) (Nat.eq_sub_of_add_eq' hE)
    normalOrientationOfNormDbarLt hc hL D hs hdom hE hι' (VectorBundleOrientation.reindex e o') =
      VectorBundleOrientation.reindex e (normalOrientationOfNormDbarLt hc hL D hs hdom hE
        ((Fintype.card_congr e).trans hι') o') :=
  normalOrientationOfSection_reindex (by simp) hs _ hE e hι' o'

/-- Reversing the orientation of `L` reverses the normal orientation
`SymplecticGeometry.normalOrientationOfNormDbarLt`. -/
@[simp]
theorem normalOrientationOfNormDbarLt_neg {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = finrank ℝ F) (o' : VectorBundleOrientation F L ι) :
    letI := zeroSetChartedSpaceOfNormDbarLt hc hL D hs hdom hE
    haveI := isManifold_zeroSetOfNormDbarLt hc hL D hs hdom hE
    letI := (SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE).normalSpaceFiberBundle (P := F)
      (by simp) (Nat.eq_sub_of_add_eq' hE)
    letI := (SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE).normalSpaceVectorBundle (P := F)
      (by simp) (Nat.eq_sub_of_add_eq' hE)
    normalOrientationOfNormDbarLt hc hL D hs hdom hE hι (-o') =
      -normalOrientationOfNormDbarLt hc hL D hs hdom hE hι o' :=
  normalOrientationOfSection_neg (by simp) hs _ hE hι o'

end ZeroSetOfNormDbarLt

/-- **Zero sets of sections with dominant holomorphic derivative are symplectic.** Let `σ` be
compatible with `J`, let the fibres of `L` be complex lines, and let `D` be a covariant derivative
on `L`. If a smooth section `s` has, at each of its zeros `x`, a complex-antilinear part of
`D s(x)` of smaller operator norm than its complex-linear part, for the metric `σ(·, J ·)` on
`T_x M`, then `s` is transverse (`isTransverse_of_norm_dbar_lt`), and the inclusion of its zero
set, modelled on a space `E'` of dimension `dim E - dim F`, is a symplectic submanifold embedding
for `σ`. -/
theorem isSymplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt [I.Boundaryless]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    (hc : σ.Compatible J) (hL : ∀ x, finrank ℂ (L x) = 1) (D : CovariantDerivative I F L)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x))
    (hdom : ∀ x, s x = 0 →
      letI := hc.riemannianBundle
      ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (L x) : L x →L[ℝ] L x) (D s x)‖ <
        ‖complexLinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (L x) : L x →L[ℝ] L x) (D s x)‖)
    (hE : finrank ℝ E' + finrank ℝ F = finrank ℝ E) :
    letI := zeroSetChartedSpaceOfNormDbarLt hc hL D hs hdom hE
    hc.tames.isNondegenerate.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, E')
      (SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE) := by
  let := zeroSetChartedSpaceOfNormDbarLt hc hL D hs hdom hE
  refine (SmoothTwoForm.IsNondegenerate.isSymplecticSubmanifoldEmbedding_iff_of_isSmoothEmbedding
    (SmoothEmbedding.isSmoothEmbedding _)).2
    (SmoothTwoForm.IsNondegenerate.hasSymplecticTangentImages_iff_forall.2 fun z ↦ ?_)
  let := hc.riemannianBundle
  have hrange := range_mfderiv_coe_transverseZeroSet (by simp) hs
    (isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle)
      hL D (fun x _ ↦ (hs x).mdifferentiableAt (by simp)) hdom) hE z
  rw [SmoothEmbedding.coe_ofNormDbarLt, hrange]
  exact SymplecticForm.isSymplectic_ker_of_norm_complexAntilinearPart_lt
    (hc.symplecticFormAt_almostComplexStructureAt z) (hL z)
    ((norm_complexAntilinearPart_sectionLinearization_lt_iff D
      ((hs z).mdifferentiableAt (by simp)) z.property).2 (hdom z z.property))

open scoped InnerProductSpace in
/-- **The normal form of a symplectic zero set is positive on complex lines.** In the setting of
`isSymplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt`, let `N` be the isomorphism
`SymplecticGeometry.normalSpaceEquivOfNormDbarLt` of the normal space of the zero set at
`z` onto the fibre of `L` at `z`. For every nonzero `ℓ` in that fibre, the normal symplectic
form of the zero set at `z` (`TauCeti.SmoothEmbedding.symplecticNormalForm`) is positive on the
pair `(N⁻¹ ℓ, N⁻¹ (i • ℓ))`. -/
theorem symplecticNormalForm_zeroSet_pos_of_norm_dbar_lt [I.Boundaryless]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    (hc : σ.Compatible J) (hL : ∀ x, finrank ℂ (L x) = 1) (D : CovariantDerivative I F L)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x))
    (hdom : ∀ x, s x = 0 →
      letI := hc.riemannianBundle
      ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (L x) : L x →L[ℝ] L x) (D s x)‖ <
        ‖complexLinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (L x) : L x →L[ℝ] L x) (D s x)‖)
    (hE : finrank ℝ E' + finrank ℝ F = finrank ℝ E) :
    letI := zeroSetChartedSpaceOfNormDbarLt hc hL D hs hdom hE
    ∀ (z : ↥{x : M | s x = 0}) (ℓ : L (SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE z)), ℓ ≠ 0 →
      0 < (SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE).symplecticNormalForm
        (isSymplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt hc hL D hs hdom
          hE).hasSymplecticTangentImages z (by simp)
        ((normalSpaceEquivOfNormDbarLt hc hL D hs hdom hE z).symm ℓ)
        ((normalSpaceEquivOfNormDbarLt hc hL D hs hdom hE z).symm (Complex.I • ℓ)) := by
  let := zeroSetChartedSpaceOfNormDbarLt hc hL D hs hdom hE
  intro z ℓ hℓ
  set f := SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE
  have hz0 : s (f z) = 0 := by rw [SmoothEmbedding.coe_ofNormDbarLt]; exact z.property
  let := hc.riemannianBundle
  have hd := (norm_complexAntilinearPart_sectionLinearization_lt_iff D
    ((hs (f z)).mdifferentiableAt (by simp)) hz0).2 (hdom (f z) hz0)
  have hg := hc.symplecticFormAt_almostComplexStructureAt (f z)
  obtain ⟨u, w, hu, hw, hwK, hpos⟩ :=
    SymplecticForm.exists_pos_apply_of_norm_complexAntilinearPart_lt hg (hL (f z)) hd hℓ
  rw [← hw, ← hu, normalSpaceEquivOfNormDbarLt_symm_apply,
    normalSpaceEquivOfNormDbarLt_symm_apply,
    SmoothEmbedding.symplecticNormalForm_normalClass_normalClass _ _ _ _ _ ?_]
  · rwa [← SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply hc.tames.isNondegenerate]
  rw [SmoothEmbedding.symplecticNormalSpace_def]
  -- Unfold the embedding to the transverse one that `tangentRange_ofTransverseSection` is stated
  -- for; `rw [SmoothEmbedding.ofNormDbarLt_def]` fails, as terms in the goal depend on it.
  unfold SmoothEmbedding.ofNormDbarLt zeroSetChartedSpaceOfNormDbarLt
  rwa [SmoothEmbedding.tangentRange_ofTransverseSection]

section Orientation

/-! ### The normal orientation of the zero set -/

open scoped InnerProductSpace

variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F] [VectorBundle ℂ F L]

/-- **The normal orientation of a symplectic zero set.** In the setting of
`isSymplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt`, let `L` moreover be a complex line
bundle. Orient `M` by the symplectic orientation of `σ` and the zero set `Z` of `s`, of dimension
`2 k`, by the symplectic orientation of the pull-back of `σ`. The normal orientation of `Z` that
these induce (`TauCeti.SmoothEmbedding.normalOrientation`, the tangent directions first) is the
orientation `SymplecticGeometry.normalOrientationOfNormDbarLt` carried from the canonical
orientation `TauCeti.VectorBundleOrientation.complex` of `L` by the linearization of `s`. -/
theorem normalOrientation_zeroSet_eq_normalOrientationOfNormDbarLt [I.Boundaryless]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    (hc : σ.Compatible J) (hF : finrank ℂ F = 1) (D : CovariantDerivative I F L)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x))
    (hdom : ∀ x, s x = 0 →
      letI := hc.riemannianBundle
      ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (L x) : L x →L[ℝ] L x) (D s x)‖ <
        ‖complexLinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (L x) : L x →L[ℝ] L x) (D s x)‖)
    (hE : finrank ℝ E' + finrank ℝ F = finrank ℝ E) {k : ℕ} (hk : finrank ℝ E' = 2 * k) :
    letI := zeroSetChartedSpaceOfNormDbarLt hc (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom hE
    haveI := isManifold_zeroSetOfNormDbarLt hc (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom hE
    letI := (SmoothEmbedding.ofNormDbarLt hc (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom
        hE).normalSpaceFiberBundle (P := F) (by simp) (Nat.eq_sub_of_add_eq' hE)
    letI := (SmoothEmbedding.ofNormDbarLt hc (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom
        hE).normalSpaceVectorBundle (P := F) (by simp) (Nat.eq_sub_of_add_eq' hE)
    (SmoothEmbedding.ofNormDbarLt hc (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom
        hE).normalOrientation (by simp) (Nat.eq_sub_of_add_eq' hE)
        ((hc.tames.isNondegenerate.volumeOrientation (n := k + 1)
          (by rw [← hE, hk, finrank_real_eq_two_mul_finrank_complex, hF]; ring)).reindex
            (finCongr (by rw [finrank_real_eq_two_mul_finrank_complex, hF]; ring)))
        ((isSymplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt hc
          (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom
            hE).isNondegenerate_mpullback.volumeOrientation hk) =
      normalOrientationOfNormDbarLt hc (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom hE
        (Fintype.card_fin _)
        (VectorBundleOrientation.reindex
          (finCongr (finrank_real_eq_two_mul_finrank_complex (V := F)).symm)
          (VectorBundleOrientation.complex F L)) := by
  have hL := VectorBundle.finrank_eq_one ℂ F L hF
  have hT := isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle)
    hL D (fun x _ ↦ (hs x).mdifferentiableAt (by simp)) hdom
  have hm : (∞ : ℕ∞ω) ≠ 0 := by simp
  let := zeroSetChartedSpaceOfNormDbarLt hc hL D hs hdom hE
  have := isManifold_zeroSetOfNormDbarLt hc hL D hs hdom hE
  -- Unfold the named forms to the transverse ones that the lemmas below are stated for;
  -- `rw [SmoothEmbedding.ofNormDbarLt_def]` fails, as terms in the goal depend on them.
  unfold normalOrientationOfNormDbarLt SmoothEmbedding.ofNormDbarLt
    zeroSetChartedSpaceOfNormDbarLt
  rw [normalOrientation_ofTransverseSection_eq_normalOrientationOfSection_iff hm hs hT hE hk]
  intro z
  have hv := coe_tangentSpaceEquivKerOfTransverseSection_apply hm hs hT hE z
  set f := SmoothEmbedding.ofTransverseSection hm hs hT hE
  have hz0 : s (f z) = 0 := SmoothEmbedding.ofTransverseSection_apply_eq_zero hm hs hT hE z
  let := hc.riemannianBundle
  have hd := (norm_complexAntilinearPart_sectionLinearization_lt_iff D
    ((hs (f z)).mdifferentiableAt (by simp)) hz0).2 (hdom (f z) hz0)
  have hg := hc.symplecticFormAt_almostComplexStructureAt (f z)
  rw [VectorBundleOrientation.reindex_apply, VectorBundleOrientation.complex_apply,
    Manifold.Orientation.orientationAt_reindex,
    SmoothTwoForm.IsNondegenerate.orientationAt_volumeOrientation,
    SmoothTwoForm.IsNondegenerate.orientationAt_volumeOrientation]
  refine Eq.trans ?_ ((SymplecticForm.ofExact_orientation_ker_of_norm_complexAntilinearPart_lt hg
    (hL (f z)) hd (by rw [← hk]; exact hE.symm)
    ((tangentSpaceEquivKerOfTransverseSection hm hs hT hE z).finrank_eq.symm.trans hk)
    (VectorBundle.finrank_eq ℝ F L _)).trans (SymplecticForm.reindex_orientation _ _ _).symm)
  congr 1
  · -- The differential of the inclusion is a symplectomorphism onto the kernel.
    refine SymplecticForm.IsSymplectomorphism.map_orientation
      (SymplecticForm.isSymplectomorphism_iff.2 fun v w ↦ ?_) hk
    exact (SymplecticForm.restrict_apply _ _ _ _ _).trans
      ((congrArg₂ (fun a b ↦ hc.tames.isNondegenerate.symplecticFormAt (f z) a b) (hv v)
        (hv w)).trans
      ((hc.tames.isNondegenerate.symplecticFormAt_mfderiv_mfderiv _ z v w).trans
        ((SmoothForm.bilinFormAt_apply _ z v w).trans
          (SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply _ z v w).symm)))
  · -- The two `finCongr` reindexings compose to the one on the right, by definition.
    exact (Orientation.reindex_trans _ _ _).symm

end Orientation

end General

section ZeroSetClass

/-! ### The class of the zero set -/

open CategoryTheory MonoidalCategory

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

section DualClass

universe u

variable {E M : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
  {L : M → Type u} [TopologicalSpace (TotalSpace F L)] [∀ x, NormedAddCommGroup (L x)]
  [∀ x, NormedSpace ℝ (L x)] [∀ x, NormedSpace ℂ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
  [FiberBundle F L] [VectorBundle ℝ F L] [VectorBundle ℂ F L] [ContMDiffVectorBundle ∞ F L I]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M} {s : Π x, L x}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- **The dual class of a symplectic zero set is the Euler class.** In the setting of
`normalOrientation_zeroSet_eq_normalOrientationOfNormDbarLt`, orient `M` and the zero
set `Z` of `s` by their symplectic orientations. The dual class of `Z` for the normal orientation
that these induce, read in degree `2` along `Fin (finrank ℝ F) ≃ Fin 2`, is the Euler class
`TauCeti.complexEulerClass` of the complex line bundle `L`. -/
theorem dualClass_zeroSet_of_norm_dbar_lt (hc : σ.Compatible J) (hF : finrank ℂ F = 1)
    (D : CovariantDerivative I F L)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x))
    (hdom : ∀ x, s x = 0 →
      letI := hc.riemannianBundle
      ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (L x) : L x →L[ℝ] L x) (D s x)‖ <
        ‖complexLinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (L x) : L x →L[ℝ] L x) (D s x)‖)
    (hE : finrank ℝ E' + finrank ℝ F = finrank ℝ E) {k : ℕ} (hk : finrank ℝ E' = 2 * k) :
    letI := zeroSetChartedSpaceOfNormDbarLt hc (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom hE
    haveI := isManifold_zeroSetOfNormDbarLt hc (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom hE
    letI := (SmoothEmbedding.ofNormDbarLt hc (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom
        hE).normalSpaceFiberBundle (P := F) (by simp) (Nat.eq_sub_of_add_eq' hE)
    letI := (SmoothEmbedding.ofNormDbarLt hc (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom
        hE).normalSpaceVectorBundle (P := F) (by simp) (Nat.eq_sub_of_add_eq' hE)
    (SmoothEmbedding.ofNormDbarLt hc (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom
        hE).dualClass (by simp) (Nat.eq_sub_of_add_eq' hE)
        (SmoothEmbedding.isClosed_range_ofNormDbarLt hc (VectorBundle.finrank_eq_one ℂ F L hF) D
          hs hdom hE)
        (VectorBundleOrientation.reindex
          (finCongr (finrank_real_eq_two_of_finrank_complex_eq_one hF))
          ((SmoothEmbedding.ofNormDbarLt hc (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom
              hE).normalOrientation
            (by simp) (Nat.eq_sub_of_add_eq' hE)
            ((hc.tames.isNondegenerate.volumeOrientation (n := k + 1)
              (by rw [← hE, hk, finrank_real_eq_two_mul_finrank_complex, hF]; ring)).reindex
                (finCongr (by rw [finrank_real_eq_two_mul_finrank_complex, hF]; ring)))
            ((isSymplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt hc
              (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom
                hE).isNondegenerate_mpullback.volumeOrientation hk)))
        (finrank_real_eq_two_of_finrank_complex_eq_one hF) =
      complexEulerClass F L (r := 0) hF := by
  have hL := VectorBundle.finrank_eq_one ℂ F L hF
  have hT := isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle)
    hL D (fun x _ ↦ (hs x).mdifferentiableAt (by simp)) hdom
  rw [normalOrientation_zeroSet_eq_normalOrientationOfNormDbarLt hc hF D hs hdom hE hk,
    ← normalOrientationOfNormDbarLt_reindex (hι' := (Fintype.card_fin 2).trans
      (finrank_real_eq_two_of_finrank_complex_eq_one hF).symm),
    ← VectorBundleOrientation.reindex_trans]
  -- Unfold the named forms to the transverse ones that the lemma below is stated for;
  -- `rw [SmoothEmbedding.ofNormDbarLt_def]` fails, as terms in the goal depend on them.
  unfold normalOrientationOfNormDbarLt SmoothEmbedding.ofNormDbarLt
  exact SmoothEmbedding.dualClass_ofTransverseSection_eq_complexEulerClass (by simp) hs hT hE hF

end DualClass

section Closed

/-! Tau Ceti's fundamental class of a closed manifold asks for charts modelled on `E` itself, so
the results on a compact `M` take `I : ModelWithCorners ℝ E E` and the one charted-space
structure `[ChartedSpace E M]`. -/

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold I ∞ M] [T2Space M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
  {L : M → Type} [TopologicalSpace (TotalSpace F L)] [∀ x, NormedAddCommGroup (L x)]
  [∀ x, NormedSpace ℝ (L x)] [∀ x, NormedSpace ℂ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
  [FiberBundle F L] [VectorBundle ℝ F L] [VectorBundle ℂ F L] [ContMDiffVectorBundle ∞ F L I]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M} {s : Π x, L x}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- **The fundamental class of a symplectic zero set.** In the setting of
`dualClass_zeroSet_of_norm_dbar_lt`, let `M` be compact, and let the zero set `Z` of `s` have
positive dimension `2 (j + 1)`. For the fundamental classes of the homological orientations
(`toHomologicalOrientation`) of the symplectic orientations of `M` and of `Z`, the push-forward of
`[Z]` along the inclusion is the cap product of the Euler class `TauCeti.complexEulerClass` of `L`
with `[M]`: `[Z]` is Poincaré dual to the Euler class of `L`. -/
theorem singularCap_complexEulerClass_fundamentalClass_of_norm_dbar_lt [CompactSpace M]
    (hc : σ.Compatible J) (hF : finrank ℂ F = 1)
    (D : CovariantDerivative I F L)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x))
    (hdom : ∀ x, s x = 0 →
      letI := hc.riemannianBundle
      ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (L x) : L x →L[ℝ] L x) (D s x)‖ <
        ‖complexLinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (L x) : L x →L[ℝ] L x) (D s x)‖)
    (hE : finrank ℝ E' + finrank ℝ F = finrank ℝ E) {j : ℕ}
    (hk : finrank ℝ E' = 2 * (j + 1)) :
    letI := zeroSetChartedSpaceOfNormDbarLt hc (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom hE
    haveI := isManifold_zeroSetOfNormDbarLt hc (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom hE
    haveI : CompactSpace ↥{x : M | s x = 0} :=
      VectorBundle.compactSpace_setOfPred_eq_zero ℝ (b := _root_.id) hs.continuous
    ((TopCat.of M).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 (2 * j + 1 + 1) (2 * j + 3 + 1)
        (by omega) (complexEulerClass F L (r := 0) hF)).hom
      (((hc.tames.isNondegenerate.volumeOrientation (n := j + 2)
          (by rw [← hE, hk, finrank_real_eq_two_mul_finrank_complex, hF]; ring)
          ).toHomologicalOrientation (n := 2 * j + 3)
          (by rw [← hE, hk, finrank_real_eq_two_mul_finrank_complex, hF]; ring)).fundamentalClass
        (by rw [← hE, hk, finrank_real_eq_two_mul_finrank_complex, hF]; ring)) =
      (((isSymplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt hc
          (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom
            hE).isNondegenerate_mpullback.volumeOrientation hk).toHomologicalOrientation
          (n := 2 * j + 1) (by omega)).mapFundamentalClass (by omega)
        ⟨Subtype.val, continuous_subtypeVal⟩ := by
  have := ChartedSpace.secondCountable_of_sigmaCompact E M
  have hL := VectorBundle.finrank_eq_one ℂ F L hF
  have hm : (∞ : ℕ∞ω) ≠ 0 := by simp
  let := zeroSetChartedSpaceOfNormDbarLt hc hL D hs hdom hE
  have := isManifold_zeroSetOfNormDbarLt hc hL D hs hdom hE
  have hF2 : finrank ℝ F = 2 := finrank_real_eq_two_of_finrank_complex_eq_one hF
  rw [← dualClass_zeroSet_of_norm_dbar_lt hc hF D hs hdom hE hk]
  rw [SmoothEmbedding.singularCap_dualClass_reindex_finCongr (h' := by omega)]
  have h := SmoothEmbedding.dualClass_cap_fundamentalClass
    (SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE) hm (Nat.eq_sub_of_add_eq' hE)
    (SmoothEmbedding.isClosed_range_ofNormDbarLt hc hL D hs hdom hE) (m := 2 * j + 1)
    (d := 2 * j + 3) (by omega) (by omega)
    ((hc.tames.isNondegenerate.volumeOrientation (n := j + 2)
      (by rw [← hE, hk, hF2]; ring)).reindex (finCongr (by rw [hF2]; ring)))
    ((isSymplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt hc hL D hs hdom
      hE).isNondegenerate_mpullback.volumeOrientation hk)
  rw [Manifold.Orientation.reindex_finCongr_reindex_finCongr, finCongr_refl,
    Manifold.Orientation.reindex_refl] at h
  refine h.trans (congrArg _ (ContinuousMap.ext fun z ↦ ?_))
  exact congrFun (SmoothEmbedding.coe_ofNormDbarLt hc hL D hs hdom hE) z

/-- **Symplectic zero sets as embedded closed manifolds.** In the setting of
`singularCap_complexEulerClass_fundamentalClass_of_norm_dbar_lt`, there are a compact Hausdorff
manifold `Z` modelled on `E'` and a symplectic submanifold embedding `i : Z → M` whose image is
the zero set of `s`, such that, for the fundamental classes of the homological orientations of
the symplectic orientations of `M` and of `Z`, `i` pushes `[Z]` forward to the cap product of the
Euler class `TauCeti.complexEulerClass` of `L` with `[M]`. -/
theorem exists_symplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt [CompactSpace M]
    (hc : σ.Compatible J) (hF : finrank ℂ F = 1)
    (D : CovariantDerivative I F L)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x))
    (hdom : ∀ x, s x = 0 →
      letI := hc.riemannianBundle
      ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (L x) : L x →L[ℝ] L x) (D s x)‖ <
        ‖complexLinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (L x) : L x →L[ℝ] L x) (D s x)‖)
    (hE : finrank ℝ E' + finrank ℝ F = finrank ℝ E) {j : ℕ}
    (hk : finrank ℝ E' = 2 * (j + 1)) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace E' Z)
      (_ : IsManifold 𝓘(ℝ, E') ∞ Z) (_ : CompactSpace Z) (_ : T2Space Z) (i : Z → M)
      (hi : hc.tames.isNondegenerate.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, E') i),
      Set.range i = {x | s x = 0} ∧
      ((TopCat.of M).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 (2 * j + 1 + 1) (2 * j + 3 + 1)
          (by omega) (complexEulerClass F L (r := 0) hF)).hom
        (((hc.tames.isNondegenerate.volumeOrientation (n := j + 2)
            (by rw [← hE, hk, finrank_real_eq_two_mul_finrank_complex, hF]; ring)
            ).toHomologicalOrientation (n := 2 * j + 3)
            (by rw [← hE, hk, finrank_real_eq_two_mul_finrank_complex, hF]; ring)).fundamentalClass
          (by rw [← hE, hk, finrank_real_eq_two_mul_finrank_complex, hF]; ring)) =
        ((hi.isNondegenerate_mpullback.volumeOrientation hk).toHomologicalOrientation
          (n := 2 * j + 1) (by omega)).mapFundamentalClass
          (by omega) ⟨i, hi.isSmoothEmbedding.contMDiff.continuous⟩ := by
  have hL := VectorBundle.finrank_eq_one ℂ F L hF
  let := zeroSetChartedSpaceOfNormDbarLt (E' := E') hc hL D hs hdom hE
  have := isManifold_zeroSetOfNormDbarLt (E' := E') hc hL D hs hdom hE
  have : CompactSpace {x : M | s x = 0} :=
    VectorBundle.compactSpace_setOfPred_eq_zero ℝ (b := _root_.id) hs.continuous
  have hi : hc.tames.isNondegenerate.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, E')
      (Subtype.val : {x : M | s x = 0} → M) := by
    simpa using isSymplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt hc hL D hs hdom hE
  -- The orientation of the zero set in the class identity is that of the pull-back of `σ` along
  -- `SmoothEmbedding.ofNormDbarLt`, whose underlying map is `Subtype.val`.
  refine ⟨{x : M | s x = 0}, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Subtype.val, hi, Subtype.range_coe, ?_⟩
  convert singularCap_complexEulerClass_fundamentalClass_of_norm_dbar_lt hc hF D hs hdom hE hk
    using 4
  simp

/-- **The fundamental class of a symplectic set of points.** In the setting of
`dualClass_zeroSet_of_norm_dbar_lt`, let `M` be a compact surface, so that the zero set `Z` of `s`
is a finite set of points, each with the sign of the symplectic orientation of `Z`. For the
fundamental class of the homological orientation of the symplectic orientation of `M` and that of
the zero-dimensional homological orientation (`toHomologicalOrientationOfZeroDim`) of `Z`, the
push-forward of `[Z]` along the inclusion is the cap product of the Euler class
`TauCeti.complexEulerClass` of `L` with `[M]`. -/
theorem singularCap_complexEulerClass_fundamentalClass_of_norm_dbar_lt_of_finrank_eq_zero
    [CompactSpace M] (hc : σ.Compatible J) (hF : finrank ℂ F = 1)
    (D : CovariantDerivative I F L)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x))
    (hdom : ∀ x, s x = 0 →
      letI := hc.riemannianBundle
      ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (L x) : L x →L[ℝ] L x) (D s x)‖ <
        ‖complexLinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (L x) : L x →L[ℝ] L x) (D s x)‖)
    (hE : finrank ℝ E' + finrank ℝ F = finrank ℝ E) (hk : finrank ℝ E' = 0) :
    letI := zeroSetChartedSpaceOfNormDbarLt hc (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom hE
    haveI := isManifold_zeroSetOfNormDbarLt hc (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom hE
    haveI : CompactSpace ↥{x : M | s x = 0} :=
      VectorBundle.compactSpace_setOfPred_eq_zero ℝ (b := _root_.id) hs.continuous
    ((TopCat.of M).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 0 (1 + 1) (by omega)
        (complexEulerClass F L (r := 0) hF)).hom
      (((hc.tames.isNondegenerate.volumeOrientation (n := 1)
          (by rw [← hE, hk, finrank_real_eq_two_of_finrank_complex_eq_one hF])
          ).toHomologicalOrientation (n := 1)
          (by rw [← hE, hk, finrank_real_eq_two_of_finrank_complex_eq_one hF])).fundamentalClass
        (by rw [← hE, hk, finrank_real_eq_two_of_finrank_complex_eq_one hF])) =
      ((isSymplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt hc
          (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom
            hE).isNondegenerate_mpullback.volumeOrientation (n := 0)
          hk).toHomologicalOrientationOfZeroDim.mapFundamentalClass hk
        ⟨Subtype.val, continuous_subtypeVal⟩ := by
  have := ChartedSpace.secondCountable_of_sigmaCompact E M
  have hL := VectorBundle.finrank_eq_one ℂ F L hF
  have hm : (∞ : ℕ∞ω) ≠ 0 := by simp
  let := zeroSetChartedSpaceOfNormDbarLt hc hL D hs hdom hE
  have := isManifold_zeroSetOfNormDbarLt hc hL D hs hdom hE
  have hF2 : finrank ℝ F = 2 := finrank_real_eq_two_of_finrank_complex_eq_one hF
  rw [← dualClass_zeroSet_of_norm_dbar_lt hc hF D hs hdom hE (k := 0) hk]
  rw [SmoothEmbedding.singularCap_dualClass_reindex_finCongr (h' := by omega)]
  have h := SmoothEmbedding.dualClass_cap_fundamentalClass_of_finrank_eq_zero
    (SmoothEmbedding.ofNormDbarLt hc hL D hs hdom hE) hm (Nat.eq_sub_of_add_eq' hE)
    (SmoothEmbedding.isClosed_range_ofNormDbarLt hc hL D hs hdom hE) (d := 1) hk
    (by rw [← hE, hk, hF2])
    ((hc.tames.isNondegenerate.volumeOrientation (n := 1)
      (by rw [← hE, hk, hF2])).reindex (finCongr (by rw [hF2])))
    ((isSymplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt hc hL D hs hdom
      hE).isNondegenerate_mpullback.volumeOrientation (n := 0) hk)
  rw [Manifold.Orientation.reindex_finCongr_reindex_finCongr, finCongr_refl,
    Manifold.Orientation.reindex_refl] at h
  refine h.trans (congrArg _ (ContinuousMap.ext fun z ↦ ?_))
  exact congrFun (SmoothEmbedding.coe_ofNormDbarLt hc hL D hs hdom hE) z

/-- **Symplectic zero sets of sections with dominant holomorphic derivative.** Let `M` be a
closed manifold with a two-form `σ` compatible with an almost complex structure `J`, let `L → M`
be a complex line bundle whose fibres carry norms, and let `D` be a covariant derivative on `L`.
Let `s` be a smooth section such that, at each zero `x` of `s`, the complex-antilinear part of
`D s(x)` has smaller operator norm than its complex-linear part, for the metric `σ(·, J ·)` on
`T_x M`. Then:

1. `s` is transverse to the zero section (`isTransverse_of_norm_dbar_lt`);
2. its zero set `Z` is a symplectic submanifold
   (`isSymplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt`);
3. with the symplectic orientations of `M` and of `Z`, the dual class of `Z` is the Euler class
   `TauCeti.complexEulerClass` of `L` (`dualClass_zeroSet_of_norm_dbar_lt`);
4. for the fundamental classes of the homological orientations of these orientations, the
   push-forward of `[Z]` is the cap product of the Euler class of `L` with `[M]`: `Z` represents
   the Poincaré dual of `c₁(L)`, read as the Euler class of `L` with its complex orientation.
   This is
   `singularCap_complexEulerClass_fundamentalClass_of_norm_dbar_lt` when `Z` has positive
   dimension and
   `singularCap_complexEulerClass_fundamentalClass_of_norm_dbar_lt_of_finrank_eq_zero` when `M`
   is a surface.

Each fibre norm is Hermitian, since `L x` is a normed complex line, but the norms need not vary
smoothly with `x`, and `D` need not be complex linear or metric: at a zero, `D s(x)` is the
linearization of `s` for every `D`.

Milestone: *Symplectic zero set criterion for a line bundle section*. -/
theorem dualClass_zeroSet_eq_complexEulerClass_of_norm_dbar_lt [CompactSpace M]
    (hc : σ.Compatible J) (hF : finrank ℂ F = 1)
    (D : CovariantDerivative I F L)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x))
    (hdom : ∀ x, s x = 0 →
      letI := hc.riemannianBundle
      ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (L x) : L x →L[ℝ] L x) (D s x)‖ <
        ‖complexLinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (L x) : L x →L[ℝ] L x) (D s x)‖)
    (hE : finrank ℝ E' + finrank ℝ F = finrank ℝ E) :
    (∀ x, s x = 0 → Surjective (sectionLinearization (F := F) I _root_.id s x)) ∧
    (letI := zeroSetChartedSpaceOfNormDbarLt hc (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom hE
    hc.tames.isNondegenerate.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, E')
      (SmoothEmbedding.ofNormDbarLt hc (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom hE)) ∧
    (∀ {k : ℕ} (hk : finrank ℝ E' = 2 * k),
      haveI := ChartedSpace.secondCountable_of_sigmaCompact E M
      letI := zeroSetChartedSpaceOfNormDbarLt hc (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom hE
      haveI := isManifold_zeroSetOfNormDbarLt hc (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom hE
      letI := (SmoothEmbedding.ofNormDbarLt hc (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom
          hE).normalSpaceFiberBundle (P := F) (by simp) (Nat.eq_sub_of_add_eq' hE)
      letI := (SmoothEmbedding.ofNormDbarLt hc (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom
          hE).normalSpaceVectorBundle (P := F) (by simp) (Nat.eq_sub_of_add_eq' hE)
      (SmoothEmbedding.ofNormDbarLt hc (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom
          hE).dualClass (by simp) (Nat.eq_sub_of_add_eq' hE)
          (SmoothEmbedding.isClosed_range_ofNormDbarLt hc
            (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom hE)
          (VectorBundleOrientation.reindex
            (finCongr (finrank_real_eq_two_of_finrank_complex_eq_one hF))
            ((SmoothEmbedding.ofNormDbarLt hc (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom
                hE).normalOrientation
              (by simp) (Nat.eq_sub_of_add_eq' hE)
              ((hc.tames.isNondegenerate.volumeOrientation (n := k + 1)
                (by rw [← hE, hk, finrank_real_eq_two_mul_finrank_complex, hF]; ring)).reindex
                  (finCongr (by rw [finrank_real_eq_two_mul_finrank_complex, hF]; ring)))
              ((isSymplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt hc
                (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom
                  hE).isNondegenerate_mpullback.volumeOrientation hk)))
          (finrank_real_eq_two_of_finrank_complex_eq_one hF) =
        complexEulerClass F L (r := 0) hF) ∧
    (∀ {j : ℕ} (hk : finrank ℝ E' = 2 * (j + 1)),
      letI := zeroSetChartedSpaceOfNormDbarLt hc (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom hE
      haveI := isManifold_zeroSetOfNormDbarLt hc (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom hE
      haveI : CompactSpace ↥{x : M | s x = 0} :=
        VectorBundle.compactSpace_setOfPred_eq_zero ℝ (b := _root_.id) hs.continuous
      ((TopCat.of M).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 (2 * j + 1 + 1) (2 * j + 3 + 1)
          (by omega) (complexEulerClass F L (r := 0) hF)).hom
        (((hc.tames.isNondegenerate.volumeOrientation (n := j + 2)
            (by rw [← hE, hk, finrank_real_eq_two_mul_finrank_complex, hF]; ring)
            ).toHomologicalOrientation (n := 2 * j + 3)
            (by rw [← hE, hk, finrank_real_eq_two_mul_finrank_complex, hF]; ring)).fundamentalClass
          (by rw [← hE, hk, finrank_real_eq_two_mul_finrank_complex, hF]; ring)) =
        (((isSymplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt hc
            (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom
              hE).isNondegenerate_mpullback.volumeOrientation hk).toHomologicalOrientation
            (n := 2 * j + 1) (by omega)).mapFundamentalClass (by omega)
          ⟨Subtype.val, continuous_subtypeVal⟩) ∧
    ∀ hk : finrank ℝ E' = 0,
    letI := zeroSetChartedSpaceOfNormDbarLt hc (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom hE
    haveI := isManifold_zeroSetOfNormDbarLt hc (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom hE
    haveI : CompactSpace ↥{x : M | s x = 0} :=
      VectorBundle.compactSpace_setOfPred_eq_zero ℝ (b := _root_.id) hs.continuous
    ((TopCat.of M).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 0 (1 + 1) (by omega)
        (complexEulerClass F L (r := 0) hF)).hom
      (((hc.tames.isNondegenerate.volumeOrientation (n := 1)
          (by rw [← hE, hk, finrank_real_eq_two_of_finrank_complex_eq_one hF])
          ).toHomologicalOrientation (n := 1)
          (by rw [← hE, hk, finrank_real_eq_two_of_finrank_complex_eq_one hF])).fundamentalClass
        (by rw [← hE, hk, finrank_real_eq_two_of_finrank_complex_eq_one hF])) =
      ((isSymplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt hc
          (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom
            hE).isNondegenerate_mpullback.volumeOrientation (n := 0)
          hk).toHomologicalOrientationOfZeroDim.mapFundamentalClass hk
        ⟨Subtype.val, continuous_subtypeVal⟩ := by
  have := ChartedSpace.secondCountable_of_sigmaCompact E M
  exact ⟨isTransverse_of_norm_dbar_lt (g := hc.riemannianBundle)
    (VectorBundle.finrank_eq_one ℂ F L hF) D
      (fun x _ ↦ (hs x).mdifferentiableAt (by simp)) hdom,
    isSymplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt hc
      (VectorBundle.finrank_eq_one ℂ F L hF) D hs hdom hE,
    dualClass_zeroSet_of_norm_dbar_lt hc hF D hs hdom hE,
    singularCap_complexEulerClass_fundamentalClass_of_norm_dbar_lt hc hF D hs hdom hE,
    singularCap_complexEulerClass_fundamentalClass_of_norm_dbar_lt_of_finrank_eq_zero hc hF D hs
      hdom hE⟩

end Closed

end ZeroSetClass

end SymplecticGeometry
