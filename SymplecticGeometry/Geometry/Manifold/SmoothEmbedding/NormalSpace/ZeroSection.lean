/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Data.ENat.Basic
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.ZeroSection
public import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Quotient

/-!
# The normal bundle of the zero section

Let `V` be a `C^n` vector bundle, `1 ≤ n`, with finite-dimensional model fibre `F` over a
manifold `B` without boundary, with finite-dimensional model. The tangent space of the total
space at the zero vector `0_b` splits as `T_b B × V b` (Tau Ceti's
`TauCeti.Bundle.zeroSectionTangentEquiv`), and the horizontal summand is the tangent range of the
zero section. The vertical part `TauCeti.Bundle.zeroSectionVerticalPart` of the splitting
therefore identifies the normal space of the zero section
`Bundle.zeroSectionSmoothEmbedding` at `b`, Tau Ceti's
`Manifold.IsImmersion.NormalSpace`, with the fibre `V b`. For a smooth bundle the identification
is a smooth isomorphism of vector bundles over `B`.

## Main definitions

* `SymplecticGeometry.Bundle.normalSpaceZeroSectionEquiv hn b`: the continuous linear equivalence
  from the normal space of the zero section at `b` onto `V b`.
* `SymplecticGeometry.Bundle.normalBundleZeroSectionDiffeomorph`: the induced smooth
  diffeomorphism `TauCeti.bundleDiffeomorph` from the total space of the normal bundle of the
  zero section, with Tau Ceti's bundle structure `TauCeti.SmoothEmbedding.normalSpaceFiberBundle`,
  onto that of `V`, over the identity of `B`.

## Main results

* `SymplecticGeometry.Bundle.normalSpaceZeroSectionEquiv_symm_apply`: the inverse sends `v` to the
  normal class of the velocity at `0` of the line `t ↦ t • v` in the fibre over `b`.
* `SymplecticGeometry.Bundle.finrank_normalSpace_zeroSectionSmoothEmbedding`: the normal spaces of
  the zero section have rank `finrank 𝕜 F`.
* `SymplecticGeometry.Bundle.contMDiff_normalSpaceZeroSectionEquiv`,
  `SymplecticGeometry.Bundle.contMDiff_normalSpaceZeroSectionEquiv_symm`: the equivalences and
  their inverses are smooth as maps of total spaces.

The smoothness of the inverse comes from the velocities of the lines `t ↦ t • v`, which form a
smooth map into the pulled-back tangent bundle (`Bundle.contMDiff_mfderiv_smul_curve`), followed
by the smooth normal quotient map; that of the equivalence itself then follows from Tau Ceti's
`TauCeti.contMDiff_bundle_symm`, which inverts smooth families of fibrewise equivalences.

From `normalSpaceZeroSectionEquiv` on, the declarations assume as instances that each fibre
`V b` is a Hausdorff, finite-dimensional topological vector space, as Tau Ceti's
`TauCeti/Geometry/Manifold/SmoothEmbedding/NormalSpace/VectorBundle/Equiv.lean` does; Mathlib's
vector-bundle files take only the two topological-vector-space instances in this way. Every
vector bundle with a finite-dimensional model fibre has them: they are Tau Ceti's
`VectorBundle.isTopologicalAddGroup` and `VectorBundle.continuousSMul`, and Mathlib's
`FiberBundle.t2Space` and `VectorBundle.finiteDimensional`, for a caller whose fibres do not
carry them.

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], Chapter 4 (normal bundles).
-/

public section

noncomputable section

open Bundle Module TauCeti TauCeti.Bundle
open scoped Manifold ContDiff

namespace SymplecticGeometry.Bundle

variable {𝕜 EB HB B : Type*} [RCLike 𝕜]
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [FiniteDimensional 𝕜 EB]
  [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [IB.Boundaryless]
  [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module 𝕜 (V b)]
  [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

section Pointwise

variable {n : WithTop ℕ∞} [IsManifold IB n B] [ContMDiffVectorBundle n F V IB]

variable (IB F V) in
/-- The normal spaces of the zero section of `V` have the dimension of the model fibre `F`. -/
theorem finrank_normalSpace_zeroSectionSmoothEmbedding (hn : 1 ≤ n) (b : B) :
    finrank 𝕜 ((zeroSectionSmoothEmbedding (I := IB) (F := F) V hn).isImmersion.NormalSpace b
      (ENat.one_le_iff_ne_zero_withTop.1 hn)) = finrank 𝕜 F := by
  rw [Manifold.IsImmersion.finrank_normalSpace, TauCeti.finrank_tangentSpace,
    TauCeti.finrank_tangentSpace, finrank_prod]
  omega

/-- A tangent vector of the total space at `0_b` is tangent to the zero section exactly when its
vertical part vanishes. -/
theorem zeroSectionVerticalPart_eq_zero_iff_mem_tangentRange (hn : 1 ≤ n) (b : B)
    (w : TangentSpace (IB.prod 𝓘(𝕜, F)) (zeroSection F V b)) :
    zeroSectionVerticalPart IB F V b w = 0 ↔
      w ∈ (zeroSectionSmoothEmbedding (I := IB) (F := F) V hn).isImmersion.tangentRange b
        (ENat.one_le_iff_ne_zero_withTop.1 hn) := by
  rw [Manifold.IsImmersion.tangentRange_def, zeroSectionVerticalPart_eq_zero_iff,
    coe_zeroSectionSmoothEmbedding]

variable [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousSMul 𝕜 (V b)] [∀ b, T2Space (V b)]
  [∀ b, FiniteDimensional 𝕜 (V b)]

variable (IB F V) in
/-- **The normal bundle of the zero section is the bundle.** The continuous linear equivalence
from the normal space at `b` of the zero section
`Bundle.zeroSectionSmoothEmbedding (I := IB) (F := F) V hn`, Tau Ceti's
`Manifold.IsImmersion.NormalSpace`, onto the fibre `V b`. It sends the normal class of a tangent
vector at `0_b` to its vertical part `TauCeti.Bundle.zeroSectionVerticalPart IB F V b`; its
inverse sends `v` to the normal class of the velocity at `0` of `t ↦ t • v`
(`normalSpaceZeroSectionEquiv_symm_apply`). -/
def normalSpaceZeroSectionEquiv (hn : 1 ≤ n) (b : B) :
    (zeroSectionSmoothEmbedding (I := IB) (F := F) V hn).isImmersion.NormalSpace b
        (ENat.one_le_iff_ne_zero_withTop.1 hn) ≃L[𝕜] V b :=
  (zeroSectionSmoothEmbedding (I := IB) (F := F) V hn).isImmersion.normalSpaceEquivOfKer b
    (ENat.one_le_iff_ne_zero_withTop.1 hn)
    (zeroSectionVerticalPart IB F V b) (zeroSectionVerticalPart_eq_zero_iff_mem_tangentRange hn b)
    ((finrank_normalSpace_zeroSectionSmoothEmbedding IB F V hn b).trans
      (VectorBundle.finrank_eq 𝕜 F V b).symm)

/-- `normalSpaceZeroSectionEquiv` sends the normal class of a tangent vector `w` at `0_b` to the
vertical part of `w`. -/
@[simp]
theorem normalSpaceZeroSectionEquiv_normalClass (hn : 1 ≤ n) (b : B)
    (w : TangentSpace (IB.prod 𝓘(𝕜, F)) (zeroSection F V b)) :
    normalSpaceZeroSectionEquiv IB F V hn b
        ((zeroSectionSmoothEmbedding (I := IB) (F := F) V hn).isImmersion.normalClass b
          (ENat.one_le_iff_ne_zero_withTop.1 hn) w) =
      zeroSectionVerticalPart IB F V b w :=
  Manifold.IsImmersion.normalSpaceEquivOfKer_normalClass ..

/-- The inverse of `normalSpaceZeroSectionEquiv` sends `v` to the normal class of the vertical
vector `(0, v)` of the splitting `TauCeti.Bundle.zeroSectionTangentEquiv b`, the velocity at `0` of
the line `t ↦ t • v` in the fibre over `b`. -/
theorem normalSpaceZeroSectionEquiv_symm_apply (hn : 1 ≤ n) (b : B) (v : V b) :
    (normalSpaceZeroSectionEquiv IB F V hn b).symm v =
      (zeroSectionSmoothEmbedding (I := IB) (F := F) V hn).isImmersion.normalClass b
        (ENat.one_le_iff_ne_zero_withTop.1 hn)
        (mfderiv 𝓘(𝕜) (IB.prod 𝓘(𝕜, F)) (fun t : 𝕜 ↦ (⟨b, t • v⟩ : TotalSpace F V)) 0 (1 : 𝕜)) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, ← zeroSectionTangentEquiv_symm_inr,
    normalSpaceZeroSectionEquiv_normalClass, zeroSectionVerticalPart_zeroSectionTangentEquiv_symm]

end Pointwise

section Smooth

variable [IsManifold IB ∞ B] [ContMDiffVectorBundle ∞ F V IB]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P] [FiniteDimensional 𝕜 P]
  [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousSMul 𝕜 (V b)] [∀ b, T2Space (V b)]
  [∀ b, FiniteDimensional 𝕜 (V b)]

/-- The inverses of `normalSpaceZeroSectionEquiv` form a smooth map from the total space of `V` to
that of the normal bundle of the zero section, with Tau Ceti's bundle structure
`TauCeti.SmoothEmbedding.normalSpaceFiberBundle` of model fibre `P`. -/
theorem contMDiff_normalSpaceZeroSectionEquiv_symm (hn : 1 ≤ (∞ : WithTop ℕ∞))
    (hdim : finrank 𝕜 P = finrank 𝕜 (EB × F) - finrank 𝕜 EB) :
    letI := (zeroSectionSmoothEmbedding (I := IB) (F := F) V hn).normalSpaceFiberBundle
      ENat.coe_top_ne_zero hdim
    ContMDiff (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, P)) ∞
      (fun p : TotalSpace F V ↦
        TotalSpace.mk' P (E := fun b ↦
          (zeroSectionSmoothEmbedding (I := IB) (F := F) V hn).isImmersion.NormalSpace b
            ENat.coe_top_ne_zero)
          p.proj ((normalSpaceZeroSectionEquiv IB F V hn p.proj).symm p.snd)) := by
  let := (zeroSectionSmoothEmbedding (I := IB) (F := F) V hn).normalSpaceFiberBundle
    ENat.coe_top_ne_zero hdim
  -- The velocities of the lines `t ↦ t • v` form a smooth map into the pulled-back tangent bundle.
  have hv := contMDiff_mfderiv_smul_curve (Φ := id)
    (f := ⟨zeroSectionSmoothEmbedding (I := IB) (F := F) V hn,
      (zeroSectionSmoothEmbedding (I := IB) (F := F) V hn).contMDiff⟩)
    (fun _ ↦ contMDiffAt_id) (funext fun b ↦
      (congrFun (coe_zeroSectionSmoothEmbedding (I := IB) (F := F) V hn) b).symm)
  have hq := (zeroSectionSmoothEmbedding (I := IB) (F := F) V hn).contMDiff_normalQuotientMap
    ENat.coe_top_ne_zero (m := ∞) (by simp) hdim
  refine (hq.comp hv).congr fun p ↦ ?_
  rw [normalSpaceZeroSectionEquiv_symm_apply]
  simp only [Function.comp_apply, SmoothEmbedding.normalQuotientMap_apply, id_eq]

/-- The equivalences `normalSpaceZeroSectionEquiv` form a smooth map from the total space of the
normal bundle of the zero section, with Tau Ceti's bundle structure
`TauCeti.SmoothEmbedding.normalSpaceFiberBundle` of model fibre `P`, to that of `V`. -/
theorem contMDiff_normalSpaceZeroSectionEquiv (hn : 1 ≤ (∞ : WithTop ℕ∞))
    (hdim : finrank 𝕜 P = finrank 𝕜 (EB × F) - finrank 𝕜 EB) :
    letI := (zeroSectionSmoothEmbedding (I := IB) (F := F) V hn).normalSpaceFiberBundle
      ENat.coe_top_ne_zero hdim
    ContMDiff (IB.prod 𝓘(𝕜, P)) (IB.prod 𝓘(𝕜, F)) ∞
      (fun p : TotalSpace P (fun b ↦
          (zeroSectionSmoothEmbedding (I := IB) (F := F) V hn).isImmersion.NormalSpace b
            ENat.coe_top_ne_zero) ↦
        TotalSpace.mk' F (E := V) p.proj (normalSpaceZeroSectionEquiv IB F V hn p.proj p.snd)) := by
  let := (zeroSectionSmoothEmbedding (I := IB) (F := F) V hn).normalSpaceFiberBundle
    ENat.coe_top_ne_zero hdim
  let := (zeroSectionSmoothEmbedding (I := IB) (F := F) V hn).normalSpaceVectorBundle
    ENat.coe_top_ne_zero hdim
  simpa only [ContinuousLinearEquiv.symm_symm] using
    contMDiff_bundle_symm (fun b ↦ (normalSpaceZeroSectionEquiv IB F V hn b).symm)
      (contMDiff_normalSpaceZeroSectionEquiv_symm hn hdim)

variable (IB F V) in
/-- **The total space of the normal bundle of the zero section is that of the bundle.** The
smooth diffeomorphism, over the identity of `B`, from the total space of the normal bundle of the
zero section, with Tau Ceti's bundle structure `TauCeti.SmoothEmbedding.normalSpaceFiberBundle`
of model fibre `P`, onto the total space of `V`, given by `normalSpaceZeroSectionEquiv` on each
fibre. -/
def normalBundleZeroSectionDiffeomorph (hn : 1 ≤ (∞ : WithTop ℕ∞))
    (hdim : finrank 𝕜 P = finrank 𝕜 (EB × F) - finrank 𝕜 EB) :
    letI := (zeroSectionSmoothEmbedding (I := IB) (F := F) V hn).normalSpaceFiberBundle
      ENat.coe_top_ne_zero hdim
    TotalSpace P (fun b ↦
        (zeroSectionSmoothEmbedding (I := IB) (F := F) V hn).isImmersion.NormalSpace b
          ENat.coe_top_ne_zero) ≃ₘ⟮
      IB.prod 𝓘(𝕜, P), IB.prod 𝓘(𝕜, F)⟯ TotalSpace F V :=
  letI := (zeroSectionSmoothEmbedding (I := IB) (F := F) V hn).normalSpaceFiberBundle
    ENat.coe_top_ne_zero hdim
  letI := (zeroSectionSmoothEmbedding (I := IB) (F := F) V hn).normalSpaceVectorBundle
    ENat.coe_top_ne_zero hdim
  bundleDiffeomorph (normalSpaceZeroSectionEquiv IB F V hn)
    (contMDiff_normalSpaceZeroSectionEquiv hn hdim)

/-- `normalBundleZeroSectionDiffeomorph` applies `normalSpaceZeroSectionEquiv` on each fibre. -/
@[simp]
theorem normalBundleZeroSectionDiffeomorph_apply (hn : 1 ≤ (∞ : WithTop ℕ∞))
    (hdim : finrank 𝕜 P = finrank 𝕜 (EB × F) - finrank 𝕜 EB)
    (p : TotalSpace P (fun b ↦
      (zeroSectionSmoothEmbedding (I := IB) (F := F) V hn).isImmersion.NormalSpace b
        ENat.coe_top_ne_zero)) :
    letI := (zeroSectionSmoothEmbedding (I := IB) (F := F) V hn).normalSpaceFiberBundle
      ENat.coe_top_ne_zero hdim
    normalBundleZeroSectionDiffeomorph IB F V hn hdim p =
      ⟨p.proj, normalSpaceZeroSectionEquiv IB F V hn p.proj p.snd⟩ := by
  let := (zeroSectionSmoothEmbedding (I := IB) (F := F) V hn).normalSpaceFiberBundle
    ENat.coe_top_ne_zero hdim
  let := (zeroSectionSmoothEmbedding (I := IB) (F := F) V hn).normalSpaceVectorBundle
    ENat.coe_top_ne_zero hdim
  exact bundleDiffeomorph_apply _ _ p

/-- The inverse of `normalBundleZeroSectionDiffeomorph` applies the inverse of
`normalSpaceZeroSectionEquiv` on each fibre. -/
@[simp]
theorem normalBundleZeroSectionDiffeomorph_symm_apply (hn : 1 ≤ (∞ : WithTop ℕ∞))
    (hdim : finrank 𝕜 P = finrank 𝕜 (EB × F) - finrank 𝕜 EB) (p : TotalSpace F V) :
    letI := (zeroSectionSmoothEmbedding (I := IB) (F := F) V hn).normalSpaceFiberBundle
      ENat.coe_top_ne_zero hdim
    (normalBundleZeroSectionDiffeomorph IB F V hn hdim).symm p =
      ⟨p.proj, (normalSpaceZeroSectionEquiv IB F V hn p.proj).symm p.snd⟩ := by
  let := (zeroSectionSmoothEmbedding (I := IB) (F := F) V hn).normalSpaceFiberBundle
    ENat.coe_top_ne_zero hdim
  let := (zeroSectionSmoothEmbedding (I := IB) (F := F) V hn).normalSpaceVectorBundle
    ENat.coe_top_ne_zero hdim
  exact bundleDiffeomorph_symm_apply _ _ p

end Smooth

end SymplecticGeometry.Bundle

end
