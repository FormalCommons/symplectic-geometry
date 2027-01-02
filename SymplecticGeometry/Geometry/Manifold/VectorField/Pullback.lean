/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Opens
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorField.Pullback
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Flow.Covering
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.LocalDiffeomorph
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Pulling back vector fields along local diffeomorphisms

Mathlib's `VectorField.mpullback I J f V` is the vector field `x ↦ (df_x)⁻¹ (V (f x))`, which is
meaningful when the differential of `f` is invertible. This file gives its basic properties
when that differential is invertible at a point and when `f` is a local diffeomorphism, and
specializes them to the inclusion `Subtype.val : U → M` of an open subset, where the
pullback is the restriction of a vector field to `U`.

* `VectorField.mfderiv_apply_mpullback`: at a point where the differential of `f` is
  invertible, it sends the pulled-back field to `V (f x)`; that is, the pullback is
  `f`-related to `V` there. This covers maps that are not local diffeomorphisms, such as the
  inclusion of a regular sublevel at its boundary. Tau Ceti's
  `IsLocalDiffeomorphAt.mfderiv_mpullback_apply` is the case of a local diffeomorphism.
* `VectorField.mpullback_apply_eq_iff` and `VectorField.mpullback_apply_eq_zero_iff`: at such a
  point, the value of the pullback is the unique vector that the differential sends to `V (f x)`;
  in particular, the pullback vanishes at `x` exactly when `V` vanishes at `f x`.
* `VectorField.mvfderiv_comp_apply_mpullback`: by the chain rule, the derivative of `g ∘ f`
  along the pulled-back field is the derivative of `g` along `V`.
* `VectorField.mpullback_apply_eq_self_of_eventuallyEq_id`: a map that is the identity near `x`
  does not change the value of a field at `x`.
* `VectorField.mpullback_eventuallyEq_of_tendsto`: if `f` tends to `y` at `x`, fields that agree
  near `y` have pullbacks that agree near `x`.
* `VectorField.mpullback_comp_apply_of_left`, `VectorField.mpullback_comp_apply_of_right`,
  `VectorField.mpullback_comp_of_left` and `VectorField.mpullback_comp_of_right`: pulling back
  along `g ∘ f` is pulling back along `g` and then along `f`, at a point where `f` is
  differentiable and `dg` invertible or `g` differentiable and `df` invertible, and as fields
  where this holds everywhere. They are the case of the whole spaces of Mathlib's
  `VectorField.mpullbackWithin_comp_of_left` and `VectorField.mpullbackWithin_comp_of_right`.
  `IsLocalDiffeomorphAt.mpullback_comp_apply` is the same at a point where `f` is a local
  diffeomorphism, with no hypothesis on `g`, by Tau Ceti's chain rule
  `IsLocalDiffeomorphAt.mfderiv_comp`, which asks none.
* `IsLocalDiffeomorph.contMDiffOn_mpullback`: if `f` is a `C^n` local diffeomorphism and `V` is
  `C^m` on a set `t`, with `m + 1 ≤ n`, then the pullback is `C^m` on `f ⁻¹' t`;
  `IsLocalDiffeomorph.contMDiff_mpullback` is the case of the whole of `N`. At a single point,
  `IsLocalDiffeomorphAt.contMDiffAt_mpullback`: if `f` is a local diffeomorphism at `x` and `V`
  is `C^m` at `f x`, then the pullback is `C^m` at `x`.
* `PartialDiffeomorph.contMDiffOn_mpullback`: if `ψ` is a `C^n` partial diffeomorphism and `V`
  is `C^m` on a set `t`, with `m + 1 ≤ n`, then the pullback is `C^m` on `ψ.source ∩ ψ ⁻¹' t`.
* `Diffeomorph.contMDiff_family_mpullback`: a family of vector fields that is `C^m` in the
  parameter and the point stays so when it is pulled back along a `C^n` diffeomorphism `Φ`,
  with `m + 1 ≤ n`, since the pullback is the image of the field under the tangent map of `Φ⁻¹`.
  Tau Ceti's `Diffeomorph.contMDiff_mpullback_family` is the companion result for one vector
  field and a smooth family of diffeomorphisms.
* `Diffeomorph.contMDiff_family_mpullback_family`: the same along a family of diffeomorphisms
  `Φ p` that depends on the parameter, jointly `C^m` with jointly `C^n` inverses. Its proof
  adapts that of Tau Ceti's `Diffeomorph.contMDiff_mpullback_family` to a family of vector
  fields. Where Tau Ceti derives the smoothness of the inverses from
  `Diffeomorph.contMDiff_symm_family`, it is a hypothesis here, since that lemma asks for a
  parameter manifold without boundary, which `[0, 1]` is not.
* `VectorField.contMDiffAt_family_mpullback` and `VectorField.contMDiff_family_mpullback`: the
  same along a `C^n` map `f` that need not be a diffeomorphism, only have an invertible
  differential, at a point and everywhere; such a map is the inclusion of a regular sublevel,
  at its boundary. The family `X p` gives the vertical field `(p, y) ↦ (0, X p y)` on `P × N`,
  whose pull-back along `Prod.map id f` is the vertical field of the pulled-back family, and
  Mathlib's `ContMDiffAt.mpullback_vectorField_preimage` applies to it. The smoothness of the
  vertical field follows the proof of Tau Ceti's `TauCeti.contMDiffAt_verticalField`, which is
  stated over `ℝ`.
* `VectorField.mfderiv_subtypeVal_mpullback_subtypeVal` and
  `VectorField.contMDiff_mpullback_subtypeVal`: for an open subset `U`, the restriction of `V`
  to `U` is related to `V` by the inclusion, and is a `C^m` vector field on `U` when `V` is
  `C^m` on `U`.
* `VectorField.mpullback_subtypeVal_apply`: at a point of `U`, the restriction of `V` takes the
  value of `V`.
* `VectorField.mpullback_apply_eq_mpullback_of_subtypeVal_comp_eq`: if `Ψ : U → U'` is the
  restriction of `χ : M → N` to open sets, the pullbacks of two fields along `χ` and along `Ψ`
  agree at each point where the fields agree at its image.
* `VectorField.mpullback_subtypeVal_extendSectionByZero`: restricting to an open set `U` the
  extension by zero `TauCeti.extendSectionByZero` of a vector field on `U` gives back the field.
* `VectorField.isMIntegralCurveOn_mpullback_subtypeVal_iff`: a curve in `U` is an integral curve
  of the restriction of `V` exactly when, read in `M`, it is an integral curve of `V`.
* `VectorField.isMIntegralCurveOn_subtypeVal_comp_extendSectionByZero_iff` and
  `VectorField.isMIntegralCurve_subtypeVal_comp_extendSectionByZero_iff`: the same for a field
  `X` on `U` and its extension by zero.
* `VectorField.extendSectionByZero_eventuallyEq_of_eventuallyEq`: a field on `U` that agrees with
  a field `V` on `M` near a point of `U` has an extension by zero that agrees with `V` near that
  point.
* `VectorField.glue`: the vector field glued pointwise from fields on two manifolds along two
  maps, the image of each field under the differential of its map; `VectorField.glue_apply_of_mem`
  and `VectorField.glue_apply_of_notMem` give its values where the maps are injective, and
  `VectorField.mpullback_glue_apply_of_mem` and `VectorField.mpullback_glue_apply_of_notMem` its
  pull-backs along them where their differentials are also invertible. It is the
  counterpart for vector fields of the library's `TauCeti.RoughForm.glue` for forms.
  `VectorField.contMDiff_glue`: the glued field is `C^m` when the two fields are and the maps are
  local diffeomorphisms where the gluing uses them, as `TauCeti.RoughForm.isSmoothForm_glue` is
  for forms; at each point, its proof is Tau Ceti's `IsLocalDiffeomorphAt.contMDiffAt_of_related`.

The first item has the proof of Tau Ceti's `Diffeomorph.mfderiv_apply_mpullback` and
`TauCeti.IsLocalRiemannianIsometry.mfderiv_apply_mpullback`, which state it for a global
diffeomorphism and for a local Riemannian isometry, and `VectorField.mpullback_apply_eq_iff`
has the proof of Tau Ceti's `TauCeti.IsLocalRiemannianIsometry.mpullback_apply_eq_iff`.
`IsLocalDiffeomorph.contMDiffOn_mpullback`, `IsLocalDiffeomorph.contMDiff_mpullback` and
`IsLocalDiffeomorphAt.contMDiffAt_mpullback` follow Mathlib's
`ContMDiffOn.mpullback_vectorField_preimage`, `ContMDiff.mpullback_vectorField` and
`ContMDiffAt.mpullback_vectorField_preimage`, and `PartialDiffeomorph.contMDiffOn_mpullback`
follows `ContMDiffWithinAt.mpullback_vectorField_preimage`, with the invertibility of the
differential given by `IsLocalDiffeomorph.isInvertible_mfderiv` and
`IsLocalDiffeomorphAt.isInvertible_mfderiv`. The last is Mathlib's
`IsMIntegralCurveOn.map_of_mfderiv_eq` in one direction and Tau Ceti's
`IsMIntegralCurveOn.of_comp` in the other.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Springer, 2013, Chapter 8.
-/

public section

open Set TopologicalSpace Filter
open scoped Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  {f : M → N} {m n : ℕ∞ω}

namespace VectorField

/-- At a point `x` where the differential of `f` is invertible, the differential of `f` sends the
pullback of a vector field `V` to the value of `V` at `f x`; that is, the pullback is `f`-related
to `V` at `x`. -/
theorem mfderiv_apply_mpullback {x : M} (hf : (mfderiv I J f x).IsInvertible)
    (V : Π y : N, TangentSpace J y) :
    mfderiv I J f x (VectorField.mpullback I J f V x) = V (f x) :=
  hf.self_apply_inverse _

/-- At a point `x` where the differential of `f` is invertible, the pullback of a vector field `V`
takes the value `v` at `x` exactly when the differential of `f` sends `v` to `V (f x)`. -/
theorem mpullback_apply_eq_iff {x : M} (hf : (mfderiv I J f x).IsInvertible)
    (V : Π y : N, TangentSpace J y) (v : TangentSpace I x) :
    VectorField.mpullback I J f V x = v ↔ mfderiv I J f x v = V (f x) := by
  rw [← mfderiv_apply_mpullback hf V, hf.injective.eq_iff, eq_comm]

/-- At a point `x` where the differential of `f` is invertible, the pullback of a vector field `V`
vanishes at `x` exactly when `V` vanishes at `f x`. -/
theorem mpullback_apply_eq_zero_iff {x : M} (hf : (mfderiv I J f x).IsInvertible)
    (V : Π y : N, TangentSpace J y) :
    VectorField.mpullback I J f V x = 0 ↔ V (f x) = 0 := by
  rw [mpullback_apply_eq_iff hf, map_zero, eq_comm]

/-- **Chain rule along a pulled-back field.** If the differential of `f` at `x` is invertible
and `g` is differentiable at `f x`, then the derivative of `g ∘ f` at `x` along the
pullback of a vector field `V` is the derivative of `g` at `f x` along `V (f x)`. -/
theorem mvfderiv_comp_apply_mpullback {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {g : N → F} {x : M} (hg : MDifferentiableAt J 𝓘(𝕜, F) g (f x))
    (hf : (mfderiv I J f x).IsInvertible) (V : Π y : N, TangentSpace J y) :
    mvfderiv I (g ∘ f) x (VectorField.mpullback I J f V x) = mvfderiv J g (f x) (V (f x)) := by
  rw [mvfderiv_comp_apply x hg (mdifferentiableAt_of_isInvertible_mfderiv hf),
    mfderiv_apply_mpullback hf]

/-- A map that is the identity near `x` pulls a vector field `V` back to a field with the same value
as `V` at `x`. -/
theorem mpullback_apply_eq_self_of_eventuallyEq_id {f : M → M} {x : M} (h : f =ᶠ[𝓝 x] id)
    (V : Π y : M, TangentSpace I y) : VectorField.mpullback I I f V x = V x := by
  have hd : mfderiv I I f x = tangentSpaceCast I x (f x) := by
    rw [h.mfderiv_eq, mfderiv_id, ContinuousLinearMap.comp_id, id_eq]
  rw [VectorField.mpullback_apply, hd, ContinuousLinearMap.inverse_equiv]
  -- The inverse of `tangentSpaceCast I x (f x)` is `tangentSpaceCast I (f x) x`; both are the
  -- identity of the model space, and `f x = x`.
  exact congrArg (fun y ↦ tangentSpaceCast I y x (V y)) h.eq_of_nhds

/-- If `f` tends to `y` at `x`, then vector fields that agree near `y` have pullbacks along `f`
that agree near `x`. -/
theorem mpullback_eventuallyEq_of_tendsto {x : M} {y : N} {V W : Π z : N, TangentSpace J z}
    (hf : Tendsto f (𝓝 x) (𝓝 y)) (h : V =ᶠ[𝓝 y] W) :
    VectorField.mpullback I J f V =ᶠ[𝓝 x] VectorField.mpullback I J f W := by
  filter_upwards [hf h.eventually_nhds] with z hz
  rw [VectorField.mpullback_apply, VectorField.mpullback_apply, hz.self_of_nhds]

section Comp

variable {E'' H'' P : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [TopologicalSpace H'']
  {K : ModelWithCorners 𝕜 E'' H''} [TopologicalSpace P] [ChartedSpace H'' P] {g : N → P}

/-- **Pulling back along a composite, at a point.** If `f` is differentiable at `x` and the
differential of `g` at `f x` is invertible, then pulling a vector field `V` back along `g ∘ f`
gives at `x` the value of its pullback along `g`, pulled back along `f`. -/
theorem mpullback_comp_apply_of_left {x : M} (hf : MDifferentiableAt I J f x)
    (hg : (mfderiv J K g (f x)).IsInvertible) (V : Π z : P, TangentSpace K z) :
    VectorField.mpullback I K (g ∘ f) V x =
      VectorField.mpullback I J f (VectorField.mpullback J K g V) x := by
  simpa only [VectorField.mpullbackWithin_univ] using
    VectorField.mpullbackWithin_comp_of_left (V := V) (t := univ) hf.mdifferentiableWithinAt
      (mapsTo_univ _ _) (uniqueMDiffWithinAt_univ I) (by rwa [mfderivWithin_univ])

/-- **Pulling back along a composite, at a point.** If `g` is differentiable at `f x` and the
differential of `f` at `x` is invertible, then pulling a vector field `V` back along `g ∘ f`
gives at `x` the value of its pullback along `g`, pulled back along `f`. -/
theorem mpullback_comp_apply_of_right {x : M} (hg : MDifferentiableAt J K g (f x))
    (hf : (mfderiv I J f x).IsInvertible) (V : Π z : P, TangentSpace K z) :
    VectorField.mpullback I K (g ∘ f) V x =
      VectorField.mpullback I J f (VectorField.mpullback J K g V) x := by
  simpa only [VectorField.mpullbackWithin_univ] using
    VectorField.mpullbackWithin_comp_of_right (V := V) (t := univ) hg.mdifferentiableWithinAt
      (mapsTo_univ _ _) (uniqueMDiffWithinAt_univ I) (by rwa [mfderivWithin_univ])

/-- **Pulling back along a composite.** If `f` is differentiable and the differential of `g` is
invertible at every point, then pulling a vector field back along `g ∘ f` is pulling it back
along `g` and then along `f`. -/
theorem mpullback_comp_of_left (hf : MDifferentiable I J f)
    (hg : ∀ y, (mfderiv J K g y).IsInvertible) (V : Π z : P, TangentSpace K z) :
    VectorField.mpullback I K (g ∘ f) V =
      VectorField.mpullback I J f (VectorField.mpullback J K g V) :=
  funext fun x ↦ mpullback_comp_apply_of_left (hf x) (hg (f x)) V

/-- **Pulling back along a composite.** If `g` is differentiable and the differential of `f` is
invertible at every point, then pulling a vector field back along `g ∘ f` is pulling it back
along `g` and then along `f`. -/
theorem mpullback_comp_of_right (hg : MDifferentiable J K g)
    (hf : ∀ x, (mfderiv I J f x).IsInvertible) (V : Π z : P, TangentSpace K z) :
    VectorField.mpullback I K (g ∘ f) V =
      VectorField.mpullback I J f (VectorField.mpullback J K g V) :=
  funext fun x ↦ mpullback_comp_apply_of_right (hg (f x)) (hf x) V

end Comp

end VectorField

/-- **Pulling back along a composite with a local diffeomorphism, at a point.** If `f` is a `C^n`
local diffeomorphism at `x`, `n ≠ 0`, then for every map `g`, differentiable or not, pulling a
vector field `V` back along `g ∘ f` gives at `x` the value of its pullback along `g`, pulled back
along `f`. -/
theorem IsLocalDiffeomorphAt.mpullback_comp_apply {E'' H'' P : Type*} [NormedAddCommGroup E'']
    [NormedSpace 𝕜 E''] [TopologicalSpace H''] {K : ModelWithCorners 𝕜 E'' H''}
    [TopologicalSpace P] [ChartedSpace H'' P] {x : M} (hf : IsLocalDiffeomorphAt I J n f x)
    (hn : n ≠ 0) (g : N → P) (V : Π z : P, TangentSpace K z) :
    VectorField.mpullback I K (g ∘ f) V x =
      VectorField.mpullback I J f (VectorField.mpullback J K g V) x := by
  rw [VectorField.mpullback_apply, VectorField.mpullback_apply, VectorField.mpullback_apply,
    hf.mfderiv_comp hn, (hf.isInvertible_mfderiv hn).inverse_comp_apply_of_right,
    Function.comp_apply]

/-- The pullback of a vector field that is `C^m` on a set `t` along a `C^n` local diffeomorphism
`f`, with `m + 1 ≤ n`, is `C^m` on `f ⁻¹' t`. -/
theorem IsLocalDiffeomorph.contMDiffOn_mpullback [CompleteSpace E] [IsManifold I 1 M]
    [IsManifold J 1 N] (hf : IsLocalDiffeomorph I J n f) {V : Π y : N, TangentSpace J y}
    {t : Set N} (hV : ContMDiffOn J J.tangent m (T% V) t) (hmn : m + 1 ≤ n) :
    ContMDiffOn I I.tangent m (T% (VectorField.mpullback I J f V)) (f ⁻¹' t) :=
  hV.mpullback_vectorField_preimage hf.contMDiff
    (fun x _ ↦ hf.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hmn) x) hmn

/-- The pullback of a `C^m` vector field along a `C^n` local diffeomorphism `f`, with
`m + 1 ≤ n`, is `C^m`. -/
theorem IsLocalDiffeomorph.contMDiff_mpullback [CompleteSpace E] [IsManifold I 1 M]
    [IsManifold J 1 N] (hf : IsLocalDiffeomorph I J n f) {V : Π y : N, TangentSpace J y}
    (hV : ContMDiff J J.tangent m (T% V)) (hmn : m + 1 ≤ n) :
    ContMDiff I I.tangent m (T% (VectorField.mpullback I J f V)) :=
  hV.mpullback_vectorField hf.contMDiff
    (hf.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hmn)) hmn

/-- The pullback of a vector field `V` that is `C^m` at `f x`, along a map `f` that is a `C^n`
local diffeomorphism at `x`, with `m + 1 ≤ n`, is `C^m` at `x`. -/
theorem IsLocalDiffeomorphAt.contMDiffAt_mpullback [CompleteSpace E] [IsManifold I 1 M]
    [IsManifold J 1 N] {x : M} (hf : IsLocalDiffeomorphAt I J n f x)
    {V : Π y : N, TangentSpace J y} (hV : ContMDiffAt J J.tangent m (T% V) (f x))
    (hmn : m + 1 ≤ n) :
    ContMDiffAt I I.tangent m (T% (VectorField.mpullback I J f V)) x :=
  hV.mpullback_vectorField_preimage hf.contMDiffAt
    (hf.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hmn)) hmn

/-- The pullback of a vector field that is `C^m` on a set `t` along a partial diffeomorphism `ψ`
of class `C^n`, with `m + 1 ≤ n`, is `C^m` on the points of the source of `ψ` that `ψ` sends
into `t`. -/
theorem PartialDiffeomorph.contMDiffOn_mpullback [CompleteSpace E] [IsManifold I 1 M]
    [IsManifold J 1 N] (ψ : PartialDiffeomorph I J M N n) {V : Π y : N, TangentSpace J y}
    {t : Set N} (hV : ContMDiffOn J J.tangent m (T% V) t) (hmn : m + 1 ≤ n) :
    ContMDiffOn I I.tangent m (T% (VectorField.mpullback I J ψ V)) (ψ.source ∩ ψ ⁻¹' t) :=
  fun x hx ↦
    have hf := ψ.isLocalDiffeomorphAt I J n hx.1
    ((hV _ hx.2).mpullback_vectorField_preimage hf.contMDiffAt
      (hf.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hmn)) hmn).mono
      Set.inter_subset_right

/-- **A smooth family of vector fields pulls back to a smooth family.** If `X p` is a family of
vector fields on `N`, indexed by `p : P`, that is jointly `C^m` in the parameter and the point,
and `Φ : M → N` is a `C^n` diffeomorphism with `m + 1 ≤ n`, then the family of pullbacks
`Φ^* (X p)` on `M` is jointly `C^m`. -/
theorem Diffeomorph.contMDiff_family_mpullback [IsManifold I 1 M] [IsManifold J 1 N]
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP] [TopologicalSpace HP]
    {IP : ModelWithCorners 𝕜 EP HP} [TopologicalSpace P] [ChartedSpace HP P]
    (Φ : M ≃ₘ^n⟮I, J⟯ N) {X : P → Π y : N, TangentSpace J y}
    (h : ContMDiff (IP.prod J) J.tangent m
      fun p : P × N ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle J N)) (hmn : m + 1 ≤ n) :
    ContMDiff (IP.prod I) I.tangent m fun p : P × M ↦
      (⟨p.2, VectorField.mpullback I J Φ (X p.1) p.2⟩ : TangentBundle I M) := by
  have hn : n ≠ 0 := ne_bot_of_le_ne_bot (by simp) hmn
  have hΦ : ContMDiff (IP.prod I) (IP.prod J) m fun p : P × M ↦ (p.1, Φ p.2) :=
    contMDiff_fst.prodMk ((Φ.contMDiff.of_le (le_self_add.trans hmn)).comp contMDiff_snd)
  -- The pulled-back field is the image of `X p` under the tangent map of `Φ⁻¹`.
  have hfield : (fun p : P × M ↦
      (⟨p.2, VectorField.mpullback I J Φ (X p.1) p.2⟩ : TangentBundle I M)) =
      tangentMap J I Φ.symm ∘ fun p : P × M ↦ (⟨Φ p.2, X p.1 (Φ p.2)⟩ : TangentBundle J N) :=
    funext fun p ↦ by
      rw [Function.comp_apply, Φ.tangentMap_symm_mk hn, VectorField.mpullback_apply]
  rw [hfield]
  exact (Φ.symm.contMDiff.contMDiff_tangentMap hmn).comp (h.comp hΦ)

/-- **A smooth family of vector fields pulls back to a smooth family along a smooth family of
diffeomorphisms.** Let `Φ p : M → N` be `C^n` diffeomorphisms, indexed by `p : P`, such that
`(p, x) ↦ Φ p x` is jointly `C^m` and the inverses `(p, y) ↦ (Φ p)⁻¹ y` are jointly `C^n`, with
`m + 1 ≤ n`. If the family of vector fields `X p` on `N` is jointly `C^m` in the parameter and
the point, then so is the family of pullbacks `(Φ p)^* (X p)` on `M`, since the pullback at `x`
is the image of `X p (Φ p x)` under the tangent map of `(Φ p)⁻¹`. -/
theorem Diffeomorph.contMDiff_family_mpullback_family [IsManifold I 1 M] [IsManifold J 1 N]
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP] [TopologicalSpace HP]
    {IP : ModelWithCorners 𝕜 EP HP} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP n P]
    (Φ : P → M ≃ₘ^n⟮I, J⟯ N) (hΦ : ContMDiff (IP.prod I) J m fun p : P × M ↦ Φ p.1 p.2)
    (hΦsymm : ContMDiff (IP.prod J) I n fun p : P × N ↦ (Φ p.1).symm p.2)
    {X : P → Π y : N, TangentSpace J y}
    (h : ContMDiff (IP.prod J) J.tangent m
      fun p : P × N ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle J N)) (hmn : m + 1 ≤ n) :
    ContMDiff (IP.prod I) I.tangent m fun p : P × M ↦
      (⟨p.2, VectorField.mpullback I J (Φ p.1) (X p.1) p.2⟩ : TangentBundle I M) := by
  have hn : n ≠ 0 := ne_bot_of_le_ne_bot (by simp) hmn
  refine ((ContMDiff.contMDiff_tangentMap_family (f := fun p ↦ (Φ p).symm) hΦsymm hmn).comp
    (contMDiff_fst.prodMk (h.comp (contMDiff_fst.prodMk hΦ)))).congr fun p ↦ ?_
  dsimp only [Function.comp_apply]
  rw [(Φ p.1).tangentMap_symm_mk hn, VectorField.mpullback_apply]

/-- **A smooth family of vector fields pulls back to a smooth family, at a point.** Let `X p` be a
family of vector fields on `N`, indexed by `p : P`, that is jointly `C^m` in the parameter and the
point at `(z.1, f z.2)`, and let `f : M → N` be `C^n` at `z.2` with invertible differential
there, with `m + 1 ≤ n`. Then the family of pullbacks `f^* (X p)` on `M` is jointly `C^m` at `z`.
The map `f` need not be a local diffeomorphism. -/
theorem VectorField.contMDiffAt_family_mpullback [CompleteSpace E] [IsManifold I 1 M]
    [IsManifold J 1 N]
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP] [CompleteSpace EP]
    [TopologicalSpace HP] {IP : ModelWithCorners 𝕜 EP HP} [TopologicalSpace P]
    [ChartedSpace HP P] [IsManifold IP 1 P] {X : P → Π y : N, TangentSpace J y} {z : P × M}
    (h : ContMDiffAt (IP.prod J) J.tangent m
      (fun p : P × N ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle J N)) (z.1, f z.2))
    (hf : ContMDiffAt I J n f z.2) (hf' : (mfderiv I J f z.2).IsInvertible) (hmn : m + 1 ≤ n) :
    ContMDiffAt (IP.prod I) I.tangent m (fun p : P × M ↦
      (⟨p.2, VectorField.mpullback I J f (X p.1) p.2⟩ : TangentBundle I M)) z := by
  -- The vertical field `(p, y) ↦ (0, X p y)` on `P × N`.
  set Y : Π q : P × N, TangentSpace (IP.prod J) q := fun q ↦ ((0 : EP), X q.1 q.2)
  have hYs : ContMDiffAt (IP.prod J) (IP.prod J).tangent m
      (fun q : P × N ↦ (⟨q, Y q⟩ : TangentBundle (IP.prod J) (P × N))) (Prod.map id f z) := by
    -- It is the zero section of `TP` paired with the family, read through
    -- `equivTangentBundleProd`, whose inverse only repackages the pair.
    have e : (fun q : P × N ↦ (⟨q, Y q⟩ : TangentBundle (IP.prod J) (P × N))) =
        (equivTangentBundleProd IP P J N).symm ∘
          fun q ↦ (Bundle.zeroSection EP (TangentSpace IP) q.1, ⟨q.2, X q.1 q.2⟩) :=
      funext fun _ ↦ rfl
    rw [e]
    exact contMDiff_equivTangentBundleProd_symm.contMDiffAt.comp _
      ((((Bundle.contMDiff_zeroSection 𝕜 (TangentSpace IP (M := P))).comp
        contMDiff_fst).contMDiffAt).prodMk h)
  have hΨ : ContMDiffAt (IP.prod I) (IP.prod J) n (Prod.map id f) z :=
    contMDiffAt_fst.prodMk (hf.comp z contMDiffAt_snd)
  have hinv (q : P × M) (hq : (mfderiv I J f q.2).IsInvertible) :
      (mfderiv (IP.prod I) (IP.prod J) (Prod.map id f) q).IsInvertible :=
    TauCeti.Manifold.isInvertible_mfderiv_prodMap
      (by rw [mfderiv_id]; exact ContinuousLinearMap.isInvertible_id) hq
  have key := contMDiff_snd.contMDiffAt.comp _ (contMDiff_equivTangentBundleProd.contMDiffAt.comp _
    (hYs.mpullback_vectorField_preimage hΨ (hinv z hf') hmn))
  -- Where `f` is differentiable, the pull-back of `Y` along `Prod.map id f` is the vertical field
  -- of the pulled-back family.
  have hval : ∀ q : P × M, MDifferentiableAt I J f q.2 →
      VectorField.mpullback (IP.prod I) (IP.prod J) (Prod.map id f) Y q =
        ((0 : EP), VectorField.mpullback I J f (X q.1) q.2) := by
    intro q hq
    have hΨq : mfderiv (IP.prod I) (IP.prod J) (Prod.map id f) q =
        (mfderiv IP IP id q.1).prodMap (mfderiv I J f q.2) :=
      mfderiv_prodMap mdifferentiableAt_id hq
    by_cases hq' : (mfderiv I J f q.2).IsInvertible
    · refine (VectorField.mpullback_apply_eq_iff (hinv q hq') Y _).2 ?_
      rw [hΨq]
      exact Prod.ext (map_zero (mfderiv IP IP id q.1)) (VectorField.mfderiv_apply_mpullback hq' _)
    · have h0 : ¬ (mfderiv (IP.prod I) (IP.prod J) (Prod.map id f) q).IsInvertible := fun h ↦ by
        rw [hΨq] at h
        exact hq' (ContinuousLinearMap.isInvertible_prodMap_iff.1 h).2
      simp only [VectorField.mpullback_apply, ContinuousLinearMap.inverse_of_not_isInvertible h0,
        ContinuousLinearMap.inverse_of_not_isInvertible hq']
      exact Prod.mk_zero_zero.symm
  have hev : ∀ᶠ q in 𝓝 z, MDifferentiableAt I J f q.2 := by
    have h1 : ContMDiffAt I J 1 f z.2 := hf.of_le (by
      simpa using (le_add_self : (1 : ℕ∞ω) ≤ m + 1).trans hmn)
    exact (continuousAt_snd.eventually ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 h1)).mono
      fun q hq ↦ hq.mdifferentiableAt one_ne_zero
  refine key.congr_of_eventuallyEq (hev.mono fun q hq ↦ ?_)
  simp [hval q hq]

/-- **A smooth family of vector fields pulls back to a smooth family.** If `X p` is a family of
vector fields on `N`, indexed by `p : P`, that is jointly `C^m` in the parameter and the point,
and `f : M → N` is a `C^n` map whose differential is invertible at every point, with
`m + 1 ≤ n`, then the family of pullbacks `f^* (X p)` on `M` is jointly `C^m`. The map `f` need
not be a diffeomorphism, as the inclusion of a regular sublevel shows. -/
theorem VectorField.contMDiff_family_mpullback [CompleteSpace E] [IsManifold I 1 M]
    [IsManifold J 1 N]
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP] [CompleteSpace EP]
    [TopologicalSpace HP] {IP : ModelWithCorners 𝕜 EP HP} [TopologicalSpace P]
    [ChartedSpace HP P] [IsManifold IP 1 P] {X : P → Π y : N, TangentSpace J y}
    (h : ContMDiff (IP.prod J) J.tangent m
      fun p : P × N ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle J N))
    (hf : ContMDiff I J n f) (hf' : ∀ x, (mfderiv I J f x).IsInvertible) (hmn : m + 1 ≤ n) :
    ContMDiff (IP.prod I) I.tangent m fun p : P × M ↦
      (⟨p.2, VectorField.mpullback I J f (X p.1) p.2⟩ : TangentBundle I M) :=
  fun _ ↦ VectorField.contMDiffAt_family_mpullback (h _) (hf _) (hf' _) hmn

namespace VectorField

/-- The restriction `VectorField.mpullback I I Subtype.val V` of a vector field `V` to an open
set `U` is related to `V` by the inclusion of `U`. -/
theorem mfderiv_subtypeVal_mpullback_subtypeVal {U : Opens M} (V : Π x : M, TangentSpace I x)
    (x : U) :
    mfderiv I I (Subtype.val : U → M) x (VectorField.mpullback I I Subtype.val V x) = V x :=
  (TauCeti.isLocalDiffeomorph_subtype_val (n := 1) x).mfderiv_mpullback_apply one_ne_zero V

/-- At a point `x` of an open set `U`, the restriction `VectorField.mpullback I I Subtype.val V`
of a vector field `V` to `U` takes the value `V x`, the tangent spaces of `U` and of `M` at `x`
being the same model space. -/
theorem mpullback_subtypeVal_apply {U : Opens M} (V : Π x : M, TangentSpace I x) (x : U) :
    VectorField.mpullback I I (Subtype.val : U → M) V x = V x := by
  have h := mfderiv_subtypeVal_mpullback_subtypeVal V x
  rwa [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at h

/-- Let `Ψ : U → U'` be the restriction of a map `χ : M → N` to open sets `U` of `M` and `U'` of
`N`, and let `V` and `W` be vector fields on `N` and on `U'` that take the same value at `Ψ y`.
Then the pullbacks of `V` along `χ` and of `W` along `Ψ` take the same value at `y`. -/
theorem mpullback_apply_eq_mpullback_of_subtypeVal_comp_eq {U : Opens M} {U' : Opens N}
    {Ψ : U → U'} {χ : M → N} (h : Subtype.val ∘ Ψ = χ ∘ Subtype.val) {y : U}
    {V : Π x : N, TangentSpace J x} {W : Π x : U', TangentSpace J x}
    (hVW : V (Ψ y) = W (Ψ y)) :
    VectorField.mpullback I J χ V y = VectorField.mpullback I J Ψ W y := by
  -- The differentials of `χ` and `Ψ` at `y` agree, the tangent spaces of `U` and `M` at `y`
  -- being the same model space, and so do those of `U'` and `N` at `Ψ y`.
  have hd : mfderiv I J χ y = mfderiv I J Ψ y := ContinuousLinearMap.ext fun v ↦
    (TauCeti.Manifold.mfderiv_apply_of_subtype_val_comp_eq h v).symm
  simp only [VectorField.mpullback, hd]
  exact congrArg (mfderiv I J Ψ y).inverse ((congrArg V (congr_fun h y)).symm.trans hVW)

/-- On an open set `U`, the restriction `VectorField.mpullback I I Subtype.val V` of a vector field
`V` that is `C^m` on `U` is a `C^m` vector field on `U`. -/
theorem contMDiff_mpullback_subtypeVal [CompleteSpace E] [IsManifold I 1 M] {U : Opens M}
    {V : Π x : M, TangentSpace I x} (hV : ContMDiffOn I I.tangent m (T% V) U) :
    ContMDiff I I.tangent m (T% (VectorField.mpullback I I (Subtype.val : U → M) V)) := by
  have := (TauCeti.isLocalDiffeomorph_subtype_val (I := I) (n := ω) (U := U)).contMDiffOn_mpullback
    hV le_top
  rwa [show (Subtype.val : U → M) ⁻¹' U = univ from eq_univ_of_forall fun y ↦ y.property,
    contMDiffOn_univ] at this

/-- At a point `x` of an open set `U`, the extension by zero of a vector field `X` on `U` takes
the value `X ⟨x, hx⟩`. This is Tau Ceti's `TauCeti.extendSectionByZero_of_mem` at the type of a
field on `U`, whose fibres are the tangent spaces of `U`: they agree with the fibres of
`TangentSpace I` on `M` only after unfolding `TangentSpace`, so Tau Ceti's lemma does not rewrite
there. -/
theorem extendSectionByZero_tangentSpace_of_mem {U : Opens M} (X : Π x : U, TangentSpace I x)
    {x : M} (hx : x ∈ U) :
    TauCeti.extendSectionByZero (V := TangentSpace I) X x = X ⟨x, hx⟩ :=
  TauCeti.extendSectionByZero_of_mem _ hx

/-- Restricting to `U` the extension by zero of a vector field on an open set `U` gives back the
field. -/
@[simp]
theorem mpullback_subtypeVal_extendSectionByZero {U : Opens M}
    (X : Π x : U, TangentSpace I x) :
    VectorField.mpullback I I (Subtype.val : U → M)
      (TauCeti.extendSectionByZero (V := TangentSpace I) X) = X := by
  funext x
  rw [mpullback_subtypeVal_apply, extendSectionByZero_tangentSpace_of_mem X x.property]

/-- If a vector field `X` on an open set `U` agrees near a point `z` of `U` with a vector field
`V` on `M`, then the extension by zero of `X` agrees with `V` near `z` in `M`. -/
theorem extendSectionByZero_eventuallyEq_of_eventuallyEq {U : Opens M}
    {X : Π x : U, TangentSpace I x} {V : Π x : M, TangentSpace I x} {z : U}
    (h : X =ᶠ[𝓝 z] fun y ↦ (V y : TangentSpace I y)) :
    TauCeti.extendSectionByZero (V := TangentSpace I) X =ᶠ[𝓝 (z : M)] V := by
  filter_upwards [U.isOpen.isOpenMap_subtypeVal.image_mem_nhds h]
  rintro _ ⟨w, hw, rfl⟩
  exact (extendSectionByZero_tangentSpace_of_mem X w.property).trans hw

end VectorField

section Glue

variable {E'' H'' M'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [TopologicalSpace H'']
  {I'' : ModelWithCorners 𝕜 E'' H''} [TopologicalSpace M''] [ChartedSpace H'' M'']
  {f₁ : M → M''} {s₁ : Set M} {f₂ : N → M''} {X₁ : Π x : M, TangentSpace I x}
  {X₂ : Π y : N, TangentSpace J y} {x : M} {y : N}

namespace VectorField

open Classical in
variable (I'') in
/-- The vector field on `M''` glued pointwise from a vector field `X₁` on `M` and a vector field
`X₂` on `N` along `f₁ : M → M''` and `f₂ : N → M''`: at a point `f₁ x` with `x ∈ s₁` it is the
image of `X₁ x` under the differential of `f₁`, at the other points `f₂ y` the image of `X₂ y`
under the differential of `f₂`, and `0` off both images. It is meant for `f₁` injective on `s₁`
and `f₂` injective (`glue_apply_of_mem`, `glue_apply_of_notMem`). This is the counterpart for
vector fields of `TauCeti.RoughForm.glue`. -/
noncomputable def glue (f₁ : M → M'') (s₁ : Set M) (f₂ : N → M'')
    (X₁ : Π x : M, TangentSpace I x) (X₂ : Π y : N, TangentSpace J y) :
    Π z : M'', TangentSpace I'' z := fun z ↦
  if hz : ∃ x ∈ s₁, f₁ x = z then
    tangentSpaceCast I'' (f₁ hz.choose) z (mfderiv I I'' f₁ hz.choose (X₁ hz.choose))
  else if hz' : ∃ y, f₂ y = z then
    tangentSpaceCast I'' (f₂ hz'.choose) z (mfderiv J I'' f₂ hz'.choose (X₂ hz'.choose))
  else 0

open Classical in
variable (I'') in
theorem glue_def (f₁ : M → M'') (s₁ : Set M) (f₂ : N → M'')
    (X₁ : Π x : M, TangentSpace I x) (X₂ : Π y : N, TangentSpace J y) (z : M'') :
    glue I'' f₁ s₁ f₂ X₁ X₂ z =
      if hz : ∃ x ∈ s₁, f₁ x = z then
        tangentSpaceCast I'' (f₁ hz.choose) z (mfderiv I I'' f₁ hz.choose (X₁ hz.choose))
      else if hz' : ∃ y, f₂ y = z then
        tangentSpaceCast I'' (f₂ hz'.choose) z (mfderiv J I'' f₂ hz'.choose (X₂ hz'.choose))
      else 0 :=
  (rfl)

/-- At `f₁ x` with `x ∈ s₁`, where `f₁` is injective on `s₁`, the glued field is the image of
`X₁ x` under the differential of `f₁`. -/
theorem glue_apply_of_mem (hf₁ : InjOn f₁ s₁) (hx : x ∈ s₁) :
    glue I'' f₁ s₁ f₂ X₁ X₂ (f₁ x) = mfderiv I I'' f₁ x (X₁ x) := by
  have hz : ∃ x' ∈ s₁, f₁ x' = f₁ x := ⟨x, hx, rfl⟩
  rw [glue_def, dite_eq_left hz, hf₁ hz.choose_spec.1 hx hz.choose_spec.2,
    TauCeti.tangentSpaceCast_self]

/-- At `f₂ y` off `f₁ '' s₁`, where `f₂` is injective, the glued field is the image of `X₂ y`
under the differential of `f₂`. -/
theorem glue_apply_of_notMem (hf₂ : Function.Injective f₂) (hy : f₂ y ∉ f₁ '' s₁) :
    glue I'' f₁ s₁ f₂ X₁ X₂ (f₂ y) = mfderiv J I'' f₂ y (X₂ y) := by
  have hz : ¬∃ x ∈ s₁, f₁ x = f₂ y := fun ⟨x, hx, hxy⟩ ↦ hy ⟨x, hx, hxy⟩
  have hz' : ∃ y', f₂ y' = f₂ y := ⟨y, rfl⟩
  rw [glue_def, dite_eq_right hz, dite_eq_left hz', hf₂ hz'.choose_spec,
    TauCeti.tangentSpaceCast_self]

/-- If `f₁` is injective on `s₁` and its differential at `x ∈ s₁` is invertible, the glued field
pulls back along `f₁` to `X₁` at `x`. -/
theorem mpullback_glue_apply_of_mem (hf₁ : InjOn f₁ s₁) (hx : x ∈ s₁)
    (hd : (mfderiv I I'' f₁ x).IsInvertible) :
    mpullback I I'' f₁ (glue I'' f₁ s₁ f₂ X₁ X₂) x = X₁ x :=
  (mpullback_apply_eq_iff hd _ _).2 (glue_apply_of_mem hf₁ hx).symm

/-- If `f₂` is injective, `f₂ y` is off `f₁ '' s₁` and the differential of `f₂` at `y` is
invertible, the glued field pulls back along `f₂` to `X₂` at `y`. -/
theorem mpullback_glue_apply_of_notMem (hf₂ : Function.Injective f₂) (hy : f₂ y ∉ f₁ '' s₁)
    (hd : (mfderiv J I'' f₂ y).IsInvertible) :
    mpullback J I'' f₂ (glue I'' f₁ s₁ f₂ X₁ X₂) y = X₂ y :=
  (mpullback_apply_eq_iff hd _ _).2 (glue_apply_of_notMem hf₂ hy).symm

/-- Let `m + 1 ≤ n`, let `f₁` be a `C^n` local diffeomorphism on an open set `s₁`, injective
there, and let `X₁` and `X₂` be `C^m` vector fields. If every point off `f₁ '' s₁` is `f₂ y` for a
point `y` at which `f₂` is a `C^n` local diffeomorphism and near which the differential of `f₂`
sends `X₂` to the glued field, then the glued field is `C^m`. This is the counterpart for vector
fields of `TauCeti.RoughForm.isSmoothForm_glue`. -/
theorem contMDiff_glue [IsManifold I 1 M] [IsManifold J 1 N] [IsManifold I'' 1 M'']
    (hmn : m + 1 ≤ n) (hs₁ : IsOpen s₁) (hf₁ : InjOn f₁ s₁)
    (hd₁ : IsLocalDiffeomorphOn I I'' n f₁ s₁) (hX₁ : ContMDiff I I.tangent m (T% X₁))
    (hX₂ : ContMDiff J J.tangent m (T% X₂))
    (h₂ : ∀ z ∉ f₁ '' s₁, ∃ y, f₂ y = z ∧ IsLocalDiffeomorphAt J I'' n f₂ y ∧
      ∀ᶠ r in 𝓝 y, mfderiv J I'' f₂ r (X₂ r) = glue I'' f₁ s₁ f₂ X₁ X₂ (f₂ r)) :
    ContMDiff I'' I''.tangent m (T% (glue I'' f₁ s₁ f₂ X₁ X₂)) := by
  intro z
  by_cases hz : z ∈ f₁ '' s₁
  · obtain ⟨x, hx, rfl⟩ := hz
    exact (hd₁ ⟨x, hx⟩).contMDiffAt_of_related hmn (hX₁ x)
      (eventually_of_mem (hs₁.mem_nhds hx) fun r hr ↦ (glue_apply_of_mem hf₁ hr).symm)
  · obtain ⟨y, rfl, hy, hc⟩ := h₂ z hz
    exact hy.contMDiffAt_of_related hmn (hX₂ y) hc

end VectorField

end Glue

section Real

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

namespace VectorField

/-- A curve `γ` in an open set `U` is an integral curve on `s` of the restriction
`VectorField.mpullback I I Subtype.val V` of `V` to `U` exactly when, read in `M`, it is an
integral curve of `V` on `s`. -/
theorem isMIntegralCurveOn_mpullback_subtypeVal_iff {U : Opens M}
    {V : Π x : M, TangentSpace I x} {γ : ℝ → U} {s : Set ℝ} :
    IsMIntegralCurveOn γ (VectorField.mpullback I I Subtype.val V) s ↔
      IsMIntegralCurveOn (Subtype.val ∘ γ) V s := by
  refine ⟨fun h ↦ h.map_of_mfderiv_eq (fun _ _ ↦ mdifferentiableAt_subtypeVal)
    (fun t _ ↦ mfderiv_subtypeVal_mpullback_subtypeVal V (γ t)), fun h ↦ ?_⟩
  refine h.of_comp (fun t _ ↦ ?_) (fun t _ ↦ mfderiv_subtypeVal_mpullback_subtypeVal V (γ t))
    (Topology.IsInducing.subtypeVal.continuousOn_iff.2 h.continuousOn)
  rw [← (TauCeti.isLocalDiffeomorph_subtype_val (n := 1) (γ t)).mfderivToContinuousLinearEquiv_coe
    one_ne_zero]
  exact (TauCeti.isLocalDiffeomorph_subtype_val (n := 1) (γ t)).mfderivToContinuousLinearEquiv
    one_ne_zero |>.toHomeomorph.isEmbedding

/-- A curve `γ` in an open set `U` is an integral curve on `s` of a vector field `X` on `U`
exactly when, read in `M`, it is an integral curve on `s` of the extension by zero of `X`. -/
theorem isMIntegralCurveOn_subtypeVal_comp_extendSectionByZero_iff {U : Opens M}
    {X : Π x : U, TangentSpace I x} {γ : ℝ → U} {s : Set ℝ} :
    IsMIntegralCurveOn (Subtype.val ∘ γ) (TauCeti.extendSectionByZero (V := TangentSpace I) X) s ↔
      IsMIntegralCurveOn γ X s := by
  rw [← isMIntegralCurveOn_mpullback_subtypeVal_iff, mpullback_subtypeVal_extendSectionByZero]

/-- A curve `γ` in an open set `U` is an integral curve of a vector field `X` on `U` exactly when,
read in `M`, it is an integral curve of the extension by zero of `X`. -/
theorem isMIntegralCurve_subtypeVal_comp_extendSectionByZero_iff {U : Opens M}
    {X : Π x : U, TangentSpace I x} {γ : ℝ → U} :
    IsMIntegralCurve (Subtype.val ∘ γ) (TauCeti.extendSectionByZero (V := TangentSpace I) X) ↔
      IsMIntegralCurve γ X := by
  simp only [isMIntegralCurve_iff_isMIntegralCurveOn,
    isMIntegralCurveOn_subtypeVal_comp_extendSectionByZero_iff]

end VectorField

end Real

end
