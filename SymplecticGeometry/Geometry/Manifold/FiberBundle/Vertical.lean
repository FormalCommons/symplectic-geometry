/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Equiv.Submodule
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.MapFiber
public import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod
public import TauCeti.Analysis.Normed.Operator.Splitting.Basic
public import TauCeti.Geometry.Manifold.Distribution.VectorBundle
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# The vertical bundle along a section

For a map `proj : M → B` whose vertical spaces, the kernels of the derivative of `proj`, form a
smooth distribution (for a smooth atlas, by
`TauCeti.MapFiber.Atlas.IsContMDiff.isContMDiffDistribution_ker_mfderiv`), the pull-back of that
distribution along a section `s : B → M` is a vector bundle over `B`. This file compares such
pull-backs in two situations.

* A diffeomorphism `Φ : M → M'` over the base, `proj' ∘ Φ = proj`, maps vertical spaces onto
  vertical spaces by its derivative, and these maps carry the pull-back along `s` to the
  pull-back along `Φ ∘ s` smoothly.
* For the product `Prod.fst : B × F → B`, the derivative of `v ↦ (x, v)` identifies the tangent
  space of `F` at `y` with the vertical space at `(x, y)`; along the section `x ↦ (x, g x)` these
  maps carry the pull-back of the tangent bundle of `F` along `g` smoothly to the pull-back of
  the vertical bundle.

In both cases the vertical bundles are those of the given distributions, with the bundle
structures that they give, used as local instances.

## Main definitions

* `Diffeomorph.mfderivKerEquiv`: the derivative of a diffeomorphism over the base, restricted to
  vertical spaces, as a continuous linear isomorphism. It is the continuous version, for vertical
  spaces, of Tau Ceti's `IsLocalDiffeomorphAt.mfderivRestrictEquiv`.
* `SymplecticGeometry.mfderivProdMkKerEquiv`: the derivative of `v ↦ (x, v)` at `y`, as a
  continuous linear isomorphism from the tangent space of `F` at `y` onto the vertical space of
  `Prod.fst` at `(x, y)`.

## Main results

* `Diffeomorph.coe_mfderivKerEquiv_apply` and
  `SymplecticGeometry.coe_mfderivProdMkKerEquiv_apply`: both maps are derivatives, read in the
  ambient tangent spaces.
* `TauCeti.MapFiber.Atlas.coe_mfderivFiberInclusionMapEquiv_trivAt_productAtlas_apply`: on a
  chart of the product atlas, `Bundle.Trivialization.mfderivFiberInclusionMapEquiv` and
  `mfderivProdMkKerEquiv` give the same tangent vectors of `B × F`.
* `Diffeomorph.contMDiff_mfderivKerEquiv`: along a smooth section, the derivatives of a
  diffeomorphism over the base form a smooth map between the pull-backs of the vertical bundles.
* `SymplecticGeometry.contMDiff_mfderivProdMkKerEquiv`: along the section `x ↦ (x, g x)` of a
  product, the maps `mfderivProdMkKerEquiv` form a smooth map from the pull-back of the tangent
  bundle of `F` along `g`.

## Implementation notes

`mfderivProdMkKerEquiv` is built, as `Bundle.Trivialization.mfderivFiberInclusionMapEquiv` is,
from `ContinuousLinearMap.kerEquivOfProd` for the derivatives of the two projections; the fibre
inclusions of the product atlas are the maps `v ↦ (x, v)` only up to a propositional equality,
and transporting the vertical spaces along it would add casts. Read in the ambient tangent
spaces, the two isomorphisms agree
(`TauCeti.MapFiber.Atlas.coe_mfderivFiberInclusionMapEquiv_trivAt_productAtlas_apply`). The
smoothness proofs follow that in `TauCeti.MapFiber.Atlas.map_realFirstChernClass_vertical`: a map
into a pull-back of a distribution is smooth when its lift to the tangent bundle is
(`TauCeti.IsContMDiffDistribution.contMDiffAt_totalSpace_mk`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapters 3
  and 10, for tangent maps and vector bundles.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

/-! ### Transport by a diffeomorphism over the base -/

namespace Diffeomorph

section Fiber

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EM' : Type*} [NormedAddCommGroup EM'] [NormedSpace 𝕜 EM'] {HM' : Type*}
  [TopologicalSpace HM'] {IM' : ModelWithCorners 𝕜 EM' HM'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace HM' M']
  (Φ : M ≃ₘ^n⟮IM, IM'⟯ M') {proj : M → B} {proj' : M' → B}

/-- The derivative of a diffeomorphism `Φ` over the base, `proj' ∘ Φ = proj`, maps the vertical
space of `proj` at `y` onto that of `proj'` at `Φ y`. -/
theorem map_mfderiv_ker_eq (hn : n ≠ 0) (h : proj' ∘ Φ = proj) (y : M) :
    (mfderiv IM IB proj y).ker.map
        (Φ.mfderivToContinuousLinearEquiv hn y).toLinearEquiv.toLinearMap =
      (mfderiv IM' IB proj' (Φ y)).ker := by
  subst h
  rw [Φ.mfderivToContinuousLinearEquiv_toLinearMap hn, Φ.mfderiv_comp_diffeomorph hn,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.ker_comp]
  exact Submodule.map_comap_eq_of_surjective (Φ.isInvertible_mfderiv hn).surjective _

variable (IB) in
/-- The derivative at `y` of a diffeomorphism `Φ` over the base, `proj' ∘ Φ = proj`, as a
continuous linear isomorphism from the vertical space of `proj` at `y` onto that of `proj'` at
`Φ y`. -/
def mfderivKerEquiv (hn : n ≠ 0) (h : proj' ∘ Φ = proj) (y : M) :
    (mfderiv IM IB proj y).ker ≃L[𝕜] (mfderiv IM' IB proj' (Φ y)).ker :=
  (Φ.mfderivToContinuousLinearEquiv hn y).ofSubmodules _ _ (Φ.map_mfderiv_ker_eq hn h y)

theorem mfderivKerEquiv_def (hn : n ≠ 0) (h : proj' ∘ Φ = proj) (y : M) :
    Φ.mfderivKerEquiv IB hn h y =
      (Φ.mfderivToContinuousLinearEquiv hn y).ofSubmodules _ _ (Φ.map_mfderiv_ker_eq hn h y) :=
  (rfl)

/-- `Φ.mfderivKerEquiv IB hn h y` sends a vertical vector `v` to its image under the derivative
of `Φ` at `y`. -/
@[simp]
theorem coe_mfderivKerEquiv_apply (hn : n ≠ 0) (h : proj' ∘ Φ = proj) (y : M)
    (v : (mfderiv IM IB proj y).ker) :
    (Φ.mfderivKerEquiv IB hn h y v : TangentSpace IM' (Φ y)) = mfderiv IM IM' Φ y v := by
  rw [mfderivKerEquiv_def, ContinuousLinearEquiv.ofSubmodules_apply,
    Φ.mfderivToContinuousLinearEquiv_apply hn]

/-- The inverse of `Φ.mfderivKerEquiv IB hn h y` is the inverse of the derivative of `Φ` at `y`,
on vertical vectors. -/
@[simp]
theorem coe_mfderivKerEquiv_symm_apply (hn : n ≠ 0) (h : proj' ∘ Φ = proj) (y : M)
    (w : (mfderiv IM' IB proj' (Φ y)).ker) :
    ((Φ.mfderivKerEquiv IB hn h y).symm w : TangentSpace IM y) =
      (Φ.mfderivToContinuousLinearEquiv hn y).symm w := by
  rw [mfderivKerEquiv_def, ContinuousLinearEquiv.ofSubmodules_symm_apply]

end Fiber

section Smooth

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] {n m : ℕ∞ω} {k k' : ℕ}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM 1 M]
  {EM' : Type*} [NormedAddCommGroup EM'] [NormedSpace 𝕜 EM'] {HM' : Type*}
  [TopologicalSpace HM'] {IM' : ModelWithCorners 𝕜 EM' HM'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace HM' M'] [IsManifold IM' 1 M']
  (Φ : M ≃ₘ^n⟮IM, IM'⟯ M') {proj : M → B} {proj' : M' → B}

/-- **Transport of the vertical bundle along a section.** Let `Φ` be a `C^n` diffeomorphism over
the base, `proj' ∘ Φ = proj`, and let the vertical spaces of `proj` and `proj'` form `C^m`
distributions `hD` and `hD'`, of ranks `k` and `k'`, with `m + 1 ≤ n`. Along a `C^m` section
`s`, the derivatives of `Φ` on vertical spaces form a `C^m` map from the pull-back of the vertical
bundle of `proj` along `s` to the pull-back of that of `proj'` along `Φ ∘ s`. -/
theorem contMDiff_mfderivKerEquiv [IsManifold IM (m + 1) M] [IsManifold IM' (m + 1) M']
    (hn : n ≠ 0) (h : proj' ∘ Φ = proj) (hmn : m + 1 ≤ n)
    (hD : TauCeti.IsContMDiffDistribution IM m k fun y ↦ (mfderiv IM IB proj y).ker)
    (hD' : TauCeti.IsContMDiffDistribution IM' m k' fun y ↦ (mfderiv IM' IB proj' y).ker)
    (s : C(B, M)) (hs : ContMDiff IB IM m s) :
    letI := hD.fiberBundle; letI := hD'.fiberBundle
    ContMDiff (IB.prod 𝓘(𝕜, Fin k → 𝕜)) (IB.prod 𝓘(𝕜, Fin k' → 𝕜)) m
      (fun p : TotalSpace (Fin k → 𝕜) ((s : B → M) *ᵖ fun y ↦ (mfderiv IM IB proj y).ker) ↦
        TotalSpace.mk' (Fin k' → 𝕜)
          (E := ((⟨Φ ∘ s, Φ.continuous.comp s.continuous⟩ : C(B, M')) : B → M') *ᵖ
            fun z ↦ (mfderiv IM' IB proj' z).ker)
          p.proj (Φ.mfderivKerEquiv IB hn h (s p.proj) p.snd)) := by
  let := hD.fiberBundle; let := hD'.fiberBundle
  have hΦs : ContMDiff IB IM' m (⟨Φ ∘ s, Φ.continuous.comp s.continuous⟩ : C(B, M')) :=
    (Φ.contMDiff.of_le (le_self_add.trans hmn)).comp hs
  rw [Bundle.Pullback.contMDiff_iff _ hΦs]
  refine ⟨contMDiff_proj _, fun p ↦ hD'.contMDiffAt_totalSpace_mk
    (b := fun p : TotalSpace (Fin k → 𝕜) ((s : B → M) *ᵖ fun y ↦ (mfderiv IM IB proj y).ker) ↦
      Φ (s p.proj))
    (w := fun p ↦ Subtype.val (Φ.mfderivKerEquiv IB hn h (s p.proj) p.snd)) ?_
    fun p ↦ (Φ.mfderivKerEquiv IB hn h (s p.proj) p.snd).property⟩
  have key := (Φ.contMDiff.contMDiff_tangentMap hmn).comp
    (hD.contMDiff_totalSpace_inclusion.comp (Bundle.Pullback.contMDiff_lift s hs))
  refine (key p).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)
  exact congrArg (TotalSpace.mk _) (Φ.coe_mfderivKerEquiv_apply hn h _ _)

end Smooth

end Diffeomorph

/-! ### The vertical bundle of a product -/

namespace SymplecticGeometry

section Product

section Fiber

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  (IB : ModelWithCorners 𝕜 EB HB) {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace 𝕜 EF] {HF : Type*} [TopologicalSpace HF]
  (IF : ModelWithCorners 𝕜 EF HF) {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]

-- The codomain of the derivative of `Prod.fst` is given as `TangentSpace IB x`, which is
-- `TangentSpace IB (x, y).1` up to reducible unfolding. `simp` reduces `(x, y).1` to `x` in the
-- types of the terms it visits, so the `@[simp]` lemma `coe_mfderivProdMkKerEquiv_apply`, whose
-- left-hand side has this type in it, would not match those terms if it kept `(x, y).1`.
/-- The derivative at `y` of `v ↦ (x, v)`, as a continuous linear isomorphism from the tangent
space of `F` at `y` onto the vertical space of `Prod.fst : B × F → B` at `(x, y)`. Its inverse is
the derivative of `Prod.snd`. -/
def mfderivProdMkKerEquiv (x : B) (y : F) :
    TangentSpace IF y ≃L[𝕜] LinearMap.ker (ContinuousLinearMap.toLinearMap
      (M₂ := TangentSpace IB x) (mfderiv (IB.prod IF) IB Prod.fst (x, y))) :=
  ContinuousLinearMap.kerEquivOfProd _ _
    (isInvertible_mfderiv_fst_prod_mfderiv_snd (I := IB) (I' := IF) (x, y))

theorem mfderivProdMkKerEquiv_def (x : B) (y : F) :
    mfderivProdMkKerEquiv IB IF x y =
      ContinuousLinearMap.kerEquivOfProd _ _
        (isInvertible_mfderiv_fst_prod_mfderiv_snd (I := IB) (I' := IF) (x, y)) :=
  (rfl)

/-- `mfderivProdMkKerEquiv IB IF x y` sends `v` to its image under the derivative of
`v ↦ (x, v)` at `y`. -/
@[simp]
theorem coe_mfderivProdMkKerEquiv_apply (x : B) (y : F) (v : TangentSpace IF y) :
    (mfderivProdMkKerEquiv IB IF x y v : TangentSpace (IB.prod IF) (x, y)) =
      mfderiv IF (IB.prod IF) (fun v ↦ (x, v)) y v := by
  rw [mfderivProdMkKerEquiv_def, ContinuousLinearMap.coe_kerEquivOfProd_apply,
    ← ContinuousLinearMap.eq_kerSection
      (isInvertible_mfderiv_fst_prod_mfderiv_snd (I := IB) (I' := IF) (x, y))
      (g := mfderiv IF (IB.prod IF) (fun v ↦ (x, v)) y) fun w ↦ ?_]
  rw [ContinuousLinearMap.prod_apply, mfderiv_prodMk_right_apply]
  exact Prod.ext (TauCeti.mfderiv_fst_apply _ _) (TauCeti.mfderiv_snd_apply _ _)

/-- The inverse of `mfderivProdMkKerEquiv IB IF x y` is the derivative of `Prod.snd` at
`(x, y)`, on vertical vectors. -/
-- Not `@[simp]`: `simp` would rewrite `e.symm u` inside `e (e.symm u)` before
-- `ContinuousLinearEquiv.apply_symm_apply` could fire, and could not simplify the result.
theorem mfderivProdMkKerEquiv_symm_apply (x : B) (y : F)
    (u : (mfderiv (IB.prod IF) IB Prod.fst (x, y)).ker) :
    (mfderivProdMkKerEquiv IB IF x y).symm u = mfderiv (IB.prod IF) IF Prod.snd (x, y) u := by
  rw [mfderivProdMkKerEquiv_def, ContinuousLinearMap.kerEquivOfProd_symm_apply]

open TauCeti.MapFiber.Atlas in
/-- On a chart of the product atlas, the derivative at `y` of the fibre inclusion over `x`, as an
isomorphism onto the vertical space, sends each tangent vector of `F` to the same tangent vector
of `B × F` as `mfderivProdMkKerEquiv IB IF x y`: both are its image under the derivative of
`v ↦ (x, v)` at `y`. -/
theorem _root_.TauCeti.MapFiber.Atlas.coe_mfderivFiberInclusionMapEquiv_trivAt_productAtlas_apply
    {b x : B}
    (he : ((productAtlas B F).trivAt b).toOpenPartialHomeomorph.MDifferentiable
      (IB.prod IF) (IB.prod IF))
    (hx : x ∈ ((productAtlas B F).trivAt b).baseSet) (y : F)
    (w : TangentSpace IF y) :
    (Trivialization.mfderivFiberInclusionMapEquiv he hx y w :
        TangentSpace (IB.prod IF) (((productAtlas B F).trivAt b).fiberInclusionMap hx y)) =
      (mfderivProdMkKerEquiv IB IF x y w : TangentSpace (IB.prod IF) (x, y)) := by
  rw [Trivialization.coe_mfderivFiberInclusionMapEquiv_apply, coe_mfderivProdMkKerEquiv_apply,
    coe_fiberInclusionMap_trivAt_productAtlas]

end Fiber

section Smooth

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] {m : ℕ∞ω} {k : ℕ}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB 1 B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace 𝕜 EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners 𝕜 EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  [IsManifold IF 1 F]

/-- **The vertical bundle of a product along a section.** Let the vertical spaces of
`Prod.fst : B × F → B` form a `C^m` distribution `hD` of rank `k`. Along the section
`x ↦ (x, g x)` of a `C^m` map `g : B → F`, the derivatives of the maps `v ↦ (x, v)` form a `C^m`
map from the pull-back of the tangent bundle of `F` along `g` to the pull-back of the vertical
bundle along `x ↦ (x, g x)`. -/
theorem contMDiff_mfderivProdMkKerEquiv [IsManifold IB (m + 1) B] [IsManifold IF (m + 1) F]
    (hD : TauCeti.IsContMDiffDistribution (IB.prod IF) m k
      fun (z : B × F) ↦ (mfderiv (IB.prod IF) IB Prod.fst z).ker)
    (g : C(B, F)) (hg : ContMDiff IB IF m g) :
    letI := hD.fiberBundle
    ContMDiff (IB.prod 𝓘(𝕜, EF)) (IB.prod 𝓘(𝕜, Fin k → 𝕜)) m
      (fun p : TotalSpace EF ((g : B → F) *ᵖ (TangentSpace IF)) ↦
        TotalSpace.mk' (Fin k → 𝕜)
          (E := ((⟨fun x ↦ (x, g x), continuous_id.prodMk g.continuous⟩ : C(B, B × F)) :
              B → B × F) *ᵖ
            fun z ↦ (mfderiv (IB.prod IF) IB Prod.fst z).ker)
          p.proj (mfderivProdMkKerEquiv IB IF p.proj (g p.proj) p.snd)) := by
  let := hD.fiberBundle
  have hσ : ContMDiff IB (IB.prod IF) m
      (⟨fun x ↦ (x, g x), continuous_id.prodMk g.continuous⟩ : C(B, B × F)) :=
    contMDiff_id.prodMk hg
  rw [Bundle.Pullback.contMDiff_iff _ hσ]
  refine ⟨contMDiff_proj _, fun p ↦ hD.contMDiffAt_totalSpace_mk
    (b := fun p : TotalSpace EF ((g : B → F) *ᵖ (TangentSpace IF)) ↦ (p.proj, g p.proj))
    (w := fun p ↦ Subtype.val (mfderivProdMkKerEquiv IB IF p.proj (g p.proj) p.snd)) ?_
    fun p ↦ (mfderivProdMkKerEquiv IB IF p.proj (g p.proj) p.snd).property⟩
  have key := (contMDiff_equivTangentBundleProd_symm (n := m) (I := IB) (M := B) (I' := IF)
    (M' := F)).comp (((contMDiff_zeroSection 𝕜 (TangentSpace IB : B → Type _)).comp
      (contMDiff_proj _)).prodMk (Bundle.Pullback.contMDiff_lift g hg))
  refine (key p).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)
  refine TotalSpace.ext (by simp) (heq_of_eq ?_)
  refine ((coe_mfderivProdMkKerEquiv_apply IB IF _ _ _).trans ?_).trans
    (equivTangentBundleProd_symm_apply_snd _ _ _ _ _).symm
  exact mfderiv_prodMk_right_apply _

end Smooth

end Product

end SymplecticGeometry

end
