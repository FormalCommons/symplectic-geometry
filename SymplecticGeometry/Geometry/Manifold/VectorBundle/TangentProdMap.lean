/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# Products of tangent endomorphism fields

For smooth fields of endomorphisms `f` of the tangent bundle of `M` and `g` of that of `N`,
`ContMDiffSection.tangentProdMap f g` is the field of endomorphisms of the tangent bundle of
`M × N` which acts by `f` on the first factor and by `g` on the second, `(v, w) ↦ (f v, g w)`.
It is a smooth section of the endomorphism bundle of `T(M × N)`.

The proof follows Tau Ceti's proof of the smoothness of the block structures of
`TauCeti.ContMDiffAlmostComplexStructure.prodFamily`
(`TauCeti/Geometry/Symplectic/Manifold/AlmostComplex/Prod.lean`): it identifies the tangent
bundle of the product with the product of the tangent bundles
(`contMDiff_equivTangentBundleProd`) and applies each field to its own component.

## Main definitions

* `ContMDiffSection.tangentProdMap f g`: the product of two smooth tangent endomorphism fields.
-/

public section

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace ContMDiffSection

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {n : WithTop ℕ∞} [IsManifold I ∞ M] [IsManifold I' ∞ N]

/-- **The product of two smooth tangent endomorphism fields**: the field of endomorphisms of the
tangent bundle of `M × N` which is `f` on the tangent vectors of `M` and `g` on those of `N`. -/
def tangentProdMap
    (f : ContMDiffSection I (E →L[𝕜] E) n
      (fun x : M ↦ TangentSpace I x →L[𝕜] TangentSpace I x))
    (g : ContMDiffSection I' (E' →L[𝕜] E') n
      (fun x : N ↦ TangentSpace I' x →L[𝕜] TangentSpace I' x)) :
    ContMDiffSection (I.prod I') ((E × E') →L[𝕜] (E × E')) n
      (fun p : M × N ↦ TangentSpace (I.prod I') p →L[𝕜] TangentSpace (I.prod I') p) where
  toFun p := (f p.1).prodMap (g p.2)
  contMDiff_toFun := by
    refine (TauCeti.contMDiff_hom_bundle_iff (E₁ := TangentSpace (I.prod I') (M := M × N))
      (E₂ := TangentSpace (I.prod I') (M := M × N)) _).2 ?_
    have hsplit := contMDiff_equivTangentBundleProd (I := I) (M := M) (I' := I') (M' := N)
      (n := n)
    have hf := (f.contMDiff.comp
      ((contMDiff_proj (TangentSpace I)).comp hsplit.fst)).clm_bundle_apply hsplit.fst
    have hg := (g.contMDiff.comp
      ((contMDiff_proj (TangentSpace I')).comp hsplit.snd)).clm_bundle_apply hsplit.snd
    exact contMDiff_equivTangentBundleProd_symm.comp (hf.prodMk hg)

/-- The product field acts by `f` on the first component and by `g` on the second. -/
@[simp]
theorem tangentProdMap_apply
    (f : ContMDiffSection I (E →L[𝕜] E) n
      (fun x : M ↦ TangentSpace I x →L[𝕜] TangentSpace I x))
    (g : ContMDiffSection I' (E' →L[𝕜] E') n
      (fun x : N ↦ TangentSpace I' x →L[𝕜] TangentSpace I' x)) (p : M × N) :
    f.tangentProdMap g p = (f p.1).prodMap (g p.2) :=
  (rfl)

end ContMDiffSection
