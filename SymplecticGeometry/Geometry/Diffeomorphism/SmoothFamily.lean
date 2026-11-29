/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import TauCeti.Geometry.Diffeomorphism.Group
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Opens
import TauCeti.Geometry.Manifold.Diffeomorph.Family

/-!
# Families of self-diffeomorphisms that are jointly smooth on a set

A family `f : P → TauCeti.Diff I M n` of self-diffeomorphisms of `M` is jointly `C^m` on `s ⊆ P`
when its uncurried map `(x, v) ↦ f x v` is `C^m` on `s ×ˢ univ`. Tau Ceti's
`TauCeti/Geometry/Diffeomorphism/Group.lean` treats families that are jointly smooth on all of
`P`; this file gives the forms of two of its facts on a set, and the form on an open set of
Tau Ceti's `Diffeomorph.contMDiff_symm_family`
(`TauCeti/Geometry/Manifold/Diffeomorph/Family.lean`), which says that the inverses of a jointly
smooth family form one.

## Main results

* `Diffeomorph.contMDiffOn_mul_apply`: the pointwise product of two families that are jointly
  `C^m` on `s` is jointly `C^m` on `s`. It is `Diffeomorph.contMDiff_mul_apply` on a set, with
  the same proof.
* `Diffeomorph.contMDiffOn_apply_of_eqOn_one`: a family equal to `1` on `s` is jointly `C^m` on
  `s`.
* `Diffeomorph.contMDiffOn_inv_apply_of_isOpen`: over a real or complex field, the inverses of a
  family that is jointly `C^n` on an open set `s`, `1 ≤ n`, of a boundaryless `P` are jointly
  `C^n` on `s`, when `M` is boundaryless and the model spaces are complete. It is
  `Diffeomorph.contMDiff_symm_family` applied to the family over `s`, read as a manifold.
-/

public section

open Set
open scoped Manifold ContDiff

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} {P : Type*} [TopologicalSpace P]
  [ChartedSpace H' P] {m : ℕ∞ω} {s : Set P}

/-- The pointwise product of two families of self-diffeomorphisms that are jointly `C^m` on
`s ×ˢ univ` is jointly `C^m` on `s ×ˢ univ`. -/
theorem contMDiffOn_mul_apply {f g : P → M ≃ₘ^n⟮I, I⟯ M}
    (hf : ContMDiffOn (I'.prod I) I m (fun q : P × M ↦ f q.1 q.2) (s ×ˢ univ))
    (hg : ContMDiffOn (I'.prod I) I m (fun q : P × M ↦ g q.1 q.2) (s ×ˢ univ)) :
    ContMDiffOn (I'.prod I) I m (fun q : P × M ↦ (f q.1 * g q.1) q.2) (s ×ˢ univ) :=
  hf.comp (contMDiffOn_fst.prodMk hg) fun _ hq ↦ ⟨hq.1, trivial⟩

/-- A family of self-diffeomorphisms that is `1` on `s` is jointly `C^m` on `s ×ˢ univ`. -/
theorem contMDiffOn_apply_of_eqOn_one {f : P → M ≃ₘ^n⟮I, I⟯ M} (hf : EqOn f 1 s) :
    ContMDiffOn (I'.prod I) I m (fun q : P × M ↦ f q.1 q.2) (s ×ˢ univ) :=
  contMDiffOn_snd.congr fun q hq ↦ by rw [hf hq.1, Pi.one_apply, one_apply]

section Inv

variable {𝕂 : Type*} [RCLike 𝕂]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕂 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕂 E'] [CompleteSpace E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners 𝕂 E' H'} {P : Type*} [TopologicalSpace P]
  [ChartedSpace H' P] {n : ℕ∞ω} [IsManifold I n M] [BoundarylessManifold I M]
  [IsManifold I' n P] [BoundarylessManifold I' P] {s : Set P}

/-- The inverses of a family of self-diffeomorphisms that is jointly `C^n` on `s ×ˢ univ`, for an
open set `s` and `1 ≤ n`, are jointly `C^n` on `s ×ˢ univ`. -/
theorem contMDiffOn_inv_apply_of_isOpen {f : P → M ≃ₘ^n⟮I, I⟯ M} (hs : IsOpen s) (hn : 1 ≤ n)
    (hf : ContMDiffOn (I'.prod I) I n (fun q : P × M ↦ f q.1 q.2) (s ×ˢ univ)) :
    ContMDiffOn (I'.prod I) I n (fun q : P × M ↦ (f q.1)⁻¹ q.2) (s ×ˢ univ) := by
  let U : TopologicalSpace.Opens P := ⟨s, hs⟩
  let W : TopologicalSpace.Opens (P × M) := ⟨s ×ˢ univ, hs.prod isOpen_univ⟩
  have hU : ContMDiff (I'.prod I) I n fun z : U × M ↦ f z.1 z.2 :=
    hf.comp_contMDiff ((contMDiff_subtypeVal.comp contMDiff_fst).prodMk contMDiff_snd)
      fun z ↦ ⟨z.1.property, mem_univ _⟩
  -- The first coordinate of a point of `W = s ×ˢ univ`, as a point of `U`.
  have hWU : ContMDiff (I'.prod I) I' n fun z : W ↦ (⟨(z : P × M).1, z.property.1⟩ : U) :=
    contMDiff_fst.restrict_opens fun _ ↦ rfl
  refine contMDiff_subtype_iff (U := W) (f := fun q : P × M ↦ (f q.1)⁻¹ q.2) |>.1 ?_
  exact ((contMDiff_symm_family (f := fun x : U ↦ f x) hU hn).comp
    (hWU.prodMk (contMDiff_snd.comp contMDiff_subtypeVal))).congr fun _ ↦ by simp

end Inv

end Diffeomorph

end
