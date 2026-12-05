/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Regularity of a differential applied to a field along a map

Let `f : M → F` be a map from a manifold to a normed space, `g : N → M` a map between
manifolds, and `V` a field of tangent vectors along `g`, so that `V q` lies in the tangent space
of `M` at `g q`. This file gives the regularity at a point of `q ↦ df_{g q} (V q)`, from that of
`f` at `g p` and that of the map `q ↦ ⟨g q, V q⟩` into the tangent bundle at `p`.

Tau Ceti states the regularity of the differential applied to tangent vectors on the tangent
bundle itself (`ContMDiffAt.contMDiffAt_mvfderiv_apply`), and the differentiable form for a
vector field along the identity (`TauCeti.mdifferentiableAt_mvfderiv_apply`). The lemmas here
compose the first with a map into the tangent bundle, as the proof of the second does.
Along the identity, for a vector field on `M`, the `C^m` statement is Mathlib's
`ContMDiffAt.mvfderiv` (globally, `ContMDiff.mvfderiv`); use those in that case.

## Main results

* `ContMDiffAt.mvfderiv_apply`: if `f` is `C^n` at `g p` and `q ↦ ⟨g q, V q⟩` is `C^m` at `p`,
  with `m + 1 ≤ n`, then `q ↦ df_{g q} (V q)` is `C^m` at `p`;
* `ContMDiffAt.continuousAt_mvfderiv_apply`: its case `m = 0`, with continuity as conclusion;
* `MDifferentiableAt.mvfderiv_apply`: if `f` is `C^n` at `g p` with `2 ≤ n` and
  `q ↦ ⟨g q, V q⟩` is differentiable at `p`, then so is `q ↦ df_{g q} (V q)`. This extends
  `TauCeti.mdifferentiableAt_mvfderiv_apply` from vector fields to fields along a map.
-/

public section

open scoped ContDiff Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {n m : ℕ∞ω} {f : M → F} {g : N → M} {V : ∀ q : N, TangentSpace I (g q)} {p : N}

/-- If `f` is `C^n` at `g p` and the field `V` along `g` is `C^m` at `p`, as a map into the
tangent bundle, with `m + 1 ≤ n`, then `q ↦ df_{g q} (V q)` is `C^m` at `p`. -/
theorem ContMDiffAt.mvfderiv_apply (hf : ContMDiffAt I 𝓘(𝕜, F) n f (g p))
    (hV : ContMDiffAt J I.tangent m (fun q ↦ (⟨g q, V q⟩ : TangentBundle I M)) p)
    (hmn : m + 1 ≤ n) :
    ContMDiffAt J 𝓘(𝕜, F) m (fun q ↦ mvfderiv I f (g q) (V q)) p :=
  (ContMDiffAt.contMDiffAt_mvfderiv_apply (p := (⟨g p, V p⟩ : TangentBundle I M)) hf hmn).comp
    p hV

/-- If `f` is `C^n` at `g p` with `1 ≤ n`, and the field `V` along `g` is `C^0` at `p`, as a map
into the tangent bundle, then `q ↦ df_{g q} (V q)` is continuous at `p`. -/
theorem ContMDiffAt.continuousAt_mvfderiv_apply (hf : ContMDiffAt I 𝓘(𝕜, F) n f (g p))
    (hV : ContMDiffAt J I.tangent 0 (fun q ↦ (⟨g q, V q⟩ : TangentBundle I M)) p)
    (hn : 1 ≤ n) :
    ContinuousAt (fun q ↦ mvfderiv I f (g q) (V q)) p :=
  (hf.mvfderiv_apply hV (by simpa using hn)).continuousAt

/-- If `f` is `C^n` at `g p` with `2 ≤ n`, and the field `V` along `g` is differentiable at `p`,
as a map into the tangent bundle, then `q ↦ df_{g q} (V q)` is differentiable at `p`. -/
theorem MDifferentiableAt.mvfderiv_apply (hf : ContMDiffAt I 𝓘(𝕜, F) n f (g p)) (hn : 2 ≤ n)
    (hV : MDifferentiableAt J I.tangent (fun q ↦ (⟨g q, V q⟩ : TangentBundle I M)) p) :
    MDifferentiableAt J 𝓘(𝕜, F) (fun q ↦ mvfderiv I f (g q) (V q)) p :=
  ((ContMDiffAt.contMDiffAt_mvfderiv_apply (p := (⟨g p, V p⟩ : TangentBundle I M)) (m := 1) hf
    (by simpa [one_add_one_eq_two] using hn)).mdifferentiableAt one_ne_zero).comp p hV

end
