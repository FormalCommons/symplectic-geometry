/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv

/-!
# Smoothness of derivatives of smooth maps

## The derivative in the first factor of a jointly smooth function

For a function `g : E → P → F`, with `E` and `F` normed spaces and `P` a manifold, that is
jointly `C^m` near a point of `E × P`, the derivative in the first variable,
`(x, p) ↦ fderiv 𝕜 (g · p) x`, is jointly `C^n` when `n + 1 ≤ m`.

## Pushing a vector field forward along a section

Let `q : N → M` be `C^n` and let `σ : M → N` be a section of `q` near a point, `q (σ z) = z`.
A vector field `X` on `N` then gives the vector field `z ↦ dq_{σ z} (X (σ z))` on `M`. It is
`C^m`, `m + 1 ≤ n`, wherever `z ↦ (σ z, X (σ z))` is `C^m` as a map into the tangent bundle of
`N`: it is that map followed by the tangent map of `q`, once the base point `q (σ z)` of the
image vector is replaced by `z`. More generally, the base point may be any map `f` with
`q ∘ σ = f`.

## Main results

* `ContMDiffAt.fderiv_left`: the counterpart, for the first factor, of Tau Ceti's
  `ContMDiffAt.fderiv_right`, which differentiates in the second factor of `P × E`.
* `ContMDiffAt.contMDiffAt_mk_mfderiv`: if `q` is `C^n` at `σ p`, `p ↦ (σ p, v p)` is `C^m` at
  `p` and `q ∘ σ = f` near `p`, then `p ↦ (f p, dq_{σ p} (v p))` is `C^m` at `p`.
* `ContMDiffAt.contMDiffAt_mfderiv_section`, `ContMDiff.contMDiffOn_mfderiv_section`,
  `ContMDiff.contMDiff_mfderiv_section`: the vector field `z ↦ dq_{σ z} (X (σ z))` is `C^m`.

The proof of `ContMDiffAt.fderiv_left` swaps the two factors and applies
`ContMDiffAt.fderiv_right`, as the proof of Tau Ceti's `ContMDiffAt.deriv_uncurry` does for a
scalar parameter. The push-forward lemmas compose with Mathlib's
`ContMDiffAt.contMDiffAt_tangentMap`.
-/

public section

open Bundle Filter
open scoped ContDiff Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners 𝕜 G H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold J 1 P]
  {g : E → P → F} {m n : ℕ∞ω} {z : E × P}

/-- The derivative in the first, vector-space, variable of a function on `E × P` that is jointly
`C^m` at a point is jointly `C^n` there when `n + 1 ≤ m`. No finite-dimensionality or
completeness is required. -/
theorem ContMDiffAt.fderiv_left
    (hg : ContMDiffAt (𝓘(𝕜, E).prod J) 𝓘(𝕜, F) m (Function.uncurry g) z)
    (hnm : n + 1 ≤ m) :
    ContMDiffAt (𝓘(𝕜, E).prod J) 𝓘(𝕜, E →L[𝕜] F) n
      (fun q : E × P ↦ fderiv 𝕜 (fun x ↦ g x q.2) q.1) z := by
  have hswap : ContMDiffAt (J.prod 𝓘(𝕜, E)) 𝓘(𝕜, F) m
      (Function.uncurry fun (p : P) (x : E) ↦ g x p) (z.2, z.1) :=
    hg.comp (z.2, z.1) (contMDiffAt_snd.prodMk contMDiffAt_fst)
  exact (hswap.fderiv_right hnm).comp z (contMDiffAt_snd.prodMk contMDiffAt_fst)

section Pushforward

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I 1 N]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {H'' : Type*} [TopologicalSpace H''] {I' : ModelWithCorners 𝕜 F' H''}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H'' M] [IsManifold I' 1 M]
  {q : N → M}

omit [IsManifold J 1 P] in
/-- Let `q : N → M` be `C^n` at `σ p`, with `m + 1 ≤ n`, and let `p ↦ (σ p, v p)` be a map into
the tangent bundle of `N` that is `C^m` at `p`. If `q (σ p') = f p'` for `p'` near `p`, then
`p ↦ (f p, dq_{σ p} (v p))` is a map into the tangent bundle of `M` that is `C^m` at `p`. -/
theorem ContMDiffAt.contMDiffAt_mk_mfderiv {f : P → M} {σ : P → N}
    {v : Π p : P, TangentSpace I (σ p)} {p : P} (hq : ContMDiffAt I I' n q (σ p))
    (hmn : m + 1 ≤ n)
    (hv : ContMDiffAt J I.tangent m (fun p ↦ (⟨σ p, v p⟩ : TangentBundle I N)) p)
    (hqσ : ∀ᶠ p' in 𝓝 p, q (σ p') = f p') :
    ContMDiffAt J I'.tangent m
      (fun p ↦ (⟨f p, mfderiv I I' q (σ p) (v p)⟩ : TangentBundle I' M)) p :=
  ((hq.contMDiffAt_tangentMap (X := ⟨σ p, v p⟩) hmn).comp p hv).congr_of_eventuallyEq
    (hqσ.mono fun p' h ↦ TotalSpace.mk_cast h (mfderiv I I' q (σ p') (v p')))

/-- Let `q : N → M` be `C^n` at `σ y`, with `m + 1 ≤ n`, let `σ` be a section of `q` near `y`, and
let `X` be a vector field on `N` such that `z ↦ (σ z, X (σ z))` is `C^m` at `y`. Then the vector
field `z ↦ dq_{σ z} (X (σ z))` on `M` is `C^m` at `y`. -/
theorem ContMDiffAt.contMDiffAt_mfderiv_section {σ : M → N} {X : Π x : N, TangentSpace I x}
    {y : M} (hq : ContMDiffAt I I' n q (σ y)) (hmn : m + 1 ≤ n)
    (hX : ContMDiffAt I' I.tangent m (fun z ↦ (⟨σ z, X (σ z)⟩ : TangentBundle I N)) y)
    (hqσ : ∀ᶠ z in 𝓝 y, q (σ z) = z) :
    ContMDiffAt I' I'.tangent m
      (fun z ↦ (⟨z, mfderiv I I' q (σ z) (X (σ z))⟩ : TangentBundle I' M)) y :=
  hq.contMDiffAt_mk_mfderiv hmn hX hqσ

/-- Let `q : N → M` be `C^n`, with `m + 1 ≤ n`, let `σ` be a section of `q` over `s`, and let `X`
be a vector field on `N` such that `z ↦ (σ z, X (σ z))` is `C^m` on `s`. Then the vector field
`z ↦ dq_{σ z} (X (σ z))` on `M` is `C^m` on `s`. -/
theorem ContMDiff.contMDiffOn_mfderiv_section {σ : M → N} {X : Π x : N, TangentSpace I x}
    {s : Set M} (hq : ContMDiff I I' n q) (hmn : m + 1 ≤ n)
    (hX : ContMDiffOn I' I.tangent m (fun z ↦ (⟨σ z, X (σ z)⟩ : TangentBundle I N)) s)
    (hqσ : ∀ z ∈ s, q (σ z) = z) :
    ContMDiffOn I' I'.tangent m
      (fun z ↦ (⟨z, mfderiv I I' q (σ z) (X (σ z))⟩ : TangentBundle I' M)) s := fun y hy ↦
  ((hq.contMDiffAt.contMDiffAt_tangentMap (X := ⟨σ y, X (σ y)⟩) hmn).comp_contMDiffWithinAt y
    (hX y hy)).congr (fun z hz ↦ TotalSpace.mk_cast (hqσ z hz) (mfderiv I I' q (σ z) (X (σ z))))
    (TotalSpace.mk_cast (hqσ y hy) (mfderiv I I' q (σ y) (X (σ y))))

/-- Let `q : N → M` be `C^n`, with `m + 1 ≤ n`, let `σ` be a section of `q`, and let `X` be a
vector field on `N` such that `z ↦ (σ z, X (σ z))` is `C^m`. Then the vector field
`z ↦ dq_{σ z} (X (σ z))` on `M` is `C^m`. -/
theorem ContMDiff.contMDiff_mfderiv_section {σ : M → N} {X : Π x : N, TangentSpace I x}
    (hq : ContMDiff I I' n q) (hmn : m + 1 ≤ n)
    (hX : ContMDiff I' I.tangent m (fun z ↦ (⟨σ z, X (σ z)⟩ : TangentBundle I N)))
    (hqσ : ∀ z, q (σ z) = z) :
    ContMDiff I' I'.tangent m
      (fun z ↦ (⟨z, mfderiv I I' q (σ z) (X (σ z))⟩ : TangentBundle I' M)) := fun y ↦
  hq.contMDiffAt.contMDiffAt_mfderiv_section hmn (hX y) (.of_forall hqσ)

end Pushforward

end
