/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Smooth vector fields as maps into the tangent bundle

A `C^n` section `X` of the tangent bundle of `M`, bundled as a term of
`Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯`, gives a `C^n` map `x ↦ ⟨x, X x⟩` from `M` to
`TangentBundle I M`. Lemmas about unbundled vector fields usually take this smoothness, for the
model `I.tangent`, as a hypothesis. `ContMDiffSection.contMDiff_tangentBundle` states it in that
form and is tagged `@[simp]`, so that `simp` discharges such hypotheses for bundled fields.

For sums, differences, negations and scalar multiples of fields given as functions, Mathlib's
`ContMDiff.add_section`, `ContMDiff.sub_section`, `ContMDiff.neg_section`,
`ContMDiff.const_smul_section` and `ContMDiff.smul_section` give the smoothness, with the field
written as an operation on functions, such as `(X + Y) x`. Before it tries to discharge a side
goal, `simp` rewrites `(X + Y) x` to `X x + Y x`, and then those lemmas no longer match. The
lemmas below restate them with the field taken pointwise (`X x + Y x`, `c • X x`, …), in the
form `simp` leaves. Tagged `@[simp]`, they let `simp` prove, for instance, that `c • ⇑X - ⇑Y` is
smooth for bundled fields `X` and `Y`.

## Main results

* `ContMDiffSection.contMDiff_tangentBundle`: a bundled `C^n` vector field is `C^n` as a map into
  the tangent bundle.
* `ContMDiff.add_section_tangentBundle`, `ContMDiff.sub_section_tangentBundle`,
  `ContMDiff.neg_section_tangentBundle`, `ContMDiff.const_smul_section_tangentBundle`,
  `ContMDiff.smul_section_tangentBundle`: sums, differences, negations and scalar multiples of
  `C^n` vector fields are `C^n` as maps into the tangent bundle.
-/

public section

open Bundle
open scoped Manifold

namespace ContMDiffSection

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {n : WithTop ℕ∞}

/-- A `C^n` vector field, bundled as a section of the tangent bundle, is `C^n` as the map
`x ↦ ⟨x, X x⟩` from `M` to `TangentBundle I M`. -/
@[simp]
theorem contMDiff_tangentBundle (X : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I I.tangent n (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) :=
  X.contMDiff

end ContMDiffSection

namespace ContMDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {n : WithTop ℕ∞} {X Y : (x : M) → TangentSpace I x}

/-- The sum of two `C^n` vector fields is `C^n` as a map into the tangent bundle. -/
@[simp]
theorem add_section_tangentBundle
    (hX : ContMDiff I I.tangent n (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hY : ContMDiff I I.tangent n (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M))) :
    ContMDiff I I.tangent n (fun x ↦ (⟨x, X x + Y x⟩ : TangentBundle I M)) :=
  hX.add_section hY

/-- The difference of two `C^n` vector fields is `C^n` as a map into the tangent bundle. -/
@[simp]
theorem sub_section_tangentBundle
    (hX : ContMDiff I I.tangent n (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hY : ContMDiff I I.tangent n (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M))) :
    ContMDiff I I.tangent n (fun x ↦ (⟨x, X x - Y x⟩ : TangentBundle I M)) :=
  hX.sub_section hY

/-- The negation of a `C^n` vector field is `C^n` as a map into the tangent bundle. -/
@[simp]
theorem neg_section_tangentBundle
    (hX : ContMDiff I I.tangent n (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) :
    ContMDiff I I.tangent n (fun x ↦ (⟨x, -X x⟩ : TangentBundle I M)) :=
  hX.neg_section

/-- A constant multiple of a `C^n` vector field is `C^n` as a map into the tangent bundle. -/
@[simp]
theorem const_smul_section_tangentBundle (c : 𝕜)
    (hX : ContMDiff I I.tangent n (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) :
    ContMDiff I I.tangent n (fun x ↦ (⟨x, c • X x⟩ : TangentBundle I M)) :=
  hX.const_smul_section

/-- The product of a `C^n` function and a `C^n` vector field is `C^n` as a map into the tangent
bundle. -/
@[simp]
theorem smul_section_tangentBundle {f : M → 𝕜} (hf : ContMDiff I 𝓘(𝕜) n f)
    (hX : ContMDiff I I.tangent n (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) :
    ContMDiff I I.tangent n (fun x ↦ (⟨x, f x • X x⟩ : TangentBundle I M)) :=
  hf.smul_section hX

end ContMDiff

end
