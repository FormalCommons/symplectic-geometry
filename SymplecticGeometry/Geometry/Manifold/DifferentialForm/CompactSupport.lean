/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Manifold.DifferentialForm.Support

/-!
# Compactly supported complex-valued differential forms

Tau Ceti's `TauCeti.compactlySupportedForms` is the real subspace of compactly supported smooth
real-valued forms. This file gives its counterpart for complex-valued forms, a complex subspace
`SymplecticGeometry.complexCompactlySupportedForms I M k` of `TauCeti.SmoothForm I M ℂ k`. It
needs no metric and no measure.

Its closure under complex scalars rests on `TauCeti.SmoothForm.tsupport_smul_subset`: multiplying
a smooth form by a scalar acting on its coefficients, such as a complex number on a complex-valued
form, does not enlarge its topological support. Tau Ceti's `TauCeti.RoughForm.tsupport_smul_subset`
states this for real scalars only.

The definition follows Tau Ceti's `TauCeti.compactlySupportedForms` and
`TauCeti.mem_compactlySupportedForms` (`Geometry/Manifold/DeRham/CompactSupport.lean`).

## Main definitions

* `SymplecticGeometry.complexCompactlySupportedForms I M k`: the compactly supported smooth
  complex-valued `k`-forms, a complex subspace of all smooth complex-valued `k`-forms.

## Main results

* `TauCeti.SmoothForm.tsupport_smul_subset`: a scalar multiple of a smooth form has support in
  that of the form.
* `SymplecticGeometry.mem_complexCompactlySupportedForms`: membership is compactness of the
  topological support.
-/

public section

open scoped Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {k : ℕ}

namespace TauCeti.SmoothForm

variable {F S : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Monoid S]
  [DistribMulAction S F] [ContinuousConstSMul S F] [SMulCommClass ℝ S F]

/-- A scalar multiple `c • φ` of a smooth form, for a scalar acting on the coefficients, has
topological support contained in that of `φ`. -/
theorem tsupport_smul_subset (c : S) (φ : SmoothForm I M F k) :
    _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) (c • φ).val ⊆
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) φ.val := by
  refine closure_mono fun x hx h ↦ hx ?_
  rw [smul_toRoughForm, Pi.smul_apply, show φ.val x = 0 from h, smul_zero]
  -- The zero of the fibre at `x` is, by definition, that of the model `E [⋀^Fin k]→L[ℝ] F`.
  rfl

end TauCeti.SmoothForm

namespace SymplecticGeometry

variable (I M) in
/-- The complex subspace of smooth complex-valued `k`-forms with compact topological support. -/
def complexCompactlySupportedForms (k : ℕ) : Submodule ℂ (TauCeti.SmoothForm I M ℂ k) where
  carrier := {φ | IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℂ) φ.val)}
  add_mem' := TauCeti.RoughForm.isCompact_tsupport_add
  zero_mem' := TauCeti.RoughForm.isCompact_tsupport_zero
  smul_mem' c φ hφ := hφ.of_isClosed_subset
    (_root_.isClosed_tsupport (α := E [⋀^Fin k]→L[ℝ] ℂ) _)
    (TauCeti.SmoothForm.tsupport_smul_subset c φ)

/-- A smooth complex-valued form is compactly supported when its topological support is
compact. -/
@[simp]
theorem mem_complexCompactlySupportedForms {φ : TauCeti.SmoothForm I M ℂ k} :
    φ ∈ complexCompactlySupportedForms I M k ↔
      IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℂ) φ.val) :=
  Iff.rfl

end SymplecticGeometry

end
