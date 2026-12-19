/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks

/-!
# The groupoid of curves with unordered auxiliary marks

Basic API for Tau Ceti's groupoid of marked nodal curves with unordered auxiliary marks,
`TauCeti.NodalGluing.AuxiliaryMarkedCurve.unorderedAuxiliaryIsomorphismGroupoid`, that Tau Ceti's
file `TauCeti/AlgebraicGeometry/Curves/NodalGluing/AuxiliaryMarks.lean` does not have yet: the
identity and a composite as functions on the normalizations
(`TauCeti.NodalGluing.AuxiliaryMarkedCurve.id_apply`,
`TauCeti.NodalGluing.AuxiliaryMarkedCurve.comp_apply`).
-/

public section

open CategoryTheory
open scoped Manifold ContDiff

namespace TauCeti.NodalGluing.AuxiliaryMarkedCurve

universe u v w

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {N R : Type*} {C C' C'' : AuxiliaryMarkedCurve.{u, v, w} I n N R}

/-- The identity arrow of a curve is the identity of its normalization. -/
@[simp]
theorem id_apply (C : AuxiliaryMarkedCurve.{u, v, w} I n N R) (x : Σ i, C.X i) :
    DFunLike.coe (F := AuxiliaryIso I n C.marking C.marking) (𝟙 C) x = x := by
  rw [id_def, AuxiliaryIso.refl_apply]

/-- A composite of arrows of curves applies the first arrow, then the second. -/
@[simp]
theorem comp_apply (e : C ⟶ C') (e' : C' ⟶ C'') (x : Σ i, C.X i) :
    DFunLike.coe (F := AuxiliaryIso I n C.marking C''.marking) (e ≫ e') x =
      DFunLike.coe (F := AuxiliaryIso I n C'.marking C''.marking) e'
        (DFunLike.coe (F := AuxiliaryIso I n C.marking C'.marking) e x) := by
  rw [comp_def, AuxiliaryIso.trans_apply]

end TauCeti.NodalGluing.AuxiliaryMarkedCurve

end
