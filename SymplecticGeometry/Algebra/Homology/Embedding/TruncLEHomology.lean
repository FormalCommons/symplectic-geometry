/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
import TauCeti.Algebra.Homology.Embedding.TruncLE

/-!
# The homology of the canonical truncation `truncLE'`

For an embedding `e : c.Embedding c'` with `e.IsTruncLE`, Mathlib's canonical truncation
`K.truncLE' e` is a complex of shape `c` whose homology in degree `i` is that of `K` in degree
`e.f i` (Tau Ceti's `HomologicalComplex.truncLE'HomologyIso`, natural in `K`). This file draws
the two consequences that Mathlib states for `truncLE` but not for `truncLE'`:

* `HomologicalComplex.Acyclic.truncLE'`: the truncation of an acyclic complex is acyclic;
* `HomologicalComplex.quasiIso_truncLE'Map`: the truncation of a quasi-isomorphism is a
  quasi-isomorphism.
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  {K L : HomologicalComplex C c'} (e : c.Embedding c') [e.IsTruncLE]
  [∀ i', K.HasHomology i'] [∀ i', L.HasHomology i']

/-- The canonical truncation `K.truncLE' e` of an acyclic complex `K` is acyclic. -/
theorem Acyclic.truncLE' (hK : K.Acyclic) : (K.truncLE' e).Acyclic := fun i ↦
  (exactAt_iff_isZero_homology _ _).2
    ((hK (e.f i)).isZero_homology.of_iso (K.truncLE'HomologyIso e i))

/-- The canonical truncation `truncLE'Map φ e` of a quasi-isomorphism `φ` is a
quasi-isomorphism. -/
theorem quasiIso_truncLE'Map (φ : K ⟶ L) [QuasiIso φ] : QuasiIso (truncLE'Map φ e) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap,
    (Iso.eq_comp_inv _).2 (truncLE'HomologyIso_hom_naturality φ i)]
  infer_instance

end HomologicalComplex
