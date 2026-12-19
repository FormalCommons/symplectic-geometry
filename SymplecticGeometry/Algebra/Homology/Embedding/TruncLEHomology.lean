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
`e.f i` (Tau Ceti's `HomologicalComplex.truncLE'HomologyIso`, natural in `K`). This file states
for `truncLE'` the counterparts of Mathlib's `acyclic_truncLE_iff_isSupportedOutside` and
`quasiIso_truncLEMap_iff`:

* `HomologicalComplex.acyclic_truncLE'_iff`: `K.truncLE' e` is acyclic if and only if `K` is
  exact in every degree `e.f i`, with the corollary `HomologicalComplex.Acyclic.truncLE'`;
* `HomologicalComplex.quasiIsoAt_truncLE'Map_iff`: `truncLE'Map φ e` is a quasi-isomorphism in
  degree `i` if and only if `φ` is one in degree `e.f i`;
* `HomologicalComplex.quasiIso_truncLE'Map_iff`: `truncLE'Map φ e` is a quasi-isomorphism if and
  only if `φ` is one in every degree `e.f i`, with the corollary
  `HomologicalComplex.quasiIso_truncLE'Map` for a quasi-isomorphism `φ`.
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  {K L : HomologicalComplex C c'} (e : c.Embedding c') [e.IsTruncLE]
  [∀ i', K.HasHomology i'] [∀ i', L.HasHomology i']

/-- The canonical truncation `K.truncLE' e` is acyclic if and only if `K` is exact in every
degree `e.f i`. -/
theorem acyclic_truncLE'_iff : (K.truncLE' e).Acyclic ↔ ∀ i, K.ExactAt (e.f i) :=
  forall_congr' fun i ↦ by
    rw [exactAt_iff_isZero_homology, exactAt_iff_isZero_homology]
    exact (K.truncLE'HomologyIso e i).isZero_iff

/-- The canonical truncation `K.truncLE' e` of an acyclic complex `K` is acyclic. -/
theorem Acyclic.truncLE' (hK : K.Acyclic) : (K.truncLE' e).Acyclic :=
  (acyclic_truncLE'_iff e).2 fun i ↦ hK (e.f i)

/-- The canonical truncation `truncLE'Map φ e` is a quasi-isomorphism in degree `i` if and only
if `φ` is a quasi-isomorphism in degree `e.f i`. -/
theorem quasiIsoAt_truncLE'Map_iff (φ : K ⟶ L) (i : ι) :
    QuasiIsoAt (truncLE'Map φ e) i ↔ QuasiIsoAt φ (e.f i) := by
  rw [quasiIsoAt_iff_isIso_homologyMap, quasiIsoAt_iff_isIso_homologyMap,
    (Iso.eq_comp_inv _).2 (truncLE'HomologyIso_hom_naturality φ i)]
  simp

/-- The canonical truncation `truncLE'Map φ e` is a quasi-isomorphism if and only if `φ` is a
quasi-isomorphism in every degree `e.f i`. -/
theorem quasiIso_truncLE'Map_iff (φ : K ⟶ L) :
    QuasiIso (truncLE'Map φ e) ↔ ∀ i, QuasiIsoAt φ (e.f i) := by
  simp [quasiIso_iff, quasiIsoAt_truncLE'Map_iff]

/-- The canonical truncation `truncLE'Map φ e` of a quasi-isomorphism `φ` is a
quasi-isomorphism. -/
theorem quasiIso_truncLE'Map (φ : K ⟶ L) [QuasiIso φ] : QuasiIso (truncLE'Map φ e) :=
  (quasiIso_truncLE'Map_iff e φ).2 fun _ ↦ inferInstance

end HomologicalComplex
