/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Restriction

/-!
# Abstract simplicial complexes

Supplementary API for Mathlib's abstract simplicial complexes.

## Main results

* `PreAbstractSimplicialComplex.mem_addSingletons`: the faces of
  `PreAbstractSimplicialComplex.addSingletons ι K` are the faces of `K` and the singletons.
* `PreAbstractSimplicialComplex.restrict_map_val`: relabeling a precomplex on a set `S` into the
  ambient type and restricting back to `S` gives it back; Tau Ceti's
  `PreAbstractSimplicialComplex.map_val_restrict` is the other composite.
-/

public section

namespace PreAbstractSimplicialComplex

variable {ι : Type*}

/-- A finite set is a face of `addSingletons ι K` exactly when it is a face of `K` or a
singleton. -/
@[simp]
theorem mem_addSingletons (K : PreAbstractSimplicialComplex ι) {t : Finset ι} :
    t ∈ addSingletons ι K ↔ t ∈ K ∨ ∃ v, t = {v} :=
  Iff.rfl

/-- Relabeling a precomplex on `S` into `ι` and restricting back to `S` gives it back. -/
@[simp]
theorem restrict_map_val [DecidableEq ι] {S : Set ι} (L : PreAbstractSimplicialComplex S) :
    (L.map Subtype.val).restrict S = L :=
  SetLike.ext fun σ => by rw [mem_restrict_iff, image_mem_map_iff Subtype.val_injective]

end PreAbstractSimplicialComplex

end
