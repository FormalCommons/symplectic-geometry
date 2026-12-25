/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.Homeomorph.Defs
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus
import SymplecticGeometry.Topology.Homeomorph.Subtype.Univ

/-!
# The zero locus of an empty family of polynomials

Tau Ceti's `TauCeti.complexProjectiveZeroLocus_of_isEmpty` says that an empty family of
homogeneous equations cuts out all of `ℙ ℂ (Fin N → ℂ)`. This file bundles that equality of sets
as a homeomorphism of the zero locus, as a subspace, with the whole projective space.

## Main definitions

* `TauCeti.complexProjectiveZeroLocusHomeomorphOfIsEmpty`: for an empty index type, the zero
  locus `complexProjectiveZeroLocus p` is homeomorphic to `ℙ ℂ (Fin N → ℂ)`, by the inclusion.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace TauCeti

variable {N : ℕ} {ι : Type*} [IsEmpty ι]

/-- For an empty family `p`, the inclusion of the zero locus `complexProjectiveZeroLocus p` into
`ℙ ℂ (Fin N → ℂ)` is a homeomorphism, since the zero locus is the whole space. -/
noncomputable def complexProjectiveZeroLocusHomeomorphOfIsEmpty (p : ι → MvPolynomial (Fin N) ℂ) :
    complexProjectiveZeroLocus p ≃ₜ ℙ ℂ (Fin N → ℂ) :=
  Homeomorph.subtypeUnivEquiv
    (Set.eq_univ_iff_forall.1 (complexProjectiveZeroLocus_of_isEmpty p))

@[simp]
theorem complexProjectiveZeroLocusHomeomorphOfIsEmpty_apply (p : ι → MvPolynomial (Fin N) ℂ)
    (x : complexProjectiveZeroLocus p) :
    complexProjectiveZeroLocusHomeomorphOfIsEmpty p x = x :=
  (rfl)

@[simp]
theorem coe_complexProjectiveZeroLocusHomeomorphOfIsEmpty_symm_apply
    (p : ι → MvPolynomial (Fin N) ℂ) (L : ℙ ℂ (Fin N → ℂ)) :
    ((complexProjectiveZeroLocusHomeomorphOfIsEmpty p).symm L : ℙ ℂ (Fin N → ℂ)) = L :=
  (rfl)

end TauCeti

end
