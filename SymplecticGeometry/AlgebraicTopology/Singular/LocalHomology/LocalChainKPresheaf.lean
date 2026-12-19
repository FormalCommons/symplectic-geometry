/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.HomotopyKSheaf
import TauCeti.AlgebraicTopology.Singular.LocalHomology.PureKSheaf

/-!
# Exactness of the K-presheaf of local chains

Tau Ceti's `TauCeti.localChainKPresheaf R Z p` sends a compact set `K` of a space `X` to the
relative singular chains `C_(p - •)(M, M ∖ Z K)`, for a monotone map `Z` from the compact subsets
of `X` to the subsets of `M`. This file reads the exactness of its values off local homology.

## Main results

* `SymplecticGeometry.exactAt_localChainKPresheaf_obj_iff`: the value at `K` is exact in degree
  `i` if and only if `Hₖ(M, M ∖ Z K)` vanishes for every `k` with `p - k = i`. It is Tau Ceti's
  `TauCeti.localChainComplex_extend_exactAt_iff` read through `TauCeti.localChainKPresheaf_obj`.
* `SymplecticGeometry.exactAt_localChainKPresheaf_obj_of_lt`: if `Hₖ(M, M ∖ Z K)` vanishes for
  `k > d`, the value at `K` is exact in every degree `i < p - d`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.6, where these complexes are the relative
  singular chains of Lemma A.6.3.
-/

public section

open CategoryTheory Limits TopologicalSpace TauCeti

universe w v u

namespace SymplecticGeometry

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {X : TopCat.{w}} {M : Type w} [TopologicalSpace M] (Z : Compacts X →o Set M) (p : ℤ)
  (K : (Compacts X)ᵒᵖ)

/-- The relative chains `C_(p - •)(M, M ∖ Z K)`, the value at `K` of
`localChainKPresheaf R Z p`, are exact in degree `i` if and only if the local homology
`Hₖ(M, M ∖ Z K)` vanishes for every `k` with `p - k = i`. -/
theorem exactAt_localChainKPresheaf_obj_iff (i : ℤ) :
    ((localChainKPresheaf R Z p).obj K).ExactAt i ↔
      ∀ k : ℕ, p - k = i → IsZero (localHomology R (Z K.unop) k) := by
  rw [localChainKPresheaf_obj, localChainComplex_extend_exactAt_iff]

/-- If the local homology `Hₖ(M, M ∖ Z K)` vanishes for every `k > d`, the relative chains
`C_(p - •)(M, M ∖ Z K)`, the value at `K` of `localChainKPresheaf R Z p`, are exact in every
degree `i < p - d`. -/
theorem exactAt_localChainKPresheaf_obj_of_lt {d : ℕ}
    (h : ∀ k : ℕ, d < k → IsZero (localHomology R (Z K.unop) k)) {i : ℤ} (hi : i < p - d) :
    ((localChainKPresheaf R Z p).obj K).ExactAt i :=
  (exactAt_localChainKPresheaf_obj_iff R Z p K i).2 fun k hk ↦ h k (by omega)

end SymplecticGeometry

end
