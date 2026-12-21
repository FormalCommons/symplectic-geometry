/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Sheaves.KSheaf.ToPresheaf

/-!
# Components of sections of the presheaf of a K-presheaf along equal compact sets

For a K-presheaf `F` on `X`, a section of `F.toPresheaf` over an open set `U` has a component
`F.kRestrict U K h` in `F(K)` for each compact `K ⊆ U` (Tau Ceti's `TopCat.KPresheaf.kRestrict`).
When `K = K'`, the values `F(K)` and `F(K')` are identified by `eqToHom`, and
`TopCat.KPresheaf.kRestrict_comp_eqToHom` says that this identification carries the component on
`K` to the component on `K'`. A compact set is often given as an image, such as the image
`j(L)` of a compact `L` under a map `j`, that is only propositionally equal to the compact set one
reads the component on, such as `{j x}` for `L = {x}`; the lemma passes between the two.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.1 (the presheaf of a K-presheaf).
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u v w

namespace TopCat.KPresheaf

variable {C : Type u} [Category.{v} C] {X : TopCat.{w}} [Limits.HasLimitsOfSize.{w, w} C]

/-- For equal compact sets `K = K'` inside an open set `U`, the component on `K` of a section of
`F.toPresheaf` over `U`, carried to `F(K')` by the `eqToHom` that `K = K'` gives, is its component
on `K'`. -/
@[reassoc]
theorem kRestrict_comp_eqToHom (F : KPresheaf C X) (U : Opens X) {K K' : Compacts X}
    (h : K = K') (hK : (K : Set X) ⊆ U) (hK' : (K' : Set X) ⊆ U) :
    F.kRestrict U K hK ≫ eqToHom (congrArg (fun K ↦ F.obj (op K)) h) = F.kRestrict U K' hK' := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

end TopCat.KPresheaf
