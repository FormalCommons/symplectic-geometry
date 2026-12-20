/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ModelCategory.Lifting
import Mathlib.CategoryTheory.Abelian.Exact
import SymplecticGeometry.Algebra.Homology.HomotopyCategory.KProjective
import SymplecticGeometry.Algebra.Homology.ShortComplex.LiftingProperties
import TauCeti.Algebra.Homology.Embedding.CochainComplex

/-!
# Lifting monomorphisms with projective cokernel against surjective quasi-isomorphisms

Let `C` be an abelian category and `i : A ⟶ B` a monomorphism of cochain complexes in `C`
whose cokernel `Q` is projective in each degree. This file shows that `i` has the left lifting
property with respect to every morphism `p : X ⟶ Y` that is an epimorphism and a
quasi-isomorphism, when `Q` is K-projective, and in particular when `Q` is bounded above. These
are the cofibrations and the trivial fibrations of the projective model structure on cochain
complexes.

## Main results

* `CochainComplex.hasLiftingProperty_of_isKProjective`: the lifting property when the cokernel is
  projective in each degree and K-projective.
* `CochainComplex.hasLiftingProperty_of_isStrictlyLE`: the lifting property when the cokernel is
  projective in each degree and bounded above.
* `CochainComplex.hasLiftingProperty_of_isStrictlyLE_of_projective_cokernel_f`: the lifting
  property for a morphism that is a monomorphism in each degree, with projective cokernels in
  each degree, and whose target is bounded above.

The bound cannot be dropped from the second statement. Over `ZMod 4`, let `K` be the complex
with `ZMod 4` in each degree and multiplication by `2` as differential. It is acyclic and
projective in each degree, but `𝟙 K` is not homotopic to zero, so `0 ⟶ K` has no lift against
the epimorphic quasi-isomorphism onto `K` from the shifted mapping cone of `𝟙 K`.

## Implementation notes

The proof is the dual of that of Mathlib's private lemma `lifting` in
`Mathlib.Algebra.Homology.ModelCategory.Injective` (the lifting property of the model structure
on bounded below complexes), and of Tau Ceti's `CochainComplex.hasLiftingProperty_of_forall_eq_δ`.
In each degree the square has a lift, because the short exact sequence `A.X n ⟶ B.X n ⟶ Q.X n`
has a projective cokernel (`CategoryTheory.ShortComplex.ShortExact.hasLiftingProperty_f`). These
lifts are corrected into a morphism of complexes by Mathlib's `CochainComplex.Lifting.hasLift`,
once the obstruction cocycle `CochainComplex.Lifting.cocycle₁`, from `Q` to the kernel of `p`, is
a coboundary. That kernel is acyclic, since `p` is an epimorphism and a quasi-isomorphism, so the
cocycle is a coboundary when `Q` is K-projective (`CochainComplex.IsKProjective.eq_δ_of_cocycle`).
A bounded above complex of projectives is K-projective by Mathlib's
`CochainComplex.isKProjective_of_projective`.

## References

* [D. G. Quillen, *Homotopical algebra*, §I.1, Example A][Quillen1967]
-/

public section

namespace CochainComplex

open CategoryTheory Limits HomComplex

variable {C : Type*} [Category* C] [Abelian C]

/-- Let `i : A ⟶ B` be a monomorphism of cochain complexes, with a cokernel `Q` that is
projective in each degree and K-projective. Then `i` has the left lifting property with respect
to every morphism `p` that is an epimorphism and a quasi-isomorphism. -/
theorem hasLiftingProperty_of_isKProjective {A B X Y Q : CochainComplex C ℤ} (i : A ⟶ B)
    (p : X ⟶ Y) [Mono i] [Epi p] [QuasiIso p] {π : B ⟶ Q} {hπ : i ≫ π = 0}
    (hQ : IsColimit (CokernelCofork.ofπ π hπ)) [∀ n, Projective (Q.X n)] [Q.IsKProjective] :
    HasLiftingProperty i p where
  sq_hasLift {t b} sq := by
    have sq' (n : ℤ) : CommSq (t.f n) (i.f n) (p.f n) (b.f n) :=
      sq.map (HomologicalComplex.eval _ _ n)
    -- in each degree, `i` is the first map of a short exact sequence with projective third term
    have (n : ℤ) : (sq' n).HasLift := by
      have hQn := (CokernelCofork.isColimitMapCoconeEquiv _ _).toFun
        (isColimitOfPreserves (HomologicalComplex.eval _ _ n) hQ)
      let S := ShortComplex.mk (i.f n) (π.f n) (by simp [← HomologicalComplex.comp_f, hπ])
      have hS : S.ShortExact :=
        .mk' (S.exact_of_g_is_cokernel hQn) inferInstance (Cofork.IsColimit.epi hQn)
      have : Projective S.X₃ := ‹∀ n, Projective (Q.X n)› n
      have := hS.hasLiftingProperty_f (p.f n)
      infer_instance
    have hK : (kernel p).Acyclic :=
      (ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel p) inferInstance
        (inferInstance : Epi p)).acyclic_X₁ (by dsimp; infer_instance)
    obtain ⟨α, hα⟩ := IsKProjective.eq_δ_of_cocycle
      (Lifting.cocycle₁ sq (fun n ↦ { l := (sq' n).lift }) hQ (kernelIsKernel p)
        (hι := kernel.condition p)) hK 0 (by simp)
    exact Lifting.hasLift sq _ hQ (kernelIsKernel p) α hα

/-- Let `i : A ⟶ B` be a monomorphism of cochain complexes, with a cokernel `Q` that is
projective in each degree and bounded above. Then `i` has the left lifting property with respect
to every morphism `p` that is an epimorphism and a quasi-isomorphism. -/
theorem hasLiftingProperty_of_isStrictlyLE {A B X Y Q : CochainComplex C ℤ} (i : A ⟶ B)
    (p : X ⟶ Y) [Mono i] [Epi p] [QuasiIso p] {π : B ⟶ Q} {hπ : i ≫ π = 0}
    (hQ : IsColimit (CokernelCofork.ofπ π hπ)) [∀ n, Projective (Q.X n)] (d : ℤ)
    [Q.IsStrictlyLE d] :
    HasLiftingProperty i p :=
  have := isKProjective_of_projective Q d
  hasLiftingProperty_of_isKProjective i p hQ

/-- Let `i : A ⟶ B` be a morphism of cochain complexes that is a monomorphism in each degree,
with a projective cokernel in each degree, and whose target `B` is bounded above. Then `i` has
the left lifting property with respect to every morphism `p` that is an epimorphism and a
quasi-isomorphism. -/
theorem hasLiftingProperty_of_isStrictlyLE_of_projective_cokernel_f
    {A B X Y : CochainComplex C ℤ} (i : A ⟶ B) (p : X ⟶ Y) [∀ n, Mono (i.f n)] [Epi p]
    [QuasiIso p] [∀ n, Projective (cokernel (i.f n))] (d : ℤ) [B.IsStrictlyLE d] :
    HasLiftingProperty i p := by
  have : Mono i := HomologicalComplex.mono_of_mono_f _ inferInstance
  -- in each degree, the cokernel of `i` is the cokernel of `i.f n`
  have (n : ℤ) : Projective ((cokernel i).X n) :=
    .of_iso (PreservesCokernel.iso (HomologicalComplex.eval _ _ n) i).symm
      (inferInstanceAs (Projective (cokernel (i.f n))))
  have (n : ℤ) : Epi ((cokernel.π i).f n) :=
    inferInstanceAs (Epi ((HomologicalComplex.eval _ _ n).map _))
  have := isStrictlyLE_of_epi (cokernel.π i) d
  exact hasLiftingProperty_of_isStrictlyLE i p (cokernelIsCokernel i)
    (hπ := cokernel.condition i) d

end CochainComplex

end
