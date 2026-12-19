/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Relative

/-!
# Homology of the relative singular chain functor

Tau Ceti's relative singular chain functor `TopPair.singularChainComplexFunctor C` sends a
coefficient object `R` and a topological pair `P` to the relative chains of `P`, but only up to
unfolding (`TopPair.singularChainComplexFunctor_obj_obj`). This file gives the resulting
isomorphism between the homology of `((TopPair.singularChainComplexFunctor C).obj R).obj P` in
degree `n` and the relative singular homology `P.singularHomology R n`
(`TopPair.singularChainComplexFunctorHomologyIso`), so that results on relative singular homology
apply to the homology of complexes built with the functor.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v u

namespace TopPair

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  [CategoryWithHomology C]

/-- The homology in degree `n` of the relative singular chains of `P`, as the functor
`TopPair.singularChainComplexFunctor C` gives them, is the relative singular homology of `P`. -/
def singularChainComplexFunctorHomologyIso (P : TopPair.{w}) (R : C) (n : ℕ) :
    (((singularChainComplexFunctor C).obj R).obj P).homology n ≅ P.singularHomology R n :=
  eqToIso (by rw [singularChainComplexFunctor_obj_obj])

/-- The isomorphism `TopPair.singularChainComplexFunctorHomologyIso` is the transport along
`TopPair.singularChainComplexFunctor_obj_obj`. -/
theorem singularChainComplexFunctorHomologyIso_hom (P : TopPair.{w}) (R : C) (n : ℕ) :
    (singularChainComplexFunctorHomologyIso P R n).hom =
      eqToHom (by rw [singularChainComplexFunctor_obj_obj]) :=
  (rfl)

end TopPair

end
