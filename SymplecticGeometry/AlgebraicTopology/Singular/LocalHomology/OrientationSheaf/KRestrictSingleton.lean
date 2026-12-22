/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Basic

/-!
# The component on a point of a section of the orientation sheaf, through one `eqToHom`

For a manifold `M` without boundary, charted on `E`, the map
`SymplecticGeometry.orientationKSheafKRestrictSingleton` sends a section over an open set `U ∋ x`
of the sheaf of the orientation K-sheaf to its component on `{x}`, in `Hₙ(M, M ∖ {x}; k)`,
`n = dim E`. By definition it is the component `kRestrict U {x}` of the orientation K-sheaf
between `eqToHom`s, the first of which is an identity.

Statements often read this component in another description of `Hₙ(M, M ∖ {x}; k)`, through a
further `eqToHom`, such as one that changes `n`. The lemma
`SymplecticGeometry.orientationKSheafKRestrictSingleton_comp_eqToHom` writes that composite as
`kRestrict U {x}` followed by a single `eqToHom`. The composites involved are well typed only up
to unfolding the sheaf of a K-sheaf, so `simp` cannot reassociate them; the lemma does it once.
-/

public section

open CategoryTheory TopologicalSpace

universe w

namespace SymplecticGeometry

variable (k : Type w) [Ring k] (M : Type w) [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M]

/-- The component on `{x}` of a section of the sheaf of the orientation K-sheaf, read through an
`eqToHom h` out of `Hₙ(M, M ∖ {x}; k)`, is the component `kRestrict U {x}` of the orientation
K-sheaf followed by a single `eqToHom`. -/
theorem orientationKSheafKRestrictSingleton_comp_eqToHom (x : M) (U : Opens M) (hx : x ∈ U)
    {Z : ModuleCat.{w} k}
    (h : TauCeti.localHomology (ModuleCat.of k k) ({x} : Set M) (Module.finrank ℝ E) = Z) :
    haveI := ChartedSpace.locallyCompactSpace E M
    orientationKSheafKRestrictSingleton k M x U hx ≫ eqToHom h =
      (TauCeti.orientationKSheaf (ModuleCat.of k k) M E).obj.kRestrict U {x}
          (Set.singleton_subset_iff.2 hx) ≫
        eqToHom (((congrArg (fun P ↦ P.obj (Opposite.op ({x} : Compacts (TopCat.of M))))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) M E)).trans
          (TauCeti.localHomologyKPresheaf_obj (ModuleCat.of k k) M (Module.finrank ℝ E)
            (Opposite.op ({x} : Compacts (TopCat.of M))))).trans h) := by
  have := ChartedSpace.locallyCompactSpace E M
  rw [orientationKSheafKRestrictSingleton_def]
  -- the composites are well typed only up to unfolding the sheaf of the K-sheaf, which
  -- `Category.assoc` in `simp` does not do, so they are reassociated by hand
  refine (Category.assoc _ _ _).trans <|
    (TopCat.eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp _ _ _).trans <|
    (Category.assoc _ _ _).trans (whisker_eq _ ?_)
  rw [eqToHom_trans, eqToHom_trans]

end SymplecticGeometry

end
