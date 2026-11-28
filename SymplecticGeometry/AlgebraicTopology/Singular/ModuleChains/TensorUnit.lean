/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic

/-!
# Singular homology with coefficients in the tensor unit

For a commutative ring `k`, the Kronecker pairing and Poincaré duality take singular homology
with coefficients in the tensor unit `𝟙_ (ModuleCat k)`, while Tau Ceti's element-level interface
(`TauCeti.singularChains`, `ContinuousMap.singularHomologyMap`) uses the coefficients
`ModuleCat.of k k`. The two agree by definition, but not up to reducible unfolding, so that Tau
Ceti's `TauCeti.singularHomologyFunctor_obj_obj` and
`ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map` do not apply to the first. This
file states the identification in the form with `𝟙_ (ModuleCat k)`:

* `TauCeti.singularHomologyFunctor_obj_tensorUnit_obj`: the singular homology of `X` with
  coefficients `𝟙_ (ModuleCat k)` is the homology of `TauCeti.singularChains k`;
* `ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_tensorUnit_map`: so are the maps
  induced by a continuous map.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicTopology

universe u

namespace TauCeti

variable (k : Type u) [CommRing k]

/-- Singular homology with coefficients in the tensor unit `𝟙_ (ModuleCat k)` is the homology of
the singular chains `singularChains k`. -/
theorem singularHomologyFunctor_obj_tensorUnit_obj (X : TopCat.{u}) (i : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} k) i).obj (𝟙_ (ModuleCat.{u} k))).obj X =
      ((singularChains k).obj X).homology i :=
  rfl

end TauCeti

namespace ContinuousMap

open TauCeti

variable (k : Type u) [CommRing k] (n : ℕ)

/-- The map induced on the homology of `singularChains k` by a continuous map `g` is the map of the
singular homology functor with coefficients `𝟙_ (ModuleCat k)` on `TopCat.ofHom g`. -/
theorem singularHomologyMap_eq_singularHomologyFunctor_tensorUnit_map {Y Z : Type u}
    [TopologicalSpace Y] [TopologicalSpace Z] (g : C(Y, Z)) :
    singularHomologyMap k n g =
      (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ (ModuleCat.{u} k))).map
        (TopCat.ofHom g)).hom :=
  rfl

end ContinuousMap

end
