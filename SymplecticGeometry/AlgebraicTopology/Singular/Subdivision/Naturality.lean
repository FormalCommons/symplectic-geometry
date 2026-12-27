/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.AlgebraicTopology.Singular.Subdivision.Basic

/-!
# Naturality of the barycentric subdivision on single chains

Tau Ceti's barycentric subdivision of singular chains, `TauCeti.singularSubdivisionX`, is natural
in the space: this is the `naturality` field of the natural transformation
`TauCeti.singularSubdivision`. This file states that naturality, and the compatibility of the
subdivision with the identification `HomologicalComplex.XIsoOfEq` of equal degrees, on a single
chain with coefficients in a ring `k`:

* `TauCeti.singularChains_map_f_singularSubdivisionX`: pushing the subdivision of a chain forward
  along a continuous map is subdividing the pushforward of the chain;
* `TauCeti.XIsoOfEq_hom_singularSubdivisionX`: moving the subdivision of a chain to an equal
  degree is subdividing the moved chain.

Tau Ceti's `singularChains k` of a space `X` is, by definition, the chain complex of the singular
simplicial set of `X` with coefficients in `k` on which `singularSubdivisionX` acts, so both sides
of these statements live in the same module.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1, proof of
  Proposition 2.21.
-/

public section

open CategoryTheory

universe u

namespace TauCeti

variable {k : Type u} [Ring k]

/-- The barycentric subdivision of singular chains is natural in the space, on a single chain:
for a continuous map `g : X ⟶ Y` and an `n`-chain `c` of `X`, the pushforward along `g` of the
subdivision of `c` is the subdivision of the pushforward of `c`. -/
theorem singularChains_map_f_singularSubdivisionX {X Y : TopCat.{u}} (g : X ⟶ Y) {n : ℕ}
    (c : ((singularChains k).obj X).X n) :
    (((singularChains k).map g).f n).hom ((singularSubdivisionX (ModuleCat.of k k) X n).hom c) =
      (singularSubdivisionX (ModuleCat.of k k) Y n).hom
        ((((singularChains k).map g).f n).hom c) := by
  have h := HomologicalComplex.congr_hom ((singularSubdivision (ModuleCat.of k k)).naturality g) n
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, singularSubdivision_app,
    singularSubdivision_app, singularSubdivisionChainMap_f, singularSubdivisionChainMap_f] at h
  exact (ConcreteCategory.congr_hom h c).symm

/-- The barycentric subdivision of singular chains commutes with the identification of equal
degrees: for `h : n = m` and an `n`-chain `c` of `X`, moving the subdivision of `c` to the degree
`m` along `HomologicalComplex.XIsoOfEq` is subdividing `c` moved to the degree `m`. -/
theorem XIsoOfEq_hom_singularSubdivisionX {X : TopCat.{u}} {n m : ℕ} (h : n = m)
    (c : ((singularChains k).obj X).X n) :
    (((singularChains k).obj X).XIsoOfEq h).hom.hom
        ((singularSubdivisionX (ModuleCat.of k k) X n).hom c) =
      (singularSubdivisionX (ModuleCat.of k k) X m).hom
        ((((singularChains k).obj X).XIsoOfEq h).hom.hom c) := by
  have h' := HomologicalComplex.XIsoOfEq_hom_naturality
    ((singularSubdivision (ModuleCat.of k k)).app X) h
  rw [singularSubdivision_app, singularSubdivisionChainMap_f, singularSubdivisionChainMap_f] at h'
  exact ConcreteCategory.congr_hom h' c

end TauCeti

end
