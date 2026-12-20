/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.Topology.Category.TopCat.Quotient
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Topology.Algebra.ProperAction.Basic

/-!
# The quotient map of a group action in `TopCat`

For an action of a group `G` on a topological space `X`, the quotient map
`X → X/G = MulAction.orbitRel.Quotient G X`, as a morphism of `TopCat`:
`TopCat.orbitRelQuotientMk G X`. It is Tau Ceti's `TauCeti.TopCat.quotientMk` for the orbit
relation, stated with the orbit space `MulAction.orbitRel.Quotient G X` as its codomain, so that
statements about orbit spaces can name it without spelling out the quotient by a setoid. It
sends a point to its orbit (`TopCat.orbitRelQuotientMk_apply`), is invariant
(`TopCat.orbitRelQuotientMk_smul`), identifies exactly the points of an orbit
(`TopCat.orbitRelQuotientMk_eq_orbitRelQuotientMk_iff`), is a surjective quotient map
(`TopCat.orbitRelQuotientMk_surjective`, `TopCat.isQuotientMap_orbitRelQuotientMk`), is open when
each `g • ·` is continuous (`TopCat.isOpenQuotientMap_orbitRelQuotientMk`, by Mathlib's
`MulAction.isOpenQuotientMap_quotientMk`), and, for a continuous action of a compact group, is
proper (`TopCat.isProperMap_orbitRelQuotientMk`, by Tau Ceti's
`MulAction.isProperMap_quotientMk_of_compactSpace`), so that K-presheaves on `X` push forward
along it (Mathlib's `TopCat.KPresheaf.pushforward`).
-/

public section

open CategoryTheory

universe u v

namespace TopCat

variable (G : Type v) (X : Type u) [Group G] [MulAction G X] [TopologicalSpace X]

/-- The quotient map `X → X/G` of an action of a group `G` on a topological space `X`, as a
morphism of `TopCat` to the orbit space `MulAction.orbitRel.Quotient G X`. -/
-- Exposed so that preimages of sets of the orbit space under it compute to preimages under
-- `Quotient.mk`, as for `TauCeti.TopCat.quotientMk`.
@[expose]
def orbitRelQuotientMk : TopCat.of X ⟶ TopCat.of (MulAction.orbitRel.Quotient G X) :=
  TauCeti.TopCat.quotientMk (MulAction.orbitRel G X)

lemma orbitRelQuotientMk_def :
    orbitRelQuotientMk G X = TauCeti.TopCat.quotientMk (MulAction.orbitRel G X) :=
  (rfl)

variable {X}

/-- The quotient map of a group action sends a point to its orbit. -/
@[simp]
-- Avoid indexing on the two definitionally equal presentations of the continuous-map type, as
-- `TauCeti.TopCat.quotientMk_apply` does.
lemma orbitRelQuotientMk_apply (x : X) :
    DFunLike.coe (F := no_index _) (ConcreteCategory.hom (orbitRelQuotientMk G X)) x =
      (Quotient.mk _ x : MulAction.orbitRel.Quotient G X) := by
  rw [orbitRelQuotientMk_def, TauCeti.TopCat.quotientMk_apply]

variable (X) in
lemma coe_orbitRelQuotientMk :
    ⇑(orbitRelQuotientMk G X) = (Quotient.mk _ : X → MulAction.orbitRel.Quotient G X) :=
  funext (orbitRelQuotientMk_apply G)

/-- The quotient map of a group action takes the same value on the points of an orbit. -/
-- Not `@[simp]`: `simp` proves it by `orbitRelQuotientMk_apply`.
lemma orbitRelQuotientMk_smul (g : G) (x : X) :
    orbitRelQuotientMk G X (g • x) = orbitRelQuotientMk G X x := by
  rw [orbitRelQuotientMk_apply, orbitRelQuotientMk_apply,
    MulAction.orbitRel.Quotient.quotient_smul_eq]

/-- Two points have the same image under the quotient map of a group action exactly when they
lie in one orbit. -/
lemma orbitRelQuotientMk_eq_orbitRelQuotientMk_iff {x y : X} :
    orbitRelQuotientMk G X x = orbitRelQuotientMk G X y ↔ ∃ g : G, g • y = x := by
  rw [orbitRelQuotientMk_apply, orbitRelQuotientMk_apply]
  exact eq_comm.trans TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq

variable (X)

/-- Every orbit is the image of a point under the quotient map of a group action. -/
lemma orbitRelQuotientMk_surjective : Function.Surjective (orbitRelQuotientMk G X) := by
  rw [coe_orbitRelQuotientMk]
  exact Quotient.mk_surjective

/-- The quotient map of a group action is a quotient map of topological spaces. -/
lemma isQuotientMap_orbitRelQuotientMk : Topology.IsQuotientMap (orbitRelQuotientMk G X) := by
  rw [coe_orbitRelQuotientMk]
  exact isQuotientMap_quotient_mk'

/-- When each `g • ·` is continuous, the quotient map of a group action is an open quotient
map. -/
lemma isOpenQuotientMap_orbitRelQuotientMk [ContinuousConstSMul G X] :
    IsOpenQuotientMap (orbitRelQuotientMk G X) := by
  rw [coe_orbitRelQuotientMk]
  exact MulAction.isOpenQuotientMap_quotientMk

/-- **The quotient map of a compact group action is proper**: for a continuous action of a
compact group `G` on `X`, the morphism `X ⟶ X/G` of `TopCat` is a proper map, so that
K-presheaves on `X` push forward along it. -/
theorem isProperMap_orbitRelQuotientMk [TopologicalSpace G] [CompactSpace G]
    [ContinuousSMul G X] : IsProperMap (orbitRelQuotientMk G X) := by
  rw [coe_orbitRelQuotientMk]
  exact MulAction.isProperMap_quotientMk_of_compactSpace

end TopCat

end
