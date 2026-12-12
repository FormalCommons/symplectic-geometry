/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Basic

/-!
# Bundle morphisms multiplied by scalar functions

A coordinate morphism `a` between two vector bundle cores over `B`, in Tau Ceti's sense
(`VectorBundleCore.CoordinateHom`), can be multiplied by a continuous function `c : C(B, 𝕜)`: the
chart operators of `c • a` are those of `a` multiplied at each point by the value of `c`, and its
fibre map at `x` is `c x • a x` (`VectorBundleCore.CoordinateHom.fiberMap_smul`). The same holds
for the morphisms of Tau Ceti's finite-rank cores (`TauCeti.FiniteRankBundleCore.fiberMap_smul`),
which are coordinate morphisms. With Tau Ceti's addition, both form modules over `C(B, 𝕜)`
(`VectorBundleCore.CoordinateHom.instModuleContinuousMap`,
`TauCeti.FiniteRankBundleCore.instModuleContinuousMapHom`). The composition of morphisms of
finite-rank cores is `C(B, 𝕜)`-linear in each argument, so that their category is `C(B, 𝕜)`-linear
in Mathlib's sense (`TauCeti.FiniteRankBundleCore.instLinearContinuousMap`), and Mathlib's API for
linear categories, such as `CategoryTheory.Linear.smul_comp` and
`CategoryTheory.Linear.comp_smul`, applies.

With the addition of morphisms, this gives convex combinations of morphisms with coefficients
depending on the point of the base, such as the segment between two clutching functions.

## References

* [A. Hatcher, *Vector Bundles and K-Theory*][Hatcher2017], §1.1 (bundle maps).
-/

public section

open CategoryTheory

namespace VectorBundleCore.CoordinateHom

variable {𝕜 B F G ι κ : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {Z : VectorBundleCore 𝕜 B F ι} {W : VectorBundleCore 𝕜 B G κ}

/-- A coordinate morphism multiplied by a continuous scalar function on the base: its chart
operators are those of the morphism, multiplied at each point by the value of the function. -/
instance instSMulContinuousMap : SMul C(B, 𝕜) (CoordinateHom Z W) where
  smul c a :=
    { operator i j := ⟨fun x ↦ c x.val • a.operator i j x,
        (c.continuous.comp continuous_subtypeVal).smul (a.operator i j).continuous⟩
      compatible i i' j j' x hi hi' hj hj' v := by
        simp only [ContinuousMap.coe_mk, smul_apply, map_smul,
          a.compatible i i' j j' x hi hi' hj hj' v] }

@[simp]
theorem operator_smul (c : C(B, 𝕜)) (a : CoordinateHom Z W) (i : ι) (j : κ) :
    (c • a).operator i j = c.restrict (Z.baseSet i ∩ W.baseSet j) • a.operator i j :=
  (rfl)

@[simp]
theorem fiberMap_smul (c : C(B, 𝕜)) (a : CoordinateHom Z W) (x : B) :
    (c • a).fiberMap x = c x • a.fiberMap x := by
  rw [fiberMap_def, operator_smul, ContinuousMap.smul_apply', ContinuousMap.restrict_apply,
    fiberMap_def]

/-- Coordinate morphisms form a module over the ring of continuous scalar functions on the base,
under the multiplication of their chart operators pointwise. -/
instance instModuleContinuousMap : Module C(B, 𝕜) (CoordinateHom Z W) :=
  letI : Module C(B, 𝕜) (B → F →L[𝕜] G) := Module.compHom _
    ({ toFun := (⇑)
       map_one' := rfl
       map_mul' := fun _ _ ↦ rfl
       map_zero' := rfl
       map_add' := fun _ _ ↦ rfl } : C(B, 𝕜) →+* (B → 𝕜))
  fiberMap_injective.module C(B, 𝕜) ⟨⟨fiberMap, funext fiberMap_zero⟩,
    fun a b ↦ funext (fiberMap_add a b)⟩ fun c a ↦ funext (fiberMap_smul c a)

end VectorBundleCore.CoordinateHom

namespace TauCeti.FiniteRankBundleCore

variable {𝕜 B : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  {A D : FiniteRankBundleCore 𝕜 B}

/-- The morphisms of finite-rank cores form a module over the ring of continuous scalar functions
on the base, as coordinate morphisms. -/
instance instModuleContinuousMapHom : Module C(B, 𝕜) (A ⟶ D) :=
  inferInstanceAs (Module C(B, 𝕜) (VectorBundleCore.CoordinateHom A.core D.core))

@[simp]
theorem fiberMap_smul (c : C(B, 𝕜)) (a : A ⟶ D) (x : B) :
    (c • a).fiberMap x = c x • a.fiberMap x :=
  VectorBundleCore.CoordinateHom.fiberMap_smul c a x

/-- The category of finite-rank cores over `B` is `C(B, 𝕜)`-linear: composition of morphisms is
`C(B, 𝕜)`-linear in each argument. -/
instance instLinearContinuousMap : Linear C(B, 𝕜) (FiniteRankBundleCore 𝕜 B) where
  homModule _ _ := instModuleContinuousMapHom
  smul_comp _ _ _ _ _ _ := hom_ext fun x ↦ by simp [fiberMap_comp]
  comp_smul _ _ _ _ _ _ := hom_ext fun x ↦ by simp [fiberMap_comp]

end TauCeti.FiniteRankBundleCore

end
