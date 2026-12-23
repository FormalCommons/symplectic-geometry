/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass
import TauCeti.AlgebraicTopology.EilenbergMacLane.Basic
import TauCeti.AlgebraicTopology.Singular.LocalHomology.AddCircle
import TauCeti.AlgebraicTopology.UniversalCover.Torus.EilenbergMacLane

/-!
# The torus classes of loops on the torus `AddCircle 1 × AddCircle 1`

This file computes `SymplecticGeometry.torusClasses` for two classes of loops on the torus
`T = AddCircle 1 × AddCircle 1`.

* `SymplecticGeometry.torusClasses_const_eq_bot`: on any space whose second homotopy group at `m`
  is trivial, the torus classes of the constant loop at `m` are zero, since they are the image of
  the Hurewicz map on `π₂(X, m)` (`SymplecticGeometry.torusClasses_const`).
* `SymplecticGeometry.torusClasses_const_addCircleProd`: for the constant loops of `T` the torus
  classes are zero. The torus is aspherical (Tau Ceti's `AddCircle.isAspherical` and
  `TauCeti.IsAspherical.prod`), so its second homotopy group is trivial.
* `SymplecticGeometry.torusClasses_id_prodMk_const_zero`: for the class of the loop
  `t ↦ (t, 0)` the torus classes are all of `H₂(T; ℤ)`. The cylinder `(s, t) ↦ (t, [s])` from this
  loop to itself sweeps the torus by the swap of its factors, so its class is
  `-addCircleProdFundamentalClass 1 1`
  (`ContinuousMap.Homotopy.cylinderHomologyClass_refl_eq_singularHomologyMap` and
  `TauCeti.singularHomologyMap_prodSwap_addCircleProdFundamentalClass`). The class of the torus
  is a fundamental class (`TauCeti.isFundamentalClass_addCircleProdFundamentalClass`), so every
  class of `H₂(T; ℤ)` is an integer multiple of it
  (`TauCeti.IsFundamentalClass.existsUnique_eq_smul`).

## References

* [V. L. Ginzburg, B. Z. Gürel, *Conley conjecture revisited*][GinzburgGurel2016], §2.1
-/

public section

open TauCeti

namespace SymplecticGeometry

/-- **A space with trivial second homotopy group has no torus classes of constant loops.** If
`π₂(X, m)` is trivial, the torus classes of the class of the constant loop at `m` are zero. -/
theorem torusClasses_const_eq_bot {X : Type} [TopologicalSpace X] (m : X)
    [Subsingleton (HomotopyGroup (Fin 2) X m)] :
    torusClasses (ZerothHomotopy.mk (ContinuousMap.const (AddCircle (1 : ℝ)) m)) = ⊥ := by
  rw [torusClasses_const, eq_bot_iff]
  rintro _ ⟨a, rfl⟩
  rw [Subsingleton.elim a 0, map_zero]
  exact zero_mem _

/-- **The constant loops of the torus have no torus classes.** On the torus
`AddCircle 1 × AddCircle 1`, the torus classes of the class of a constant loop are zero: the
torus is aspherical, so its second homotopy group is trivial. -/
theorem torusClasses_const_addCircleProd (m : AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :
    torusClasses (ZerothHomotopy.mk (ContinuousMap.const (AddCircle (1 : ℝ)) m)) = ⊥ :=
  have := ((AddCircle.isAspherical 1 m.1).prod
    (AddCircle.isAspherical 1 m.2)).subsingleton_homotopyGroup 0
  torusClasses_const_eq_bot m

/-- **The loop `t ↦ (t, 0)` of the torus has every class of `H₂` as torus class.** On the torus
`AddCircle 1 × AddCircle 1`, the torus classes of the class of the loop `t ↦ (t, 0)` are all of
`H₂(AddCircle 1 × AddCircle 1; ℤ)`. -/
theorem torusClasses_id_prodMk_const_zero :
    torusClasses (ZerothHomotopy.mk ((ContinuousMap.id (AddCircle (1 : ℝ))).prodMk
      (ContinuousMap.const (AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ))))) = ⊤ := by
  set x := (ContinuousMap.id (AddCircle (1 : ℝ))).prodMk
    (ContinuousMap.const (AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)))
  -- The cylinder `(s, t) ↦ (t, [s])` from `x` to itself.
  let w : ContinuousMap.Homotopy x x :=
    { toFun := fun p ↦ (p.2, AddCircle.ofUnitInterval 1 p.1)
      continuous_toFun := by fun_prop
      map_zero_left := fun t ↦ by simp [x]
      map_one_left := fun t ↦ by simp [x] }
  -- `hswap` is an equation in `homology 2`, where Tau Ceti's `singularHomologyMap` lands; the
  -- closing `exact hswap` reads it in the group of `singularHomologyFunctor`, which is the same by
  -- definition (`TauCeti.singularHomologyFunctor_obj_obj`).
  have hswap : ContinuousMap.singularHomologyMap ℤ 2 ContinuousMap.prodSwap
      (addCircleProdFundamentalClass 1 1) = -addCircleProdFundamentalClass 1 1 :=
    singularHomologyMap_prodSwap_addCircleProdFundamentalClass 1 1
  have hw : w.cylinderHomologyClass (.refl x) = -addCircleProdFundamentalClass 1 1 := by
    rw [ContinuousMap.Homotopy.cylinderHomologyClass_refl_eq_singularHomologyMap w
      ContinuousMap.prodSwap fun s t ↦ rfl]
    exact hswap
  have hmem : addCircleProdFundamentalClass 1 1 ∈ torusClasses (ZerothHomotopy.mk x) :=
    neg_neg (addCircleProdFundamentalClass 1 1) ▸
      neg_mem (mem_torusClasses_mk_iff.2 ⟨w, hw⟩)
  refine eq_top_iff.2 fun h _ ↦ ?_
  -- The torus as a manifold modelled on `ℝ × ℝ`.
  let : ChartedSpace (ℝ × ℝ) (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
    prodChartedSpace ℝ (AddCircle (1 : ℝ)) ℝ (AddCircle (1 : ℝ))
  obtain ⟨c, hc, -⟩ :=
    (isFundamentalClass_addCircleProdFundamentalClass 1 1).existsUnique_eq_smul
      (E := ℝ × ℝ) (by simp) h
  -- `hc` takes the multiple in the module structure of the simplicial homology that Tau Ceti's
  -- fundamental classes use; every `ℤ`-module structure is the one of `zsmul`.
  have hc' : h = c • addCircleProdFundamentalClass 1 1 :=
    hc.trans (int_smul_eq_zsmul _ c _)
  exact hc' ▸ zsmul_mem hmem c

end SymplecticGeometry

end
