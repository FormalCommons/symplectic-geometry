/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.FlowModule
public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Map
import SymplecticGeometry.CategoryTheory.Monoidal.ListTensor

/-!
# Strata of a pulled-back flow module

For a map `f : Y ⟶ Z` of semisimplicial sets, a flow module `W` over generators `P` on `Z`, and a
triple `t` over the pulled-back generators `P.pullback f`, the strata of `t` correspond to those
of `t.map f` under `Stratum.map f`, and the factors of `s.map f` are the images under
`Triple.map f` of those of `s`. Since the object of `W.pullback f` at a triple is that of `W` at
its image, the strata of `W.pullback f` [Pardon2016, §7.1] and their objects are those of `W`.

## Main definitions and results

* `FlowModule.mem_strata_pullback_iff`: a stratum `s` of `t` is a stratum of `W.pullback f`
  exactly when `s.map f` is a stratum of `W`.
* `FlowModule.strataPullbackOrderIso`: the restriction of `Stratum.mapOrderIso f t` to an order
  isomorphism from the strata of `W.pullback f` at `t` to those of `W` at `t.map f`.
* `FlowModule.totalObj_pullback`: the object of `W.pullback f` along a stratum `s` is that of
  `W` along `s.map f`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open CategoryTheory TauCeti

universe v u

namespace SymplecticGeometry

namespace FlowModule

variable {Y Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {C : Type*} [Category C]
  [MonoidalCategory C] (f : Y ⟶ Z) (W : FlowModule P C) (empty : C → Prop)
  {t : Triple (P.pullback f)}

variable {f W empty} in
/-- A stratum `s` of a triple `t` over the pulled-back generators is a stratum of the pulled-back
flow module `W.pullback f` exactly when its image `s.map f` is a stratum of `W`. -/
@[simp]
theorem mem_strata_pullback_iff {s : Stratum t} :
    s ∈ (W.pullback f).strata empty t ↔ s.map f ∈ W.strata empty (t.map f) := by
  simp only [mem_strata_iff, Stratum.factors_map, List.forall_mem_map,
    W.mem_support_pullback_iff empty]

variable (t) in
/-- The order isomorphism `Stratum.mapOrderIso f t` between the strata of `t` and those of
`t.map f`, restricted to the strata of `W.pullback f` at `t` and those of `W` at `t.map f`. -/
def strataPullbackOrderIso : (W.pullback f).strata empty t ≃o W.strata empty (t.map f) where
  toEquiv := (Stratum.mapOrderIso f t).toEquiv.subtypeEquiv fun _ ↦ mem_strata_pullback_iff
  map_rel_iff' := Stratum.map_le_map_iff

/-- The order isomorphism `strataPullbackOrderIso` sends a stratum `s` to `s.map f`. -/
@[simp]
lemma coe_strataPullbackOrderIso_apply (s : (W.pullback f).strata empty t) :
    (W.strataPullbackOrderIso f empty t s : Stratum (t.map f)) = s.val.map f :=
  (rfl)

/-- The inverse of `strataPullbackOrderIso` sends a stratum `s` to `s.comap f`. -/
@[simp]
lemma coe_strataPullbackOrderIso_symm_apply (s : W.strata empty (t.map f)) :
    ((W.strataPullbackOrderIso f empty t).symm s : Stratum t) = s.val.comap f :=
  (rfl)

/-- The object of the pulled-back flow module `W.pullback f` along a stratum `s` is the object of
`W` along its image `s.map f`. -/
theorem totalObj_pullback (s : Stratum t) : (W.pullback f).totalObj s = W.totalObj (s.map f) := by
  rw [totalObj_def, totalObj_def, Stratum.factors_map, listTensor_map]
  exact congrArg (listTensor · s.factors) (funext (pullback_obj f W))

end FlowModule

end SymplecticGeometry

end
