/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Hom

/-!
# Equivariant maps out of the acting monoid

A map `f : R → M` that commutes with the action of `R`, with `R` acting on itself by left
multiplication, is determined by its value at `1`: `f r = r • f 1` (`map_eq_smul_map_one`). This
covers linear maps, linear equivalences and linear isometries out of the scalar ring, such as a
complex-linear map out of `ℂ`. A bijective equivariant map also carries free generators to free
generators and back (`Function.Bijective.bijective_smul_map_iff`).

## Main results

* `map_eq_smul_map_one`: an equivariant map `f` out of `R` sends `r` to `r • f 1`.
* `Function.Bijective.bijective_smul_map_iff`: for a bijective equivariant map `f`, the map
  `c ↦ c • f a` is bijective exactly when `c ↦ c • a` is.
-/

public section

namespace SymplecticGeometry

/-- A map `f` out of `R` that commutes with the action of `R` on itself by left multiplication is
the action on its value at `1`: `f r = r • f 1`. -/
theorem map_eq_smul_map_one {R M F : Type*} [MulOneClass R] [SMul R M] [FunLike F R M]
    [MulActionHomClass F R R M] (f : F) (r : R) : f r = r • f 1 := by
  rw [← map_smul, smul_eq_mul, mul_one]

end SymplecticGeometry

/-- For a bijective equivariant map `f`, the map `c ↦ c • f a` from the scalars is a bijection
exactly when `c ↦ c • a` is. -/
theorem Function.Bijective.bijective_smul_map_iff {R A B G : Type*} [SMul R A] [SMul R B]
    [FunLike G A B] [MulActionHomClass G R A B] {f : G} (hf : Function.Bijective f) (a : A) :
    Function.Bijective (fun c : R ↦ c • f a) ↔ Function.Bijective fun c : R ↦ c • a := by
  have : (fun c : R ↦ c • f a) = f ∘ fun c : R ↦ c • a := funext fun c ↦ (map_smul f c a).symm
  rw [this, hf.of_comp_iff']

end
