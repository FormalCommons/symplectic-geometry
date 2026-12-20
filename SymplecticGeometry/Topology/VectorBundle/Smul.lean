/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.VectorBundle.Smul

/-!
# The fibrewise contraction of a map into a vector bundle

For a continuous map `φ : X → E` into the total space of a real topological vector bundle
`E → B`, scaling each vector `φ x` by `t ∈ [0, 1]` in its fibre is a homotopy from the zero
section under `φ`, the map `x ↦ 0_{π (φ x)}`, to `φ`
(`TauCeti.VectorBundle.scaleHomotopy`). Its continuity is Tau Ceti's
`Continuous.smul_totalSpace`. For `φ` the identity of the total space it is the homotopy of Tau
Ceti's `TauCeti.VectorBundle.totalSpaceHomotopyEquiv`, from the projection followed by the zero
section to the identity, given here as data with its formula
(`TauCeti.VectorBundle.scaleHomotopy_apply`) rather than inside a proof of homotopy equivalence.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9 (the disc and sphere bundles of a vector bundle).
-/

public section

open Bundle

namespace TauCeti.VectorBundle

variable {B F X : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  [TopologicalSpace X]

/-- **The fibrewise contraction of a map into a vector bundle.** For a continuous map `φ` into the
total space of a real vector bundle, the homotopy `(t, x) ↦ t • φ x`, scaling in the fibre over
`π (φ x)`, from the map `x ↦ 0_{π (φ x)}` (the zero section under `φ`) to `φ`. -/
def scaleHomotopy (φ : C(X, TotalSpace F E)) :
    ContinuousMap.Homotopy
      ⟨fun x ↦ zeroSection F E (φ x).proj,
        (Trivialization.continuous_zeroSection ℝ).comp ((FiberBundle.continuous_proj F E).comp
          φ.continuous)⟩ φ where
  toFun p := TotalSpace.mk' F (φ p.2).proj ((p.1 : ℝ) • (φ p.2).snd)
  continuous_toFun :=
    (continuous_subtypeVal.comp continuous_fst).smul_totalSpace (φ.continuous.comp continuous_snd)
  map_zero_left x := congrArg (TotalSpace.mk' F (φ x).proj) (zero_smul ℝ (φ x).snd)
  map_one_left x := congrArg (TotalSpace.mk' F (φ x).proj) (one_smul ℝ (φ x).snd)

/-- The fibrewise contraction sends `(t, x)` to the vector `t • φ x` over `π (φ x)`. -/
@[simp]
theorem scaleHomotopy_apply (φ : C(X, TotalSpace F E)) (p : unitInterval × X) :
    scaleHomotopy φ p = TotalSpace.mk' F (φ p.2).proj ((p.1 : ℝ) • (φ p.2).snd) :=
  (rfl)

/-- The fibrewise contraction stays in the fibre of `π (φ x)`. -/
@[simp]
theorem proj_scaleHomotopy (φ : C(X, TotalSpace F E)) (p : unitInterval × X) :
    (scaleHomotopy φ p).proj = (φ p.2).proj :=
  (rfl)

end TauCeti.VectorBundle
