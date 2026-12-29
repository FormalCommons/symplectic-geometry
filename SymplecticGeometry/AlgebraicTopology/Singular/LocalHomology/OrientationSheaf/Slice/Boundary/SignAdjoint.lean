/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Boundary.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Boundary.Sign
import SymplecticGeometry.Topology.Sheaves.Pullback.Basic

/-!
# The slice sign theorem in inverse-image form

Let `T` and a slice `C ⊆ T`, cut out by a normal coordinate `ν : T → F`, be charted on
half-spaces, and write `j : ∂C → C` for the inclusion of the boundary of `C`.
`IsNormalCoordinate.sliceOrientationSheafIso_hom_comp_orientationSheafBoundaryMap` compares two
morphisms of sheaves on `C` into the pushforward `j_* 𝔬_∂C`. This file states the same
comparison for the morphisms of sheaves on `∂C` that the adjunction
`TopCat.Sheaf.pullbackPushforwardAdjunction` between `j^*` and `j_*` attaches to them: the inverse
image along `j` of the slice isomorphism `sliceOrientationSheafIso` of `C`, followed by the
isomorphism `orientationSheafBoundaryIso` of `C`, is `(-1) ^ dim F` times the adjoint of
`boundarySliceOrientationSheafMap`. It follows from the pushforward form by the naturality of
the adjunction and the additivity of the inverse image (`TopCat.Sheaf.additive_pullback`).

## Main results

* `pullback_map_sliceOrientationSheafIso_hom_comp_orientationSheafBoundaryIso_hom` (in the
  namespace `SymplecticGeometry.IsNormalCoordinate`): the inverse image of the slice isomorphism
  followed by `orientationSheafBoundaryIso` of `C` is `(-1) ^ dim F` times the adjoint of
  `boundarySliceOrientationSheafMap`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2
  (the orientation sheaf and its boundary map), Section 4.1 and Remark 4.4.1 (the normal factor
  written first).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed TauCeti Module Manifold
open scoped TensorProduct

universe w

namespace SymplecticGeometry

namespace IsNormalCoordinate

variable {n n' : ℕ} (k : Type w) [CommRing k]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : StrongDual ℝ E} {hf : f ≠ 0}
  {T : Type w} [TopologicalSpace T] [T2Space T] [ChartedSpace {x : E | 0 ≤ f x} T]
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {f' : StrongDual ℝ E'} {hf' : f' ≠ 0}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T}

/-- **The slice sign theorem in inverse-image form.** Let `T` and the slice `C` cut out by the
normal coordinate `ν : T → F` be charted on half-spaces, with `T` of dimension `n + 1` and `C` of
dimension `n' + 1`, and let `j : ∂C → C` be the inclusion. Then the inverse image along `j` of
the slice isomorphism `sliceOrientationSheafIso`, followed by `orientationSheafBoundaryIso` of
`C`, is `(-1) ^ dim F` times the morphism of sheaves on `∂C` that the adjunction between `j^*`
and `j_*` attaches to `boundarySliceOrientationSheafMap`. -/
theorem pullback_map_sliceOrientationSheafIso_hom_comp_orientationSheafBoundaryIso_hom
    (hn : finrank ℝ E = n + 1) (hn' : finrank ℝ E' = n' + 1)
    (h : IsNormalCoordinate (f.halfSpaceModelWithCorners hf) (f'.halfSpaceModelWithCorners hf')
      ν C) :
    letI := h.chartedSpace
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom
        (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C)))).map
        (h.sliceOrientationSheafIso k).hom ≫
      (orientationSheafBoundaryIso k C hf' hn').hom =
      ((-1 : ℤ) ^ finrank ℝ F) •
        ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{w} k) (TopCat.ofHom
          (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C)))).homEquiv
            _ _).symm (boundarySliceOrientationSheafMap k hf hn h) := by
  let := h.chartedSpace
  rw [orientationSheafBoundaryIso_hom, ← Adjunction.homEquiv_naturality_left_symm,
    sliceOrientationSheafIso_hom_comp_orientationSheafBoundaryMap k hn hn' h,
    Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_zsmul,
    Preadditive.zsmul_comp]

end IsNormalCoordinate

end SymplecticGeometry

end
