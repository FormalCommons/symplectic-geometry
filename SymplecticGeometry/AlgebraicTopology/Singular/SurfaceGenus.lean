/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Surface.Basic
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.CapDuality
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Coefficients

/-!
# The genus of surfaces

Facts about Tau Ceti's `TauCeti.surfaceGenus`, half the rank of the first rational singular
homology, rounded down. The file has the name of Tau Ceti's file on the same subject, so that the
two can merge.

## Main results

* `TauCeti.surfaceGenus_sphere_of_finrank_eq_three`: the unit sphere of a real normed space of
  dimension `3` has genus `0`, since its first rational homology vanishes (Tau Ceti's
  `ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ`).
* `TauCeti.surfaceGenus_sphere`: the case of `S²` in `EuclideanSpace ℝ (Fin 3)`.
* `TauCeti.HomologicalOrientation.even_finrank_singularHomology_one`: a compact homologically
  oriented surface has even first rational Betti number, the case `p = 1`, `k = ℚ` of Tau Ceti's
  `TauCeti.HomologicalOrientation.even_finrank_singularHomology_of_odd`. Together with Tau Ceti's
  `TauCeti.HomologicalOrientation.eulerChar_eq_two_sub_two_mul_genus_iff_even_finrank`, it gives
  `χ(M) = 2 - 2 · genus M` for such a surface that is connected and of finite CW type.
* `TauCeti.HomologicalOrientation.eulerChar_eq_two_sub_two_mul_surfaceGenus`: such a surface has
  `χ(M) = 2 - 2g` for `g = TauCeti.surfaceGenus M`, from Tau Ceti's `χ(M) = 2 - b₁`
  (`TauCeti.HomologicalOrientation.eulerChar_eq_two_sub_finrank_singularHomology_one`) and the
  evenness of `b₁`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3, Theorem 3.30
  and Proposition 3.38.
* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017]
-/

public section

namespace TauCeti

/-- **The 2-sphere has genus `0`.** The unit sphere of a real normed space `E` of dimension `3`
has genus `0`, since its first rational homology vanishes. -/
@[simp]
theorem surfaceGenus_sphere_of_finrank_eq_three {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : Module.finrank ℝ E = 3) :
    surfaceGenus (Metric.sphere (0 : E) 1) = 0 := by
  rw [surfaceGenus_def, ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ
    (ModuleCat.of ℚ ℚ) (d := 2) hE 1]
  simp

/-- The unit sphere `S²` of `ℝ³ = EuclideanSpace ℝ (Fin 3)` has genus `0`, since its first
rational homology vanishes. -/
theorem surfaceGenus_sphere :
    surfaceGenus (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 0 :=
  surfaceGenus_sphere_of_finrank_eq_three finrank_euclideanSpace_fin

/-- **The first Betti number of a closed oriented surface is even.** If `M` is a compact
Hausdorff space with charts in a real normed space of dimension `2` and a homological orientation,
then `H₁(M; ℚ)` has even `finrank` over `ℚ`. `M` need not be connected. -/
theorem HomologicalOrientation.even_finrank_singularHomology_one {M E : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] (o : HomologicalOrientation M E 2)
    (hn : Module.finrank ℝ E = 2) :
    Even (Module.finrank ℚ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of M))) :=
  o.even_finrank_singularHomology_of_odd hn ℚ two_ne_zero odd_one rfl

/-- **The Euler characteristic of a closed oriented surface is `2 - 2g`.** If `M` is a compact
connected Hausdorff space of finite CW type with charts in a real normed space of dimension `2`
and a homological orientation, then `χ(M) = 2 - 2g`, where `g = TauCeti.surfaceGenus M` is half
the first rational Betti number. -/
theorem HomologicalOrientation.eulerChar_eq_two_sub_two_mul_surfaceGenus {M E : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] [FiniteCWType M]
    (o : HomologicalOrientation M E 2) (hn : Module.finrank ℝ E = 2) :
    eulerChar M = 2 - 2 * surfaceGenus M := by
  obtain ⟨m, hm⟩ := o.even_finrank_singularHomology_one hn
  rw [o.eulerChar_eq_two_sub_finrank_singularHomology_one hn, surfaceGenus_def, hm]
  omega

end TauCeti

end
