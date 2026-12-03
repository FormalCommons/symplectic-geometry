/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Orientation.NormalOrientation
public import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.NormalSpace.ComplexStructure
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Submanifold
import SymplecticGeometry.LinearAlgebra.ComplexStructure.Orientation
public import TauCeti.Topology.VectorBundle.Complex.Orientation

/-!
# The normal orientation of a `J`-invariant submanifold

Let `X` be a manifold with an almost complex structure `J`, and let `f : N → X` be a smooth
embedding, of any dimension, whose tangent spaces `J` preserves. Then `J` restricts to an almost
complex structure `J.restrict f hJ` on `N` (`TauCeti.SmoothAlmostComplexStructure.restrict`) and
descends to a complex structure on the normal bundle `ν` of `f`
(`TauCeti.SmoothEmbedding.normalComplexStructure`). This file shows that the three complex
orientations fit together along the short exact sequence `0 → T_c N → T_{f c} X → ν_c → 0`.

## Main results

* `TauCeti.SmoothEmbedding.shortExact_orientationAt_normalSpace`: with `N` oriented at `c` by the
  structure that `J` induces on it, the orientations of `T_c N` and of `ν_c` induce that of `J`
  at `f c`. Its linear algebra is `TauCeti.AlmostComplexStructure.shortExact_orientation`.
* `TauCeti.SmoothEmbedding.normalOrientation_eq_orientation_normalComplexStructure`: with `N`, and
  `X` along `f`, oriented by `J`, the orientation of the normal bundle that they induce
  (`TauCeti.SmoothEmbedding.normalOrientation`) is the complex orientation of the structure that
  `J` induces on it. It combines the previous result with Tau Ceti's
  `Orientation.shortExact_eq_ofExact` and `TauCeti.SmoothEmbedding.normalOrientation_eq_iff`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Example 4.4.5.
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §14.
-/

public section

noncomputable section

open Module
open scoped Manifold ContDiff

namespace TauCeti.SmoothEmbedding

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {hn : (∞ : ℕ∞ω) ≠ 0}
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N]

/-- **The orientations of `N` and of the normal spaces induce that of `J`.**
Let `f` embed a manifold `N` of real dimension `k` so that `J` preserves its tangent spaces, and
let `o` orient `N` at `c` by the almost complex structure `J.restrict f hJ` that `J` induces on
`N`. Then the orientation that the short exact sequence `0 → T_c N → T_{f c} X → ν_c → 0`, of the
differential and the normal class map, induces from `o` at `c` and the orientation of the structure
that `J` induces on `ν_c`, with `T_c N` first, is the orientation of `J` at `f c`.

For a surface, `k = 2`, a hypothesis that the frames `(u, J' u)` of `T_c N` are positive for `o`,
where `J' = J.restrict f hJ`, gives `ho` through `orientation_eq_reindex` and
`TauCeti.AlmostComplexStructure.orientation_eq_basis_orientation` with `n = 1`. -/
theorem shortExact_orientationAt_normalSpace {k : ℕ} (hk : finrank ℝ E' = k)
    (f : SmoothEmbedding I' I ∞ N X) (J : SmoothAlmostComplexStructure I X)
    (hJ : ∀ x, Set.MapsTo (J (f x)) (f.isImmersion.tangentRange x hn)
        (f.isImmersion.tangentRange x hn))
    {o : Manifold.Orientation I' N (Fin k)} {c : N}
    (ho : o.orientationAt c = Orientation.reindex ℝ _
      (finCongr (n := finrank ℝ (TangentSpace I' c)) hk)
      (((J.restrict f hJ).almostComplexStructureAt c).orientation rfl)) :
    Orientation.shortExact (f.isSmoothEmbedding_toFun.isImmersion.mfderiv_injective hn c)
        (f.isImmersion.exact_mfderiv_normalClass c hn) (f.isImmersion.normalClass_surjective c hn)
            (o.orientationAt c)
        ((f.normalAlmostComplexStructureAt J hJ c).orientation rfl) hk rfl =
      Orientation.reindex ℝ _ (finCongr (by
        have h : finrank ℝ (TangentSpace I' c) = k := hk
        have := f.isImmersion.finrank_normalSpace_add_finrank c hn
        omega))
        ((J.almostComplexStructureAt (f c)).orientation rfl) := by
  rw [ho]
  refine (Orientation.shortExact_reindex_finCongr_left _ _ _ _ _ _ _ _).trans ?_
  rw [AlmostComplexStructure.shortExact_orientation _ _ _
      (SmoothAlmostComplexStructure.isComplexLinearMap_mfderiv hJ c)
      (f.isComplexLinearMap_normalClass J hJ c)]
  exact Orientation.reindex_finCongr_reindex_finCongr _ _ _

/-- **The normal orientation induced by `J` is the complex orientation.** Let `f` embed a
manifold `N` of real dimension `k` so that `J` preserves its tangent spaces, with normal bundle of
model fibre `P`. If `oX` orients `X` by `J` along `f`, and `oN` orients `N` by the structure
`J.restrict f hJ` that `J` induces on it, then the orientation of the normal bundle induced by
`oX` and `oN` (`normalOrientation`) is the complex orientation of the structure that `J` induces
on the normal bundle (`normalComplexStructure`). -/
theorem normalOrientation_eq_orientation_normalComplexStructure {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {k : ℕ}
    (hk : finrank ℝ E' = k) (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (f : SmoothEmbedding I' I ∞ N X) (J : SmoothAlmostComplexStructure I X)
    (hJ : ∀ x, Set.MapsTo (J (f x)) (f.isImmersion.tangentRange x hn)
        (f.isImmersion.tangentRange x hn))
    {oX : Manifold.Orientation I X (Fin (k + finrank ℝ P))}
    {oN : Manifold.Orientation I' N (Fin k)}
    (hoX : ∀ c, oX.orientationAt (f c) = (J.almostComplexStructureAt (f c)).orientation
      (by simpa using oX.finrank_tangentSpace_eq (f c)))
    (hoN : ∀ c, oN.orientationAt c = Orientation.reindex ℝ _
      (finCongr (n := finrank ℝ (TangentSpace I' c)) hk)
      (((J.restrict f hJ).almostComplexStructureAt c).orientation rfl)) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    normalOrientation f hn hdim oX oN =
      (f.normalComplexStructure hn J hdim hJ).orientation rfl := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  ext c
  have hm : finrank ℝ (TangentSpace I' c) = k := hk
  have hr := f.finrank_normalSpace_eq hn hdim c
  rw [normalOrientation_eq_iff f hn hdim oX oN c _ hm hr, ← Orientation.shortExact_eq_ofExact,
    Bundle.ContinuousComplexStructure.orientation_apply,
    almostComplexStructureAt_normalComplexStructure,
    AlmostComplexStructure.orientation_eq_reindex, Orientation.shortExact_reindex_finCongr_right,
    shortExact_orientationAt_normalSpace hk f J hJ (hoN c), hoX,
    AlmostComplexStructure.orientation_eq_reindex _ (k := k + finrank ℝ P),
    Orientation.reindex_finCongr_reindex_finCongr]


end TauCeti.SmoothEmbedding

end
