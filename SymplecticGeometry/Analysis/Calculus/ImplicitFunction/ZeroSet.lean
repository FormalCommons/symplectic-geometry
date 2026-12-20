/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# Charts of a zero set with a prescribed extra coordinate

Let `f : E → F` be strictly differentiable at a zero `x`, with derivative `D`, on a
finite-dimensional real space `E`, and let `g : E → G` be strictly differentiable at `x`, with
derivative `g'`, such that `D.prod g'` is onto. Then the zero set of `f` is, near `x`,
homeomorphic to an open subset of `EuclideanSpace ℝ (Fin n) × G`, with
`n + dim F + dim G = dim E`, by a chart whose `G`-component is `g`. The chart can be taken with
source in any given open neighbourhood `V` of `x`, and it is also a chart of any set `S` that
agrees with the zero set inside `V`, such as the part of the zero set in a closed half-space when
`V` lies in the open half-space.

The proof adapts that of Tau Ceti's
`TauCeti.ImplicitAtlas.ThickeningData.exists_openPartialHomeomorph_zeroSet`: the implicit function
theorem `HasStrictFDerivAt.implicitToOpenPartialHomeomorph` straightens `y ↦ (f y, g y)`, and
`OpenPartialHomeomorph.subtypeCoord` restricts the straightening to the zero set, read in
coordinates by `ContinuousLinearEquiv.ofFinrankEq`. The half-space form, in which `g` is joined by
a linear functional whose sign cuts out the half-space, is
`HasStrictFDerivAt.exists_openPartialHomeomorph_zeroSet_halfSpace` in
`SymplecticGeometry/Analysis/Calculus/ImplicitFunction/HalfSpace.lean`.

## Main results

* `HasStrictFDerivAt.exists_openPartialHomeomorph_zeroSet_of_inter_eq`: the chart above, on a set
  `S` with `S ∩ V = {y | f y = 0} ∩ V`.
* `HasStrictFDerivAt.exists_openPartialHomeomorph_zeroSet`: the chart above, on the zero set of
  `f`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Proposition 5.3.4 (the submersion axiom for
  the zero set of a section, in the interior)
-/

public section

open Function Module Set

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

namespace HasStrictFDerivAt

/-- **The implicit function chart of a zero set with an extra coordinate, on a set that
agrees with the zero set near the point.** Let `V` be an open subset of a finite-dimensional real
space `E`, and `S ⊆ E` a set with `S ∩ V = {y | f y = 0} ∩ V`. Let `x ∈ S ∩ V` be a point at which
`f : E → F` has strict derivative `D` and `g : E → G` has strict derivative `g'`, with
`D.prod g'` onto. Then, with `n + dim F + dim G = dim E`, there is an open partial homeomorphism
from `S` to `EuclideanSpace ℝ (Fin n) × G` whose source contains `x` and lies in `V`, and whose
`G`-component is `g`. -/
theorem exists_openPartialHomeomorph_zeroSet_of_inter_eq {f : E → F} {D : E →L[ℝ] F}
    {g : E → G} {g' : E →L[ℝ] G} {S V : Set E} (hV : IsOpen V)
    (hS : S ∩ V = {y | f y = 0} ∩ V) (x : S) (hxV : (x : E) ∈ V) (hf : HasStrictFDerivAt f D x)
    (hg : HasStrictFDerivAt g g' x) (hsurj : Surjective (D.prod g')) :
    ∃ n : ℕ, n + finrank ℝ F + finrank ℝ G = finrank ℝ E ∧
      ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin n) × G),
        x ∈ e.source ∧ (∀ y ∈ e.source, (y : E) ∈ V) ∧ ∀ y, (e y).2 = g y := by
  have hG : HasStrictFDerivAt (fun y ↦ (f y, g y)) (D.prod g') x := hf.prodMk hg
  have hr : (D.prod g').range = ⊤ := LinearMap.range_eq_top.2 hsurj
  set n := finrank ℝ (D.prod g').ker
  have hdim : n + finrank ℝ F + finrank ℝ G = finrank ℝ E := by
    have := LinearMap.finrank_range_add_finrank_ker (D.prod g' : E →ₗ[ℝ] F × G)
    rw [hr, finrank_top, finrank_prod] at this
    omega
  let κ : (D.prod g').ker ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  set ψ := (hG.implicitToOpenPartialHomeomorph _ (D.prod g') hr).restrOpen V hV
  have hψ (y : E) : (ψ y).1 = (f y, g y) := hG.implicitToOpenPartialHomeomorph_fst hr y
  have hψV {y : E} (hy : y ∈ ψ.source) : y ∈ V := by
    rw [OpenPartialHomeomorph.restrOpen_source] at hy
    exact hy.2
  -- `ι` parametrizes the slice `f = 0` of the straightened coordinates, `π` reads it
  let ι : EuclideanSpace ℝ (Fin n) × G → (F × G) × (D.prod g').ker :=
    fun z ↦ ((0, z.2), κ.symm z.1)
  let π : (F × G) × (D.prod g').ker → EuclideanSpace ℝ (Fin n) × G := fun q ↦ (κ q.2, q.1.2)
  have hleft : LeftInvOn π ι (ι ⁻¹' ψ.target) := fun z _ ↦ Prod.ext (κ.apply_symm_apply _) rfl
  refine ⟨n, hdim, ψ.subtypeCoord S ⟨x⟩ ι π (fun {z} hz ↦ ?_) (fun {y} hyψ hy ↦ ?_) hleft
    (by fun_prop) (Continuous.continuousOn (by fun_prop)), ?_, fun y hy ↦ ?_, fun y ↦ ?_⟩
  · have h := hψ (ψ.symm (ι z))
    rw [ψ.right_inv hz] at h
    have hm : ψ.symm (ι z) ∈ {y | f y = 0} ∩ V :=
      ⟨(congrArg Prod.fst h).symm, hψV (ψ.map_target hz)⟩
    rw [← hS] at hm
    exact hm.1
  · have hfy : y ∈ {y | f y = 0} ∩ V := hS ▸ ⟨hy, hψV hyψ⟩
    refine Prod.ext (Prod.ext ?_ rfl) (κ.symm_apply_apply _)
    rw [hψ]
    exact hfy.1.symm
  · rw [OpenPartialHomeomorph.subtypeCoord_source, mem_preimage,
      OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hG.mem_implicitToOpenPartialHomeomorph_source hr, hxV⟩
  · rw [OpenPartialHomeomorph.subtypeCoord_source] at hy
    exact hψV hy
  · rw [OpenPartialHomeomorph.subtypeCoord_apply]
    exact congrArg Prod.snd (hψ y)

/-- **The implicit function chart of a zero set with an extra coordinate.** Let `V` be an
open subset of a finite-dimensional real space `E`, and let `x ∈ V` be a zero of `f : E → F` at
which `f` has strict derivative `D`, and let `g : E → G` have strict derivative `g'` at `x`, with
`D.prod g'` onto. Then, with `n + dim F + dim G = dim E`, there is an open partial homeomorphism
from the zero set of `f` to `EuclideanSpace ℝ (Fin n) × G` whose source contains `x` and lies in
`V`, and whose `G`-component is `g`. Tau Ceti's
`TauCeti.ImplicitAtlas.ThickeningData.exists_openPartialHomeomorph_zeroSet` builds the same chart
for the thickened sections of an implicit atlas. -/
theorem exists_openPartialHomeomorph_zeroSet {f : E → F} {D : E →L[ℝ] F} {g : E → G}
    {g' : E →L[ℝ] G} {V : Set E} (hV : IsOpen V) (x : {y : E | f y = 0}) (hxV : (x : E) ∈ V)
    (hf : HasStrictFDerivAt f D x) (hg : HasStrictFDerivAt g g' x)
    (hsurj : Surjective (D.prod g')) :
    ∃ n : ℕ, n + finrank ℝ F + finrank ℝ G = finrank ℝ E ∧
      ∃ e : OpenPartialHomeomorph {y : E | f y = 0} (EuclideanSpace ℝ (Fin n) × G),
        x ∈ e.source ∧ (∀ y ∈ e.source, (y : E) ∈ V) ∧ ∀ y, (e y).2 = g y :=
  exists_openPartialHomeomorph_zeroSet_of_inter_eq hV rfl x hxV hf hg hsurj

end HasStrictFDerivAt

end
