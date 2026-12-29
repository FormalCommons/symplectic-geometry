/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Isolating
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.LocalIndexConstancy
import SymplecticGeometry.Topology.IsLocalHomeomorph

/-!
# The local degree of a local homeomorphism counts its fibre

Let `M` and `N` be Hausdorff spaces charted on finite-dimensional real normed spaces `E` and `F`
of dimension `n`, oriented by `o` and `o'`, and let `f : C(M, N)` be a local homeomorphism at the
points of a set `s`. Let `U ⊆ s` be a preconnected open set in which `f` takes the value `y` at
only finitely many points. Then the local degree of `f` on `U` at `y`,
`(o.comap U.isOpenEmbedding').localDegree o' hE (f.restrict U) y`, counts these points, up to a
sign that is the same for all of them.

Indeed, adding up the local indices of `f` at these points gives the local degree
(`TauCeti.HomologicalOrientation.localDegree_restrict_eq_sum_localIndex`). Each local index is `1`
or `-1`
(`TauCeti.HomologicalOrientation.localIndex_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn`), and it
is the same at all points of the preconnected set `U`
(`TauCeti.HomologicalOrientation.localIndex_eq_of_isLocalHomeomorphOn_of_isPreconnected`).

When `U` has compact closure and `f` does not take the value `y` on its frontier, there are only
finitely many such points (`IsLocalHomeomorphOn.finite_preimage_singleton_inter`). In that case a
local degree of `1` or `-1` on `U` means that exactly one point of `U` is sent to `y`.

By Rouché's principle
(`TauCeti.HomologicalOrientation.localDegree_restrict_eq_of_norm_sub_lt`), two local
homeomorphisms `f, g : M → F` to a normed space that are close enough on the frontier of `U` have
the same local degree on `U` at `y`. So, on a preconnected `U` with compact closure, they take the
value `y` equally often in `U`.

## Main results

* `TauCeti.HomologicalOrientation.localDegree_restrict_eq_localIndex_mul_ncard`: the local degree
  on `U` is the local index of `f` at any point of `U` times the number of points of the fibre in
  `U`.
* `TauCeti.HomologicalOrientation.natAbs_localDegree_restrict_eq_ncard`: its absolute value is that
  number.
* `TauCeti.HomologicalOrientation.exists_preimage_singleton_inter_eq_singleton`: on a set with
  compact closure whose frontier misses the fibre, a local degree of `1` or `-1` means that the
  fibre in `U` is a single point.
* `TauCeti.HomologicalOrientation.ncard_preimage_singleton_inter_eq_of_norm_sub_lt`: two local
  homeomorphisms to `F` that are close on the frontier of a preconnected set `U` with compact
  closure take the value `y` equally often in `U`.
* `TauCeti.HomologicalOrientation.subsingleton_preimage_singleton_inter_of_norm_sub_lt`: under the
  same hypotheses, if the first takes the value `y` at most once in `U`, so does the second.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 2.2, the degree of a map as a sum of
  local degrees over a finite fibre.
-/

public section

open Module Set TopologicalSpace

namespace TauCeti

namespace HomologicalOrientation

variable {M N E F : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  {n : ℕ} (o : HomologicalOrientation M E n) (o' : HomologicalOrientation N F n)
  (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)

include hF in
/-- **The local degree of a local homeomorphism on a preconnected set.** Let `f` be a local
homeomorphism at the points of `s`, and let `U ⊆ s` be a preconnected open set in which `f` takes
the value `y` at only finitely many points. Then the local degree of `f` on `U` at `y` is the local
index of `f` at any point `x` of `U` times the number of these points. -/
theorem localDegree_restrict_eq_localIndex_mul_ncard {f : C(M, N)} {s : Set M}
    (hf : IsLocalHomeomorphOn f s) {U : Opens M} (hUs : (U : Set M) ⊆ s)
    (hUc : IsPreconnected (U : Set M)) {y : N} (hfin : (f ⁻¹' {y} ∩ U).Finite) {x : M}
    (hx : x ∈ U) :
    (o.comap U.isOpenEmbedding').localDegree o' hE (f.restrict U) y =
      o.localIndex o' f x * (f ⁻¹' {y} ∩ U).ncard := by
  rw [o.localDegree_restrict_eq_sum_localIndex o' hE hF hfin, ncard_eq_toFinset_card _ hfin,
    Finset.sum_congr rfl fun z hz ↦ o.localIndex_eq_of_isLocalHomeomorphOn_of_isPreconnected o' hF
      hf hUc hUs ((Finite.mem_toFinset hfin).1 hz).2 hx,
    Finset.sum_const, nsmul_eq_mul, mul_comm]

include hF in
/-- **The local degree of a local homeomorphism counts its fibre up to sign.** Let `f` be a local
homeomorphism at the points of `s`, and let `U ⊆ s` be a preconnected open set in which `f` takes
the value `y` at only finitely many points. Then the absolute value of the local degree of `f` on
`U` at `y` is the number of these points. -/
theorem natAbs_localDegree_restrict_eq_ncard {f : C(M, N)} {s : Set M}
    (hf : IsLocalHomeomorphOn f s) {U : Opens M} (hUs : (U : Set M) ⊆ s)
    (hUc : IsPreconnected (U : Set M)) {y : N} (hfin : (f ⁻¹' {y} ∩ U).Finite) :
    ((o.comap U.isOpenEmbedding').localDegree o' hE (f.restrict U) y).natAbs =
      (f ⁻¹' {y} ∩ U).ncard := by
  rcases eq_empty_or_nonempty (f ⁻¹' {y} ∩ U) with h | ⟨x, -, hx⟩
  · rw [o.localDegree_restrict_eq_sum_localIndex o' hE hF hfin]
    simp [h]
  · rw [o.localDegree_restrict_eq_localIndex_mul_ncard o' hE hF hf hUs hUc hfin hx,
      Int.natAbs_mul, Int.natAbs_natCast]
    rcases o.localIndex_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn o' hF hf (hUs hx) with h | h <;>
      simp [h]

include hF in
/-- **A local degree `±1` means a single point in the fibre.** Let `f` be a local homeomorphism at
the points of `s`, and let `U ⊆ s` be a preconnected open set with compact closure on whose
frontier `f` does not take the value `y`. If the local degree of `f` on `U` at `y` is `1` or `-1`,
then exactly one point of `U` is sent to `y` by `f`. -/
theorem exists_preimage_singleton_inter_eq_singleton {f : C(M, N)} {s : Set M}
    (hf : IsLocalHomeomorphOn f s) {U : Opens M} (hUs : (U : Set M) ⊆ s)
    (hUc : IsPreconnected (U : Set M)) (hU : IsCompact (closure (U : Set M))) {y : N}
    (hy : ∀ x ∈ frontier (U : Set M), f x ≠ y)
    (hd : (o.comap U.isOpenEmbedding').localDegree o' hE (f.restrict U) y = 1 ∨
      (o.comap U.isOpenEmbedding').localDegree o' hE (f.restrict U) y = -1) :
    ∃ x, f ⁻¹' {y} ∩ U = {x} := by
  rw [← ncard_eq_one, ← o.natAbs_localDegree_restrict_eq_ncard o' hE hF hf hUs hUc
    (hf.finite_preimage_singleton_inter f.continuous hUs hU hy)]
  rcases hd with h | h <;> simp [h]

include o hE hF in
/-- **Close local homeomorphisms have fibres of the same size.** Let `M` be oriented by `o`, let
`U` be a preconnected open set with compact closure, and let `f, g : M → F` be local
homeomorphisms at the points of `U`. If `‖g x - f x‖ < ‖f x - y‖ + ‖g x - y‖` on the frontier of
`U`, then `f` and `g` take the value `y` the same number of times in `U`. -/
theorem ncard_preimage_singleton_inter_eq_of_norm_sub_lt {f g : C(M, F)} {U : Opens M}
    (hf : IsLocalHomeomorphOn f U) (hg : IsLocalHomeomorphOn g U)
    (hUc : IsPreconnected (U : Set M)) (hU : IsCompact (closure (U : Set M))) {y : F}
    (hfg : ∀ x ∈ frontier (U : Set M), ‖g x - f x‖ < ‖f x - y‖ + ‖g x - y‖) :
    (g ⁻¹' {y} ∩ U).ncard = (f ⁻¹' {y} ∩ U).ncard := by
  obtain ⟨o'⟩ := nonempty_of_simplyConnectedSpace (M := F) (E := F) hF
  have hfy : ∀ x ∈ frontier (U : Set M), f x ≠ y := fun x hx h ↦ by simpa [h] using hfg x hx
  have hgy : ∀ x ∈ frontier (U : Set M), g x ≠ y := fun x hx h ↦ by
    simpa [h, norm_sub_rev y] using hfg x hx
  rw [← o.natAbs_localDegree_restrict_eq_ncard o' hE hF hg subset_rfl hUc
      (hg.finite_preimage_singleton_inter g.continuous subset_rfl hU hgy),
    ← o.localDegree_restrict_eq_of_norm_sub_lt o' hE hF hU hfg,
    o.natAbs_localDegree_restrict_eq_ncard o' hE hF hf subset_rfl hUc
      (hf.finite_preimage_singleton_inter f.continuous subset_rfl hU hfy)]

include o hE hF in
/-- **A local homeomorphism close to one with a subsingleton fibre has a subsingleton fibre.** Let
`M` be oriented by `o`, let `U` be a preconnected open set with compact closure, and let
`f, g : M → F` be local homeomorphisms at the points of `U`. If
`‖g x - f x‖ < ‖f x - y‖ + ‖g x - y‖` on the frontier of `U` and `f` takes the value `y` at most
once in `U`, then so does `g`. -/
theorem subsingleton_preimage_singleton_inter_of_norm_sub_lt {f g : C(M, F)} {U : Opens M}
    (hf : IsLocalHomeomorphOn f U) (hg : IsLocalHomeomorphOn g U)
    (hUc : IsPreconnected (U : Set M)) (hU : IsCompact (closure (U : Set M))) {y : F}
    (hfg : ∀ x ∈ frontier (U : Set M), ‖g x - f x‖ < ‖f x - y‖ + ‖g x - y‖)
    (hsub : (f ⁻¹' {y} ∩ U).Subsingleton) : (g ⁻¹' {y} ∩ U).Subsingleton := by
  have := hsub.finite.to_subtype
  have hgy : ∀ x ∈ frontier (U : Set M), g x ≠ y := fun x hx h ↦ by
    simpa [h, norm_sub_rev y] using hfg x hx
  have := (hg.finite_preimage_singleton_inter g.continuous subset_rfl hU hgy).to_subtype
  rw [← ncard_le_one_iff_subsingleton,
    o.ncard_preimage_singleton_inter_eq_of_norm_sub_lt hE hF hf hg hUc hU hfg]
  exact ncard_le_one_iff_subsingleton.2 hsub

end HomologicalOrientation

end TauCeti

end
