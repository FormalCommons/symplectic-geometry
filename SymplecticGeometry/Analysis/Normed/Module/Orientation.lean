/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Orientation
public import TauCeti.LinearAlgebra.Orientation.ShortExact
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.Normed.Module.Orientation
import TauCeti.LinearAlgebra.Basis.Exact
import TauCeti.LinearAlgebra.Orientation.Basic
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# Orientations along continuous and convergent families of linear maps

Let `L x : V → W` be a continuous family of injective continuous linear maps between real normed
spaces, `V` finite-dimensional, over a preconnected space. If two of its members are the linear
equivalences `S` and `T`, then `S` and `T` carry each orientation of `V` to the same orientation of
`W` (`Orientation.map_eq_map_of_continuous`): the determinant of `S⁻¹ ∘ L x` never vanishes and is
`1` where `L x = S`, so it is positive where `L x = T`
(`TauCeti.det_pos_of_continuous_of_forall_det_ne_zero`).

Tau Ceti's `Orientation.eventually_map_eq_map_of_continuousAt` is the local form of this, for
families of linear equivalences near a point. Its filter form for maps tending to a linear
equivalence `e₀` is `Orientation.eventually_exists_continuousLinearEquiv_and_map_eq_of_tendsto`:
such maps are eventually linear equivalences, since these form an open set
(`ContinuousLinearEquiv.isOpen`), and they then transport every orientation as `e₀` does. The
proof follows Tau Ceti's `Orientation.eventually_bijective_and_linearMapSign_eq`, and passes from
one orientation to all of them through Tau Ceti's `Orientation.map_eq_map_iff_det_pos`.

For maps `L x : V → W` tending to a surjection `L₀`, bases of `V` assembled from kernel vectors and
lifts have the orientation that `L₀` prescribes
(`Orientation.eventually_exists_basis_append_orientation_eq_shortExact_of_tendsto`). If kernel
vectors `v x` of `L x` tend to a basis `b₀` of `ker L₀`, and vectors `w x`, which need not
converge, are carried by `L x` to bases of `W` of a fixed orientation `p`, then eventually `v x`
followed by `w x` is a basis of `V` oriented subspace first by `b₀` and `p` through `L₀`
(Tau Ceti's `Orientation.shortExact`). The `L x` are eventually onto and the `v x` eventually form
bases of their kernels; the basis is Tau Ceti's `Module.Basis.ofExactLift`, its orientation is the
one induced through `L x` (`Orientation.shortExact_basis_orientation`), and Tau Ceti's
`Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto` with
`Orientation.shortExactLeft_eq_iff` carries that orientation over to `L₀`. The assembly of the
basis follows the proof of Tau Ceti's private
`eventually_orientation_eq_shortExactLeft_iff_of_tendsto_basis`.

## Main results

* `Orientation.map_eq_map_of_continuous`: two linear equivalences that a continuous family of
  injective linear maps over a preconnected space joins transport orientations alike.
* `Orientation.eventually_exists_continuousLinearEquiv_and_map_eq_of_tendsto`: maps tending to a
  linear equivalence `e₀` are eventually linear equivalences that transport orientations as `e₀`
  does.
* `Orientation.eventually_exists_basis_append_orientation_eq_shortExact_of_tendsto`: along maps
  tending to a surjection, convergent kernel vectors followed by lifts of bases of a fixed
  orientation eventually form a basis with the orientation induced through the limit.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix A.2, for orientations of exact sequences.
-/

public section

open Filter Module
open scoped Topology

namespace Orientation

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {ι : Type*} [Fintype ι]

/-- **Linear equivalences joined by injective maps transport orientations alike.** Let `L` be a
continuous family of injective continuous linear maps `V → W`, `V` finite-dimensional, over a
preconnected space. If `L x₀` is the linear equivalence `S` and `L x₁` the linear equivalence
`T`, then `S` and `T` carry each orientation of `V`, indexed by a type of cardinality the
dimension of `V`, to the same orientation of `W`. -/
theorem map_eq_map_of_continuous [FiniteDimensional ℝ V] {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {L : X → V →L[ℝ] W} (hL : Continuous L)
    (hinj : ∀ x, Function.Injective (L x)) {S T : V ≃ₗ[ℝ] W} {x₀ x₁ : X}
    (hS : (L x₀ : V →ₗ[ℝ] W) = S) (hT : (L x₁ : V →ₗ[ℝ] W) = T)
    (hι : Fintype.card ι = finrank ℝ V) (o : Orientation ℝ V ι) :
    map ι S o = map ι T o := by
  -- The determinant of `S⁻¹ ∘ L x` never vanishes, and is `1` at `x₀`.
  let A (x : X) : V →L[ℝ] V := (S.toContinuousLinearEquiv.symm : W →L[ℝ] V).comp (L x)
  have hA (x : X) : (A x : V →ₗ[ℝ] V) = S.symm.toLinearMap ∘ₗ (L x : V →ₗ[ℝ] W) :=
    LinearMap.ext fun v ↦ by simp [A]
  have hne (x : X) : (A x).det ≠ 0 := by
    rw [ContinuousLinearMap.det, hA, ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not,
      LinearMap.ker_eq_bot]
    exact S.symm.injective.comp (hinj x)
  have h₀ : 0 < (A x₀).det := by
    rw [ContinuousLinearMap.det, hA, hS, ← LinearEquiv.coe_trans, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, LinearMap.det_id]
    exact one_pos
  have h₁ := TauCeti.det_pos_of_continuous_of_forall_det_ne_zero
    (continuous_const.clm_comp hL) hne h₀ x₁
  rw [ContinuousLinearMap.det, hA, hT, ← LinearEquiv.coe_trans] at h₁
  exact ((o.map_eq_map_iff_det_pos T S hι).2 h₁).symm

/-- **Maps tending to a linear equivalence eventually transport orientations alike.** Let
continuous linear maps `B a : V → W`, `V` complete, tend along `l` to a continuous linear
equivalence `e₀`. Then eventually along `l` the map `B a` is a continuous linear equivalence `F`,
and `F` carries each orientation of `V`, indexed by a type of cardinality the dimension of `V`, to
the same orientation of `W` as `e₀` does. -/
theorem eventually_exists_continuousLinearEquiv_and_map_eq_of_tendsto [CompleteSpace V]
    {α : Type*} {l : Filter α} {B : α → V →L[ℝ] W} {e₀ : V ≃L[ℝ] W}
    (hB : Tendsto B l (𝓝 (e₀ : V →L[ℝ] W))) (hι : Fintype.card ι = finrank ℝ V) :
    ∀ᶠ a in l, ∃ F : V ≃L[ℝ] W, (F : V →L[ℝ] W) = B a ∧
      ∀ o : Orientation ℝ V ι, map ι F.toLinearEquiv o = map ι e₀.toLinearEquiv o := by
  have hequiv := hB.eventually (ContinuousLinearEquiv.isOpen.mem_nhds ⟨e₀, rfl⟩)
  rcases isEmpty_or_nonempty (Orientation ℝ V ι) with hO | hO
  · filter_upwards [hequiv] with a ⟨F, hF⟩
    exact ⟨F, hF, fun o ↦ hO.elim o⟩
  obtain ⟨o₀⟩ := hO
  -- Whether `F` transports an orientation as `e₀` does depends only on `det (e₀⁻¹ ∘ F)`, so the
  -- statement for one orientation `o₀` gives it for all.
  filter_upwards [hequiv, hB.eventually (eventually_map_eq_map_of_continuousAt hι o₀ (L := id)
    (fun _ ↦ continuousAt_id) rfl)] with a ⟨F, hF⟩ ha
  refine ⟨F, hF, fun o ↦ ?_⟩
  rw [map_eq_map_iff_det_pos o _ _ hι, ← map_eq_map_iff_det_pos o₀ _ _ hι]
  exact ha F hF

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {a c : ℕ}

/-- **Kernel vectors followed by lifts form a basis of the short-exact orientation.** Let
continuous linear maps `L x : V → W`, `V` finite-dimensional, tend along `l` to a surjection `L₀`,
with `W` of dimension `c`. Let `v x` be families of kernel vectors of `L x` tending to a basis `b₀`
of `ker L₀`, and let `w x` be families of vectors of `V` such that `L x ∘ w x` is a basis of `W`
of orientation `p`; the `w x` need not converge. Then eventually along `l` the family `v x`
followed by `w x` is a basis of `V`, whose orientation is the one induced subspace first by the
orientations of `b₀` and of `p` through `0 → ker L₀ → V → W → 0` (`Orientation.shortExact`). -/
theorem eventually_exists_basis_append_orientation_eq_shortExact_of_tendsto {α : Type*}
    {l : Filter α} {L : α → V →L[ℝ] W} {L₀ : V →L[ℝ] W} (hL : Tendsto L l (𝓝 L₀))
    (hL₀ : Function.Surjective L₀) (hc : finrank ℝ W = c)
    (b₀ : Basis (Fin a) ℝ (LinearMap.ker L₀.toLinearMap)) {v : α → Fin a → V}
    (hv : Tendsto v l (𝓝 fun i ↦ (b₀ i : V))) (hvL : ∀ᶠ x in l, ∀ i, L x (v x i) = 0)
    (p : Orientation ℝ W (Fin c)) {w : α → Fin c → V}
    (hw : ∀ᶠ x in l, ∃ e : Basis (Fin c) ℝ W, ⇑e = L x ∘ w x ∧ e.orientation = p) :
    ∀ᶠ x in l, ∃ B : Basis (Fin (a + c)) ℝ V, ⇑B = Fin.append (v x) (w x) ∧
      B.orientation = shortExact (LinearMap.ker _).subtype_injective
        (LinearMap.exact_subtype_ker_map L₀.toLinearMap) hL₀ b₀.orientation p
        ((finrank_eq_card_basis b₀).trans (Fintype.card_fin a)) hc := by
  have ha₀ := (finrank_eq_card_basis b₀).trans (Fintype.card_fin a)
  set ov := shortExact (LinearMap.ker _).subtype_injective
    (LinearMap.exact_subtype_ker_map L₀.toLinearMap) hL₀ b₀.orientation p ha₀ hc
  have hind : LinearIndependent ℝ fun i ↦ (b₀ i : V) :=
    b₀.linearIndependent.map' _ (LinearMap.ker_eq_bot.2 (LinearMap.ker _).subtype_injective)
  filter_upwards [hv.eventually hind.eventually, hvL, hw,
    eventually_orientation_eq_shortExactLeft_iff_of_tendsto hL hL₀ b₀ hv hc ov p]
    with x hvi hvx ⟨e, he, hep⟩ hx
  -- `L x` is onto, since its range contains the basis `e`, so its kernel has dimension `a`.
  have hg : Function.Surjective (L x) := by
    refine LinearMap.range_eq_top.1 (eq_top_iff.2 ?_)
    rw [← e.span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨w x j, by simp [he]⟩
  have ha : finrank ℝ (LinearMap.ker (L x).toLinearMap) = a := by
    have h₁ := (L x).toLinearMap.finrank_range_add_finrank_ker
    have h₂ := L₀.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hg, finrank_top] at h₁
    rw [LinearMap.range_eq_top.2 hL₀, finrank_top] at h₂
    omega
  -- The vectors `v x` form a basis `b` of `ker (L x)`.
  set b : Basis (Fin a) ℝ (LinearMap.ker (L x).toLinearMap) :=
    basisOfLinearIndependentOfCardEqFinrank' (fun i ↦ ⟨v x i, hvx i⟩)
      (LinearIndependent.of_comp (LinearMap.ker _).subtype hvi) (by rw [Fintype.card_fin, ha])
  have hb (i : Fin a) : (b i : V) = v x i := by simp [b, basisOfLinearIndependentOfCardEqFinrank']
  have ht (j : Fin c) : (L x).toLinearMap (w x j) = e j := by simp [he]
  refine ⟨(Basis.ofExactLift (LinearMap.ker _).subtype_injective
    (LinearMap.exact_subtype_ker_map (L x).toLinearMap) b e (w x) ht).reindex finSumFinEquiv,
    ?_, ?_⟩
  · rw [Basis.coe_reindex_ofExactLift]
    exact congrArg (Fin.append · _) (funext hb)
  · rw [← shortExact_basis_orientation (LinearMap.ker _).subtype_injective
      (LinearMap.exact_subtype_ker_map (L x).toLinearMap) hg ha hc b e _
      (fun i ↦ by simp) (fun j ↦ by simp [ht]), hep,
      ← shortExactLeft_eq_iff]
    exact ((hx hg ha b hb).2 (shortExactLeft_shortExact _ _ _ _ _ _ _).symm).symm

end Orientation

end
