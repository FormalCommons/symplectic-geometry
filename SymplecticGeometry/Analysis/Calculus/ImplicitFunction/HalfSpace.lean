/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Geometry.Manifold.Instances.Real
import TauCeti.Geometry.Manifold.Boundary.Model
import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# The implicit function theorem on a half-space

Let `ℓ : E → ℝ` be a nonzero continuous linear functional on a finite-dimensional real space `E`,
so that `{y | 0 ≤ ℓ y}` is a closed half-space with boundary hyperplane `ker ℓ`. Let `f : E → F`
and `g : E → G` be strictly differentiable at a point `x` of the half-space with `f x = 0`, and
suppose that the derivative of `y ↦ (f y, g y)` is already onto on `ker ℓ`. Then the part of the
zero set of `f` in the half-space is, near `x`, homeomorphic to an open subset of the product of a
Euclidean half-space `EuclideanHalfSpace (n + 1)` with `G`, by a chart whose `G`-component is `g`
and whose normal coordinate is `ℓ`: so the boundary of the half-space goes to the boundary
hyperplane of `EuclideanHalfSpace (n + 1)`.

This is the half-space form of Tau Ceti's `TauCeti.exists_openPartialHomeomorph_zeroSet`, the
local model of the submersion axiom of an implicit atlas, and it is proved in the same way: the
implicit function theorem `HasStrictFDerivAt.implicitToOpenPartialHomeomorph` straightens the
map `y ↦ ((f y, g y), ℓ y)`, and `OpenPartialHomeomorph.subtypeCoord` restricts the straightening
to the zero set. Taking `ℓ` as a coordinate of the straightened map is what makes the chart
respect the half-space. With `x` in the interior (`0 < ℓ x`) the theorem still holds; it is meant
for boundary points, where the hypothesis on `ker ℓ` asks that `f` and its restriction to the
boundary hyperplane both be submersions, jointly with `g`.

## Main results

* `HasStrictFDerivAt.exists_openPartialHomeomorph_zeroSet_halfSpace`: the chart above.
* `ContinuousLinearMap.range_prod_eq_top_of_surjective_comp_ker`: a linear map onto on the
  kernel of a nonzero functional `ℓ` stays onto when `ℓ` is added as a coordinate.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Proposition 5.3.4 (the boundary case of the
  submersion axiom for the zero set of a section)
-/

public section

noncomputable section

open Function Module

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If a continuous linear map `A` is onto already on the kernel of a nonzero functional `ℓ`, then
`v ↦ (A v, ℓ v)` is onto. -/
theorem range_prod_eq_top_of_surjective_comp_ker {A : E →L[𝕜] F} {ℓ : E →L[𝕜] 𝕜} (hℓ : ℓ ≠ 0)
    (hA : Surjective (A ∘L ℓ.ker.subtypeL)) : (A.prod ℓ).range = ⊤ := by
  obtain ⟨v, hv⟩ : ∃ v, ℓ v ≠ 0 := by
    by_contra! h
    exact hℓ (ContinuousLinearMap.ext h)
  refine LinearMap.range_eq_top.2 fun ⟨a, t⟩ ↦ ?_
  set w := (t / ℓ v) • v
  obtain ⟨k, hk⟩ := hA (a - A w)
  refine ⟨k + w, ?_⟩
  have hk0 : ℓ k = 0 := by simp
  have hk' : A k = a - A w := by simpa using hk
  simp [w, hk', hk0, hv]

end ContinuousLinearMap

namespace HasStrictFDerivAt

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- **The implicit function theorem on a half-space.** Let `ℓ` be a nonzero continuous linear
functional on a finite-dimensional real space `E`, and let `x` be a point of the half-space
`0 ≤ ℓ` at which `f : E → F` vanishes. Suppose that `f` and `g : E → G` are strictly
differentiable at `x`, with derivatives `f'` and `g'` such that `(f', g')` is onto on `ker ℓ`.
Then, with `n + 1 + dim F + dim G = dim E`, there is an open partial homeomorphism from the zero
set of `f` in the half-space to `EuclideanHalfSpace (n + 1) × G`, defined at `x`, whose zeroth
coordinate is `ℓ` and whose `G`-component is `g`. In particular it maps the points of the zero set
with `ℓ y = 0` to the boundary hyperplane. It is the half-space form of Tau Ceti's
`TauCeti.exists_openPartialHomeomorph_zeroSet`. -/
theorem exists_openPartialHomeomorph_zeroSet_halfSpace {f : E → F} {g : E → G}
    {f' : E →L[ℝ] F} {g' : E →L[ℝ] G} {ℓ : E →L[ℝ] ℝ} (x : {y : E | 0 ≤ ℓ y ∧ f y = 0})
    (hf : HasStrictFDerivAt f f' x) (hg : HasStrictFDerivAt g g' x) (hℓ : ℓ ≠ 0)
    (hsurj : Surjective ((f'.prod g') ∘L ℓ.ker.subtypeL)) :
    ∃ n : ℕ, n + 1 + finrank ℝ F + finrank ℝ G = finrank ℝ E ∧
      ∃ e : OpenPartialHomeomorph {y : E | 0 ≤ ℓ y ∧ f y = 0} (EuclideanHalfSpace (n + 1) × G),
        x ∈ e.source ∧ (∀ y, (e y).1.val 0 = ℓ y) ∧ ∀ y, (e y).2 = g y := by
  set Φ' := (f'.prod g').prod ℓ
  have hΦ : HasStrictFDerivAt (fun y ↦ ((f y, g y), ℓ y)) Φ' x :=
    (hf.prodMk hg).prodMk ℓ.hasStrictFDerivAt
  have hr : Φ'.range = ⊤ := ContinuousLinearMap.range_prod_eq_top_of_surjective_comp_ker hℓ hsurj
  set n := finrank ℝ Φ'.ker
  have hdim : n + 1 + finrank ℝ F + finrank ℝ G = finrank ℝ E := by
    have := LinearMap.finrank_range_add_finrank_ker (Φ' : E →ₗ[ℝ] (F × G) × ℝ)
    rw [hr, finrank_top] at this
    simp only [finrank_prod, Module.finrank_self] at this
    omega
  let σ : Φ'.ker ≃L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  let B := TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n
  have hB (v : EuclideanSpace ℝ (Fin (n + 1))) : (B.symm v).2 = v 0 := by
    have h := TauCeti.euclideanHalfSpaceBoundaryNormalEquiv_apply_zero n (B.symm v).1 (B.symm v).2
    rw [Prod.mk.eta] at h
    exact h.symm.trans (congrArg (· 0) (B.apply_symm_apply v))
  set ψ := hΦ.implicitToOpenPartialHomeomorph _ Φ' hr
  have hψ (y : E) : (ψ y).1 = ((f y, g y), ℓ y) :=
    hΦ.implicitToOpenPartialHomeomorph_fst hr y
  -- `ι` parametrizes the slice `f = 0, ℓ ≥ 0` of the straightened coordinates, `π` reads it
  let ι : EuclideanHalfSpace (n + 1) × G → ((F × G) × ℝ) × Φ'.ker :=
    fun z ↦ (((0, z.2), (B.symm z.1.val).2), σ.symm (B.symm z.1.val).1)
  let π : ((F × G) × ℝ) × Φ'.ker → EuclideanHalfSpace (n + 1) × G :=
    fun q ↦ (⟨B (σ q.2, max q.1.2 0), by simp [B]⟩, q.1.1.2)
  have hπι : ∀ z, π (ι z) = z := by
    rintro ⟨⟨v, hv⟩, c⟩
    have : max (B.symm v).2 0 = (B.symm v).2 := max_eq_left (by rw [hB]; exact hv)
    simp only [π, ι, ContinuousLinearEquiv.apply_symm_apply, this, Prod.mk.eta]
  have hleft : Set.LeftInvOn π ι (ι ⁻¹' ψ.target) := fun z _ ↦ hπι z
  refine ⟨n, hdim, ψ.subtypeCoord _ ⟨x⟩ ι π (fun {z} hz ↦ ?_) (fun {y} _ hy ↦ ?_)
    hleft (by fun_prop) (Continuous.continuousOn (by fun_prop)), ?_, fun y ↦ ?_,
    fun y ↦ ?_⟩
  · have h := hψ (ψ.symm (ι z))
    rw [ψ.right_inv hz] at h
    simp only [ι, Prod.mk.injEq] at h
    refine ⟨?_, h.1.1.symm⟩
    simp only [ι]
    rw [← h.2, hB]
    exact z.1.property
  · obtain ⟨hy0, hfy⟩ := hy
    ext <;> simp [ι, π, hψ, hfy, hy0, B]
  · rw [OpenPartialHomeomorph.subtypeCoord_source]
    exact hΦ.mem_implicitToOpenPartialHomeomorph_source hr
  · rw [OpenPartialHomeomorph.subtypeCoord_apply]
    simp [π, hψ, B, y.property.1]
  · rw [OpenPartialHomeomorph.subtypeCoord_apply]
    simp [π, hψ]

end HasStrictFDerivAt
