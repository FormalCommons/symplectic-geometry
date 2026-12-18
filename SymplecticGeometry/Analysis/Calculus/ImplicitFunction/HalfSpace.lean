/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Sobolev.Trace.Reflection.Seeley
import TauCeti.Geometry.Manifold.Boundary.Model
import TauCeti.LinearAlgebra.Prod
import TauCeti.LinearAlgebra.Unimodular
import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# The implicit function theorem on a half-space

Let `ℓ : E → ℝ` be a nonzero continuous linear functional on a finite-dimensional real space `E`,
so that `{y | 0 ≤ ℓ y}` is a closed half-space with boundary hyperplane `ker ℓ`. Let `f : E → F`
and `g : E → G` be differentiable at a point `x` of the half-space with `f x = 0`, and suppose that
the derivative of `y ↦ (f y, g y)` is already onto on `ker ℓ`. Then the part of the zero set of `f`
in the half-space is, near `x`, homeomorphic to an open subset of the product of a Euclidean
half-space `EuclideanHalfSpace (n + 1)` with `G`, by a chart whose `G`-component is `g` and whose
normal coordinate is `ℓ`: so the boundary of the half-space goes to the boundary hyperplane of
`EuclideanHalfSpace (n + 1)`.

Two forms are proved. In the first, `f` and `g` are strictly differentiable at `x` as maps on all
of `E`. In the second, the one for the submersion axiom of an implicit atlas at a boundary point,
`f` and `g` are only `C¹` on the half-space near `x`, and the derivatives are taken within the
half-space. Seeley's extension (`TauCeti.HalfSpaceExtension.exists_contDiff_eqOn_upperHalfSpace`,
carried to `{0 ≤ ℓ}` by `ContDiffOn.exists_contDiff_eqOn_halfSpace`) reduces the second form to
the first.

This is the half-space form of Tau Ceti's
`TauCeti.ImplicitAtlas.ThickeningData.exists_openPartialHomeomorph_zeroSet`, and its proof adapts
that one: the implicit function theorem `HasStrictFDerivAt.implicitToOpenPartialHomeomorph`
straightens the map `y ↦ (ℓ y, f y, g y)`, and `OpenPartialHomeomorph.subtypeCoord` restricts the
straightening to the zero set. Taking `ℓ` as a coordinate of the straightened map is what makes the
chart respect the half-space. With `x` in the interior (`0 < ℓ x`) the theorems still hold; they
are meant for boundary points, where the hypothesis on `ker ℓ` asks that `f` and its restriction
to the boundary hyperplane both be submersions, jointly with `g`.

## Main results

* `HasStrictFDerivAt.exists_openPartialHomeomorph_zeroSet_halfSpace`: the chart above, for maps
  strictly differentiable at `x`.
* `HasStrictFDerivAt.exists_openPartialHomeomorph_zeroSet_halfSpace_of_eqOn`: the same, for a map
  `f` that agrees on the half-space near `x` with one strictly differentiable at `x`.
* `ContDiffOn.exists_openPartialHomeomorph_zeroSet_halfSpace`: the chart above, for maps `C¹` on
  the half-space near `x`.
* `ContDiffOn.exists_contDiff_eqOn_halfSpace`: a map `Cⁿ` on the half-space `{0 ≤ ℓ}` near a
  point agrees there, near that point, with a map `Cⁿ` on all of `E`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Proposition 5.3.4 (the boundary case of the
  submersion axiom for the zero set of a section)
-/

public section

noncomputable section

open Function Module Set Topology

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

namespace ContDiffOn

/-- **Local extension from a half-space.** Let `ℓ` be a nonzero continuous linear functional on a
finite-dimensional real space `E`. A map that is `Cⁿ` on the part of a neighbourhood `s` of `a` in
the half-space `{0 ≤ ℓ}` agrees, on the half-space near `a`, with a map `Cⁿ` on all of `E`. -/
theorem exists_contDiff_eqOn_halfSpace {n : ℕ∞} {f : E → F} {ℓ : E →L[ℝ] ℝ} {a : E} {s : Set E}
    (hf : ContDiffOn ℝ n f (s ∩ {y | 0 ≤ ℓ y})) (hs : s ∈ 𝓝 a) (hℓ : ℓ ≠ 0) :
    ∃ f₁ : E → F, ∃ V : Set E, IsOpen V ∧ a ∈ V ∧ V ⊆ s ∧ ContDiff ℝ n f₁ ∧
      EqOn f₁ f (V ∩ {y | 0 ≤ ℓ y}) := by
  obtain ⟨v, hv⟩ := LinearMap.range_eq_top.1
    (Module.Dual.range_eq_top_of_ne_zero (f := (ℓ : Module.Dual ℝ E)) (by exact_mod_cast hℓ)) 1
  -- `L y = (ℓ y, y - ℓ y • v)` identifies `{0 ≤ ℓ}` with Tau Ceti's `upperHalfSpace (ker ℓ)`
  let L : E ≃L[ℝ] ℝ × LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) :=
    ((LinearMap.kerProdEquivOfApplyEqOne (f := (ℓ : E →ₗ[ℝ] ℝ)) hv).symm.trans
      (LinearEquiv.prodComm ℝ _ ℝ)).toContinuousLinearEquiv
  have hL (y : E) : (L y).1 = ℓ y := LinearMap.kerProdEquivOfApplyEqOne_symm_apply_snd hv y
  have hf₀ : ContDiffOn ℝ n (f ∘ L.symm)
      (L.symm ⁻¹' s ∩ TauCeti.HalfSpaceExtension.upperHalfSpace _) :=
    hf.comp L.symm.contDiff.contDiffOn fun z hz ↦
      ⟨hz.1, by simpa [← hL] using TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mp hz.2⟩
  have hs₀ : L.symm ⁻¹' s ∈ 𝓝 (L a) :=
    L.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hs)
  obtain ⟨f₀, r, hr, hrs, hf₀c, heq⟩ :=
    TauCeti.HalfSpaceExtension.exists_contDiff_eqOn_upperHalfSpace hf₀ hs₀
  refine ⟨f₀ ∘ L, L ⁻¹' Metric.ball (L a) r, Metric.isOpen_ball.preimage L.continuous,
    by simpa using hr, fun y hy ↦ by simpa using hrs hy, hf₀c.comp L.contDiff, fun y hy ↦ ?_⟩
  have := heq ⟨hy.1, TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mpr (by rw [hL]; exact hy.2)⟩
  simpa using this

end ContDiffOn

namespace HasStrictFDerivAt

/-- **The implicit function theorem on a half-space, for a map that agrees near `x` with a
strictly differentiable one.** Let `ℓ` be a nonzero continuous linear functional on a
finite-dimensional real space `E`, let `V` be an open set containing a point `x` of the half-space
`0 ≤ ℓ` at which `f : E → F` vanishes, and let `f₁ : E → F` agree with `f` on the part of `V` in
the half-space. Suppose that `f₁` and `g : E → G` are strictly differentiable at `x`, with
derivatives `f'` and `g'` such that `(f', g')` is onto on `ker ℓ`. Then, with
`n + 1 + dim F + dim G = dim E`, there is an open partial homeomorphism from the zero set of `f`
in the half-space to `EuclideanHalfSpace (n + 1) × G`, defined at `x`, whose source lies in `V`,
whose zeroth coordinate is `ℓ` and whose `G`-component is `g`. -/
theorem exists_openPartialHomeomorph_zeroSet_halfSpace_of_eqOn {f f₁ : E → F} {g : E → G}
    {f' : E →L[ℝ] F} {g' : E →L[ℝ] G} {ℓ : E →L[ℝ] ℝ} {V : Set E} (hV : IsOpen V)
    (x : {y : E | 0 ≤ ℓ y ∧ f y = 0}) (hxV : (x : E) ∈ V)
    (hfV : EqOn f₁ f (V ∩ {y | 0 ≤ ℓ y}))
    (hf : HasStrictFDerivAt f₁ f' x) (hg : HasStrictFDerivAt g g' x) (hℓ : ℓ ≠ 0)
    (hsurj : Surjective ((f'.prod g') ∘L ℓ.ker.subtypeL)) :
    ∃ n : ℕ, n + 1 + finrank ℝ F + finrank ℝ G = finrank ℝ E ∧
      ∃ e : OpenPartialHomeomorph {y : E | 0 ≤ ℓ y ∧ f y = 0} (EuclideanHalfSpace (n + 1) × G),
        x ∈ e.source ∧ (∀ y ∈ e.source, (y : E) ∈ V) ∧ (∀ y, (e y).1.val 0 = ℓ y) ∧
          ∀ y, (e y).2 = g y := by
  set Φ' := ℓ.prod (f'.prod g')
  have hΦ : HasStrictFDerivAt (fun y ↦ (ℓ y, (f₁ y, g y))) Φ' x :=
    ℓ.hasStrictFDerivAt.prodMk (hf.prodMk hg)
  have hr : Φ'.range = ⊤ := LinearMap.range_eq_top.2 <|
    (LinearMap.surjective_prod_iff (f := (ℓ : E →ₗ[ℝ] ℝ)) (g := _)).2
      ⟨LinearMap.range_eq_top.1
        (Module.Dual.range_eq_top_of_ne_zero (f := (ℓ : Module.Dual ℝ E)) (by exact_mod_cast hℓ)),
        hsurj⟩
  set n := finrank ℝ Φ'.ker
  have hdim : n + 1 + finrank ℝ F + finrank ℝ G = finrank ℝ E := by
    have := LinearMap.finrank_range_add_finrank_ker (Φ' : E →ₗ[ℝ] ℝ × (F × G))
    rw [hr, finrank_top] at this
    simp only [finrank_prod, Module.finrank_self] at this
    omega
  let σ : Φ'.ker ≃L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  let B := TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n
  set ψ := (hΦ.implicitToOpenPartialHomeomorph _ Φ' hr).restrOpen V hV
  have hψ (y : E) : (ψ y).1 = (ℓ y, (f₁ y, g y)) :=
    hΦ.implicitToOpenPartialHomeomorph_fst hr y
  have hψV {y : E} (hy : y ∈ ψ.source) : y ∈ V := by
    rw [OpenPartialHomeomorph.restrOpen_source] at hy
    exact hy.2
  -- `ι` parametrizes the slice `f = 0, ℓ ≥ 0` of the straightened coordinates, `π` reads it
  let ι : EuclideanHalfSpace (n + 1) × G → (ℝ × (F × G)) × Φ'.ker :=
    fun z ↦ (((B.symm z.1.val).2, (0, z.2)), σ.symm (B.symm z.1.val).1)
  let π : (ℝ × (F × G)) × Φ'.ker → EuclideanHalfSpace (n + 1) × G :=
    fun q ↦ (⟨B (σ q.2, max q.1.1 0), by simp [B]⟩, q.1.2.2)
  have hπι : ∀ z, π (ι z) = z := by
    rintro ⟨⟨v, hv⟩, c⟩
    have : max (B.symm v).2 0 = (B.symm v).2 := max_eq_left (by simpa [B] using hv)
    simp only [π, ι, ContinuousLinearEquiv.apply_symm_apply, this, Prod.mk.eta]
  have hleft : Set.LeftInvOn π ι (ι ⁻¹' ψ.target) := fun z _ ↦ hπι z
  refine ⟨n, hdim, ψ.subtypeCoord _ ⟨x⟩ ι π (fun {z} hz ↦ ?_) (fun {y} hyψ hy ↦ ?_)
    hleft (by fun_prop) (Continuous.continuousOn (by fun_prop)), ?_, fun y hy ↦ ?_, fun y ↦ ?_,
    fun y ↦ ?_⟩
  · set y := ψ.symm (ι z)
    have h := hψ y
    rw [ψ.right_inv hz] at h
    have hℓy : 0 ≤ ℓ y := by
      rw [← show (ι z).1.1 = ℓ y from congrArg Prod.fst h]
      simpa [ι, B] using z.1.property
    have hf₁y : f₁ y = 0 := by simpa [ι] using (congrArg (fun q ↦ q.2.1) h).symm
    exact ⟨hℓy, (hfV ⟨hψV (ψ.map_target hz), hℓy⟩).symm.trans hf₁y⟩
  · obtain ⟨hy0, hfy⟩ := hy
    have hf₁y : f₁ y = 0 := (hfV ⟨hψV hyψ, hy0⟩).trans hfy
    ext <;> simp [ι, π, hψ, hf₁y, hy0, B]
  · rw [OpenPartialHomeomorph.subtypeCoord_source, OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hΦ.mem_implicitToOpenPartialHomeomorph_source hr, hxV⟩
  · rw [OpenPartialHomeomorph.subtypeCoord_source] at hy
    exact hψV hy
  · rw [OpenPartialHomeomorph.subtypeCoord_apply]
    simp [π, hψ, B, y.property.1]
  · rw [OpenPartialHomeomorph.subtypeCoord_apply]
    simp [π, hψ]

/-- **The implicit function theorem on a half-space.** Let `ℓ` be a nonzero continuous linear
functional on a finite-dimensional real space `E`, and let `x` be a point of the half-space
`0 ≤ ℓ` at which `f : E → F` vanishes. Suppose that `f` and `g : E → G` are strictly
differentiable at `x`, with derivatives `f'` and `g'` such that `(f', g')` is onto on `ker ℓ`.
Then, with `n + 1 + dim F + dim G = dim E`, there is an open partial homeomorphism from the zero
set of `f` in the half-space to `EuclideanHalfSpace (n + 1) × G`, defined at `x`, whose zeroth
coordinate is `ℓ` and whose `G`-component is `g`. In particular it maps the points of the zero set
with `ℓ y = 0` to the boundary hyperplane. It is the half-space form of Tau Ceti's
`TauCeti.ImplicitAtlas.ThickeningData.exists_openPartialHomeomorph_zeroSet`. -/
theorem exists_openPartialHomeomorph_zeroSet_halfSpace {f : E → F} {g : E → G}
    {f' : E →L[ℝ] F} {g' : E →L[ℝ] G} {ℓ : E →L[ℝ] ℝ} (x : {y : E | 0 ≤ ℓ y ∧ f y = 0})
    (hf : HasStrictFDerivAt f f' x) (hg : HasStrictFDerivAt g g' x) (hℓ : ℓ ≠ 0)
    (hsurj : Surjective ((f'.prod g') ∘L ℓ.ker.subtypeL)) :
    ∃ n : ℕ, n + 1 + finrank ℝ F + finrank ℝ G = finrank ℝ E ∧
      ∃ e : OpenPartialHomeomorph {y : E | 0 ≤ ℓ y ∧ f y = 0} (EuclideanHalfSpace (n + 1) × G),
        x ∈ e.source ∧ (∀ y, (e y).1.val 0 = ℓ y) ∧ ∀ y, (e y).2 = g y := by
  obtain ⟨n, hdim, e, hx, -, hℓe, hge⟩ :=
    exists_openPartialHomeomorph_zeroSet_halfSpace_of_eqOn isOpen_univ x (mem_univ _)
      (fun _ _ ↦ rfl) hf hg hℓ hsurj
  exact ⟨n, hdim, e, hx, hℓe, hge⟩

end HasStrictFDerivAt

namespace ContDiffOn

/-- **The implicit function theorem on a half-space, for `C¹` maps on the half-space.** Let `ℓ` be
a nonzero continuous linear functional on a finite-dimensional real space `E`, let `U` be a
neighbourhood of a point `x` of the half-space `0 ≤ ℓ`, and let `f : E → F` and `g : E → G` be
`C¹` on the part of `U` in the half-space, with `f x = 0`. Suppose that their derivatives `f'` and
`g'` at `x` within the half-space are such that `(f', g')` is onto on `ker ℓ`. Then, with
`n + 1 + dim F + dim G = dim E`, there is an open partial homeomorphism from the zero set of `f`
in the half-space to `EuclideanHalfSpace (n + 1) × G`, defined at `x`, whose source lies in `U`,
whose zeroth coordinate is `ℓ`, and whose `G`-component is `g` on its source. In particular it
maps the points of its source with `ℓ y = 0` to the boundary hyperplane. It is the half-space
form of Tau Ceti's `TauCeti.ImplicitAtlas.ThickeningData.exists_openPartialHomeomorph_zeroSet`,
whose maps are `C¹` on an open set. -/
theorem exists_openPartialHomeomorph_zeroSet_halfSpace {f : E → F} {g : E → G}
    {f' : E →L[ℝ] F} {g' : E →L[ℝ] G} {ℓ : E →L[ℝ] ℝ} {U : Set E}
    (x : {y : E | 0 ≤ ℓ y ∧ f y = 0})
    (hf : ContDiffOn ℝ 1 f (U ∩ {y | 0 ≤ ℓ y})) (hg : ContDiffOn ℝ 1 g (U ∩ {y | 0 ≤ ℓ y}))
    (hU : U ∈ 𝓝 (x : E)) (hf' : HasFDerivWithinAt f f' {y | 0 ≤ ℓ y} x)
    (hg' : HasFDerivWithinAt g g' {y | 0 ≤ ℓ y} x) (hℓ : ℓ ≠ 0)
    (hsurj : Surjective ((f'.prod g') ∘L ℓ.ker.subtypeL)) :
    ∃ n : ℕ, n + 1 + finrank ℝ F + finrank ℝ G = finrank ℝ E ∧
      ∃ e : OpenPartialHomeomorph {y : E | 0 ≤ ℓ y ∧ f y = 0} (EuclideanHalfSpace (n + 1) × G),
        x ∈ e.source ∧ (∀ y ∈ e.source, (y : E) ∈ U) ∧ (∀ y, (e y).1.val 0 = ℓ y) ∧
          ∀ y ∈ e.source, (e y).2 = g y := by
  obtain ⟨k, V, hV, hxV, hVU, hk, hkfg⟩ :=
    (hf.prodMk hg).exists_contDiff_eqOn_halfSpace hU hℓ
  -- the derivative of the extension `k` of `(f, g)` at `x` is the one within the half-space
  have hkx : HasStrictFDerivAt k (f'.prod g') x := by
    have hs := hk.contDiffAt.hasStrictFDerivAt
      (hk.differentiable one_ne_zero x).hasFDerivAt one_ne_zero
    have hkk : (fun y ↦ (f y, g y)) =ᶠ[𝓝[{y | 0 ≤ ℓ y}] (x : E)] k :=
      hkfg.symm.eventuallyEq_of_mem <|
        Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV)) self_mem_nhdsWithin
    have := (ℓ.uniqueDiffOn_halfSpace 0 _ x.property.1).eq
      (hs.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq hkk (hkfg ⟨hxV, x.property.1⟩).symm)
      (hf'.prodMk hg')
    rwa [this] at hs
  obtain ⟨n, hdim, e, hx, heV, hℓe, hge⟩ :=
    HasStrictFDerivAt.exists_openPartialHomeomorph_zeroSet_halfSpace_of_eqOn
      hV x hxV (fun y hy ↦ congrArg Prod.fst (hkfg hy)) hkx.fst hkx.snd hℓ
      (by simpa using hsurj)
  refine ⟨n, hdim, e, hx, fun y hy ↦ hVU (heV y hy), hℓe, fun y hy ↦ ?_⟩
  rw [hge]
  exact congrArg Prod.snd (hkfg ⟨heV y hy, y.property.1⟩)

end ContDiffOn

end
