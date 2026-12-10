/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.IsotopyExtension.Ball.Basic
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic

/-!
# Composing a symplectic ball embedding with a symplectic map

If `j` is a symplectic embedding of the closed ball `B(r)` into `(M, σ)` and `f : M → N` is a
smooth injective map with `f^* τ = σ`, then `f ∘ j` is a symplectic embedding of `B(r)` into
`(N, τ)`. In particular every slice `Φ_s` of a diffeotopy of `M` whose slices preserve `σ`, such
as a compactly supported Hamiltonian diffeotopy, carries symplectic ball embeddings to symplectic
ball embeddings. This is a step of the proof of McDuff–Salamon, Proposition 7.1.22 (second part),
where the diffeotopy moreover fixes every point outside a compact subset of the open ball, so that
its slices map `B(r)` onto itself (Mathlib's `Set.image_perm`, applied to the slice as an
equivalence). A smooth family of symplectic balls can also be reparametrized by a smooth family of
symplectic self-embeddings of a ball `B(R)`, `R ≤ r`, that map that ball into itself, as the
normalization of a family of ball embeddings does in the proof of McDuff–Salamon, Theorem 7.1.23.

## Main results

* `SymplecticGeometry.IsSymplecticBallEmbedding.comp`: `f ∘ j` is a symplectic ball embedding
  for a smooth injective `f` with `f^* τ = σ`.
* `SymplecticGeometry.isSymplecticBallEmbedding_diffeomorph_comp_iff`: for a diffeomorphism
  `φ : M → N`, `φ ∘ j` is a symplectic ball embedding for `τ` exactly when `j` is one for
  `φ^* τ`; one direction is `comp`, the other is `comp` along `φ⁻¹`.
* `SymplecticGeometry.IsSymplecticBallEmbedding.diffeotopy_comp`: `z ↦ Φ (s, j z)` is a
  symplectic ball embedding when the slice `Φ_s` preserves `σ`.
* `SymplecticGeometry.IsSymplecticBallEmbedding.isSymplecticBallFamily_diffeotopy_comp`:
  `(s, z) ↦ Φ (s, j z)` is a smooth family of symplectic ball embeddings when every slice
  `Φ_s` preserves `σ`.
* `SymplecticGeometry.IsSymplecticBallEmbedding.comp_of_mapsTo`: `j ∘ χ` is a symplectic
  embedding of `B(R)` when `χ` is a symplectic embedding of `B(R)`, `R ≤ r`, for `ω₀` that maps
  `B(R)` into itself.
* `SymplecticGeometry.IsSymplecticBallFamily.comp_of_mapsTo`: `(t, z) ↦ e (t, χ (t, z))` is a
  smooth family of symplectic ball embeddings of `B(R)` when every `χ_t` is a symplectic
  embedding of `B(R)`, `R ≤ r`, that maps `B(R)` into itself.
* `TauCeti.SymplecticForm.IsSymplectomorphism.isSymplecticBallEmbedding`: a continuous linear
  equivalence `e : StdSpace (Fin n) ≃L[ℝ] W` that pulls a symplectic form `σ` on `W` back to the
  standard form is a symplectic embedding of every closed ball for the constant form of `σ`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Proposition 7.1.22, and the proof of Theorem 7.1.23.
-/

public section

open Function Metric
open scoped ContDiff Manifold

namespace SymplecticGeometry

open TauCeti

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {n : ℕ} {σ : SmoothTwoForm I M} {r : ℝ} {j : StdSpace (Fin n) → M}

/-- If `j` is a symplectic embedding of `B(r)` into `(M, σ)` and `f : M → N` is smooth,
injective and pulls `τ` back to `σ`, then `f ∘ j` is a symplectic embedding of `B(r)` into
`(N, τ)`. -/
theorem IsSymplecticBallEmbedding.comp (hj : IsSymplecticBallEmbedding σ r j)
    {τ : SmoothTwoForm I' N} {f : M → N} (hf : ContMDiff I I' ∞ f) (hfi : Injective f)
    (hfτ : mpullback I I' f τ.val = σ.val) : IsSymplecticBallEmbedding τ r (f ∘ j) := by
  obtain ⟨U, hU, hrU, hjU⟩ := hj.exists_contMDiffOn
  refine (isSymplecticBallEmbedding_def _ _ _).2
    ⟨⟨U, hU, hrU, hf.comp_contMDiffOn hjU⟩, hfi.comp_injOn hj.injOn, fun z hz ↦ ?_⟩
  have hjz : MDifferentiableAt 𝓘(ℝ, StdSpace (Fin n)) I j z :=
    (hjU.contMDiffAt (hU.mem_nhds (hrU (ball_subset_closedBall hz)))).mdifferentiableAt
      (by simp)
  rw [mpullback_comp_at hjz (hf.mdifferentiableAt (by simp)), hfτ]
  exact hj.mpullback_eq hz

/-- For a diffeomorphism `φ : M → N` and a two-form `τ` on `N`, the map `φ ∘ j` is a symplectic
embedding of `B(r)` into `(N, τ)` exactly when `j` is a symplectic embedding of `B(r)` into
`(M, φ^* τ)`. For the push-forward `(φ⁻¹)^* σ` of a form `σ` on `M`, Tau Ceti's
`SmoothForm.mpullback_mpullback_symm` turns the right side into
`IsSymplecticBallEmbedding σ r j`. -/
theorem isSymplecticBallEmbedding_diffeomorph_comp_iff (φ : M ≃ₘ⟮I, I'⟯ N)
    {τ : SmoothTwoForm I' N} :
    IsSymplecticBallEmbedding τ r (φ ∘ j) ↔
      IsSymplecticBallEmbedding (SmoothForm.mpullback φ φ.contMDiff τ) r j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp φ.contMDiff φ.injective (SmoothForm.coe_mpullback ..).symm⟩
  have h' := h.comp φ.symm.contMDiff φ.symm.injective
    (τ := SmoothForm.mpullback φ φ.contMDiff τ)
    (by rw [← SmoothForm.coe_mpullback _ φ.symm.contMDiff, SmoothForm.mpullback_symm_mpullback])
  simpa only [comp_def, Diffeomorph.symm_apply_apply] using h'

/-- If `j` is a symplectic embedding of `B(r)` into `(M, σ)` and the slice `Φ_s` of a diffeotopy
`Φ` of `M` preserves `σ`, then `z ↦ Φ (s, j z)` is a symplectic embedding of `B(r)`. Every slice
of a compactly supported Hamiltonian diffeotopy preserves `σ`
(`TauCeti.Diffeotopy.IsCompactlySupportedHamiltonian`). -/
theorem IsSymplecticBallEmbedding.diffeotopy_comp (hj : IsSymplecticBallEmbedding σ r j)
    {Φ : Diffeotopy I ∞ M} {s : unitInterval}
    (hΦ : Φ.timeSlice s ∈ SmoothForm.diffeomorphStabilizer σ) :
    IsSymplecticBallEmbedding σ r fun z ↦ Φ (s, j z) := by
  have h := hj.comp (Φ.timeSlice s).contMDiff (Φ.timeSlice s).injective
    (by rw [← SmoothForm.coe_mpullback _ (Φ.timeSlice s).contMDiff,
      SmoothForm.mem_diffeomorphStabilizer.1 hΦ])
  simpa only [comp_def, Diffeotopy.timeSlice_apply] using h

/-- If `j` is a symplectic embedding of `B(r)` into `(M, σ)` and every slice of a diffeotopy `Φ`
of `M` preserves `σ`, then `(s, z) ↦ Φ (s, j z)` is a smooth family of symplectic embeddings of
`B(r)`. -/
theorem IsSymplecticBallEmbedding.isSymplecticBallFamily_diffeotopy_comp
    (hj : IsSymplecticBallEmbedding σ r j) {Φ : Diffeotopy I ∞ M}
    (hΦ : ∀ s, Φ.timeSlice s ∈ SmoothForm.diffeomorphStabilizer σ) :
    IsSymplecticBallFamily σ r fun p ↦ Φ (p.1, j p.2) := by
  obtain ⟨U, hUo, hrU, hjU⟩ := hj.exists_contMDiffOn
  exact (isSymplecticBallFamily_def _ _ _).2 ⟨⟨U, hUo, hrU, Φ.contMDiff.comp_contMDiffOn
    (contMDiffOn_fst.prodMk (hjU.comp contMDiffOn_snd fun _ hp ↦ hp.2))⟩,
    fun s ↦ hj.diffeotopy_comp (hΦ s)⟩

/-- If `j` is a symplectic embedding of `B(r)` into `(M, σ)` and `χ` is a symplectic embedding
of `B(R)`, `R ≤ r`, for `ω₀` that maps `B(R)` into itself, then `j ∘ χ` is a symplectic embedding
of `B(R)` into `(M, σ)`. -/
theorem IsSymplecticBallEmbedding.comp_of_mapsTo (hj : IsSymplecticBallEmbedding σ r j) {R : ℝ}
    (hRr : R ≤ r) {χ : StdSpace (Fin n) → StdSpace (Fin n)}
    (hχ : IsSymplecticBallEmbedding (stdForm (Fin n)).constSmooth R χ)
    (hχR : Set.MapsTo χ (closedBall 0 R) (closedBall 0 R)) :
    IsSymplecticBallEmbedding σ R (j ∘ χ) := by
  obtain ⟨U, hU, hrU, hjU⟩ := hj.exists_contMDiffOn
  obtain ⟨V, hV, hRV, hχV⟩ := hχ.exists_contMDiffOn
  have hRr' : Set.MapsTo χ (closedBall 0 R) (closedBall 0 r) :=
    hχR.mono_right (closedBall_subset_closedBall hRr)
  refine (isSymplecticBallEmbedding_def _ _ _).2
    ⟨⟨V ∩ χ ⁻¹' U, hχV.continuousOn.isOpen_inter_preimage hV hU,
      fun z hz ↦ ⟨hRV hz, hrU (hRr' hz)⟩,
      hjU.comp (hχV.mono Set.inter_subset_left) fun _ hz ↦ hz.2⟩,
      hj.injOn.comp hχ.injOn hRr', fun z hz ↦ ?_⟩
  have hr : 0 < r := (pos_of_mem_ball hz).trans_le hRr
  have hχz := hRr' (ball_subset_closedBall hz)
  have hjz : MDifferentiableAt 𝓘(ℝ, StdSpace (Fin n)) I j (χ z) :=
    (hjU.contMDiffAt (hU.mem_nhds (hrU hχz))).mdifferentiableAt (by simp)
  have hχz' : MDifferentiableAt 𝓘(ℝ, StdSpace (Fin n)) 𝓘(ℝ, StdSpace (Fin n)) χ z :=
    (hχV.contMDiffAt (hV.mem_nhds (hRV (ball_subset_closedBall hz)))).mdifferentiableAt
      (by simp)
  rw [mpullback_comp_at hχz' hjz σ.val,
    mpullback_apply_congr (f := χ) (x := z) (hj.mpullback_eq_of_mem_closedBall hr hχz)]
  exact hχ.mpullback_eq hz

/-- **Reparametrizing a family of symplectic balls.** Suppose `IsSymplecticBallFamily σ r e`,
and let `χ` be a jointly smooth family of self-maps of `StdSpace (Fin n)` whose slices are
symplectic embeddings of a ball `B(R)`, `R ≤ r`, for `ω₀`, each mapping `B(R)` into
itself. Then `(t, z) ↦ e (t, χ (t, z))` satisfies `IsSymplecticBallFamily σ R`. -/
theorem IsSymplecticBallFamily.comp_of_mapsTo {e : unitInterval × StdSpace (Fin n) → M}
    (he : IsSymplecticBallFamily σ r e) {R : ℝ} (hRr : R ≤ r)
    {χ : unitInterval × StdSpace (Fin n) → StdSpace (Fin n)}
    (hχ : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, StdSpace (Fin n))) 𝓘(ℝ, StdSpace (Fin n)) ∞ χ)
    (hχe : ∀ t, IsSymplecticBallEmbedding (stdForm (Fin n)).constSmooth R fun z ↦ χ (t, z))
    (hχR : ∀ t, Set.MapsTo (fun z ↦ χ (t, z)) (closedBall 0 R) (closedBall 0 R)) :
    IsSymplecticBallFamily σ R fun p ↦ e (p.1, χ p) := by
  obtain ⟨U, hU, hrU, heU⟩ := he.exists_contMDiffOn
  have hRU : ∀ t, ∀ z ∈ closedBall (0 : StdSpace (Fin n)) R, χ (t, z) ∈ U := fun t z hz ↦
    hrU (closedBall_subset_closedBall hRr (hχR t hz))
  -- A neighbourhood `V` of `B(R)` that every `χ_t` maps into `U`, by the tube lemma.
  obtain ⟨_u, V, -, hV, hu, hRV, hUV⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_closedBall (0 : StdSpace (Fin n)) R) (hU.preimage hχ.continuous)
    fun p hp ↦ hRU p.1 p.2 hp.2
  exact (isSymplecticBallFamily_def _ _ _).2
    ⟨⟨V, hV, hRV, heU.comp (contMDiffOn_fst.prodMk hχ.contMDiffOn) fun p hp ↦
      ⟨Set.mem_univ _, hUV ⟨hu (Set.mem_univ _), hp.2⟩⟩⟩,
      fun t ↦ (he.isSymplecticBallEmbedding t).comp_of_mapsTo hRr (hχe t) (hχR t)⟩

/-- A continuous linear equivalence `e : StdSpace (Fin n) ≃L[ℝ] W` that pulls a symplectic form
`σ` on `W` back to the standard form is a symplectic embedding of the closed ball `B(r)` into `W`
with the constant form of `σ`, for every radius `r`. -/
theorem _root_.TauCeti.SymplecticForm.IsSymplectomorphism.isSymplecticBallEmbedding
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : SymplecticForm W} {e : StdSpace (Fin n) ≃L[ℝ] W}
    (he : (stdForm (Fin n)).IsSymplectomorphism σ e.toLinearEquiv) (r : ℝ) :
    IsSymplecticBallEmbedding σ.constSmooth r e :=
  (isSymplecticBallEmbedding_id r).comp e.contDiff.contMDiff e.injective
    (by
      rw [← he.mpullback_constSmooth (e := e), SmoothForm.coe_mpullback,
        ContinuousLinearEquiv.coe_toDiffeomorph])

end SymplecticGeometry

end
