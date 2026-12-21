/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.MorseSmale
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.Gradient
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.MorseSmale
import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.SmallHamiltonian.EuclideanMorseChart
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Gradient

/-!
# A Morse–Smale small Hamiltonian with Euclidean Morse charts

Let `σ` be a symplectic form on a compact Hausdorff boundaryless manifold `M` modelled on a
finite-dimensional real normed space `E`. This file shows that there are a smooth almost complex
structure `J` compatible with `σ` and a Morse function `H₀` such that, for the metric
`g_J(u, v) = σ(u, J v)`, every critical point of `H₀` is the centre of a Morse chart of `H₀` in
which `g_J` is Euclidean (`TauCeti.MorseChart.IsEuclidean`), and the negative gradient flow of
`H₀` for `g_J` is Morse–Smale (`SymplecticGeometry.IsMorseSmaleGradient`).

The proof puts together three results of the library.

* `TauCeti.SmoothTwoForm.IsSymplectic.exists_compatible_isMorse_isEuclidean` gives a compatible
  `J₀` and a Morse function `H₀` whose critical points have Morse charts in which `g_{J₀}` is
  Euclidean. By Tau Ceti's `TauCeti.isAdaptedPseudoGradient_neg_mgradient`, the field
  `X₀ = -∇_{g_{J₀}} H₀` is then an adapted pseudo-gradient of `H₀`.
* `TauCeti.IsAdaptedPseudoGradient.exists_isMorseSmale_eqOn` (Smale's theorem) changes `X₀` away
  from an open neighbourhood `U` of the critical points into a Morse–Smale adapted
  pseudo-gradient `X` of `H₀`.
* Choose an open `V` containing the critical points with `closure V ⊆ U`.
  `TauCeti.SmoothTwoForm.Compatible.exists_compatible_eq_and_neg_mgradient_eq` gives a compatible
  `J` that equals `J₀` on `closure V` and for which `-∇_{g_J} H₀ = X`.

The Morse charts of `H₀`, restricted to `V`, stay Euclidean for `g_J`, since `g_J = g_{J₀}` there
(`TauCeti.MorseChart.IsEuclidean.restr_of_inner_eq`).
So `-∇_{g_J} H₀ = X` is the adapted pseudo-gradient of Tau Ceti's
`TauCeti.isAdaptedPseudoGradient_neg_mgradient` for `g_J`, and
`TauCeti.IsAdaptedPseudoGradient.isMorseSmaleGradient_iff` turns the Morse–Smale condition for
`X` into `SymplecticGeometry.IsMorseSmaleGradient` for `g_J`.

## Main results

* `TauCeti.SmoothTwoForm.IsSymplectic.exists_compatible_isMorse_isEuclidean_isMorseSmaleGradient`:
  the existence theorem above.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Theorem 2.2.5
  (Morse–Smale pseudo-gradients exist).
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Section 4.1 (compatible almost complex structures).
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **A Morse–Smale small Hamiltonian with Euclidean Morse charts.** Let `σ` be a symplectic form
on a compact Hausdorff boundaryless manifold `M` whose model is a finite-dimensional real normed
space `E`. Then there are a smooth almost complex structure `J` compatible with `σ` and a Morse
function `H₀` on `M` such that, for the metric `g_J(u, v) = σ(u, J v)` of the pair
(`TauCeti.SmoothTwoForm.Compatible.metric`, installed as
`TauCeti.SmoothTwoForm.Compatible.riemannianBundle`), every critical point `x` of `H₀` has a Morse
chart of `H₀` in which `g_J` is Euclidean, and the negative gradient flow of `H₀` for `g_J` is
Morse–Smale. -/
theorem IsSymplectic.exists_compatible_isMorse_isEuclidean_isMorseSmaleGradient [T2Space M]
    [CompactSpace M] {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsSymplectic) :
    ∃ (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M) (hJ : σ.Compatible J) (H₀ : M → ℝ),
      IsMorse 𝓘(ℝ, E) H₀ ∧
        (∀ x ∈ criticalPoints 𝓘(ℝ, E) H₀,
          letI := hJ.riemannianBundle
          ∃ φ : MorseChart E H₀ x, φ.IsEuclidean) ∧
        SymplecticGeometry.IsMorseSmaleGradient hJ.metric H₀ := by
  obtain ⟨J₀, hJ₀, H₀, hH₀, hφ₀⟩ := hσ.exists_compatible_isMorse_isEuclidean
  have hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ H₀ := hH₀.contMDiff
  -- The negative gradient for `g_{J₀}` is an adapted pseudo-gradient; make it Morse–Smale.
  obtain ⟨X, hX, U, hU, hcU, hXU, hMS⟩ := by
    letI := hJ₀.riemannianBundle
    exact (isAdaptedPseudoGradient_neg_mgradient hs fun x hx ↦
      hφ₀ x (mem_criticalPoints_iff_mfderiv_eq_zero.2 hx)).exists_isMorseSmale_eqOn hH₀
  -- An open `V ∋ crit` with `closure V ⊆ U`, and a compatible `J = J₀` on `closure V`.
  obtain ⟨V, hV, hcV, hVU⟩ := normal_exists_closure_subset
    hH₀.finite_criticalPoints.isClosed hU hcU
  obtain ⟨J, hJ, hJV, hJX⟩ := hJ₀.exists_compatible_eq_and_neg_mgradient_eq (f := H₀)
    (hs.of_le (by simp)) hX.contMDiff
    (fun x hx ↦ hX.mvfderiv_apply_lt_zero x fun h ↦ hx (mvfderiv_eq_zero_iff.2 h)) hU
    (fun x hx ↦ hcU (mem_criticalPoints_iff_mfderiv_eq_zero.2 (mvfderiv_eq_zero_iff.1 hx)))
    (fun x hx ↦ (hXU hx).symm) isClosed_closure hVU
  -- The Morse charts of `H₀`, restricted to `V`, are Euclidean for `g_J`.
  have hφ : letI := hJ.riemannianBundle
      ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) H₀ x = 0 → ∃ φ : MorseChart E H₀ x, φ.IsEuclidean := by
    intro x hx
    have hxc := mem_criticalPoints_iff_mfderiv_eq_zero.2 hx
    obtain ⟨φ, hφ⟩ := hφ₀ x hxc
    refine ⟨φ.restr hV (hcV hxc), MorseChart.IsEuclidean.restr_of_inner_eq _ _ hφ hV _
      fun y hy v w ↦ ?_⟩
    -- `g_J = g_{J₀}` at `y ∈ V`, since `J y = J₀ y` there.
    rw [hJ.riemannianBundle_def, hJ₀.riemannianBundle_def]
    simp only [Bundle.ContMDiffRiemannianMetric.toRiemannianMetric_inner, Compatible.metric_inner,
      hJV y (subset_closure hy) w]
  refine ⟨J, hJ, H₀, hH₀, fun x hx ↦ hφ x (mem_criticalPoints_iff_mfderiv_eq_zero.1 hx), ?_⟩
  rw [hJ.riemannianBundle_def] at hφ hJX
  let : Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨hJ.metric.toRiemannianMetric⟩
  rw [IsAdaptedPseudoGradient.isMorseSmaleGradient_iff (g := hJ.metric) hs
    (isAdaptedPseudoGradient_neg_mgradient hs hφ)]
  subst hJX
  exact hMS

end SmoothTwoForm

end TauCeti

end
