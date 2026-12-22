/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import TauCeti.Geometry.Symplectic.AlmostComplex.ContinuousLinearMap
public import TauCeti.Geometry.Symplectic.Prod.Skew
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.SliceLimit

/-!
# The skew structure on `ℂ × V` of a family of data

Gromov's graph construction turns the solutions of a perturbed Cauchy–Riemann equation into
holomorphic maps for one almost complex structure on the product of the domain and the target.
This file sets it up in coordinates, as a field on `ℂ × V` for a real normed space `V`
(finite-dimensional in the last result), depending on a parameter `q : Q`. Given

* `j : Q → ℂ → (ℂ →L[ℝ] ℂ)`, complex structures on the domain,
* `J : Q → V → (V →L[ℝ] V)`, complex structures on the target, and
* `L : Q → ℂ × V → (ℂ →L[ℝ] V)`, the perturbation term,

the field `SymplecticGeometry.StableMap.skewStructure j J L q` sends a point `(w, x)` to the
endomorphism `(a, h) ↦ (j q w a, J q x (h + L q (w, x) a) - L q (w, x) (j q w a))` of `ℂ × V`.
Tau Ceti's `TauCeti.DomainDependentHomSection.graphStructure` is the same construction on a
product of manifolds; this file is its form in charts, with the joint dependence on parameters
that a convergence argument needs.

## Main results

* `SymplecticGeometry.StableMap.skewStructure_eq_skewProd`: where `j q w` and `J q x` square to
  `-1`, the field at `(w, x)` is Tau Ceti's skew product
  `TauCeti.AlmostComplexStructure.skewProd` of the two structures along `-L q (w, x)`, that is,
  the direct sum transported along the shear `(a, h) ↦ (a, h - L a)`;
* `SymplecticGeometry.StableMap.skewStructure_mul_self`: there, it squares to `-1`;
* `SymplecticGeometry.StableMap.contDiffOn_skewStructure`: the field is `C^n` jointly in the
  parameter and the point on a set where `j`, `J` and `L` are;
* `SymplecticGeometry.StableMap.tendstoUniformlyOn_iteratedFDeriv_skewStructure`: along
  parameters `q i → q₀`, for jointly `C^ℓ` data, the derivatives of order at most `ℓ` of the
  field converge uniformly on compact sets to those of the field of `q₀`, and
  `SymplecticGeometry.StableMap.tendstoLocallyUniformly_iteratedFDeriv_skewStructure` gives the
  locally uniform form, as the compactness theorems of Tau Ceti for the Cauchy–Riemann
  equation take it.

The convergence is Tau Ceti's `ContDiffOn.tendstoUniformlyOn_iteratedFDeriv_slice` for the field
as a jointly `C^ℓ` map of the parameter and the point.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 8.1, where this construction, due to Gromov, appears on the product of a Riemann
  surface with a symplectic manifold.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Theorem 9.2.10.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap

namespace SymplecticGeometry

namespace StableMap

variable {Q V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The skew structure** on `ℂ × V` of complex structures `j` on the domain and `J` on the
target and a perturbation term `L`, at the parameter `q` and the point `(w, x)`: the
endomorphism `(a, h) ↦ (j q w a, J q x (h + L q (w, x) a) - L q (w, x) (j q w a))`. Where
`j q w` and `J q x` square to `-1`, it is the skew product of the two along `-L q (w, x)`
(`SymplecticGeometry.StableMap.skewStructure_eq_skewProd`). -/
def skewStructure (j : Q → ℂ → ℂ →L[ℝ] ℂ) (J : Q → V → V →L[ℝ] V)
    (L : Q → ℂ × V → ℂ →L[ℝ] V) (q : Q) (p : ℂ × V) : ℂ × V →L[ℝ] ℂ × V :=
  ((j q p.1).comp (fst ℝ ℂ V)).prod
    ((J q p.2).comp (snd ℝ ℂ V + (L q p).comp (fst ℝ ℂ V)) -
      (L q p).comp ((j q p.1).comp (fst ℝ ℂ V)))

variable {j : Q → ℂ → ℂ →L[ℝ] ℂ} {J : Q → V → V →L[ℝ] V} {L : Q → ℂ × V → ℂ →L[ℝ] V}

theorem skewStructure_def (j : Q → ℂ → ℂ →L[ℝ] ℂ) (J : Q → V → V →L[ℝ] V)
    (L : Q → ℂ × V → ℂ →L[ℝ] V) (q : Q) (p : ℂ × V) :
    skewStructure j J L q p = ((j q p.1).comp (fst ℝ ℂ V)).prod
      ((J q p.2).comp (snd ℝ ℂ V + (L q p).comp (fst ℝ ℂ V)) -
        (L q p).comp ((j q p.1).comp (fst ℝ ℂ V))) :=
  (rfl)

@[simp]
theorem skewStructure_apply (q : Q) (p : ℂ × V) (v : ℂ × V) :
    skewStructure j J L q p v =
      (j q p.1 v.1, J q p.2 (v.2 + L q p v.1) - L q p (j q p.1 v.1)) := by
  simp [skewStructure_def]

/-- **The skew structure is Tau Ceti's skew product.** Where `j q w` and `J q x` square to `-1`,
the skew structure at `(w, x)` is the skew product
`TauCeti.AlmostComplexStructure.skewProd` of these two structures along `-L q (w, x)`. -/
theorem skewStructure_eq_skewProd {q : Q} {w : ℂ} {x : V} (hj : j q w * j q w = -1)
    (hJ : J q x * J q x = -1) :
    (skewStructure j J L q (w, x) : ℂ × V →ₗ[ℝ] ℂ × V) =
      ((TauCeti.AlmostComplexStructure.ofContinuousLinearMap (j q w)
          fun a ↦ by simpa using congr($hj a)).skewProd
        (TauCeti.AlmostComplexStructure.ofContinuousLinearMap (J q x)
          fun h ↦ by simpa using congr($hJ h))
        (-(L q (w, x) : ℂ →ₗ[ℝ] V))).toLinearMap := by
  ext v <;> simp [sub_eq_add_neg]

/-- **The skew structure squares to `-1`** at every point where `j q w` and `J q x` do. -/
theorem skewStructure_mul_self {q : Q} {w : ℂ} {x : V} (hj : j q w * j q w = -1)
    (hJ : J q x * J q x = -1) :
    skewStructure j J L q (w, x) * skewStructure j J L q (w, x) = -1 := by
  have h := congr($(skewStructure_eq_skewProd (L := L) hj hJ) ∘ₗ
    $(skewStructure_eq_skewProd (L := L) hj hJ))
  rw [TauCeti.AlmostComplexStructure.square_neg] at h
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simpa using congr($h v)

section Smooth

variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- **Joint smoothness of the skew structure.** On a set `U` of parameters and points where `j`,
`J` and `L` are `C^n` jointly in the parameter and the point, so is the skew structure. -/
theorem contDiffOn_skewStructure {n : WithTop ℕ∞} {U : Set (Q × (ℂ × V))}
    (hj : ContDiffOn ℝ n (fun r : Q × (ℂ × V) ↦ j r.1 r.2.1) U)
    (hJ : ContDiffOn ℝ n (fun r : Q × (ℂ × V) ↦ J r.1 r.2.2) U)
    (hL : ContDiffOn ℝ n (fun r : Q × (ℂ × V) ↦ L r.1 r.2) U) :
    ContDiffOn ℝ n (fun r : Q × (ℂ × V) ↦ skewStructure j J L r.1 r.2) U := by
  have hjf := hj.clm_comp (contDiffOn_const (c := fst ℝ ℂ V))
  simp only [skewStructure_def]
  exact (prodₗᵢ ℝ).toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (hjf.prodMk ((hJ.clm_comp (contDiffOn_const.add
      (hL.clm_comp contDiffOn_const))).sub (hL.clm_comp hjf)))

/-- **Joint smoothness of the skew structure**, globally: if `j`, `J` and `L` are `C^n` jointly
in the parameter and the point, so is the skew structure. -/
theorem contDiff_skewStructure {n : WithTop ℕ∞}
    (hj : ContDiff ℝ n (fun r : Q × (ℂ × V) ↦ j r.1 r.2.1))
    (hJ : ContDiff ℝ n (fun r : Q × (ℂ × V) ↦ J r.1 r.2.2))
    (hL : ContDiff ℝ n (fun r : Q × (ℂ × V) ↦ L r.1 r.2)) :
    ContDiff ℝ n (fun r : Q × (ℂ × V) ↦ skewStructure j J L r.1 r.2) :=
  contDiffOn_univ.1 (contDiffOn_skewStructure hj.contDiffOn hJ.contDiffOn hL.contDiffOn)

/-- **`C^ℓ` convergence of the skew structure on compact sets.** Let `j`, `J` and `L` be `C^ℓ`
jointly in the parameter and the point on an open set `U`, and let `K` be a compact set of points
with `{q₀} × K ⊆ U`. Along parameters `q i → q₀`, the derivatives of order at most `ℓ` of the
skew structure of `q i` converge uniformly on `K` to those of the skew structure of `q₀`. -/
theorem tendstoUniformlyOn_iteratedFDeriv_skewStructure {ℓ : ℕ} {U : Set (Q × (ℂ × V))}
    (hU : IsOpen U) (hj : ContDiffOn ℝ ℓ (fun r : Q × (ℂ × V) ↦ j r.1 r.2.1) U)
    (hJ : ContDiffOn ℝ ℓ (fun r : Q × (ℂ × V) ↦ J r.1 r.2.2) U)
    (hL : ContDiffOn ℝ ℓ (fun r : Q × (ℂ × V) ↦ L r.1 r.2) U) {q₀ : Q} {K : Set (ℂ × V)}
    (hK : IsCompact K) (hKU : ∀ p ∈ K, (q₀, p) ∈ U) {ι : Type*} {l : Filter ι} {q : ι → Q}
    (hq : Tendsto q l (𝓝 q₀)) {k : ℕ} (hk : k ≤ ℓ) :
    TendstoUniformlyOn (fun i ↦ iteratedFDeriv ℝ k (skewStructure j J L (q i)))
      (iteratedFDeriv ℝ k (skewStructure j J L q₀)) l K := by
  have h := ContDiffOn.tendstoUniformlyOn_iteratedFDeriv_slice (i := k)
    ((contDiffOn_skewStructure hj hJ hL).of_le (by exact_mod_cast hk)) hU hK hKU hq
    (g := skewStructure j J L) (Eventually.of_forall fun _ _ _ ↦ rfl)
  exact fun u hu ↦ eventually_map.1 (h u hu)

/-- **`C^ℓ` convergence of the skew structure**, in the locally uniform form that Tau Ceti's
compactness theorems for the Cauchy–Riemann equation take for their structures: if `V` is
finite-dimensional and `j`, `J` and `L` are `C^ℓ` jointly in the parameter and the point on
`W × (ℂ × V)` for a neighbourhood `W` of `q₀`, then along parameters `q i → q₀` the derivatives
of order at most `ℓ` of the skew structure of `q i` converge locally uniformly on `ℂ × V` to
those of the skew structure of `q₀`. -/
theorem tendstoLocallyUniformly_iteratedFDeriv_skewStructure [FiniteDimensional ℝ V] {ℓ : ℕ}
    {q₀ : Q} {W : Set Q} (hW : W ∈ 𝓝 q₀)
    (hj : ContDiffOn ℝ ℓ (fun r : Q × (ℂ × V) ↦ j r.1 r.2.1) (W ×ˢ univ))
    (hJ : ContDiffOn ℝ ℓ (fun r : Q × (ℂ × V) ↦ J r.1 r.2.2) (W ×ˢ univ))
    (hL : ContDiffOn ℝ ℓ (fun r : Q × (ℂ × V) ↦ L r.1 r.2) (W ×ˢ univ)) {ι : Type*}
    {l : Filter ι} {q : ι → Q} (hq : Tendsto q l (𝓝 q₀)) (k : ℕ) (hk : (k : ℕ∞) ≤ ℓ) :
    TendstoLocallyUniformly (fun i ↦ iteratedFDeriv ℝ k (skewStructure j J L (q i)))
      (iteratedFDeriv ℝ k (skewStructure j J L q₀)) l := by
  obtain ⟨W', hW'W, hW'o, hq₀⟩ := mem_nhds_iff.1 hW
  have hU : IsOpen (W' ×ˢ (univ : Set (ℂ × V))) := hW'o.prod isOpen_univ
  refine tendstoLocallyUniformly_iff_forall_isCompact.2 fun K hK ↦ ?_
  exact tendstoUniformlyOn_iteratedFDeriv_skewStructure hU
    (hj.mono (prod_mono hW'W le_rfl)) (hJ.mono (prod_mono hW'W le_rfl))
    (hL.mono (prod_mono hW'W le_rfl)) hK (fun _ _ ↦ ⟨hq₀, mem_univ _⟩) hq (by exact_mod_cast hk)

end Smooth

end StableMap

end SymplecticGeometry

end
