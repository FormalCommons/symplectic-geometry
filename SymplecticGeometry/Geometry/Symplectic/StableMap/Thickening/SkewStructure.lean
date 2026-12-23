/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import TauCeti.Geometry.Symplectic.AlmostComplex.ContinuousLinearMap
public import TauCeti.Geometry.Symplectic.Prod.Skew
public import SymplecticGeometry.Geometry.Symplectic.StableMap.FibreChart
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Datum
public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Prod
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Atlas
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.TameFamily
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.PerturbationInChart
import SymplecticGeometry.Analysis.Calculus.IteratedFDeriv.SliceCutoff
import TauCeti.Analysis.Calculus.ContDiff.TendstoAt
import TauCeti.Analysis.Calculus.IteratedFDeriv.SliceLimit

/-!
# The skew structure on `E × V` of a family of data

Gromov's graph construction turns the solutions of a perturbed Cauchy–Riemann equation into
holomorphic maps for one almost complex structure on the product of the domain and the target.
This file sets it up in coordinates, as a field on `E × V` for real normed spaces `E` and `V`
(finite-dimensional in the last result), depending on a parameter `q : Q`. The domain factor `E`
need not be `ℂ`: it may, for instance, be a product of several disc coordinates. Given

* `j : Q → E → (E →L[ℝ] E)`, complex structures on the domain,
* `J : Q → V → (V →L[ℝ] V)`, complex structures on the target, and
* `L : Q → E × V → (E →L[ℝ] V)`, the perturbation term,

the field `SymplecticGeometry.StableMap.skewStructure j J L q` sends a point `(w, x)` to the
endomorphism `(a, h) ↦ (j q w a, J q x (h + L q (w, x) a) - L q (w, x) (j q w a))` of `E × V`.
Tau Ceti has analogous constructions: `TauCeti.DomainDependentHomSection.graphStructure`, on a
product of manifolds, and `TauCeti.Floer.graphStructure`, on the Euclidean product `ℂ × V` with
`j = I` and its one-form `X` in the place of `-L`. In both, the target structure may also
depend on the domain point, so neither is a case of the field here, nor the reverse. In this
file `J` depends on the target point only, and all the data depend jointly on a parameter, as
a convergence argument needs.

## Main results

* `SymplecticGeometry.StableMap.skewStructure_eq_skewProd`: where `j q w` and `J q x` square to
  `-1`, the field at `(w, x)` is Tau Ceti's skew product
  `TauCeti.AlmostComplexStructure.skewProd` of the two structures along `-L q (w, x)`, that is,
  the direct sum transported along the shear `(a, h) ↦ (a, h - L a)`;
* `SymplecticGeometry.StableMap.skewStructure_mul_self`: there, it squares to `-1`;
* `SymplecticGeometry.StableMap.isComplexLinear_skewStructure_iff`: a linear map `f` into
  `E × V` is complex linear into the field at `p` exactly when `f.1` is into `j q p.1` and
  `f.2 + L q p ∘ f.1` is into `J q p.2`;
* `SymplecticGeometry.StableMap.contDiffOn_skewStructure`: the field is `C^n` jointly in the
  parameter and the point on a set where `j`, `J` and `L` are;
* `SymplecticGeometry.StableMap.tendstoUniformlyOn_iteratedFDeriv_skewStructure`: along
  parameters `q i → q₀`, for jointly `C^ℓ` data, the derivatives of order at most `ℓ` of the
  field converge uniformly on compact sets to those of the field of `q₀`, and
  `SymplecticGeometry.StableMap.tendstoLocallyUniformly_iteratedFDeriv_skewStructure` gives,
  for finite-dimensional `E` and `V`, their locally uniform convergence on `E × V`. A hypothesis
  on the derivatives of a structure that also depends on a domain point, as in Tau Ceti's
  compactness theorems for the Cauchy–Riemann equation, follows after precomposition with
  `Prod.snd`, by Tau Ceti's `tendstoLocallyUniformly_iteratedFDeriv_comp`.

The convergence is Tau Ceti's `ContDiffOn.tendstoUniformlyOn_iteratedFDeriv_slice` for the field
as a jointly `C^ℓ` map of the parameter and the point.

## The field of a finite set of thickening data

For a finite set `A` of thickening data (`SymplecticGeometry.StableMap.Datum`), fibre charts
`σ γ` of the chart families of its data `γ`, as
`SymplecticGeometry.NodalCurveFamily.exists_fibreChart` gives them, points `b₀ γ` of their bases
and a point `y₀` of `M`, the field is taken on
`(A → ℂ) × F`, `F` the model space of `M`, with parameters
`SymplecticGeometry.StableMap.ChartParameter A P`: the coordinates of points `b γ` of the bases in
their charts at `b₀ γ`, vectors `e γ` of the obstruction spaces, and a parameter of a family
`Jfam : P → SmoothAlmostComplexStructure I M`. The parameter space `P` is a manifold with any
model `IP`, possibly with boundary, such as `unitInterval`.

* `SymplecticGeometry.StableMap.fibreStructureInCharts`: on the `γ`-component, the fibre
  structure of `γ` read in `σ γ` at `(b γ, w γ)`;
* `SymplecticGeometry.StableMap.perturbationInCharts`: the sum over `γ` of `γ.perturbation (e γ)`
  read in `σ γ` and in the chart of `M` at `y₀`, applied to the `γ`-component;
* `SymplecticGeometry.StableMap.skewStructureInCharts`: the skew structure of these and of
  `Jfam` read in the chart of `M` at `y₀`; it depends on the parameter and on `(w, x)` only;
* `SymplecticGeometry.StableMap.skewStructureInCharts_mul_self`: it squares to `-1` on
  `SymplecticGeometry.StableMap.chartsSource`, where all these charts apply;
* `SymplecticGeometry.StableMap.contDiffOn_skewStructureInCharts`: for a jointly smooth `Jfam`,
  with the parameter of `Jfam` read in an extended chart of `P`, it is smooth jointly in the
  parameter and the point there, wherever that coordinate lies in the chart target;
* `SymplecticGeometry.StableMap.tendstoUniformlyOn_iteratedFDeriv_skewStructureInCharts` and
  `SymplecticGeometry.StableMap.tendstoUniformlyOn_iteratedFDeriv_skewStructureInCharts_of_tendsto`:
  along convergent parameters, or convergent points of the bases, vectors and parameters of
  `Jfam`, its derivatives of every order converge uniformly on compact sets. Reading the
  parameter of `Jfam` in the chart at the limit, this is
  `ContDiffOn.tendstoUniformlyOn_iteratedFDeriv_slice_of_uniqueDiffOn`, for parameters in a set
  with unique derivatives, since the chart target need not be open;
* `SymplecticGeometry.StableMap.exists_contDiff_cutoff_skewStructureInCharts`: along convergent
  parameters, near a compact set over whose points at the limit parameter the charts apply, the
  skew structures agree with fields that are smooth on all of `(A → ℂ) × F` and square to `-1`
  near that set, and whose derivatives of every order converge uniformly on the whole space, and
  locally uniformly after precomposition with `Prod.snd`. It cuts off the skew structures by
  `ContDiffOn.exists_contDiff_cutoff_slice_of_uniqueDiffOn` and reads them through `Prod.snd` by
  Tau Ceti's `tendstoLocallyUniformly_iteratedFDeriv_comp`.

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

variable {Q E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- **The skew structure** on `E × V` of complex structures `j` on the domain and `J` on the
target and a perturbation term `L`, at the parameter `q` and the point `(w, x)`: the
endomorphism `(a, h) ↦ (j q w a, J q x (h + L q (w, x) a) - L q (w, x) (j q w a))`. Where
`j q w` and `J q x` square to `-1`, it is the skew product of the two along `-L q (w, x)`
(`SymplecticGeometry.StableMap.skewStructure_eq_skewProd`). -/
def skewStructure (j : Q → E → E →L[ℝ] E) (J : Q → V → V →L[ℝ] V)
    (L : Q → E × V → E →L[ℝ] V) (q : Q) (p : E × V) : E × V →L[ℝ] E × V :=
  ((j q p.1).comp (fst ℝ E V)).prod
    ((J q p.2).comp (snd ℝ E V + (L q p).comp (fst ℝ E V)) -
      (L q p).comp ((j q p.1).comp (fst ℝ E V)))

variable {j : Q → E → E →L[ℝ] E} {J : Q → V → V →L[ℝ] V} {L : Q → E × V → E →L[ℝ] V}

theorem skewStructure_def (j : Q → E → E →L[ℝ] E) (J : Q → V → V →L[ℝ] V)
    (L : Q → E × V → E →L[ℝ] V) (q : Q) (p : E × V) :
    skewStructure j J L q p = ((j q p.1).comp (fst ℝ E V)).prod
      ((J q p.2).comp (snd ℝ E V + (L q p).comp (fst ℝ E V)) -
        (L q p).comp ((j q p.1).comp (fst ℝ E V))) :=
  (rfl)

@[simp]
theorem skewStructure_apply (q : Q) (p : E × V) (v : E × V) :
    skewStructure j J L q p v =
      (j q p.1 v.1, J q p.2 (v.2 + L q p v.1) - L q p (j q p.1 v.1)) := by
  simp [skewStructure_def]

/-- **Reparametrizing the skew structure.** The skew structure at the parameter `f q` is the
skew structure of the data reparametrized by `f`, at `q`. -/
theorem skewStructure_comp {Q' : Type*} (f : Q' → Q) (q : Q') (p : E × V) :
    skewStructure j J L (f q) p =
      skewStructure (fun q ↦ j (f q)) (fun q ↦ J (f q)) (fun q ↦ L (f q)) q p := by
  simp only [skewStructure_def]

/-- **The skew structure is Tau Ceti's skew product.** Where `j q w` and `J q x` square to `-1`,
the skew structure at `(w, x)` is the skew product
`TauCeti.AlmostComplexStructure.skewProd` of these two structures along `-L q (w, x)`. -/
theorem skewStructure_eq_skewProd {q : Q} {w : E} {x : V} (hj : j q w * j q w = -1)
    (hJ : J q x * J q x = -1) :
    (skewStructure j J L q (w, x) : E × V →ₗ[ℝ] E × V) =
      ((TauCeti.AlmostComplexStructure.ofContinuousLinearMap (j q w)
          fun a ↦ by simpa using congr($hj a)).skewProd
        (TauCeti.AlmostComplexStructure.ofContinuousLinearMap (J q x)
          fun h ↦ by simpa using congr($hJ h))
        (-(L q (w, x) : E →ₗ[ℝ] V))).toLinearMap := by
  ext v <;> simp [sub_eq_add_neg]

/-- **The skew structure squares to `-1`** at every point where `j q w` and `J q x` do. -/
theorem skewStructure_mul_self {q : Q} {w : E} {x : V} (hj : j q w * j q w = -1)
    (hJ : J q x * J q x = -1) :
    skewStructure j J L q (w, x) * skewStructure j J L q (w, x) = -1 := by
  have h := congr($(skewStructure_eq_skewProd (L := L) hj hJ) ∘ₗ
    $(skewStructure_eq_skewProd (L := L) hj hJ))
  rw [TauCeti.AlmostComplexStructure.square_neg] at h
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simpa using congr($h v)

/-- **Complex linearity into the skew structure.** For a linear endomorphism `J₀` of `U`, a
linear map `f` from `U` to `E × V` is complex linear from `J₀` to the skew structure at `p`
exactly when its first component is complex linear from `J₀` to `j q p.1` and its second
component plus `L q p` after the first is complex linear from `J₀` to `J q p.2`. -/
theorem isComplexLinear_skewStructure_iff {U : Type*} [AddCommGroup U] [Module ℝ U]
    (J₀ : U →ₗ[ℝ] U) {q : Q} {p : E × V} {f : U →ₗ[ℝ] E × V} :
    TauCeti.IsComplexLinear J₀ (skewStructure j J L q p).toLinearMap f ↔
      TauCeti.IsComplexLinear J₀ (j q p.1).toLinearMap (LinearMap.fst ℝ E V ∘ₗ f) ∧
        TauCeti.IsComplexLinear J₀ (J q p.2).toLinearMap
          (LinearMap.snd ℝ E V ∘ₗ f + (L q p).toLinearMap ∘ₗ LinearMap.fst ℝ E V ∘ₗ f) := by
  simp only [TauCeti.isComplexLinear_iff, LinearMap.ext_iff, LinearMap.comp_apply,
    LinearMap.add_apply, ContinuousLinearMap.coe_coe, skewStructure_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, Prod.ext_iff, forall_and]
  refine ⟨fun h ↦ ⟨h.1, fun u ↦ ?_⟩, fun h ↦ ⟨h.1, fun u ↦ ?_⟩⟩
  · rw [h.2 u, h.1 u, sub_add_cancel]
  · rw [← h.2 u, h.1 u, add_sub_cancel_right]

section Smooth

variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- **Joint smoothness of the skew structure.** On a set `U` of parameters and points where `j`,
`J` and `L` are `C^n` jointly in the parameter and the point, so is the skew structure. -/
theorem contDiffOn_skewStructure {n : WithTop ℕ∞} {U : Set (Q × (E × V))}
    (hj : ContDiffOn ℝ n (fun r : Q × (E × V) ↦ j r.1 r.2.1) U)
    (hJ : ContDiffOn ℝ n (fun r : Q × (E × V) ↦ J r.1 r.2.2) U)
    (hL : ContDiffOn ℝ n (fun r : Q × (E × V) ↦ L r.1 r.2) U) :
    ContDiffOn ℝ n (fun r : Q × (E × V) ↦ skewStructure j J L r.1 r.2) U := by
  have hjf := hj.clm_comp (contDiffOn_const (c := fst ℝ E V))
  simp only [skewStructure_def]
  exact (prodₗᵢ ℝ).toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (hjf.prodMk ((hJ.clm_comp (contDiffOn_const.add
      (hL.clm_comp contDiffOn_const))).sub (hL.clm_comp hjf)))

/-- **Joint smoothness of the skew structure**, globally: if `j`, `J` and `L` are `C^n` jointly
in the parameter and the point, so is the skew structure. -/
theorem contDiff_skewStructure {n : WithTop ℕ∞}
    (hj : ContDiff ℝ n (fun r : Q × (E × V) ↦ j r.1 r.2.1))
    (hJ : ContDiff ℝ n (fun r : Q × (E × V) ↦ J r.1 r.2.2))
    (hL : ContDiff ℝ n (fun r : Q × (E × V) ↦ L r.1 r.2)) :
    ContDiff ℝ n (fun r : Q × (E × V) ↦ skewStructure j J L r.1 r.2) :=
  contDiffOn_univ.1 (contDiffOn_skewStructure hj.contDiffOn hJ.contDiffOn hL.contDiffOn)

/-- **`C^ℓ` convergence of the skew structure on compact sets.** Let `j`, `J` and `L` be `C^ℓ`
jointly in the parameter and the point on an open set `U`, and let `K` be a compact set of points
with `{q₀} × K ⊆ U`. Along parameters `q i → q₀`, the derivatives of order at most `ℓ` of the
skew structure of `q i` converge uniformly on `K` to those of the skew structure of `q₀`. -/
theorem tendstoUniformlyOn_iteratedFDeriv_skewStructure {ℓ : ℕ} {U : Set (Q × (E × V))}
    (hU : IsOpen U) (hj : ContDiffOn ℝ ℓ (fun r : Q × (E × V) ↦ j r.1 r.2.1) U)
    (hJ : ContDiffOn ℝ ℓ (fun r : Q × (E × V) ↦ J r.1 r.2.2) U)
    (hL : ContDiffOn ℝ ℓ (fun r : Q × (E × V) ↦ L r.1 r.2) U) {q₀ : Q} {K : Set (E × V)}
    (hK : IsCompact K) (hKU : ∀ p ∈ K, (q₀, p) ∈ U) {ι : Type*} {l : Filter ι} {q : ι → Q}
    (hq : Tendsto q l (𝓝 q₀)) {k : ℕ} (hk : k ≤ ℓ) :
    TendstoUniformlyOn (fun i ↦ iteratedFDeriv ℝ k (skewStructure j J L (q i)))
      (iteratedFDeriv ℝ k (skewStructure j J L q₀)) l K := by
  have h := ContDiffOn.tendstoUniformlyOn_iteratedFDeriv_slice (i := k)
    ((contDiffOn_skewStructure hj hJ hL).of_le (by exact_mod_cast hk)) hU hK hKU hq
    (g := skewStructure j J L) (Eventually.of_forall fun _ _ _ ↦ rfl)
  exact fun u hu ↦ eventually_map.1 (h u hu)

/-- **Locally uniform `C^ℓ` convergence of the skew structure.** If `E` and `V` are
finite-dimensional and `j`, `J` and `L` are `C^ℓ` jointly in the parameter and the point on
`W × (E × V)` for a neighbourhood `W` of `q₀`, then along parameters `q i → q₀` the derivatives
of order at most `ℓ` of the skew structure of `q i` converge locally uniformly on `E × V` to
those of the skew structure of `q₀`. -/
theorem tendstoLocallyUniformly_iteratedFDeriv_skewStructure [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ V] {ℓ : ℕ}
    {q₀ : Q} {W : Set Q} (hW : W ∈ 𝓝 q₀)
    (hj : ContDiffOn ℝ ℓ (fun r : Q × (E × V) ↦ j r.1 r.2.1) (W ×ˢ univ))
    (hJ : ContDiffOn ℝ ℓ (fun r : Q × (E × V) ↦ J r.1 r.2.2) (W ×ˢ univ))
    (hL : ContDiffOn ℝ ℓ (fun r : Q × (E × V) ↦ L r.1 r.2) (W ×ˢ univ)) {ι : Type*}
    {l : Filter ι} {q : ι → Q} (hq : Tendsto q l (𝓝 q₀)) (k : ℕ) (hk : (k : ℕ∞) ≤ ℓ) :
    TendstoLocallyUniformly (fun i ↦ iteratedFDeriv ℝ k (skewStructure j J L (q i)))
      (iteratedFDeriv ℝ k (skewStructure j J L q₀)) l := by
  obtain ⟨W', hW'W, hW'o, hq₀⟩ := mem_nhds_iff.1 hW
  have hU : IsOpen (W' ×ˢ (univ : Set (E × V))) := hW'o.prod isOpen_univ
  refine tendstoLocallyUniformly_iff_forall_isCompact.2 fun K hK ↦ ?_
  exact tendstoUniformlyOn_iteratedFDeriv_skewStructure hU
    (hj.mono (prod_mono hW'W le_rfl)) (hJ.mono (prod_mono hW'W le_rfl))
    (hL.mono (prod_mono hW'W le_rfl)) hK (fun _ _ ↦ ⟨hq₀, mem_univ _⟩) hq (by exact_mod_cast hk)

end Smooth

section Data

open scoped Manifold ContDiff

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ} {A : Finset (Datum I M g n)}
  {P : Type}

variable (A P) in
/-- The parameters of the skew structure of a finite set `A` of thickening data, read in charts:
for each datum `γ` of `A`, a point of the model space of the base of its chart (the coordinate
of a point of the base) and a vector of its obstruction space, and a parameter of the family of
almost complex structures of the target. -/
abbrev ChartParameter :=
  ((γ : A) → CurveChartModel g n γ.val.r) × ((γ : A) → γ.val.E) × P

/-- **The fibre structures of a finite set of data, read in fibre charts.** For fibre charts `σ γ`
of the chart families of the data `γ` of `A` and points `b₀ γ` of their bases, at a parameter `q`
and a point `w = (w γ)_γ`, the endomorphism of `A → ℂ` that acts on the `γ`-component by the fibre
structure of `γ` read in `σ γ` at `(b γ, w γ)`, where `b γ` is the point of coordinate `q.1 γ` in
the extended chart of the base at `b₀ γ`. -/
def fibreStructureInCharts
    (σ : (γ : A) → PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞)
    (b₀ : (γ : A) → γ.val.chart.B) (q : ChartParameter A P) (w : A → ℂ) :
    (A → ℂ) →L[ℝ] A → ℂ :=
  ContinuousLinearMap.piMap fun γ ↦ γ.val.chart.family.verticalStructureInChart (σ γ)
    ((extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ)).symm (q.1 γ)) (w γ)

/-- **The perturbation term of a finite set of data, read in charts.** For fibre charts `σ γ` of
the chart families of the data `γ` of `A`, points `b₀ γ` of their bases and a point `y₀` of `M`,
at a parameter `q` and a point `(w, x)` of `(A → ℂ) × F`, the sum over `γ` of the perturbation
`γ.perturbation (q.2.1 γ)` read in `σ γ` at `(b γ, w γ)` and at the point `y` of coordinate `x`
in the extended chart at `y₀`, followed by the trivialization of `TM` at `y₀`, applied to the
`γ`-component; `b γ` is the point of coordinate `q.1 γ` in the extended chart of the base at
`b₀ γ`. -/
def perturbationInCharts
    (σ : (γ : A) → PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞)
    (b₀ : (γ : A) → γ.val.chart.B) (y₀ : M) (q : ChartParameter A P) (p : (A → ℂ) × F) :
    (A → ℂ) →L[ℝ] F :=
  ∑ γ : A, ((trivializationAt F (TangentSpace I) y₀).continuousLinearMapAt ℝ
      ((extChartAt I y₀).symm p.2) ∘L LinearMap.toContinuousLinearMap
        (γ.val.chart.family.relativeFormInChart I M (σ γ)
          ((extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ)).symm (q.1 γ), p.1 γ)
          ((extChartAt I y₀).symm p.2) (γ.val.perturbation (q.2.1 γ)))) ∘L
    ContinuousLinearMap.proj γ

variable (P) in
/-- **The set where the skew structure of the data is read in charts**: the parameters and points
`(q, (w, x))` with `q.1 γ` in the target of the extended chart of the base at `b₀ γ`, the point
`(b γ, w γ)` in the source of `σ γ` for every `γ`, and `x` in the target of the extended chart of
`M` at `y₀`. -/
def chartsSource
    (σ : (γ : A) → PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞)
    (b₀ : (γ : A) → γ.val.chart.B) (y₀ : M) : Set (ChartParameter A P × ((A → ℂ) × F)) :=
  {r | (∀ γ, r.1.1 γ ∈ (extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ)).target ∧
      ((extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ)).symm (r.1.1 γ), r.2.1 γ) ∈
        (σ γ).source) ∧ r.2.2 ∈ (extChartAt I y₀).target}

variable {σ : (γ : A) → PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞}
  {b₀ : (γ : A) → γ.val.chart.B} {y₀ : M}

theorem fibreStructureInCharts_def (q : ChartParameter A P) (w : A → ℂ) :
    fibreStructureInCharts σ b₀ q w =
      ContinuousLinearMap.piMap fun γ ↦ γ.val.chart.family.verticalStructureInChart (σ γ)
        ((extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ)).symm (q.1 γ)) (w γ) :=
  (rfl)

@[simp]
theorem fibreStructureInCharts_apply (q : ChartParameter A P) (w v : A → ℂ) (γ : A) :
    fibreStructureInCharts σ b₀ q w v γ = γ.val.chart.family.verticalStructureInChart (σ γ)
      ((extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ)).symm (q.1 γ)) (w γ) (v γ) := by
  rw [fibreStructureInCharts_def, ContinuousLinearMap.coe_piMap', Pi.map_apply]

theorem perturbationInCharts_def (q : ChartParameter A P) (p : (A → ℂ) × F) :
    perturbationInCharts σ b₀ y₀ q p =
      ∑ γ : A, ((trivializationAt F (TangentSpace I) y₀).continuousLinearMapAt ℝ
          ((extChartAt I y₀).symm p.2) ∘L LinearMap.toContinuousLinearMap
            (γ.val.chart.family.relativeFormInChart I M (σ γ)
              ((extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ)).symm (q.1 γ), p.1 γ)
              ((extChartAt I y₀).symm p.2) (γ.val.perturbation (q.2.1 γ)))) ∘L
        ContinuousLinearMap.proj γ :=
  (rfl)

@[simp]
theorem perturbationInCharts_apply (q : ChartParameter A P) (p : (A → ℂ) × F) (v : A → ℂ) :
    perturbationInCharts σ b₀ y₀ q p v =
      ∑ γ : A, (trivializationAt F (TangentSpace I) y₀).continuousLinearMapAt ℝ
        ((extChartAt I y₀).symm p.2)
        (γ.val.chart.family.relativeFormInChart I M (σ γ)
          ((extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ)).symm (q.1 γ), p.1 γ)
          ((extChartAt I y₀).symm p.2) (γ.val.perturbation (q.2.1 γ)) (v γ)) := by
  simp only [perturbationInCharts_def, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap']

theorem mem_chartsSource_iff {r : ChartParameter A P × ((A → ℂ) × F)} :
    r ∈ chartsSource P σ b₀ y₀ ↔
      (∀ γ, r.1.1 γ ∈ (extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ)).target ∧
        ((extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ)).symm (r.1.1 γ), r.2.1 γ) ∈
          (σ γ).source) ∧ r.2.2 ∈ (extChartAt I y₀).target :=
  Iff.rfl

variable (hσ : ∀ γ : A, ∀ q ∈ (σ γ).source,
  γ.val.chart.family.proj (γ.val.chart.family.incl (σ γ q)) = q.1)

include hσ in
/-- **The fibre structures of the data read in fibre charts square to `-1`** at each point whose
components lie in the sources of the fibre charts. -/
theorem fibreStructureInCharts_mul_self {q : ChartParameter A P} {w : A → ℂ}
    (hw : ∀ γ, ((extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ)).symm (q.1 γ), w γ) ∈
      (σ γ).source) :
    fibreStructureInCharts σ b₀ q w * fibreStructureInCharts σ b₀ q w = -1 := by
  ext v γ : 2
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, fibreStructureInCharts_apply,
    fibreStructureInCharts_apply, NodalCurveFamily.verticalStructureInChart_apply_apply (hσ γ)
      (hw γ)]
  simp

section Skew

variable [FiniteDimensional ℝ F]

/-- **The skew structure of a finite set of data, read in charts**: the skew structure
`SymplecticGeometry.StableMap.skewStructure` on `(A → ℂ) × F` of the fibre structures of the
data read in fibre charts (`SymplecticGeometry.StableMap.fibreStructureInCharts`), the structure
`Jfam q.2.2` read in the chart of `M` at `y₀` (`TauCeti.Floer.almostComplexInChartAt`), and the
perturbation term of the data read in these charts
(`SymplecticGeometry.StableMap.perturbationInCharts`). By its form it is a function of the
parameter and of the point `(w, x)` only. -/
def skewStructureInCharts (Jfam : P → TauCeti.SmoothAlmostComplexStructure I M)
    (σ : (γ : A) → PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞)
    (b₀ : (γ : A) → γ.val.chart.B) (y₀ : M) :
    ChartParameter A P → (A → ℂ) × F → (A → ℂ) × F →L[ℝ] (A → ℂ) × F :=
  skewStructure (fibreStructureInCharts σ b₀)
    (fun q x ↦ TauCeti.Floer.almostComplexInChartAt I y₀
      (fun p ↦ (Jfam p).almostComplexStructureAt) (q.2.2, x))
    (perturbationInCharts σ b₀ y₀)

theorem skewStructureInCharts_def (Jfam : P → TauCeti.SmoothAlmostComplexStructure I M) :
    skewStructureInCharts Jfam σ b₀ y₀ =
      skewStructure (fibreStructureInCharts σ b₀)
        (fun q x ↦ TauCeti.Floer.almostComplexInChartAt I y₀
          (fun p ↦ (Jfam p).almostComplexStructureAt) (q.2.2, x))
        (perturbationInCharts σ b₀ y₀) :=
  (rfl)

include hσ in
/-- **The skew structure of the data read in charts squares to `-1`** on the set where it is
read in charts. -/
theorem skewStructureInCharts_mul_self (Jfam : P → TauCeti.SmoothAlmostComplexStructure I M)
    {q : ChartParameter A P} {w : A → ℂ} {x : F} (h : (q, (w, x)) ∈ chartsSource P σ b₀ y₀) :
    skewStructureInCharts Jfam σ b₀ y₀ q (w, x) * skewStructureInCharts Jfam σ b₀ y₀ q (w, x) =
      -1 := by
  rw [skewStructureInCharts_def]
  exact skewStructure_mul_self (fibreStructureInCharts_mul_self hσ fun γ ↦ (h.1 γ).2)
    (TauCeti.Floer.almostComplexInChartAt_comp_self h.2 _)

end Skew

variable [TopologicalSpace P]

/-- **The set where the skew structure of the data is read in charts is open**, for a target
modelled without boundary. -/
theorem isOpen_chartsSource [I.Boundaryless] : IsOpen (chartsSource P σ b₀ y₀) := by
  have : chartsSource P σ b₀ y₀ = (⋂ γ : A, (fun r : ChartParameter A P × ((A → ℂ) × F) ↦
      (r.1.1 γ, r.2.1 γ)) ⁻¹' {p : CurveChartModel g n γ.val.r × ℂ |
        p.1 ∈ (extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ)).target ∧
          ((extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ)).symm p.1, p.2) ∈
            (σ γ).source}) ∩ (fun r ↦ r.2.2) ⁻¹' (extChartAt I y₀).target := by
    ext r
    simp only [mem_chartsSource_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_ofPred_eq]
  rw [this]
  exact (isOpen_iInter_of_finite fun γ ↦
    (isOpen_setOf_extChartAt_symm_prodMk_mem (σ γ).open_source (b₀ γ)).preimage
      (by fun_prop)).inter
    ((isOpen_extChartAt_target y₀).preimage (by fun_prop))

variable {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP]

include hσ

/-- **The fibre structures of the data read in fibre charts are smooth** jointly in the
parameter and the point, on the set where the skew structure is read in charts, for parameters
of the family in a normed space `EP`. -/
theorem contDiffOn_fibreStructureInCharts :
    ContDiffOn ℝ ∞ (fun r : ChartParameter A EP × ((A → ℂ) × F) ↦
      fibreStructureInCharts σ b₀ r.1 r.2.1) (chartsSource EP σ b₀ y₀) := by
  have h : ∀ γ : A, ContDiffOn ℝ ∞ (fun r : ChartParameter A EP × ((A → ℂ) × F) ↦
      γ.val.chart.family.verticalStructureInChart (σ γ)
        ((extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ)).symm (r.1.1 γ)) (r.2.1 γ) ∘L
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℂ) γ)
      (chartsSource EP σ b₀ y₀) := fun γ ↦ by
    have hc : ContDiff ℝ ∞ fun r : ChartParameter A EP × ((A → ℂ) × F) ↦ (r.1.1 γ, r.2.1 γ) := by
      fun_prop
    exact ((NodalCurveFamily.contDiffOn_verticalStructureInChart_extChartAt_symm (hσ γ)
      (b₀ γ)).comp hc.contDiffOn fun r (hr : r ∈ chartsSource EP σ b₀ y₀) ↦ hr.1 γ).clm_comp
      contDiffOn_const
  exact ((ContinuousLinearMap.piEquivL ℝ (A → ℂ) fun _ : A ↦ ℂ).contDiff.comp_contDiffOn
    (contDiffOn_pi' h))

/-- **The perturbation term of the data read in charts is smooth** jointly in the parameter
(the coordinates of the bases and the vectors of the obstruction spaces) and the point, on the
set where the skew structure is read in charts, for parameters of the family in a normed space
`EP`. -/
theorem contDiffOn_perturbationInCharts :
    ContDiffOn ℝ ∞ (fun r : ChartParameter A EP × ((A → ℂ) × F) ↦
      perturbationInCharts σ b₀ y₀ r.1 r.2) (chartsSource EP σ b₀ y₀) := by
  simp only [perturbationInCharts_def]
  refine ContDiffOn.sum fun γ _ ↦ ContDiffOn.clm_comp ?_ contDiffOn_const
  have hφ : ContMDiffOn 𝓘(ℝ, ChartParameter A EP × ((A → ℂ) × F))
      ((𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)).prod (𝓘(ℝ, γ.val.E).prod I)) ∞
      (fun r : ChartParameter A EP × ((A → ℂ) × F) ↦
        (((extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ)).symm (r.1.1 γ), r.2.1 γ),
          r.1.2.1 γ, (extChartAt I y₀).symm r.2.2)) (chartsSource EP σ b₀ y₀) := by
    have h1 : ContDiff ℝ ∞ fun r : ChartParameter A EP × ((A → ℂ) × F) ↦ r.1.1 γ := by fun_prop
    have h2 : ContDiff ℝ ∞ fun r : ChartParameter A EP × ((A → ℂ) × F) ↦ r.2.1 γ := by fun_prop
    have h3 : ContDiff ℝ ∞ fun r : ChartParameter A EP × ((A → ℂ) × F) ↦ r.1.2.1 γ := by
      fun_prop
    refine ContMDiffOn.prodMk (ContMDiffOn.prodMk ?_ h2.contMDiff.contMDiffOn)
      (ContMDiffOn.prodMk h3.contMDiff.contMDiffOn ?_)
    · exact (contMDiffOn_extChartAt_symm (b₀ γ)).comp h1.contMDiff.contMDiffOn
        fun r hr ↦ (hr.1 γ).1
    · exact (contMDiffOn_extChartAt_symm y₀).comp
        (contDiff_snd.comp contDiff_snd).contMDiff.contMDiffOn fun r hr ↦ hr.2
  refine ((γ.val.contMDiffOn_continuousLinearMapAt_comp_relativeFormInChart (hσ γ) y₀).comp hφ
    fun r hr ↦ ⟨(hr.1 γ).2, Set.mem_univ _, ?_⟩).contDiffOn
  simpa using (extChartAt I y₀).map_target hr.2

variable [FiniteDimensional ℝ F] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [ChartedSpace HP P] [IsManifold IP ∞ P]

/-- **The skew structure of the data read in charts is smooth** jointly in the parameter and the
point, for a jointly smooth family `Jfam` over a manifold `P` with model `IP`, possibly with
boundary: one that freezes a smooth domain-dependent structure (as the families of
`TauCeti.SmoothTwoForm.TamesSmoothFamily` do). The parameter of `Jfam` is read in the extended
chart of `P` at `p₀`; the skew structure is then smooth, as a function of the coordinates of the
bases, the vectors of the obstruction spaces, the chart coordinate of the parameter of `Jfam`
and the point, on the set where it is read in charts and that coordinate lies in the chart
target. -/
theorem contDiffOn_skewStructureInCharts {Jfam : P → TauCeti.SmoothAlmostComplexStructure I M}
    (hJ : ∃ K : TauCeti.ContMDiffAlmostComplexStructureFamily I M IP P ⊤,
      K.freezeSmooth = Jfam) (p₀ : P) :
    ContDiffOn ℝ ∞ (fun r : ChartParameter A EP × ((A → ℂ) × F) ↦
      skewStructureInCharts Jfam σ b₀ y₀ (r.1.1, r.1.2.1, (extChartAt IP p₀).symm r.1.2.2) r.2)
      (chartsSource EP σ b₀ y₀ ∩ {r | r.1.2.2 ∈ (extChartAt IP p₀).target}) := by
  obtain ⟨K, rfl⟩ := hJ
  let f : ChartParameter A EP → ChartParameter A P :=
    fun q ↦ (q.1, q.2.1, (extChartAt IP p₀).symm q.2.2)
  have hj : ContDiffOn ℝ ∞ (fun r : ChartParameter A EP × ((A → ℂ) × F) ↦
      fibreStructureInCharts σ b₀ (f r.1) r.2.1)
      (chartsSource EP σ b₀ y₀ ∩ {r | r.1.2.2 ∈ (extChartAt IP p₀).target}) :=
    ((contDiffOn_fibreStructureInCharts hσ).mono inter_subset_left).congr fun r _ ↦ by
      simp only [f, fibreStructureInCharts_def]
  have hL : ContDiffOn ℝ ∞ (fun r : ChartParameter A EP × ((A → ℂ) × F) ↦
      perturbationInCharts σ b₀ y₀ (f r.1) r.2)
      (chartsSource EP σ b₀ y₀ ∩ {r | r.1.2.2 ∈ (extChartAt IP p₀).target}) :=
    ((contDiffOn_perturbationInCharts hσ).mono inter_subset_left).congr fun r _ ↦ by
      simp only [f, perturbationInCharts_def]
  have hJ : ContDiffOn ℝ ∞ (fun r : ChartParameter A EP × ((A → ℂ) × F) ↦
      TauCeti.Floer.almostComplexInChartAt I y₀
        (fun p ↦ (K.freezeSmooth p).almostComplexStructureAt) ((f r.1).2.2, r.2.2))
      (chartsSource EP σ b₀ y₀ ∩ {r | r.1.2.2 ∈ (extChartAt IP p₀).target}) :=
    (K.contDiffOn_almostComplexInChartAt_freezeSmooth_extChartAt_symm p₀ y₀).comp
      ((contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).prodMk
        (contDiff_snd.comp contDiff_snd)).contDiffOn
      fun r hr ↦ ⟨hr.2, hr.1.2⟩
  refine (contDiffOn_skewStructure (j := fun q ↦ fibreStructureInCharts σ b₀ (f q))
    (J := fun q x ↦ TauCeti.Floer.almostComplexInChartAt I y₀
      (fun p ↦ (K.freezeSmooth p).almostComplexStructureAt) ((f q).2.2, x))
    (L := fun q ↦ perturbationInCharts σ b₀ y₀ (f q)) hj hJ hL).congr fun r _ ↦ ?_
  rw [skewStructureInCharts_def]
  exact skewStructure_comp f r.1 r.2

omit hσ [FiniteDimensional ℝ F] [IsManifold IP ∞ P] in
/-- Along parameters `q i → q₀`, the parameters read with the parameter of the family in the
extended chart at `q₀.2.2` converge within the set where that coordinate lies in the chart
target, and they give back `q i` through the inverse chart, eventually. -/
theorem tendsto_chartParameter_extChartAt {q₀ : ChartParameter A P} {ι : Type*}
    {l : Filter ι} {q : ι → ChartParameter A P} (hq : Tendsto q l (𝓝 q₀)) :
    Tendsto (fun i ↦ ((q i).1, (q i).2.1, extChartAt IP q₀.2.2 (q i).2.2)) l
      (𝓝[univ ×ˢ univ ×ˢ (extChartAt IP q₀.2.2).target]
        (q₀.1, q₀.2.1, extChartAt IP q₀.2.2 q₀.2.2)) ∧
    ∀ᶠ i in l, ((q i).1, (q i).2.1,
      (extChartAt IP q₀.2.2).symm (extChartAt IP q₀.2.2 (q i).2.2)) = q i := by
  have hq₂ : Tendsto (fun i ↦ (q i).2.2) l (𝓝 q₀.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto q₀).comp hq
  have hs : ∀ᶠ i in l, (q i).2.2 ∈ (extChartAt IP q₀.2.2).source :=
    hq₂.eventually (extChartAt_source_mem_nhds _)
  refine ⟨tendsto_nhdsWithin_iff.2 ⟨?_, hs.mono fun i hi ↦
    ⟨mem_univ _, mem_univ _, (extChartAt IP _).map_source hi⟩⟩, hs.mono fun i hi ↦ ?_⟩
  · exact hq.fst_nhds.prodMk_nhds (hq.snd_nhds.fst_nhds.prodMk_nhds
      ((continuousAt_extChartAt q₀.2.2).tendsto.comp hq₂))
  · rw [(extChartAt IP _).left_inv hi]

omit hσ [FiniteDimensional ℝ F] [IsManifold IP ∞ P] in
/-- A parameter read with the parameter of the family in the extended chart at that parameter
gives back the parameter through the inverse chart. -/
theorem chartParameter_extChartAt_symm_self (q₀ : ChartParameter A P) :
    (q₀.1, q₀.2.1, (extChartAt IP q₀.2.2).symm (extChartAt IP q₀.2.2 q₀.2.2)) = q₀ := by
  rw [(extChartAt IP _).left_inv (mem_extChartAt_source _)]

private theorem contDiffOn_skewStructureInCharts_inter_prod
    {Jfam : P → TauCeti.SmoothAlmostComplexStructure I M}
    (hJ : ∃ K : TauCeti.ContMDiffAlmostComplexStructureFamily I M IP P ⊤,
      K.freezeSmooth = Jfam) (p₀ : P) :
    ContDiffOn ℝ ∞ (fun r : ChartParameter A EP × ((A → ℂ) × F) ↦
      skewStructureInCharts Jfam σ b₀ y₀ (r.1.1, r.1.2.1, (extChartAt IP p₀).symm r.1.2.2) r.2)
      (chartsSource EP σ b₀ y₀ ∩ (univ ×ˢ univ ×ˢ (extChartAt IP p₀).target) ×ˢ univ) :=
  (contDiffOn_skewStructureInCharts hσ hJ p₀).mono fun _ hr ↦ ⟨hr.1, hr.2.1.2.2⟩

/-- **`C^ℓ` convergence of the skew structure of the data read in charts on compact sets.** For
a target modelled without boundary and a jointly smooth family `Jfam` over a manifold `P`, let
`K` be a compact set of points with `(q₀, p)` in the set where the skew structure is read in
charts for every `p ∈ K`. Along parameters `q i → q₀` (bases in charts, vectors of the
obstruction spaces and parameters of `Jfam`), the derivatives of every order `k` of the skew
structure of `q i` converge uniformly on `K` to those of the skew structure of `q₀`. -/
theorem tendstoUniformlyOn_iteratedFDeriv_skewStructureInCharts [I.Boundaryless]
    {Jfam : P → TauCeti.SmoothAlmostComplexStructure I M}
    (hJ : ∃ K : TauCeti.ContMDiffAlmostComplexStructureFamily I M IP P ⊤,
      K.freezeSmooth = Jfam)
    {q₀ : ChartParameter A P} {K : Set ((A → ℂ) × F)} (hK : IsCompact K)
    (hKU : ∀ p ∈ K, (q₀, p) ∈ chartsSource P σ b₀ y₀) {ι : Type*} {l : Filter ι}
    {q : ι → ChartParameter A P} (hq : Tendsto q l (𝓝 q₀)) (k : ℕ) :
    TendstoUniformlyOn (fun i ↦ iteratedFDeriv ℝ k (skewStructureInCharts Jfam σ b₀ y₀ (q i)))
      (iteratedFDeriv ℝ k (skewStructureInCharts Jfam σ b₀ y₀ q₀)) l K := by
  obtain ⟨hψ, hφψ⟩ := tendsto_chartParameter_extChartAt (IP := IP) hq
  have h := ContDiffOn.tendstoUniformlyOn_iteratedFDeriv_slice_of_uniqueDiffOn (i := k)
    (a₀ := (q₀.1, q₀.2.1, extChartAt IP q₀.2.2 q₀.2.2))
    ((contDiffOn_skewStructureInCharts_inter_prod hσ hJ q₀.2.2).of_le
      (by exact_mod_cast le_top))
    isOpen_chartsSource
    (uniqueDiffOn_univ.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_extChartAt_target _)))
    ⟨mem_univ _, mem_univ _, mem_extChartAt_target _⟩ hK
    (fun x hx ↦ (by simpa only [mem_chartsSource_iff] using hKU x hx)) hψ
    (g := fun a ↦ skewStructureInCharts Jfam σ b₀ y₀
      (a.1, a.2.1, (extChartAt IP q₀.2.2).symm a.2.2))
    (Eventually.of_forall fun _ _ _ ↦ rfl)
  have h' : TendstoUniformlyOn (fun i ↦ iteratedFDeriv ℝ k (skewStructureInCharts Jfam σ b₀ y₀
      ((q i).1, (q i).2.1, (extChartAt IP q₀.2.2).symm (extChartAt IP q₀.2.2 (q i).2.2))))
      (iteratedFDeriv ℝ k (skewStructureInCharts Jfam σ b₀ y₀
        (q₀.1, q₀.2.1, (extChartAt IP q₀.2.2).symm (extChartAt IP q₀.2.2 q₀.2.2)))) l K :=
    fun u hu ↦ eventually_map.1 (h u hu)
  rw [chartParameter_extChartAt_symm_self] at h'
  exact h'.congr (hφψ.mono fun i hi ↦ by rw [hi]; exact eqOn_refl _ _)

/-- **`C^ℓ` convergence of the skew structure of the data read in charts along convergent bases,
vectors and parameters.** For a target modelled without boundary and a jointly smooth family
`Jfam` over a manifold `P`, let the points `b i γ` of the bases converge to points `b' γ` in the
chart sources at `b₀ γ`, the vectors `e i γ` of the obstruction spaces to `e' γ`, and the
parameters `p i` of `Jfam` to `p'`. Let `K` be a compact set of points such that `(q', p)` is in
the set where the skew structure is read in charts for every `p ∈ K`, where `q'` collects the
coordinates of the `b' γ`, the `e' γ` and `p'`. Then the derivatives of every order `k` of the
skew structure at the corresponding parameters converge uniformly on `K` to those of the skew
structure at `q'`. -/
theorem tendstoUniformlyOn_iteratedFDeriv_skewStructureInCharts_of_tendsto [I.Boundaryless]
    {Jfam : P → TauCeti.SmoothAlmostComplexStructure I M}
    (hJ : ∃ K : TauCeti.ContMDiffAlmostComplexStructureFamily I M IP P ⊤,
      K.freezeSmooth = Jfam)
    {ι : Type*} {l : Filter ι} {b : ι → (γ : A) → γ.val.chart.B} {b' : (γ : A) → γ.val.chart.B}
    (hb' : ∀ γ, b' γ ∈ (chartAt (CurveChartModel g n γ.val.r) (b₀ γ)).source)
    (hb : ∀ γ, Tendsto (fun i ↦ b i γ) l (𝓝 (b' γ))) {e : ι → (γ : A) → γ.val.E}
    {e' : (γ : A) → γ.val.E} (he : Tendsto e l (𝓝 e')) {p : ι → P} {p' : P}
    (hp : Tendsto p l (𝓝 p')) {K : Set ((A → ℂ) × F)} (hK : IsCompact K)
    (hKU : ∀ v ∈ K, (((fun γ ↦ extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ) (b' γ)), e',
      p'), v) ∈ chartsSource P σ b₀ y₀) (k : ℕ) :
    TendstoUniformlyOn (fun i ↦ iteratedFDeriv ℝ k (skewStructureInCharts Jfam σ b₀ y₀
        ((fun γ ↦ extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ) (b i γ)), e i, p i)))
      (iteratedFDeriv ℝ k (skewStructureInCharts Jfam σ b₀ y₀
        ((fun γ ↦ extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ) (b' γ)), e', p'))) l K := by
  refine tendstoUniformlyOn_iteratedFDeriv_skewStructureInCharts hσ hJ hK hKU
    (Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun γ ↦ ?_) (he.prodMk_nhds hp)) k
  exact (continuousAt_extChartAt' (by rw [extChartAt_source]; exact hb' γ)).tendsto.comp (hb γ)

/-- **Cutting off the skew structure of the data read in charts along convergent parameters.**
For a target modelled without boundary and a jointly smooth family `Jfam` over a manifold `P`,
let `K` be a compact set of points with `(q₀, p)` in the set where the skew structure is read in
charts for every `p ∈ K`, and let `q i → q₀` along `l`. Then there are an open neighbourhood `W`
of `K` and fields `J₀` and `J i` on `(A → ℂ) × F`, all smooth on the whole space, such that `J₀`
agrees with the skew structure of `q₀` on `W` and squares to `-1` there; eventually in `l`, each
`J i` agrees with the skew structure of `q i` on `W` and squares to `-1` there; the derivatives
of every order of the `J i` converge uniformly on the whole space to those of `J₀`; and, read as
fields on `D × ((A → ℂ) × F)` that do not depend on the first factor, their derivatives of every
order converge locally uniformly to those of `J₀`. For `D = ℂ`, these are fields of the form
that Tau Ceti's compactness theorems for the Cauchy–Riemann equation take. -/
theorem exists_contDiff_cutoff_skewStructureInCharts [I.Boundaryless]
    {Jfam : P → TauCeti.SmoothAlmostComplexStructure I M}
    (hJ : ∃ K : TauCeti.ContMDiffAlmostComplexStructureFamily I M IP P ⊤,
      K.freezeSmooth = Jfam)
    {q₀ : ChartParameter A P} {K : Set ((A → ℂ) × F)} (hK : IsCompact K)
    (hKU : ∀ p ∈ K, (q₀, p) ∈ chartsSource P σ b₀ y₀) {ι : Type*} {l : Filter ι}
    {q : ι → ChartParameter A P} (hq : Tendsto q l (𝓝 q₀)) (D : Type*) [NormedAddCommGroup D]
    [NormedSpace ℝ D] :
    ∃ W : Set ((A → ℂ) × F), IsOpen W ∧ K ⊆ W ∧
      ∃ (J₀ : (A → ℂ) × F → (A → ℂ) × F →L[ℝ] (A → ℂ) × F)
        (J : ι → (A → ℂ) × F → (A → ℂ) × F →L[ℝ] (A → ℂ) × F),
      ContDiff ℝ ∞ J₀ ∧ (∀ i, ContDiff ℝ ∞ (J i)) ∧
      EqOn J₀ (skewStructureInCharts Jfam σ b₀ y₀ q₀) W ∧ (∀ p ∈ W, J₀ p * J₀ p = -1) ∧
      (∀ᶠ i in l, EqOn (J i) (skewStructureInCharts Jfam σ b₀ y₀ (q i)) W ∧
        ∀ p ∈ W, J i p * J i p = -1) ∧
      (∀ k : ℕ, TendstoUniformly (fun i ↦ iteratedFDeriv ℝ k (J i)) (iteratedFDeriv ℝ k J₀) l) ∧
      ∀ k : ℕ, TendstoLocallyUniformly
        (fun i ↦ iteratedFDeriv ℝ k (fun z : D × ((A → ℂ) × F) ↦ J i z.2))
        (iteratedFDeriv ℝ k (fun z : D × ((A → ℂ) × F) ↦ J₀ z.2)) l := by
  obtain ⟨hψ, hφψ⟩ := tendsto_chartParameter_extChartAt (IP := IP) hq
  have hKU' : {(q₀.1, q₀.2.1, extChartAt IP q₀.2.2 q₀.2.2)} ×ˢ K ⊆ chartsSource EP σ b₀ y₀ := by
    rintro ⟨a, p⟩ ⟨rfl, hp⟩
    simpa only [mem_chartsSource_iff] using hKU p hp
  -- Naming the slices `f` lets the cut-off lemma match them without unfolding the skew structure.
  let f : ChartParameter A EP → (A → ℂ) × F → (A → ℂ) × F →L[ℝ] (A → ℂ) × F :=
    fun a ↦ skewStructureInCharts Jfam σ b₀ y₀ (a.1, a.2.1, (extChartAt IP q₀.2.2).symm a.2.2)
  have hf : ContDiffOn ℝ ∞ (fun r : ChartParameter A EP × ((A → ℂ) × F) ↦ f r.1 r.2)
      (chartsSource EP σ b₀ y₀ ∩ (univ ×ˢ univ ×ˢ (extChartAt IP q₀.2.2).target) ×ˢ univ) :=
    contDiffOn_skewStructureInCharts_inter_prod hσ hJ q₀.2.2
  obtain ⟨W, hW, hKW, hWU, J₀, J, hJ₀, hJi, hJ₀W, hJiW, hconv⟩ :=
    ContDiffOn.exists_contDiff_cutoff_slice_of_uniqueDiffOn (n := ⊤) (f := f) hf
      isOpen_chartsSource
      (uniqueDiffOn_univ.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_extChartAt_target _))) hK
      ⟨mem_univ _, mem_univ _, mem_extChartAt_target _⟩ hKU' hψ
  simp only [f, chartParameter_extChartAt_symm_self] at hJ₀W
  refine ⟨W, hW, hKW, J₀, J, hJ₀, hJi, hJ₀W, fun p hp ↦ ?_, ?_,
    fun k ↦ hconv k (by exact_mod_cast le_top), fun k ↦ ?_⟩
  · rw [hJ₀W hp]
    exact skewStructureInCharts_mul_self hσ Jfam
      (by simpa only [mem_chartsSource_iff] using hWU.self_of_nhds p hp)
  · filter_upwards [hJiW, hφψ, (hψ.mono_right nhdsWithin_le_nhds).eventually hWU]
      with i hi hφ hiU
    simp only [f, hφ] at hi
    refine ⟨hi, fun p hp ↦ ?_⟩
    rw [hi hp]
    exact skewStructureInCharts_mul_self hσ Jfam
      (by simpa only [mem_chartsSource_iff] using hiU p hp)
  exact TauCeti.tendstoLocallyUniformly_iteratedFDeriv_comp (n := ⊤) isOpen_univ
    (fun i ↦ (hJi i).contDiffOn) hJ₀.contDiffOn contDiff_snd (mapsTo_univ _ _)
    (fun k _ ↦ tendstoLocallyUniformlyOn_univ.2
      (hconv k (by exact_mod_cast le_top)).tendstoLocallyUniformly) k le_top


end Data

end StableMap

end SymplecticGeometry

end
