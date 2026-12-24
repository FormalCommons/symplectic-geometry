/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Basic
public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Manifold.Energy.Sphere
import Mathlib.Algebra.Field.Periodic
import SymplecticGeometry.Analysis.Convex.OrderPolytope
import SymplecticGeometry.Geometry.Symplectic.Floer.Chart
import TauCeti.Geometry.Symplectic.Floer.Compactness.Quantization.Sphere
import TauCeti.Geometry.Symplectic.Floer.Tameness

/-!
# Uniform constants for a family of Floer data over the simplex

Let `σ : Floer.JHSimplex ω n` be a family of Floer data over the `n`-simplex on a compact manifold
`M`. The simplex is compact, so the estimates that Tau Ceti proves for one almost complex structure
or one Hamiltonian, or for a compact family of them, hold with one constant for all the data of
`σ`. This file proves three of them, after two regularity statements that the uses of these
bounds share:

* `Floer.JHSimplex.contDiffOn_almostComplexInChartAt_J_comp`: for a map `g` into the simplex that
  is `Cᵏ` on a set `S` of a normed space, the structures `σ.J (g q)`, read in the chart at any
  point of `M`, are `Cᵏ` jointly in `q ∈ S` and the point of the chart, from
  `TauCeti.Floer.contDiffOn_almostComplexInChartAt_comp_of_contDiffOn` applied to the smooth
  extension of `σ.J` given by `Floer.JHSimplex.exists_contDiffOn_J`; it needs no compactness;
* `Floer.JHSimplex.contDiffOn_hamiltonianVectorFieldInChartAt_neg_H_comp`: likewise, for such
  `g` and a time `τ : Q → ℝ` that is `Cᵏ` on `S`, the Hamiltonian vector fields of
  `-σ.H (g q) (τ q)`, read in the chart at any point of `M`, are `Cᵏ` jointly in `q ∈ S` and the
  point of the chart, from `contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiffOn` (in the
  namespace `TauCeti.SmoothTwoForm.IsNondegenerate`) applied to the smooth extension of `σ.H`
  given by `Floer.JHSimplex.contMDiffOn_extend_H`; it needs no compactness either;

* `Floer.JHSimplex.exists_pos_forall_mul_norm_mvfderiv_sq_le`: for a `C¹` map `e : M → F` into a
  normed space there is `c > 0` with `c ‖d e v‖² ≤ ω(v, J v)` for the structure `J` of every point
  of the simplex, from Tau Ceti's
  `TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_mul_norm_mvfderiv_sq_le`;
* `Floer.JHSimplex.exists_forall_norm_mvfderiv_hamiltonianVectorField_neg_H_le`: for such `e`
  there is `B ≥ 0` bounding the pushforward by `e` of the Hamiltonian vector fields of `σ` at every
  point of the simplex and every time, from
  `exists_forall_norm_mvfderiv_hamiltonianVectorField_le_of_isCompact` of Tau Ceti, in the
  namespace `TauCeti.SmoothTwoForm.IsNondegenerate`; the reduction to times in `[0, 1]`
  adapts the proof of Tau Ceti's
  `TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_mvfderiv_hamiltonianVectorField_le`;
* `Floer.JHSimplex.exists_pos_forall_le_energy`: for a closed `ω` on a boundaryless Hausdorff `M`
  there is `ħ > 0` such that every nonconstant smooth sphere `u : OnePoint ℂ → M` that is
  pseudoholomorphic for a structure of `σ` has energy `TauCeti.SmoothTwoForm.energy` at least `ħ`.
  The energy is that of the spheres of a trajectory,
  `SymplecticGeometry.Floer.Trajectory.sphereEnergy`: the energy for the complex structure and the
  complex orientation of the Riemann sphere. The bound is Tau Ceti's
  `TauCeti.SmoothTwoForm.exists_pos_forall_le_sphereIntegral_parametric`, with the energy read as
  the integral of `ω` over the class of the sphere by
  `TauCeti.SmoothTwoForm.energy_eq_sphereIntegral`.

Tau Ceti's parametric statements ask for families that are smooth on an open set of parameters
containing a compact set, while a family of Floer data is smooth on the simplex itself, through
extensions that `ContDiffOn` sees only there (`Floer.JHSimplex.exists_contDiffOn_J`,
`Floer.JHSimplex.contMDiffOn_extend_H`). Where needed we pass between the two by reparametrizing
the simplex: the map `z ↦ baryToSimplexCoords n (z_i ^ 2 / ∑ⱼ z_j ^ 2)` is smooth on the open set
of nonzero `z : Fin (n + 1) → ℝ`, takes its values in the simplex, and maps a compact set onto it
(`SymplecticGeometry.exists_contDiffOn_mapsTo_surjOn_orderPolytope`, in
`SymplecticGeometry.Analysis.Convex.OrderedSimplex`).

None of the bounds takes a hypothesis of nondegeneracy on `ω`, since a family of Floer data
gives it (`Floer.JHSimplex.isNondegenerate`); the first states its conclusion with the linear
symplectic forms of `σ.isNondegenerate`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for families of Floer data indexed by simplices.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  §4.1, the lower bound for the energy of nonconstant pseudoholomorphic spheres.
-/

public section

open Function Set TauCeti
open scoped Manifold TauCeti.ComplexManifold

namespace SymplecticGeometry.Floer.JHSimplex

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

/-- **Joint regularity of the structures of a family over the simplex along a map.** If
`g : Q → orderPolytope (Fin n)` is `Cᵏ` on a set `S` of a normed space `Q`, then the structures
`σ.J (g q)`, as one family over `q ∈ S` and read in the chart at any `α`, are `Cᵏ` on
`S × (extChartAt I α).target`. -/
theorem contDiffOn_almostComplexInChartAt_J_comp (σ : JHSimplex ω n) {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {g : Q → orderPolytope (Fin n)} {S : Set Q}
    {k : ℕ∞} (hg : ContDiffOn ℝ k (fun q ↦ (g q : Fin n → ℝ)) S) (α : M) :
    ContDiffOn ℝ k (Floer.almostComplexInChartAt I α
      fun q x ↦ (σ.J (g q)).almostComplexStructureAt x) (S ×ˢ (extChartAt I α).target) := by
  obtain ⟨J', hJ'σ, hJ'⟩ := σ.exists_contDiffOn_J
  have hJ : (fun q x ↦ (σ.J (g q)).almostComplexStructureAt x) =
      fun q ↦ (J' (g q)).almostComplexStructureAt :=
    funext fun q ↦ by rw [← hJ'σ]
  rw [hJ]
  exact Floer.contDiffOn_almostComplexInChartAt_comp_of_contDiffOn
    (J := fun y ↦ (J' y).almostComplexStructureAt) ((hJ' α).of_le (by exact_mod_cast le_top)) hg
    (fun _ hq ↦ hq.1) fun q hq ↦ ⟨(g q.1).property, hq.2⟩

/-- **Joint regularity of the Hamiltonian vector fields of a family over the simplex along a
map.** If `g : Q → orderPolytope (Fin n)` and `τ : Q → ℝ` are `Cᵏ` on a set `S` of a normed space
`Q`, then the Hamiltonian vector fields of `-σ.H (g q) (τ q)`, as one family over `q ∈ S` and read
in the chart at any `α`, are `Cᵏ` on `S × (extChartAt I α).target`. -/
theorem contDiffOn_hamiltonianVectorFieldInChartAt_neg_H_comp (σ : JHSimplex ω n) {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {g : Q → orderPolytope (Fin n)} {τ : Q → ℝ}
    {S : Set Q} {k : ℕ∞} (hg : ContDiffOn ℝ k (fun q ↦ (g q : Fin n → ℝ)) S)
    (hτ : ContDiffOn ℝ k τ S) (α : M) :
    ContDiffOn ℝ k (ω.hamiltonianVectorFieldInChartAt α fun q ↦ -σ.H (g q) (τ q))
      (S ×ˢ (extChartAt I α).target) := by
  -- The Hamiltonians, extended by `0` off the simplex, as one family over the simplex and time.
  set K : (Fin n → ℝ) × ℝ → M → ℝ := fun b y ↦ -Function.extend Subtype.val σ.H 0 b.1 b.2 y
    with hK_def
  have hK : ContMDiffOn (𝓘(ℝ, (Fin n → ℝ) × ℝ).prod I) 𝓘(ℝ) ((⊤ : ℕ∞) + 1) (uncurry K)
      ((orderPolytope (Fin n) ×ˢ univ) ×ˢ univ) :=
    (σ.contMDiffOn_extend_H (k := (⊤ : ℕ∞) + 1) (by exact_mod_cast le_top)
      (contDiff_fst.contMDiff.comp contMDiff_fst).contMDiffOn
      (contDiff_snd.contMDiff.comp contMDiff_fst).contMDiffOn contMDiff_snd.contMDiffOn
      fun _ (hr : _ ∈ (orderPolytope (Fin n) ×ˢ univ) ×ˢ univ) ↦ hr.1.1).neg
  have hKg : (fun q ↦ -σ.H (g q) (τ q)) = fun q ↦ K ((g q : Fin n → ℝ), τ q) :=
    funext fun q ↦ funext fun y ↦ by
      rw [hK_def]
      dsimp only
      rw [Subtype.val_injective.extend_apply σ.H 0 (g q), Pi.neg_apply]
  rw [hKg]
  exact SmoothTwoForm.contDiffOn_hamiltonianVectorFieldInChartAt_comp_of_contDiffOn
    ((σ.isNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiffOn hK α).of_le
      (by exact_mod_cast le_top)) (hg.prodMk hτ)
    (fun _ hq ↦ hq.1) fun q hq ↦ ⟨⟨(g q.1).property, mem_univ _⟩, hq.2⟩

variable [CompactSpace M]

/-- **Uniform tameness of a family of Floer data over the simplex.** On a compact manifold `M`,
for a family `σ` of Floer data over the simplex, whose two-form `ω` is then nondegenerate, and a
`C¹` map `e : M → F` into a normed space, there is `c > 0` with `c ‖d e v‖² ≤ ω(v, J v)` for the
structure `J = σ.J b` of every point `b` of the simplex and every tangent vector `v` of `M`. -/
theorem exists_pos_forall_mul_norm_mvfderiv_sq_le (σ : JHSimplex ω n)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    ∃ c > 0, ∀ (b : orderPolytope (Fin n)) (x : M) (v : TangentSpace I x),
      c * ‖mvfderiv I e x v‖ ^ 2 ≤
        σ.isNondegenerate.symplecticFormAt x v ((σ.J b).almostComplexStructureAt x v) := by
  obtain ⟨J', hJ'σ, hJ'⟩ := σ.exists_contDiffOn_J
  obtain ⟨c, hc, h⟩ := σ.isNondegenerate.exists_pos_forall_mul_norm_mvfderiv_sq_le
    (J := fun y ↦ (J' y).almostComplexStructureAt) isCompact_orderPolytope isCompact_univ
    (fun α _ ↦ (hJ' α).continuousOn)
    (fun y hy x _ ↦ by
      rw [hJ'σ ⟨y, hy⟩]
      exact σ.tames_symplecticFormAt_J _ x) he
  refine ⟨c, hc, fun b x v ↦ ?_⟩
  have := h b b.property x (mem_univ x) v
  rwa [hJ'σ b] at this

/-- **Uniform bound on the Hamiltonian vector fields of a family of Floer data over the
simplex.** On a compact manifold `M`, for a family `σ` of Floer data over the simplex and a
`C¹` map `e : M → F` into a normed space, there is `B ≥ 0` such that the pushforward
by `e` of the Hamiltonian vector field of `-σ.H b t` (the field `X_{H_t}` of the sign convention
of `σ`) has norm at most `B`, for every point `b` of the simplex, every time `t` and every point
of `M`. -/
theorem exists_forall_norm_mvfderiv_hamiltonianVectorField_neg_H_le (σ : JHSimplex ω n)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    ∃ B, 0 ≤ B ∧ ∀ (b : orderPolytope (Fin n)) (t : ℝ) (x : M),
      ‖mvfderiv I e x (ω.hamiltonianVectorField (-σ.H b t) x)‖ ≤ B := by
  -- The Hamiltonians are smooth only on the simplex, so they are read through a map `ψ`, smooth
  -- on an open set `U`, that maps a compact set `C ⊆ U` onto the simplex.
  obtain ⟨U, C, ψ, hU, hCU, hC, hψ, hψU, hψC⟩ := exists_contDiffOn_mapsTo_surjOn_orderPolytope n
  set f : (Fin (n + 1) → ℝ) × ℝ → M → ℝ :=
    fun r x ↦ -Function.extend Subtype.val σ.H 0 (ψ r.1) r.2 x with hf_def
  have hH := σ.contMDiffOn_extend_H (I' := 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ).prod I)
    (s := (U ×ˢ univ) ×ˢ univ) (k := 1)
    (g := fun r : ((Fin (n + 1) → ℝ) × ℝ) × M ↦ ψ r.1.1)
    (τ := fun r : ((Fin (n + 1) → ℝ) × ℝ) × M ↦ r.1.2)
    (f := fun r : ((Fin (n + 1) → ℝ) × ℝ) × M ↦ r.2) (by exact_mod_cast le_top)
    ((hψ.of_le (by exact_mod_cast le_top)).contMDiffOn.comp
      (contDiff_fst.contMDiff.comp contMDiff_fst).contMDiffOn fun _ hr ↦ hr.1.1)
    (contDiff_snd.contMDiff.comp contMDiff_fst).contMDiffOn contMDiff_snd.contMDiffOn
    fun r hr ↦ hψU hr.1.1
  obtain ⟨B, hB⟩ :=
    σ.isNondegenerate.exists_forall_norm_mvfderiv_hamiltonianVectorField_le_of_isCompact
      (f := f) (hC.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))) he fun r hr x ↦
        hH.neg.contMDiffAt (((hU.prod isOpen_univ).prod isOpen_univ).mem_nhds
          ⟨⟨hCU hr.1, mem_univ _⟩, mem_univ _⟩)
  -- Every point of the simplex is reached from `C`, and every time is a time of `[0, 1)` up to
  -- the period.
  have hb (b : orderPolytope (Fin n)) (t : ℝ) (x : M) :
      ‖mvfderiv I e x (ω.hamiltonianVectorField (-σ.H b t) x)‖ ≤ B := by
    obtain ⟨y, hy, hyb⟩ := hψC b.property
    obtain ⟨t₀, ht₀, hHt₀⟩ := Function.Periodic.exists_mem_Ico₀ (σ.periodic b) one_pos t
    have hf : f (y, t₀) = -σ.H b t := by
      funext x
      simp only [hf_def, Pi.neg_apply, hyb, Subtype.val_injective.extend_apply σ.H 0 b, hHt₀]
    rw [← hf]
    exact hB (y, t₀) ⟨hy, Ico_subset_Icc_self ht₀⟩ x
  exact ⟨max B 0, le_max_right _ _, fun b t x ↦ (hb b t x).trans (le_max_left _ _)⟩

section Energy

attribute [local instance] Complex.finrank_real_complex_fact

variable [I.Boundaryless] [T2Space M]

/-- **A uniform energy quantum for the spheres of a family of Floer data.** Let `ω` be a closed
two-form on a compact boundaryless Hausdorff manifold `M`, and `σ` a family of Floer data over the
`n`-simplex. There is `ħ > 0` such that for every point `b` of the simplex, every smooth sphere
`u : OnePoint ℂ → M` that is pseudoholomorphic for `σ.J b` and not constant has energy at least
`ħ`, the energy for the complex structure and the complex orientation of the Riemann sphere. -/
theorem exists_pos_forall_le_energy (hω : ω.IsClosed) (σ : JHSimplex ω n) :
    ∃ ħ > 0, ∀ (b : orderPolytope (Fin n)) (u : OnePoint ℂ → M),
      ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) u →
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
          (σ.J b) u →
        (¬ ∀ z z', u z = u z') →
          ħ ≤ ω.energy (σ.J b) (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
            ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
              (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
            u := by
  obtain ⟨J', hJ'σ, hJ'⟩ := σ.exists_contDiffOn_J
  obtain ⟨U, C, φ, hU, hCU, hC, hφ, hφU, hφC⟩ := exists_contDiffOn_mapsTo_surjOn_orderPolytope n
  -- On `U`, the family `J' ∘ φ` takes the values of `σ.J`, so it is tamed by `ω` there.
  have hJφ (p : Fin (n + 1) → ℝ) (hp : p ∈ U) : J' (φ p) = σ.J ⟨φ p, hφU hp⟩ :=
    hJ'σ ⟨φ p, hφU hp⟩
  obtain ⟨ħ, hħ, h⟩ := SmoothTwoForm.exists_pos_forall_le_sphereIntegral_parametric hω
    (J := fun p ↦ J' (φ p)) hU hCU hC
    (fun α ↦ (Floer.contDiffOn_almostComplexInChartAt_comp_of_contDiffOn
      (S := U ×ˢ (extChartAt I α).target) ((hJ' α).of_le (by simp)) (hφ.of_le (by simp))
      (fun _ hq ↦ hq.1) fun q hq ↦ ⟨hφU hq.1, hq.2⟩).congr fun q _ ↦ by simp)
    (fun p hp ↦ by rw [hJφ p (hCU hp)]; exact σ.tames _)
  refine ⟨ħ, hħ, fun b u hu hhol hnc ↦ ?_⟩
  obtain ⟨p, hp, hpb⟩ := hφC b.property
  have hb : σ.J b = J' (φ p) := by
    rw [hJφ p (hCU hp)]
    exact congrArg σ.J (Subtype.ext hpb.symm)
  rw [hb] at hhol ⊢
  rw [SmoothTwoForm.energy_eq_sphereIntegral hω hu hhol]
  exact h hp u hu hhol hnc

end Energy

end SymplecticGeometry.Floer.JHSimplex

end
