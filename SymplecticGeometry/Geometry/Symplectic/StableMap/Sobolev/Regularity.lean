/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Sobolev.Basic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Density

/-!
# Regularity and the Sobolev realization of the linearization

Let `S` be a splitting of the vertical linearization at `(u₀, e₀)`
(`SymplecticGeometry.StableMap.LinearizationSplitting`), and `S.sobolevL A p k hkp` its Sobolev
realization, from the node subspace of Sobolev sections of order `k + 1` to the Sobolev
`(0,1)`-forms of order `k` on the components. This file compares the regularity of `(u₀, e₀)`
(`SymplecticGeometry.StableMap.IsRegularAt`), which asks for the surjectivity of the
linearization on smooth sections, with the surjectivity of `S.sobolevL`.

* `SymplecticGeometry.StableMap.LinearizationSplitting.surjective_sobolevL_of_isRegularAt`: for
  finitely many components and nodes and `1 < p < ∞`, at a regular point the Sobolev realization
  is onto.

Two translations between sections along `u₀`, as `IsRegularAt` reads them, and sections of the
bundles `V i = (f i)^*(TM, J)` on the components, as `sobolevL` reads them, come first:

* `SymplecticGeometry.StableMap.IsSmoothFamily.contMDiff_fiberEquiv_symm_variation`: the
  variation of a smooth family through `u₀`, read in `V i`, is a smooth section of `V i`;
* `SymplecticGeometry.StableMap.contMDiff_tangentBundle_fiberEquiv_comp` and
  `SymplecticGeometry.StableMap.isComplexAntilinear_fiberEquiv_comp`: a smooth `V i`-valued
  `(0,1)`-form, read in `TM`, is smooth and antilinear in the sense of `IsRegularAt`.

The proof is that of Pardon's Lemma 9.2.9. The range of `S.sobolevL` is closed, since it is
Fredholm (`SymplecticGeometry.StableMap.LinearizationSplitting.isFredholm_sobolevL`). A family
`σ` of smooth `(0,1)`-forms, one on each component, read in `TM` through `fiberEquiv`, is a smooth
antilinear section along `u₀`; at a regular point it is the vertical linearization along a smooth
family through `(u₀, e₀)` that respects the nodes. The variation of this family, read in the
bundles `V i`, is sent by `S.sobolevL` to the Sobolev forms of `σ`
(`SymplecticGeometry.StableMap.LinearizationSplitting.sobolevL_ofContMDiffSection`). These forms
are dense, by Tau Ceti's `TauCeti.dense_ofContMDiffSection_zeroOneSobolevSections` on each
component, so the closed range is everything. The last step is that of the surjectivity in Tau
Ceti's `bijective_torusCauchyRiemannSobolevL_phase` (`Symplectic/JHolomorphic/Normal/Torus/Index`),
where a closed range contains the dense set of Sobolev forms of smooth forms.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Lemma 9.2.9.
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff ENNReal TauCeti.ComplexManifold VectorBundle.ComplexToReal

namespace SymplecticGeometry

namespace StableMap

open TauCeti MeasureTheory

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M]
  {ι : Type*} {C : ι → Type*} [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)]
  {u₀ : (Σ i, C i) → M}
  [IsManifold I ∞ M] [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)] [FiniteDimensional ℝ E']
  {J : SmoothAlmostComplexStructure I M} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Flag : Type*}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E' = 2 * Module.finrank ℂ G)]
  {hu₀ : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : C i ↦ u₀ ⟨i, y⟩}

/-- **The variation as a smooth section of the pulled back bundle.** On the component `C i`, the
variation of a smooth family `u` with `u 0 = u₀`, read in the bundle `(f i)^*(TM, J)` through the
inverse of `fiberEquiv`, is a smooth section. -/
theorem IsSmoothFamily.contMDiff_fiberEquiv_symm_variation {u : ℝ → (Σ i, C i) → M}
    (hu : IsSmoothFamily I u) (hu0 : u 0 = u₀) (i : ι) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) ∞ fun y : C i ↦
      TotalSpace.mk' G (E := (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber) y
        (((J.pullbackComplexStructure (componentMap hu₀ i)).fiberEquiv y).symm
          (variation I u ⟨i, y⟩)) := by
  have hJ (y : C i) := J.contMDiffAt_pullbackComplexStructure ((componentMap hu₀ i).contMDiff y)
  subst hu0
  have hv : ContMDiff 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, E')) ∞ fun y : C i ↦
      TotalSpace.mk' E' (E := TangentSpace I) (componentMap hu₀ i y) (variation I u ⟨i, y⟩) :=
    (hu.contMDiff_variation i).congr fun y ↦ by rw [componentMap_apply]
  exact (J.pullbackComplexStructure (componentMap hu₀ i)).contMDiff_section_fiberEquiv_symm G hJ
    ((Bundle.Pullback.contMDiff_mk_iff (componentMap hu₀ i) (componentMap hu₀ i).contMDiff).2 hv)

/-- A smooth `(f i)^*(TM, J)`-valued one-form `σ` on `C i`, read in `TM` through `fiberEquiv`, is
smooth as a map of total spaces from `TC i` to `TM`: the smoothness that `IsRegularAt` asks of a
section along `u₀`. -/
theorem contMDiff_tangentBundle_fiberEquiv_comp (i : ι)
    (σ : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] G, fun y : C i ↦
      TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber y⟯) :
    ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent ∞ fun v : TangentBundle 𝓘(ℝ, ℂ) (C i) ↦
      (⟨u₀ ⟨i, v.proj⟩, (((J.pullbackComplexStructure (componentMap hu₀ i)).fiberEquiv v.proj :
          _ →L[ℝ] ((componentMap hu₀ i : C i → M) *ᵖ (TangentSpace I)) v.proj).comp
        (σ v.proj)) v.snd⟩ : TangentBundle I M) := by
  have hJ (y : C i) := J.contMDiffAt_pullbackComplexStructure ((componentMap hu₀ i).contMDiff y)
  have hF (y : C i) :=
    (J.pullbackComplexStructure (componentMap hu₀ i)).contMDiffAt_hom_fiberEquiv G (hJ y)
  have hL := (Bundle.Pullback.contMDiff_hom_section_iff_totalSpace (V := TangentSpace 𝓘(ℝ, ℂ))
    (W := TangentSpace I) (F := ℂ) (G := E') (componentMap hu₀ i)
    (componentMap hu₀ i).contMDiff
    (fun y ↦ ((J.pullbackComplexStructure (componentMap hu₀ i)).fiberEquiv y :
      _ →L[ℝ] ((componentMap hu₀ i : C i → M) *ᵖ (TangentSpace I)) y).comp (σ y))).1
    fun y ↦ (hF y).clm_bundle_comp (V₁ := TangentSpace 𝓘(ℝ, ℂ)) (σ.contMDiff y)
  -- The base points `componentMap hu₀ i v.proj` and `u₀ ⟨i, v.proj⟩` agree, and the vectors are
  -- the same element of `E'`, read in two fibres that are both `E'`.
  exact hL.congr fun v ↦ by rw [componentMap_apply]; rfl

omit [FiniteDimensional ℝ E'] in
/-- A `(0,1)`-form with values in `(f i)^*(TM, J)` at a point `y` of `C i`, read in `TM` through
`fiberEquiv`, is complex antilinear from `T_y C i` to `T_{u₀ ⟨i, y⟩} M` with its structure `J`:
the condition that `IsRegularAt` asks of a section along `u₀`. -/
theorem isComplexAntilinear_fiberEquiv_comp {i : ι} {y : C i}
    {σ : TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber y}
    (hσ : (SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i)).IsZeroOneForm σ) :
    IsComplexAntilinear
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i)).almostComplexStructureAt
        y).toLinearMap
      (J.almostComplexStructureAt (u₀ ⟨i, y⟩)).toLinearMap
      ((((J.pullbackComplexStructure (componentMap hu₀ i)).fiberEquiv y :
          _ →L[ℝ] ((componentMap hu₀ i : C i → M) *ᵖ (TangentSpace I)) y).comp σ :
        TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] TangentSpace I (u₀ ⟨i, y⟩))).toLinearMap := by
  refine isComplexAntilinear_of_apply fun v ↦ ?_
  have hz := SmoothAlmostComplexStructure.isZeroOneForm_iff.1 hσ v
  beta_reduce at hz
  rw [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
    SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
  -- The composite is typed into `TangentSpace I (u₀ ⟨i, y⟩)`, as `IsRegularAt` asks, so
  -- `ContinuousLinearMap.comp_apply` does not match it syntactically.
  change (J.pullbackComplexStructure (componentMap hu₀ i)).fiberEquiv y
      (σ ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i)).toEndomorphism y v)) =
    -(J.toEndomorphism (u₀ ⟨i, y⟩))
      ((J.pullbackComplexStructure (componentMap hu₀ i)).fiberEquiv y (σ v))
  rw [hz, map_neg, Bundle.ContinuousComplexStructure.fiberEquiv_I_smul,
    SmoothAlmostComplexStructure.pullbackComplexStructure_apply, componentMap_apply]
  -- The two sides differ only in the type of the vector: the fibre of the pull-back of `TM` at
  -- `y` on one side, the tangent space at `u₀ ⟨i, y⟩` on the other; both are `E'`.
  rfl

section Sobolev

variable [∀ i, T2Space (C i)] [FiniteDimensional ℝ E] {d : NodalGluing.FlagPairData ι Flag C}
  {η : Perturbation C E J} {e₀ : E}
  (A : ∀ i, FiniteBundleAtlas ℂ (C i) G (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber)
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

namespace LinearizationSplitting

/-- **At a regular point the Sobolev realization is onto.** For finitely many components and
nodes, `1 < p < ∞` and `2 < (k + 1) p`, if `(u₀, e₀)` is a regular point of the thickened
Cauchy–Riemann operator, then the Sobolev realization `sobolevL` of a splitting at `(u₀, e₀)`,
from the node subspace of Sobolev sections of order `k + 1` to the Sobolev `(0,1)`-forms of
order `k` on the components, is surjective.

This is one direction of the equivalence in Pardon's proof of Lemma 9.2.9, which works with
`W^{1,p}`, `p > 2`, the case `k = 0` here. -/
theorem surjective_sobolevL_of_isRegularAt [Finite ι] [Finite Flag]
    (S : LinearizationSplitting G d η u₀ e₀ hu₀) (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hkp : 2 < ((k + 1 : ℕ) : ℝ≥0∞) * p) (h : IsRegularAt d η u₀ e₀) :
    Function.Surjective (S.sobolevL A p k hkp) := by
  have hclosed := (S.isFredholm_sobolevL A p k hp hp_top hkp).isClosed_range
  -- The families of Sobolev forms of smooth `(0,1)`-forms, one on each component.
  set D : Set (∀ i, zeroOneSobolevSections (A i) volume p k) := {w | ∀ i,
      ∃ σ : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] G, fun y : C i ↦
        TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber y⟯,
        (∀ y, (SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i)).IsZeroOneForm (σ y)) ∧
          (w i : SobolevSection (A i).tangentHom volume p k) =
            SobolevSection.ofContMDiffSection (A i).tangentHom volume p k
              (ContMDiffSection.ofLE ENat.LEInfty.out σ)}
  have hdense : Dense D := by
    refine (dense_pi univ fun i _ ↦
      dense_ofContMDiffSection_zeroOneSobolevSections (A i) volume k hp_top).mono ?_
    intro w hw i
    exact hw i (mem_univ i)
  -- Each of them is in the range: read in `TM`, it is the vertical linearization along a smooth
  -- family that respects the nodes, and `sobolevL` sends the variation of that family to it.
  have hsub : D ⊆ range (S.sobolevL A p k hkp) := by
    intro w hw
    choose σ hσ hw using hw
    obtain ⟨u, e, hu0, he0, hu, he, hn, hlin⟩ := (isRegularAt_iff.1 h).2.2
      (fun z ↦ (((J.pullbackComplexStructure (componentMap hu₀ z.1)).fiberEquiv z.2 :
          _ →L[ℝ] ((componentMap hu₀ z.1 : C z.1 → M) *ᵖ (TangentSpace I)) z.2).comp
        (σ z.1 z.2) : TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u₀ z)))
      (fun i ↦ contMDiff_tangentBundle_fiberEquiv_comp i (σ i))
      (fun z ↦ isComplexAntilinear_fiberEquiv_comp (hσ z.1 z.2))
    let ξ (i : ι) : Cₛ^((k + 1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); G,
        (J.pullbackComplexStructure (componentMap hu₀ i)).Fiber⟯ :=
      ⟨_, (hu.contMDiff_fiberEquiv_symm_variation hu0 i).of_le (by simp)⟩
    have hξ (i : ι) (y : C i) : (J.pullbackComplexStructure (componentMap hu₀ i)).fiberEquiv y
        (ξ i y) = variation I u ⟨i, y⟩ :=
      ContinuousLinearEquiv.apply_symm_apply _ _
    refine ⟨⟨_, ofContMDiffSection_mem_sobolevDomain (A := A) hkp hn hξ (deriv e 0)⟩,
      funext fun i ↦ Subtype.ext ?_⟩
    rw [S.sobolevL_ofContMDiffSection A p k hkp hu0 he0 hu he hn hξ
      (σ := fun i ↦ ContMDiffSection.ofLE ENat.LEInfty.out (σ i))
      (fun i y v ↦ by
        rw [hlin, ContMDiffSection.coe_ofLE, ← ContinuousLinearEquiv.coe_coe]
        -- As above, the composite is typed into `TangentSpace I (u₀ ⟨i, y⟩)`.
        exact (ContinuousLinearMap.comp_apply _ _ _).symm) i, hw i]
  rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe] at hclosed
  rw [← range_eq_univ, ← hclosed.closure_eq]
  exact eq_univ_of_univ_subset (hdense.closure_eq ▸ closure_mono hsub)

end LinearizationSplitting

end Sobolev

end StableMap

end SymplecticGeometry

end
