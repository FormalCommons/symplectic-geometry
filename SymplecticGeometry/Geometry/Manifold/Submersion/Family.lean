/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.Boundary.TangentSpace
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.RegularValue.Open
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.Basic
import SymplecticGeometry.Geometry.Manifold.Boundary.Charts
import SymplecticGeometry.Topology.FiberBundle.Basic
import SymplecticGeometry.Topology.VectorBundle.Coordinates

/-!
# Stability of surjective differentials in `C¹` families

For a target manifold modelled on a finite-dimensional space over a complete field, surjectivity
of the differential in the source direction persists near a point where a family of maps is
jointly `C¹` (`ContMDiffAt.eventually_surjective_mfderiv`). The source model space may be
infinite-dimensional, and the parameter ranges over a manifold.

In tangent coordinates the differentials form a map into a space of continuous linear maps that
is continuous at the point (Tau Ceti's `ContMDiffAt.mfderiv_right`), so surjectivity persists by
the library's `ContinuousAt.eventually_surjective_of_inCoordinates`: inside the base sets a map
read in coordinates is onto exactly when the map is, and surjectivity onto a finite-dimensional
space is an open condition (Tau Ceti's `TauCeti.isOpen_setOf_surjective`). The proof adapts Tau
Ceti's `ContMDiffAt.eventually_injective_mfderiv` from injective to surjective differentials.

The same argument shows, for a family of maps out of a vector space, that spanning by the range
of the differential composed with a fixed continuous linear map, together with the line of a
tangent vector that varies continuously, persists
(`ContMDiffAt.eventually_range_mfderiv_comp_sup_span_eq_top`): the differential composed with the
linear map, together with the vector, is a family of linear maps out of the fibres of the trivial
bundle with fibre `V × 𝕜`, whose coordinate expression is continuous. This is the manifold
counterpart of the openness in Tau Ceti's
`TauCeti.isOpen_setOf_range_fderiv_perturbedFlow_comp_sup_span_eq_top`, whose proof it follows.

For a map `g : W × EQ → G` on a manifold `W` modelled on the half-space `𝓡∂ (n + 1)` times a normed
space, surjectivity of the differential together with, at boundary points, surjectivity of its
restriction to `T∂W × EQ` (Tau Ceti's `TauCeti.boundaryTangentSpace`) persists near a point where
`g` is `C¹` (`ContMDiffAt.eventually_surjective_mvfderiv_boundaryTangentSpace_prod`). The first
condition persists since regular points of a `C¹` map do (Tau Ceti's
`TauCeti.IsRegularPoint.eventually_isRegularPoint`). For the second the argument is the same as
above, in the chart at the point, which sends the tangent spaces of the boundary at nearby boundary
points into the tangent space of the boundary at the point.
-/

public section

open Bundle Filter Function Set
open scoped ContDiff Manifold Topology

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners 𝕜 EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]
  {F : P → M → N} {t₀ : P} {x : M} {n : ℕ∞ω}

/-- For a target with finite-dimensional model space, surjectivity of the differential in the
source direction persists near a point where the family is jointly `Cⁿ`, with `1 ≤ n`. -/
theorem ContMDiffAt.eventually_surjective_mfderiv
    (hF : ContMDiffAt (IP.prod I) J n (uncurry F) (t₀, x)) (hn : 1 ≤ n)
    (hsurj : Surjective (mfderiv I J (F t₀) x)) :
    ∀ᶠ p : P × M in 𝓝 (t₀, x), Surjective (mfderiv I J (F p.1) p.2) := by
  have hA : ContinuousAt (inTangentCoordinates I J (fun p : P × M ↦ p.2) (uncurry F)
      (fun p ↦ mfderiv I J (F p.1) p.2) (t₀, x)) (t₀, x) :=
    (hF.mfderiv_right (m := 0) (by simpa using hn)).continuousAt
  exact ContinuousAt.eventually_surjective_of_inCoordinates (F₁ := E) (E₁ := TangentSpace I)
    (F₂ := E') (E₂ := TangentSpace J) (b₁ := fun p : P × M ↦ p.2) (b₂ := uncurry F)
    (Φ := fun p ↦ mfderiv I J (F p.1) p.2) hA continuousAt_snd hF.continuousAt hsurj

/-- Let `F` be a family of maps from a normed space `E` into a manifold with finite-dimensional
model space, jointly `Cⁿ` at `(t₀, x₀)` with `1 ≤ n`, let `L : V →L[𝕜] E` be a continuous linear
map, and let `v p` be a tangent vector at `F p.1 p.2` that depends continuously on `p` at
`(t₀, x₀)` as a point of the tangent bundle. If the range of `mfderiv (F t₀) x₀ ∘L L` and the
line of `v (t₀, x₀)` together span the tangent space at `F t₀ x₀`, then the same holds at every
`p` near `(t₀, x₀)`. -/
theorem ContMDiffAt.eventually_range_mfderiv_comp_sup_span_eq_top {F : P → E → N} {x₀ : E}
    (hF : ContMDiffAt (IP.prod 𝓘(𝕜, E)) J n (uncurry F) (t₀, x₀)) (hn : 1 ≤ n)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] (L : V →L[𝕜] E)
    {v : (p : P × E) → TangentSpace J (F p.1 p.2)}
    (hv : ContinuousAt (fun p ↦ (⟨F p.1 p.2, v p⟩ : TangentBundle J N)) (t₀, x₀))
    (hspan : LinearMap.range (mfderiv 𝓘(𝕜, E) J (F t₀) x₀ ∘L L).toLinearMap ⊔
      (𝕜 ∙ v (t₀, x₀)) = ⊤) :
    ∀ᶠ p : P × E in 𝓝 (t₀, x₀),
      LinearMap.range (mfderiv 𝓘(𝕜, E) J (F p.1) p.2 ∘L L).toLinearMap ⊔ (𝕜 ∙ v p) = ⊤ := by
  let τ := trivializationAt E' (TangentSpace J) (F t₀ x₀)
  -- The differential composed with `L`, together with the vector `v`, as a field of linear maps
  -- out of the fibres of the trivial bundle with fibre `V × 𝕜`.
  let Φ : (p : P × E) → (V × 𝕜) →L[𝕜] TangentSpace J (F p.1 p.2) := fun p ↦
    (mfderiv 𝓘(𝕜, E) J (F p.1) p.2 ∘L L).coprod (ContinuousLinearMap.toSpanSingleton 𝕜 (v p))
  let A := inTangentCoordinates 𝓘(𝕜, E) J (fun p : P × E ↦ p.2) (uncurry F)
    (fun p ↦ mfderiv 𝓘(𝕜, E) J (F p.1) p.2) (t₀, x₀)
  -- The field `Φ` read in the trivialization `τ`, written through `A`.
  let B : P × E → (V × 𝕜) →L[𝕜] E' := fun p ↦
    (A p ∘L L).coprod (ContinuousLinearMap.toSpanSingleton 𝕜 (τ ⟨F p.1 p.2, v p⟩).2)
  have hB : ContinuousAt B (t₀, x₀) := by
    have hA : ContinuousAt A (t₀, x₀) :=
      (hF.mfderiv_right (m := 0) (by simpa using hn)).continuousAt
    have hτ : ContinuousAt (fun p : P × E ↦ (τ ⟨F p.1 p.2, v p⟩).2) (t₀, x₀) :=
      ((FiberBundle.continuousAt_totalSpace E' _).1 hv).2
    exact (ContinuousLinearMap.coprodEquivL (S := 𝕜)).continuous.continuousAt.comp
      ((hA.clm_comp continuousAt_const).prodMk
        ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := 𝕜) (E := E')).continuous.continuousAt.comp
          hτ))
  have hΦB (p : P × E) (hy : F p.1 p.2 ∈ τ.baseSet) :
      ContinuousLinearMap.inCoordinates (V × 𝕜) (Trivial (P × E) (V × 𝕜)) E' (TangentSpace J)
        (t₀, x₀) p (F t₀ x₀) (F p.1 p.2) (Φ p) = B p := by
    have hA : A p = (τ.continuousLinearEquivAt 𝕜 (F p.1 p.2) hy : _ →L[𝕜] E') ∘L
        mfderiv 𝓘(𝕜, E) J (F p.1) p.2 := by
      dsimp only [A, inTangentCoordinates, uncurry]
      have hx : p.2 ∈ (trivializationAt E (TangentSpace 𝓘(𝕜, E)) x₀).baseSet := by simp
      rw [ContinuousLinearMap.inCoordinates_eq hx hy,
        Trivialization.symm_continuousLinearEquivAt_eq', TangentBundle.symmL_model_space]
      exact congrArg (_ ∘L ·) (ContinuousLinearMap.comp_id _)
    rw [ContinuousLinearMap.inCoordinates_eq (by simp) hy]
    ext w
    · simp only [B, hA, Φ, FiberBundle.prod_trivializationAt',
        Trivial.fiberBundle_trivializationAt',
        Trivialization.continuousLinearEquivAt_prod, Trivial.continuousLinearEquivAt_trivialization,
        ContinuousLinearEquiv.prodCongr_symm, ContinuousLinearEquiv.refl_symm,
        ContinuousLinearEquiv.coe_prodCongr, ContinuousLinearEquiv.coe_refl,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.coe_prodMap', ContinuousLinearMap.coe_id', Prod.map_apply, id_eq,
        ContinuousLinearEquiv.coe_coe, Trivialization.continuousLinearEquivAt_apply,
        ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply, zero_smul,
        add_zero]
      -- The tangent space at `F p.1 p.2` is `E'` only by definition, so the composite is not
      -- rewritten by `comp_apply`; it is matched with the trivialization by `congrFun`.
      exact (congrFun (τ.continuousLinearEquivAt_apply 𝕜 _ hy) _).symm
    · simp [B, Φ, τ]
  have hc : ContinuousAt (fun p : P × E ↦ ContinuousLinearMap.inCoordinates (V × 𝕜)
      (Trivial (P × E) (V × 𝕜)) E' (TangentSpace J) (t₀, x₀) p (F t₀ x₀) (F p.1 p.2) (Φ p))
      (t₀, x₀) := by
    refine hB.congr ?_
    filter_upwards [hF.continuousAt.eventually_mem_baseSet_trivializationAt E' (TangentSpace J)]
      with p hy
    exact (hΦB p hy).symm
  -- The lemma needs a normed group, which `TangentSpace J (F p.1 p.2)` is as `E'`.
  have h₀ : Surjective (Φ (t₀, x₀)) :=
    (ContinuousLinearMap.surjective_coprod_toSpanSingleton_iff (F := E') _ _).2 hspan
  filter_upwards [ContinuousAt.eventually_surjective_of_inCoordinates (F₁ := V × 𝕜)
    (E₁ := Trivial (P × E) (V × 𝕜)) (F₂ := E') (E₂ := TangentSpace J)
    (b₁ := fun p : P × E ↦ p) (b₂ := fun p : P × E ↦ F p.1 p.2) (Φ := Φ) hc continuousAt_id
    hF.continuousAt h₀] with p hp
  exact (ContinuousLinearMap.surjective_coprod_toSpanSingleton_iff (F := E') _ _).1 hp

section Boundary

variable {n : ℕ} {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) W] [IsManifold (𝓡∂ (n + 1)) 1 W]
  {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- Let `W` be a manifold modelled on the half-space `𝓡∂ (n + 1)`, `EQ` a real normed space and
`g : W × EQ → G` a map to a finite-dimensional space that is `C¹` at `x`. If the differential of `g`
at `x` is onto, and, when `x.1` lies in the boundary of `W`, so is its restriction to
`T_{x.1}∂W × EQ`, then the same two conditions hold at every point near `x`.

In the chart at `x` the differentials form a family of linear maps that is continuous at `x`
(`ContMDiffAt.mfderiv_const`), surjectivity onto `G` is an open condition (Tau Ceti's
`TauCeti.isOpen_setOf_surjective`), and the tangent coordinate change from the chart at `x` sends
`T_{x.1}∂W` into the tangent space of the boundary at every nearby boundary point
(`TauCeti.tangentCoordChange_mem_boundaryTangentSpace`). Near an interior point there are no
boundary points. -/
theorem ContMDiffAt.eventually_surjective_mvfderiv_boundaryTangentSpace_prod {g : W × EQ → G}
    {x : W × EQ} (hg : ContMDiffAt ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EQ)) 𝓘(ℝ, G) 1 g x)
    (h₁ : Surjective (mvfderiv ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EQ)) g x))
    (h₂ : ∀ h : x.1 ∈ (𝓡∂ (n + 1)).boundary W,
      Surjective ((mvfderiv ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EQ)) g x).comp
        ((TauCeti.boundaryTangentSpace (⟨x.1, h⟩ : (𝓡∂ (n + 1)).boundary W)).prod
          (⊤ : Submodule ℝ EQ)).subtypeL)) :
    ∀ᶠ p in 𝓝 x, Surjective (mvfderiv ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EQ)) g p) ∧
      ∀ h : p.1 ∈ (𝓡∂ (n + 1)).boundary W,
        Surjective ((mvfderiv ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EQ)) g p).comp
          ((TauCeti.boundaryTangentSpace (⟨p.1, h⟩ : (𝓡∂ (n + 1)).boundary W)).prod
            (⊤ : Submodule ℝ EQ)).subtypeL) := by
  set T := tangentCoordChange ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EQ)) x
  -- The differentials of `g` in the chart at `x`.
  let A := inTangentCoordinates ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EQ)) 𝓘(ℝ, G) id g
    (fun p ↦ mfderiv ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EQ)) 𝓘(ℝ, G) g p) x
  have hA : ContinuousAt A x := (hg.mfderiv_const (m := 0) (by simp)).continuousAt
  have hAeq (p) (hp : p ∈ (chartAt (ModelProd (EuclideanHalfSpace (n + 1)) EQ) x).source) (w) :
      A p w = mvfderiv ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EQ)) g p (T p p w) := by
    have h := inTangentCoordinates_eq (I := (𝓡∂ (n + 1)).prod 𝓘(ℝ, EQ)) (I' := 𝓘(ℝ, G)) id g
      (fun p ↦ mfderiv ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EQ)) 𝓘(ℝ, G) g p) (x₀ := x) (x := p) hp
      (by simp)
    rw [show A p = _ from h, TangentBundle.coordChange_model_space]
    -- The composite is typed with the tangent spaces at `id p` and `g p`, so the lemmas that
    -- unfold `mvfderiv` do not rewrite it; the two sides agree by definition.
    rfl
  have hAx (w) : A x w = mvfderiv ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EQ)) g x w := by
    rw [hAeq _ (mem_chart_source _ _), tangentCoordChange_self (mem_extChartAt_source _)]
  have hchart : ∀ᶠ p in 𝓝 x, p ∈ (chartAt (ModelProd (EuclideanHalfSpace (n + 1)) EQ) x).source :=
    (chartAt (ModelProd (EuclideanHalfSpace (n + 1)) EQ) x).open_source.mem_nhds
      (mem_chart_source _ x)
  -- The first condition persists, since regular points of a `C¹` map do.
  have hsurj : ∀ᶠ p in 𝓝 x, Surjective (mvfderiv ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EQ)) g p) := by
    filter_upwards [(TauCeti.isRegularPoint_iff_surjective_mvfderiv.2 h₁).eventually_isRegularPoint
      hg le_rfl] with p hp
    exact TauCeti.isRegularPoint_iff_surjective_mvfderiv.1 hp
  -- The second condition persists.
  have hbd : ∀ᶠ p in 𝓝 x, ∀ h : p.1 ∈ (𝓡∂ (n + 1)).boundary W,
      p ∈ (chartAt (ModelProd (EuclideanHalfSpace (n + 1)) EQ) x).source →
      Surjective ((mvfderiv ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EQ)) g p).comp
        ((TauCeti.boundaryTangentSpace (⟨p.1, h⟩ : (𝓡∂ (n + 1)).boundary W)).prod
          (⊤ : Submodule ℝ EQ)).subtypeL) := by
    by_cases hxb : x.1 ∈ (𝓡∂ (n + 1)).boundary W
    · let K : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)) × EQ) :=
        (TauCeti.boundaryTangentSpace (⟨x.1, hxb⟩ : (𝓡∂ (n + 1)).boundary W)).prod
          (⊤ : Submodule ℝ EQ)
      have hS : ContinuousAt (fun p ↦ (A p).comp K.subtypeL) x :=
        hA.clm_comp continuousAt_const
      have hS0 : Surjective ((A x).comp K.subtypeL) := by
        intro w
        obtain ⟨k, hk⟩ := h₂ hxb w
        refine ⟨⟨k.val, k.property⟩, ?_⟩
        rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hAx]
        exact hk
      filter_upwards [hS.preimage_mem_nhds (TauCeti.isOpen_setOf_surjective.mem_nhds hS0)]
        with p hp h hpc w
      obtain ⟨k, hk⟩ := hp w
      have hp1 : p.1 ∈ (extChartAt (𝓡∂ (n + 1)) x.1).source := by
        simp only [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source, mem_prod] at hpc
        simpa [extChartAt_source] using hpc.1
      have hT : T p p k.val = (tangentCoordChange (𝓡∂ (n + 1)) x.1 p.1 p.1 k.val.1,
          tangentCoordChange 𝓘(ℝ, EQ) x.2 p.2 p.2 k.val.2) :=
        congrArg (fun L ↦ L k.val) (TauCeti.Manifold.tangentCoordChange_prod
          (I := 𝓡∂ (n + 1)) (J := 𝓘(ℝ, EQ)) (p := x) (q := p) (z := p)
          ⟨by rw [extChartAt_source]; exact hpc, mem_extChartAt_source _⟩)
      refine ⟨⟨T p p k.val, ?_, Submodule.mem_top⟩, (hAeq p hpc k.val).symm.trans hk⟩
      rw [hT]
      exact TauCeti.tangentCoordChange_mem_boundaryTangentSpace (p := ⟨x.1, hxb⟩)
        (q := ⟨p.1, h⟩) hp1 k.property.1
    · filter_upwards [continuousAt_fst.preimage_mem_nhds
        (((𝓡∂ (n + 1)).isClosed_boundary (M := W) one_ne_zero).isOpen_compl.mem_nhds hxb)]
        with p hp h
      exact absurd h hp
  filter_upwards [hsurj, hbd, hchart] with p hp hpb hpc
  exact ⟨hp, fun h ↦ hpb h hpc⟩

end Boundary

end
