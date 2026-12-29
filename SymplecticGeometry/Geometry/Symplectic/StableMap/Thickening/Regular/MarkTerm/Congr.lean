/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.MarkTerm.Basic

/-!
# Congruence of the mark term and of the perturbation term

The mark corrections, the motion of the extra marks, the mark terms and the perturbation term of
the regular locus of a thickened map (`Thickening/Regular/MarkTerm/Basic.lean`) are built from its
smooth nodal map, its structure `Jfam x.p` and its presentations, and from nothing else: not from
its family of structures, its parameter, its vectors or the other data of its set of data. This
file states that, for two thickened maps `x` and `x'` over possibly different families and sets
of data, which constructions such as the restriction to a subset of the data
(`ThickenedMap.restrict`) or the passage from the constant family at a parameter to the family
(`ThickenedMap.toFamily`) relate. The presentations, the unfoldings and the terms live in types
that depend on the curve, so they are compared as heterogeneous equalities.

* `SymplecticGeometry.StableMap.ThickenedMap.markCorrection_congr`: two thickened maps with the
  same smooth nodal map and the same presentation at a datum `a` of both have the same mark
  corrections at `a`. The correction is the only motion of a mark that stays on the divisor to
  first order (`ThickenedMap.eq_markCorrection_of_mfderiv_add_mem`), so no unfolding is needed.
* `SymplecticGeometry.StableMap.ThickenedMap.markDirection_congr`: the same for the motion of the
  extra marks.
* `SymplecticGeometry.StableMap.ThickenedMap.markTerm_congr`: if moreover the structures agree
  and the unfoldings at `a` agree, the mark terms at `a` agree.
* `SymplecticGeometry.StableMap.ThickenedMap.regPerturbation_congr`: for the same set of data,
  two thickened maps with the same smooth nodal map, structure and presentations have the same
  perturbation term of the regular locus, for the same unfoldings.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 9.2.5.
-/

public section

open scoped Manifold ContDiff TauCeti.ComplexManifold

open TauCeti

namespace SymplecticGeometry

namespace StableMap

namespace ThickenedMap

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ} {P P' : Type} {Jfam : P → SmoothAlmostComplexStructure I M}
  {Jfam' : P' → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A A' : Finset (Datum I M g n)} {x : ThickenedMap Jfam β A}

section Datum

variable {x' : ThickenedMap Jfam' β A'}

/-- **The mark corrections depend only on the map and the presentation**: if two thickened maps
`x` and `x'` have the same smooth nodal map and the same presentation at a datum `a` of both of
their sets of data, they have the same mark corrections at `a`. -/
theorem markCorrection_congr (hf : x.toSmoothNodalMap = x'.toSmoothNodalMap)
    {a : Datum I M g n} (ha : a ∈ A) (ha' : a ∈ A')
    (hπ : x.presentation ⟨a, ha⟩ ≍ x'.presentation ⟨a, ha'⟩) :
    x.markCorrection ⟨a, ha⟩ = x'.markCorrection ⟨a, ha'⟩ := by
  obtain ⟨⟨f, p, e, π, hd⟩, ht, hr⟩ := x
  obtain ⟨⟨f', p', e', π', hd'⟩, ht', hr'⟩ := x'
  obtain rfl : f = f' := hf
  have hq : π ⟨a, ha⟩ = π' ⟨a, ha'⟩ := eq_of_heq hπ
  funext k
  refine LinearMap.ext fun v ↦ eq_markCorrection_of_mfderiv_add_mem _ _ _ ?_
  have h := mfderiv_markCorrection_add_mem_range
    (⟨⟨f, p, e, π, hd⟩, ht, hr⟩ : ThickenedMap Jfam β A) ⟨a, ha⟩ k v
  -- The points of the parametrization of the divisor chosen over the image of the mark agree,
  -- since that image is the same.
  have hy : (u_marking_inr_mem_range
        (⟨⟨f, p, e, π, hd⟩, ht, hr⟩ : ThickenedMap Jfam β A) ⟨a, ha⟩ k).choose =
      (u_marking_inr_mem_range
        (⟨⟨f, p', e', π', hd'⟩, ht', hr'⟩ : ThickenedMap Jfam' β A') ⟨a, ha'⟩ k).choose :=
    a.divisor.exists_parametrization.choose.ι.isEmbedding.injective <|
      (u_marking_inr_mem_range _ _ k).choose_spec.trans <|
        (congrArg (fun q : a.chart.Presentation f.curve ↦ f.u (q.marking.point (.inr k))) hq).trans
          (u_marking_inr_mem_range
            (⟨⟨f, p', e', π', hd'⟩, ht', hr'⟩ : ThickenedMap Jfam' β A') ⟨a, ha'⟩
            k).choose_spec.symm
  rw [hy] at h
  -- The mark occurs in the type of `v`, so the condition is transported along `hq` as a function of
  -- the presentation; `show` types `v` by the mark of that presentation.
  exact Eq.mp (congrArg (fun q : a.chart.Presentation f.curve ↦
    mfderiv 𝓘(ℝ, ℂ) I f.u (q.marking.point (.inr k))
      ((⟨⟨f, p, e, π, hd⟩, ht, hr⟩ : ThickenedMap Jfam β A).markCorrection ⟨a, ha⟩ k v) +
        (show TangentSpace I (f.u (q.marking.point (.inr k))) from v) ∈
        (mfderiv a.divisor.exists_parametrization.choose.J I
          a.divisor.exists_parametrization.choose.ι
          (u_marking_inr_mem_range (⟨⟨f, p', e', π', hd'⟩, ht', hr'⟩ : ThickenedMap Jfam' β A')
            ⟨a, ha'⟩ k).choose).range) hq) h

variable [FiniteDimensional ℝ F]

/-- **The motion of the extra marks depends only on the map and the presentation**: if two
thickened maps `x` and `x'` have the same smooth nodal map and the same presentation at a datum `a`
of both of their sets of data, the extra marks of `a` move in the same way for both. -/
theorem markDirection_congr (hf : x.toSmoothNodalMap = x'.toSmoothNodalMap)
    {a : Datum I M g n} (ha : a ∈ A) (ha' : a ∈ A')
    (hπ : x.presentation ⟨a, ha⟩ ≍ x'.presentation ⟨a, ha'⟩) :
    x.markDirection ⟨a, ha⟩ = x'.markDirection ⟨a, ha'⟩ := by
  have hc := markCorrection_congr hf ha ha' hπ
  obtain ⟨⟨f, p, e, π, hd⟩, ht, hr⟩ := x
  obtain ⟨⟨f', p', e', π', hd'⟩, ht', hr'⟩ := x'
  obtain rfl : f = f' := hf
  have hq : π ⟨a, ha⟩ = π' ⟨a, ha'⟩ := eq_of_heq hπ
  funext ys k
  rw [markDirection_apply, markDirection_apply, hc]
  exact congrArg (fun q : a.chart.Presentation f.curve ↦
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q.φ (q.marking.point (.inr k))
      ((⟨⟨f, p', e', π', hd'⟩, ht', hr'⟩ : ThickenedMap Jfam' β A').markCorrection ⟨a, ha'⟩ k
        (chartDisplacement I (f.u (q.marking.point (.inr k))) (ys k)))) hq

/-- **The mark terms depend only on the map, the structure, the presentation and the unfolding**:
if two thickened maps `x` and `x'` have the same smooth nodal map and the same structure, and the
same presentation at a datum `a` of both of their sets of data, then for unfoldings `w` and `w'`
that agree at `a`, the mark terms of `a` are the same for both. -/
theorem markTerm_congr (hf : x.toSmoothNodalMap = x'.toSmoothNodalMap)
    (hJ : Jfam x.p = Jfam' x'.p) {a : Datum I M g n} (ha : a ∈ A) (ha' : a ∈ A')
    (hπ : x.presentation ⟨a, ha⟩ ≍ x'.presentation ⟨a, ha'⟩)
    {w : ∀ α : A, α.val.chart.Unfolding (x.presentation α).b}
    {w' : ∀ α : A', α.val.chart.Unfolding (x'.presentation α).b} (hw : w ⟨a, ha⟩ ≍ w' ⟨a, ha'⟩) :
    x.markTerm w ⟨a, ha⟩ ≍ x'.markTerm w' ⟨a, ha'⟩ := by
  have hdir := markDirection_congr hf ha ha' hπ
  obtain ⟨⟨f, p, e, π, hd⟩, ht, hr⟩ := x
  obtain ⟨⟨f', p', e', π', hd'⟩, ht', hr'⟩ := x'
  obtain rfl : f = f' := hf
  have hq : π ⟨a, ha⟩ = π' ⟨a, ha'⟩ := eq_of_heq hπ
  refine heq_of_eq (funext fun z ↦ funext fun y ↦ funext fun ys ↦ LinearMap.ext fun v ↦ ?_)
  rw [markTerm_apply, markTerm_apply, hdir]
  dsimp only at hJ ⊢
  rw [hJ]
  -- The unfolding is typed by the presentation, so the two are replaced together, as arguments of
  -- the value of the mark term.
  have key : ∀ (q q' : a.chart.Presentation f.curve) (w₀ : a.chart.Unfolding q.b)
      (w₁ : a.chart.Unfolding q'.b), q = q' → w₀ ≍ w₁ →
      LinearMap.toContinuousLinearMap (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (f.curve.X z.1)).almostComplexStructureAt
          z.2).toLinearMap
        ((Jfam' p').almostComplexStructureAt y).toLinearMap
        (((a.chart.pullbackIsoDeriv (a.perturbation v).val w₀ (q.φ z) y
          ((⟨⟨f, p', e', π', hd'⟩, ht', hr'⟩ : ThickenedMap Jfam' β A').markDirection ⟨a, ha'⟩ ys ∘
            q.φ.perm.symm)).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q.φ z) : TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] F) :
            TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] F)) =
      LinearMap.toContinuousLinearMap (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (f.curve.X z.1)).almostComplexStructureAt
          z.2).toLinearMap
        ((Jfam' p').almostComplexStructureAt y).toLinearMap
        (((a.chart.pullbackIsoDeriv (a.perturbation v).val w₁ (q'.φ z) y
          ((⟨⟨f, p', e', π', hd'⟩, ht', hr'⟩ : ThickenedMap Jfam' β A').markDirection ⟨a, ha'⟩ ys ∘
            q'.φ.perm.symm)).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q'.φ z) : TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] F) :
            TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] F)) := by
    rintro q _ w₀ w₁ rfl h
    rw [eq_of_heq h]
  exact key _ _ _ _ hq hw

end Datum

/-- **The perturbation term of the regular locus depends only on the map, the structure and the
presentations**: if two thickened maps `x` and `x'` for the same set of data `A` have the same
smooth nodal map, the same structure and the same presentations, then for unfoldings `w` and `w'`
that agree at every datum, their perturbation terms are the same. -/
theorem regPerturbation_congr [FiniteDimensional ℝ F] [T2Space M] {x' : ThickenedMap Jfam' β A}
    (hf : x.toSmoothNodalMap = x'.toSmoothNodalMap) (hJ : Jfam x.p = Jfam' x'.p)
    (hπ : ∀ α, x.presentation α ≍ x'.presentation α)
    {w : ∀ α : A, α.val.chart.Unfolding (x.presentation α).b}
    {w' : ∀ α : A, α.val.chart.Unfolding (x'.presentation α).b} (hw : ∀ α, w α ≍ w' α) :
    x.regPerturbation w ≍ x'.regPerturbation w' := by
  have hm (α : A) := markTerm_congr hf hJ α.property α.property (hπ α) (hw α)
  obtain ⟨⟨f, p, e, π, hd⟩, ht, hr⟩ := x
  obtain ⟨⟨f', p', e', π', hd'⟩, ht', hr'⟩ := x'
  obtain rfl : f = f' := hf
  obtain rfl : π = π' := funext fun α ↦ eq_of_heq (hπ α)
  obtain rfl : w = w' := funext fun α ↦ eq_of_heq (hw α)
  dsimp only at hJ
  -- Perturbation terms for equal structures are compared by their values.
  have key {J J' : SmoothAlmostComplexStructure I M} (hJ : J = J')
      {η : Perturbation f.curve.X ((α : A) → α.val.E) J}
      {η' : Perturbation f.curve.X ((α : A) → α.val.E) J'} (h : η.toFun = η'.toFun) : η ≍ η' := by
    subst hJ
    exact heq_of_eq (Perturbation.ext h)
  refine key hJ (funext fun u ↦ funext fun z ↦ ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [regPerturbation_toFun_apply, add_apply]
  rw [frozenPerturbation_toFun_apply, frozenPerturbation_toFun_apply, markPerturbation_toFun_apply,
    markPerturbation_toFun_apply]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun α _ ↦ ?_)
  · dsimp only
    rw [hJ]
  · rw [eq_of_heq (hm α)]

end ThickenedMap

end StableMap

end SymplecticGeometry

end
