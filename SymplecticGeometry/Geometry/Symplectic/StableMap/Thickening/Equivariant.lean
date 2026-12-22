/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.DomainCurve

/-!
# The action of the group of a chart on its smooth locus

For a chart `c : SymplecticGeometry.CurveChart g n r` of stable curves, the finite group `c.Γ`
acts on the total space `c.X` of the family and maps the smooth locus `c.Y` to itself, by a
smooth map (`SymplecticGeometry.CurveChart.exists_contMDiff_smul_incl`). Since the inclusion of
the smooth locus is injective, that map is unique, and these maps form an action of `c.Γ` on
`c.Y`. This file defines that action and shows that the nodes and the marks of the family are
invariant under the group. These are the actions through which the group of a chart acts on the
perturbations of a thickening datum ([Pardon2016], Lemma 9.2.9).

* `SymplecticGeometry.CurveChart.instMulActionY`: the action of `c.Γ` on `c.Y`, with
  `c.family.incl (γ • y) = γ • c.family.incl y`
  (`SymplecticGeometry.CurveChart.incl_smul_Y`);
* `SymplecticGeometry.CurveChart.contMDiff_smul_Y`: each element of `c.Γ` acts smoothly on `c.Y`;
* `SymplecticGeometry.CurveChart.mfderiv_smul_Y_mem_verticalSpace`: the differential of the
  action maps vertical vectors to vertical vectors, since the action covers the action on the
  base;
* `SymplecticGeometry.CurveChart.smul_mem_smoothLocus_iff`,
  `SymplecticGeometry.CurveChart.smul_mem_nodes_iff`: the smooth locus and the nodes of the
  family are invariant under `c.Γ`;
* `SymplecticGeometry.CurveChart.smul_markSection`,
  `SymplecticGeometry.CurveChart.smul_incl_markSection`,
  `SymplecticGeometry.CurveChart.smul_mem_markSet_iff`: `γ` maps the mark `k` over `b` to the
  mark over `γ • b` whose label is the image of `k` under the permutation of the arrow
  `c.fibreIso γ b`, so the set of marks of the family is invariant under `c.Γ`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma 9.2.9.
-/

public noncomputable section

open TauCeti.NodalGluing
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace CurveChart

variable {g n r : ℕ} (c : CurveChart g n r)

/-- **The action of the group of a chart on its smooth locus**: `γ • y` is the point of the
smooth locus whose image in the total space is `γ • c.family.incl y`
(`CurveChart.exists_contMDiff_smul_incl`), unique since `c.family.incl` is injective. -/
instance instMulActionY : MulAction c.Γ c.Y :=
  letI : SMul c.Γ c.Y := ⟨fun γ ↦ (c.exists_contMDiff_smul_incl γ).choose⟩
  c.family.isOpenEmbedding_incl.injective.mulAction c.family.incl fun γ ↦
    (c.exists_contMDiff_smul_incl γ).choose_spec.2

/-- The inclusion of the smooth locus into the total space commutes with the action of the
group of the chart. -/
@[simp]
theorem incl_smul_Y (γ : c.Γ) (y : c.Y) : c.family.incl (γ • y) = γ • c.family.incl y :=
  (c.exists_contMDiff_smul_incl γ).choose_spec.2 y

/-- Each element of the group of a chart acts smoothly on its smooth locus. -/
theorem contMDiff_smul_Y (γ : c.Γ) :
    ContMDiff (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) ∞ (γ • · : c.Y → c.Y) :=
  c.contMDiff_of_incl_eq_smul γ (c.incl_smul_Y γ)

/-- The projection of a point of the smooth locus to the base commutes with the action of the
group of the chart. -/
theorem proj_incl_smul_Y (γ : c.Γ) (y : c.Y) :
    c.family.proj (c.family.incl (γ • y)) = γ • c.family.proj (c.family.incl y) := by
  rw [incl_smul_Y, proj_smul]

/-- **The action of the group of a chart preserves vertical vectors**: the differential at `y`
of the action of `γ` on the smooth locus maps a vertical vector at `y` to a vertical vector at
`γ • y`, since the action covers the action of `γ` on the base. -/
theorem mfderiv_smul_Y_mem_verticalSpace (γ : c.Γ) {y : c.Y}
    {v : TangentSpace (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) y}
    (hv : v ∈ c.family.verticalSpace y) :
    mfderiv (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
        (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) (γ • · : c.Y → c.Y) y v ∈
      c.family.verticalSpace (γ • y) := by
  rw [NodalCurveFamily.mem_verticalSpace_iff] at hv ⊢
  have hπ := c.family.isSubmersion_proj_comp_incl.contMDiff
  have hcomm : (c.family.proj ∘ c.family.incl) ∘ (γ • · : c.Y → c.Y) =
      (γ • · : c.B → c.B) ∘ (c.family.proj ∘ c.family.incl) :=
    funext (c.proj_incl_smul_Y γ)
  have h := congrArg (fun f ↦ mfderiv (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
    𝓘(ℝ, CurveChartModel g n r) f y v) hcomm
  simp only at h
  rw [mfderiv_comp_apply y (hπ.mdifferentiableAt (by simp))
      ((c.contMDiff_smul_Y γ).mdifferentiableAt (by simp)),
    mfderiv_comp_apply y ((c.contMDiff_smul γ).mdifferentiableAt (by simp))
      (hπ.mdifferentiableAt (by simp)), hv, map_zero] at h
  exact h

/-- **The smooth locus of a chart is invariant under its group.** -/
@[simp]
theorem smul_mem_smoothLocus_iff (γ : c.Γ) {x : c.X} :
    γ • x ∈ c.family.smoothLocus ↔ x ∈ c.family.smoothLocus := by
  have h : ∀ (δ : c.Γ) (x : c.X), x ∈ c.family.smoothLocus → δ • x ∈ c.family.smoothLocus := by
    rintro δ _ hx
    obtain ⟨y, rfl⟩ := c.family.mem_smoothLocus_iff.mp hx
    exact c.family.mem_smoothLocus_iff.mpr ⟨δ • y, c.incl_smul_Y δ y⟩
  exact ⟨fun hx ↦ inv_smul_smul γ x ▸ h γ⁻¹ _ hx, h γ x⟩

/-- **The nodes of the family of a chart are invariant under its group.** -/
@[simp]
theorem smul_mem_nodes_iff (γ : c.Γ) {x : c.X} :
    γ • x ∈ c.family.nodes ↔ x ∈ c.family.nodes := by
  rw [NodalCurveFamily.nodes_def, Set.mem_compl_iff, Set.mem_compl_iff,
    c.smul_mem_smoothLocus_iff]

/-- **The group of a chart permutes the marks**: `γ` maps the mark `k` over `b` to the mark over
`γ • b` whose label is the image of `k` under the permutation of the auxiliary labels of the
arrow `c.fibreIso γ b`, which fixes the ordered labels. -/
theorem smul_incl_markSection (γ : c.Γ) (k : Fin n ⊕ Fin r) (b : c.B) :
    γ • c.family.incl (c.markSection k b) =
      c.family.incl (c.markSection (Sum.map id (c.fibreIso γ b).perm k) (γ • b)) := by
  rw [c.incl_markSection, c.smul_fibreHomeomorph, Iso.gluedCurveHomeomorph_mk,
    AuxiliaryIso.coe_toIso, AuxiliaryIso.apply_point, c.incl_markSection]

/-- **The group of a chart permutes the marks**, on the smooth locus: `γ` maps the mark `k` over
`b` to the mark over `γ • b` labelled by the image of `k` under the permutation of the auxiliary
labels of the arrow `c.fibreIso γ b`. -/
theorem smul_markSection (γ : c.Γ) (k : Fin n ⊕ Fin r) (b : c.B) :
    γ • c.markSection k b = c.markSection (Sum.map id (c.fibreIso γ b).perm k) (γ • b) :=
  c.family.isOpenEmbedding_incl.injective (by rw [incl_smul_Y, c.smul_incl_markSection])

/-- **The marks of the family of a chart are invariant under its group.** -/
theorem smul_mem_markSet_iff (γ : c.Γ) {x : c.X} : γ • x ∈ c.markSet ↔ x ∈ c.markSet := by
  have h : ∀ (δ : c.Γ) (x : c.X), x ∈ c.markSet → δ • x ∈ c.markSet := by
    rintro δ _ hx
    obtain ⟨k, b, rfl⟩ := c.mem_markSet_iff.mp hx
    rw [c.smul_incl_markSection]
    exact c.incl_markSection_mem_markSet _ _
  exact ⟨fun hx ↦ inv_smul_smul γ x ▸ h γ⁻¹ _ hx, h γ x⟩

end CurveChart

end SymplecticGeometry

end
