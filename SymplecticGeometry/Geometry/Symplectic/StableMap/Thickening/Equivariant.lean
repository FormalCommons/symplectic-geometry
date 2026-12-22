/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.DomainCurve
public import SymplecticGeometry.RepresentationTheory.FunLeft
import all SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Comp

/-!
# The action of the group of a chart on its smooth locus and relative forms; equivariant extension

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

Through the action on the smooth locus, the group acts on the relative forms of the chart, the
forms `η (y, x) : T_y^v → T_x M` on the vertical tangent spaces, by transport:
`(γ • η) (y, x) = η (γ⁻¹ • y, x) ∘ d(γ⁻¹ • ·)_y`, with the trivial action on `M`.

* `SymplecticGeometry.CurveChart.verticalMFDeriv`: the differential of the action of `γ` on
  vertical vectors;
* `SymplecticGeometry.CurveChart.instDistribMulActionRelativeForms`,
  `SymplecticGeometry.CurveChart.smul_relativeForms_apply`: the action on the relative forms,
  which commutes with real scalars
  (`SymplecticGeometry.CurveChart.instSMulCommClassRelativeForms`), so that it is a
  representation (`Representation.ofDistribMulAction`);
* `SymplecticGeometry.CurveChart.smul_relativeForms_apply_smul`: at `(γ • y, x)`, the form
  `γ • η` takes on the image of a vertical vector `v` at `y` the value of `η` at `(y, x)` on `v`;
* `SymplecticGeometry.CurveChart.perturbationForms`: the smooth relative forms
  (`SymplecticGeometry.NodalCurveFamily.smoothRelativeForms`) that vanish near the nodes and
  the marks (`SymplecticGeometry.CurveChart.markSet`) of the fibres
  (`SymplecticGeometry.NodalCurveFamily.relativeFormsVanishingNear`), where the perturbations
  of a thickening datum take their values;
* `SymplecticGeometry.CurveChart.smul_mem_smoothRelativeForms`,
  `SymplecticGeometry.CurveChart.smul_mem_relativeFormsVanishingNear`,
  `SymplecticGeometry.CurveChart.smul_mem_perturbationForms`: the action preserves smoothness,
  moves the set near which a form vanishes, and so preserves the perturbation forms, which carry
  the restricted action (`SymplecticGeometry.CurveChart.instDistribMulActionPerturbationForms`).

For a linear map `L` from a real vector space `V` to the perturbation forms, the equivariant
extension `SymplecticGeometry.CurveChart.equivariantExtension L`, `f ↦ ∑ γ, γ • L (f γ)`, is a
linear map from `c.Γ → V` that extends `L` along `v ↦ Pi.single 1 v`
(`SymplecticGeometry.CurveChart.equivariantExtension_single_one`) and intertwines the
representation `V ⊗ ℝ[c.Γ]` on `c.Γ → V`, Tau Ceti's
`(Representation.trivial ℝ c.Γ V).funLeft c.Γ`, with the action on the perturbation forms
(`SymplecticGeometry.CurveChart.isIntertwiningMap_equivariantExtension`). This is the obstruction
space `V ⊗ ℝ[Γ]` of [Pardon2016], Lemma 9.2.9. It is the chart's case of
`Representation.funLeftLift`. Mathlib's `Representation.freeLift` is the same sum on the free
representation `α →₀ G →₀ k`; it is not used here, since `V` need not come with a basis and the
later steps work with the functions `c.Γ → V`.

The value of a relative form of any nodal curve family depends only on the base point and on
the vertical vector read in the tangent space
(`SymplecticGeometry.NodalCurveFamily.relativeForms_apply_congr`); this moves values between
fibres over points that are only propositionally equal, such as `γ⁻¹ • γ • y` and `y`.

A smooth hom section over `Y × M` is moved along the action of `γ⁻¹` on the smooth locus by Tau
Ceti's `TauCeti.InhomogeneousTerm.compField`, of which the library has a public copy.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 9.2.1 and Lemma 9.2.9.
-/

public noncomputable section

open TauCeti.NodalGluing
open scoped Manifold ContDiff Topology Pointwise

namespace SymplecticGeometry

namespace NodalCurveFamily

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (ModelProd H ℂ) Y] [IsManifold (I.prod 𝓘(ℝ, ℂ)) ∞ Y]
  {F : NodalCurveFamily I B X Y}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- The value of a relative form at `(y, x)` on a vertical vector depends only on the point `y`
and on the vertical vector read in the tangent space of the smooth locus. -/
theorem relativeForms_apply_congr (η : F.RelativeForms I' M) {y y' : Y} (h : y = y') (x : M)
    {v : F.verticalSpace y} {v' : F.verticalSpace y'}
    (hv : (v : TangentSpace (I.prod 𝓘(ℝ, ℂ)) y) = (v' : TangentSpace (I.prod 𝓘(ℝ, ℂ)) y')) :
    η (y, x) v = η (y', x) v' := by
  subst h
  rw [Subtype.ext hv]

end NodalCurveFamily

namespace CurveChart

variable {g n r : ℕ} (c : CurveChart g n r)
  {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]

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

/-- **The action of the group of a chart on vertical vectors**: the differential at `y` of the
action of `γ` on the smooth locus, as a linear map from the vertical tangent space at `y` to that
at `γ • y` (`CurveChart.mfderiv_smul_Y_mem_verticalSpace`). -/
def verticalMFDeriv (γ : c.Γ) (y : c.Y) :
    c.family.verticalSpace y →ₗ[ℝ] c.family.verticalSpace (γ • y) :=
  (mfderiv (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) (γ • · : c.Y → c.Y) y).toLinearMap.restrict
    fun _ hv ↦ c.mfderiv_smul_Y_mem_verticalSpace γ hv

/-- The action of `γ` on a vertical vector, read in the tangent space of the smooth locus, is the
differential of `γ • ·`. -/
@[simp]
theorem coe_verticalMFDeriv_apply (γ : c.Γ) (y : c.Y) (v : c.family.verticalSpace y) :
    (c.verticalMFDeriv γ y v : TangentSpace (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
        (γ • y)) =
      mfderiv (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
        (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) (γ • · : c.Y → c.Y) y v :=
  (rfl)

/-- The identity of the group acts on vertical vectors as the identity. -/
theorem coe_verticalMFDeriv_one (y : c.Y) (v : c.family.verticalSpace y) :
    (c.verticalMFDeriv (1 : c.Γ) y v : TangentSpace (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
        ((1 : c.Γ) • y)) = (v : TangentSpace (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) y) := by
  have h : ((1 : c.Γ) • · : c.Y → c.Y) = id := funext fun y ↦ one_smul c.Γ y
  rw [coe_verticalMFDeriv_apply, h, mfderiv_id]
  -- The identity map is stated between the tangent spaces at `y` and at `1 • y`, which are the
  -- same type; neither `rw` nor `exact` can match `ContinuousLinearMap.id_apply` across them, so
  -- the identity is applied by definition.
  rfl

/-- The action on vertical vectors is compatible with the product of the group: acting by `δ`
and then by `γ` is acting by `γ * δ`. -/
theorem coe_verticalMFDeriv_verticalMFDeriv (γ δ : c.Γ) (y : c.Y)
    (v : c.family.verticalSpace y) :
    (c.verticalMFDeriv γ (δ • y) (c.verticalMFDeriv δ y v) :
        TangentSpace (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) (γ • δ • y)) =
      (c.verticalMFDeriv (γ * δ) y v :
        TangentSpace (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) ((γ * δ) • y)) := by
  have h : (γ • · : c.Y → c.Y) ∘ (δ • ·) = ((γ * δ) • ·) := funext fun y ↦ (mul_smul γ δ y).symm
  rw [coe_verticalMFDeriv_apply, coe_verticalMFDeriv_apply, coe_verticalMFDeriv_apply,
    ← mfderiv_comp_apply y ((c.contMDiff_smul_Y γ).mdifferentiableAt (by simp))
      ((c.contMDiff_smul_Y δ).mdifferentiableAt (by simp)), h]

/-- **The action of the group of a chart on its relative forms**, by transport along the action
on the smooth locus: `(γ • η) (y, x)` is `η (γ⁻¹ • y, x)` composed with the differential of the
action of `γ⁻¹` on vertical vectors. The group acts trivially on `M`. -/
instance instDistribMulActionRelativeForms :
    DistribMulAction c.Γ (c.family.RelativeForms I M) where
  smul γ η q := (η (γ⁻¹ • q.1, q.2)).comp (c.verticalMFDeriv γ⁻¹ q.1)
  one_smul η := by
    funext q
    refine LinearMap.ext fun w ↦
      NodalCurveFamily.relativeForms_apply_congr η (by rw [inv_one, one_smul]) q.2 ?_
    rw [inv_one]
    exact c.coe_verticalMFDeriv_one q.1 w
  mul_smul γ δ η := by
    funext q
    refine LinearMap.ext fun w ↦
      NodalCurveFamily.relativeForms_apply_congr η (by rw [mul_inv_rev, mul_smul]) q.2 ?_
    rw [mul_inv_rev]
    exact (c.coe_verticalMFDeriv_verticalMFDeriv δ⁻¹ γ⁻¹ q.1 w).symm
  smul_zero γ := by
    funext q
    exact LinearMap.zero_comp _
  smul_add γ η η' := by
    funext q
    exact LinearMap.add_comp _ _ _

variable {c}

/-- **The action of the group of a chart on its relative forms**, at `q = (y, x)`: `γ • η` takes
on a vertical vector `w` at `y` the value of `η` at `(γ⁻¹ • y, x)` on the image of `w` under the
differential of `γ⁻¹`. -/
@[simp]
theorem smul_relativeForms_apply (γ : c.Γ) (η : c.family.RelativeForms I M) (q : c.Y × M)
    (w : c.family.verticalSpace q.1) :
    (γ • η) q w = η (γ⁻¹ • q.1, q.2) (c.verticalMFDeriv γ⁻¹ q.1 w) :=
  (rfl)

/-- The action of the group of a chart on its relative forms commutes with real scalars. -/
instance instSMulCommClassRelativeForms : SMulCommClass c.Γ ℝ (c.family.RelativeForms I M) where
  smul_comm γ t η := by
    funext q
    ext w
    simp

/-- A relative form that vanishes near a set `S` of the total space is carried by `γ` to one that
vanishes near `γ • S`. -/
theorem smul_mem_relativeFormsVanishingNear (γ : c.Γ) {S : Set c.X}
    {η : c.family.RelativeForms I M} (hη : η ∈ c.family.relativeFormsVanishingNear I M S) :
    γ • η ∈ c.family.relativeFormsVanishingNear I M (γ • S) := by
  rw [NodalCurveFamily.mem_relativeFormsVanishingNear_iff] at hη ⊢
  have ht : Filter.Tendsto (γ⁻¹ • · : c.X → c.X) (𝓝ˢ (γ • S)) (𝓝ˢ S) :=
    (continuous_const_smul γ⁻¹).tendsto_nhdsSet fun x hx ↦ by
      rwa [Set.mem_smul_set_iff_inv_smul_mem] at hx
  filter_upwards [ht.eventually hη] with x hx q hq
  refine LinearMap.ext fun w ↦ ?_
  rw [smul_relativeForms_apply, hx (γ⁻¹ • q.1, q.2) (by rw [incl_smul_Y, hq]),
    LinearMap.zero_apply, LinearMap.zero_apply]

/-- **The action of the group of a chart on its relative forms**, at an image point: on a
vertical vector `w` at `γ • y` that is the image of a vertical vector `v` at `y` under the
differential of `γ`, the form `γ • η` takes at `(γ • y, x)` the value of `η` at `(y, x)` on `v`. -/
theorem smul_relativeForms_apply_smul (γ : c.Γ) (η : c.family.RelativeForms I M) (y : c.Y)
    (x : M) (v : c.family.verticalSpace y) (w : c.family.verticalSpace (γ • y))
    (hw : (w : TangentSpace (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) (γ • y)) =
      mfderiv (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
        (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) (γ • · : c.Y → c.Y) y v) :
    (γ • η) (γ • y, x) w = η (y, x) v := by
  rw [smul_relativeForms_apply]
  refine NodalCurveFamily.relativeForms_apply_congr η (inv_smul_smul γ y) x ?_
  rw [coe_verticalMFDeriv_apply, hw, ← coe_verticalMFDeriv_apply,
    ← coe_verticalMFDeriv_apply, coe_verticalMFDeriv_verticalMFDeriv, inv_mul_cancel]
  exact c.coe_verticalMFDeriv_one y v

variable [IsManifold I ∞ M]

variable (c I M) in
/-- **The perturbation forms** of a chart: the smooth relative forms with values in `TM` that
vanish near the nodes and the marks of the fibres. These are the values of the perturbations of
a thickening datum, Pardon's smooth sections over `C̄_α × M` supported away from the nodes and
marks, with values in all real linear maps from the tangent spaces of the fibres to `TM`. -/
def perturbationForms : Submodule ℝ (c.family.RelativeForms I M) :=
  c.family.smoothRelativeForms I M ⊓
    c.family.relativeFormsVanishingNear I M (c.family.nodes ∪ c.markSet)

variable (c I M) in
theorem perturbationForms_def :
    c.perturbationForms I M = c.family.smoothRelativeForms I M ⊓
      c.family.relativeFormsVanishingNear I M (c.family.nodes ∪ c.markSet) :=
  (rfl)

@[simp]
theorem mem_perturbationForms_iff {η : c.family.RelativeForms I M} :
    η ∈ c.perturbationForms I M ↔ η ∈ c.family.smoothRelativeForms I M ∧
      η ∈ c.family.relativeFormsVanishingNear I M (c.family.nodes ∪ c.markSet) := by
  rw [perturbationForms_def, Submodule.mem_inf]

variable (c) in
/-- The perturbation forms of a chart are smooth. -/
theorem perturbationForms_le_smoothRelativeForms :
    c.perturbationForms I M ≤ c.family.smoothRelativeForms I M := by
  rw [perturbationForms_def]
  exact inf_le_left

variable (c) in
/-- The perturbation forms of a chart vanish near the nodes and the marks of the fibres. -/
theorem perturbationForms_le_relativeFormsVanishingNear :
    c.perturbationForms I M ≤
      c.family.relativeFormsVanishingNear I M (c.family.nodes ∪ c.markSet) := by
  rw [perturbationForms_def]
  exact inf_le_right

variable (c) in
/-- The perturbation forms of a chart vanish near the nodes of the fibres. -/
theorem perturbationForms_le_relativeFormsVanishingNear_nodes :
    c.perturbationForms I M ≤ c.family.relativeFormsVanishingNear I M c.family.nodes :=
  (c.perturbationForms_le_relativeFormsVanishingNear).trans
    (NodalCurveFamily.relativeFormsVanishingNear_anti _ _ _ Set.subset_union_left)

/-- **The smooth relative forms are invariant under the group of the chart**: each element of the
group carries a smooth relative form to a smooth relative form. -/
theorem smul_mem_smoothRelativeForms (γ : c.Γ) {η : c.family.RelativeForms I M}
    (hη : η ∈ c.family.smoothRelativeForms I M) : γ • η ∈ c.family.smoothRelativeForms I M := by
  rw [NodalCurveFamily.mem_smoothRelativeForms_iff] at hη ⊢
  intro q₀
  obtain ⟨A, hA⟩ := hη (γ⁻¹ • q₀.1, q₀.2)
  have hg : ContMDiff (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) ((⊤ : ℕ∞) + 1) (γ⁻¹ • · : c.Y → c.Y) := by
    simpa using c.contMDiff_smul_Y γ⁻¹
  refine ⟨⟨TauCeti.InhomogeneousTerm.compField A (γ⁻¹ • ·),
    TauCeti.InhomogeneousTerm.contMDiff_compField A hg⟩, ?_⟩
  have ht : Filter.Tendsto (fun q : c.Y × M ↦ (γ⁻¹ • q.1, q.2)) (𝓝 q₀)
      (𝓝 (γ⁻¹ • q₀.1, q₀.2)) :=
    (((c.contMDiff_smul_Y γ⁻¹).continuous.comp continuous_fst).prodMk
      continuous_snd).continuousAt
  filter_upwards [ht.eventually hA] with q hq w
  rw [smul_relativeForms_apply, hq, TauCeti.DomainDependentHomSection.tangentHom_apply _ q]
  -- The section built from `compField` evaluates to it, and `compField` at `q` is `A` at
  -- `(γ⁻¹ • y, x)` after the differential of `γ⁻¹ • ·`, which `verticalMFDeriv` restricts.
  unfold TauCeti.InhomogeneousTerm.compField
  rfl

/-- **The perturbation forms are invariant under the group of the chart**: each element of the
group carries a perturbation form to a perturbation form. -/
theorem smul_mem_perturbationForms (γ : c.Γ) {η : c.family.RelativeForms I M}
    (hη : η ∈ c.perturbationForms I M) : γ • η ∈ c.perturbationForms I M := by
  rw [mem_perturbationForms_iff] at hη ⊢
  refine ⟨smul_mem_smoothRelativeForms γ hη.1, ?_⟩
  have hS : γ • (c.family.nodes ∪ c.markSet) = c.family.nodes ∪ c.markSet := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_union, Set.mem_union, smul_mem_nodes_iff,
      smul_mem_markSet_iff]
  exact hS ▸ smul_mem_relativeFormsVanishingNear γ hη.2

/-- The action of the group of a chart on its perturbation forms, restricted from the action on
its relative forms (`CurveChart.smul_mem_perturbationForms`). -/
instance instDistribMulActionPerturbationForms :
    DistribMulAction c.Γ (c.perturbationForms I M) :=
  letI : SMul c.Γ (c.perturbationForms I M) :=
    ⟨fun γ η ↦ ⟨γ • (η : c.family.RelativeForms I M), smul_mem_perturbationForms γ η.property⟩⟩
  Subtype.coe_injective.distribMulAction (c.perturbationForms I M).subtype.toAddMonoidHom
    fun _ _ ↦ rfl

@[simp, norm_cast]
theorem coe_smul_perturbationForms (γ : c.Γ) (η : c.perturbationForms I M) :
    ((γ • η : c.perturbationForms I M) : c.family.RelativeForms I M) =
      γ • (η : c.family.RelativeForms I M) :=
  (rfl)

/-- The action of the group of a chart on its perturbation forms commutes with real scalars. -/
instance instSMulCommClassPerturbationForms : SMulCommClass c.Γ ℝ (c.perturbationForms I M) where
  smul_comm γ t η := Subtype.ext <| by
    rw [Submodule.coe_smul, coe_smul_perturbationForms, coe_smul_perturbationForms,
      Submodule.coe_smul, smul_comm]

section EquivariantExtension

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **The equivariant extension of a perturbation over the group of a chart**: for a linear map
`L : V → c.perturbationForms I M`, the linear map on `c.Γ → V` that sends `f` to
`∑ γ, γ • L (f γ)` (`Representation.funLeftLift` for the action of the group on the perturbation
forms). It intertwines the representation `V ⊗ ℝ[c.Γ]` on `c.Γ → V`,
`(Representation.trivial ℝ c.Γ V).funLeft c.Γ`, with the action of the group on the perturbation
forms (`CurveChart.equivariantExtension_funLeft`), and it extends `L` along `v ↦ Pi.single 1 v`
(`CurveChart.equivariantExtension_single_one`). -/
def equivariantExtension (L : V →ₗ[ℝ] c.perturbationForms I M) :
    (c.Γ → V) →ₗ[ℝ] c.perturbationForms I M :=
  (Representation.ofDistribMulAction ℝ c.Γ (c.perturbationForms I M)).funLeftLift L

theorem equivariantExtension_def (L : V →ₗ[ℝ] c.perturbationForms I M) :
    equivariantExtension L =
      (Representation.ofDistribMulAction ℝ c.Γ (c.perturbationForms I M)).funLeftLift L :=
  (rfl)

theorem equivariantExtension_apply (L : V →ₗ[ℝ] c.perturbationForms I M) (f : c.Γ → V) :
    equivariantExtension L f = ∑ᶠ γ, γ • L (f γ) := by
  rw [equivariantExtension_def, Representation.funLeftLift_apply]
  simp only [Representation.ofDistribMulAction_apply_apply]

/-- The equivariant extension of `L`, as a sum over the elements of the group. -/
theorem equivariantExtension_apply_eq_sum [Fintype c.Γ] (L : V →ₗ[ℝ] c.perturbationForms I M)
    (f : c.Γ → V) : equivariantExtension L f = ∑ γ, γ • L (f γ) := by
  rw [equivariantExtension_apply, finsum_eq_sum_of_fintype]

/-- **The equivariant extension extends the perturbation**: on the function supported at the
identity of the group with value `v`, the equivariant extension of `L` is `L v`. -/
@[simp]
theorem equivariantExtension_single_one [DecidableEq c.Γ] (L : V →ₗ[ℝ] c.perturbationForms I M)
    (v : V) : equivariantExtension L (Pi.single 1 v) = L v := by
  rw [equivariantExtension_def, Representation.funLeftLift_single_one]

/-- **The equivariant extension intertwines**: the equivariant extension of `L` carries the
translation `γ • f = f (γ⁻¹ * ·)` to the action of `γ` on the perturbation forms. -/
theorem equivariantExtension_funLeft (L : V →ₗ[ℝ] c.perturbationForms I M) (γ : c.Γ)
    (f : c.Γ → V) :
    equivariantExtension L ((Representation.trivial ℝ c.Γ V).funLeft c.Γ γ f) =
      γ • equivariantExtension L f := by
  rw [equivariantExtension_def, Representation.funLeftLift_funLeft,
    Representation.ofDistribMulAction_apply_apply]

/-- **The equivariant extension is an intertwining map**: the equivariant extension of `L`
intertwines the representation `V ⊗ ℝ[c.Γ]` on `c.Γ → V` with the action of the group on the
perturbation forms. -/
theorem isIntertwiningMap_equivariantExtension (L : V →ₗ[ℝ] c.perturbationForms I M) :
    ((Representation.trivial ℝ c.Γ V).funLeft c.Γ).IsIntertwiningMap
      (Representation.ofDistribMulAction ℝ c.Γ (c.perturbationForms I M))
      (equivariantExtension L) := by
  rw [equivariantExtension_def]
  exact Representation.isIntertwiningMap_funLeftLift _ L

end EquivariantExtension

end CurveChart

end SymplecticGeometry

end
