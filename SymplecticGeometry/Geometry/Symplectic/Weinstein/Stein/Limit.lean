/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.EventualValue
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Rescale
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.Induction
public import SymplecticGeometry.Topology.LocallyEventuallyConst
import SymplecticGeometry.Geometry.Manifold.ContMDiff.EventualValue
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.LieDeriv
import SymplecticGeometry.Geometry.Manifold.Morse.GradientLike
import SymplecticGeometry.Geometry.Symplectic.Manifold.TwoForm
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.Union
import SymplecticGeometry.Topology.Maps.Proper

/-!
# The limit of the induction over sublevels

A record `S : SymplecticGeometry.SteinInduction ω₀ X₀ f₀ b` holds Weinstein homotopies whose
later pieces fix, on the open set `G k`, what the end of piece `k` built there. Since the sets
`G k` increase and cover the manifold, the ends `(S.ω k 1, S.X k 1, S.f k 1)` and the almost
complex structures `S.J k` are eventually constant near each point, and this file takes their
limit, pointwise as an eventual value (`SymplecticGeometry.eventualValue`).

The limit triple has every property of a Weinstein structure but the completeness of its field,
since each of them is local. Its function is proper because, on the sublevel `{f ∞ ≤ c}` with
`c ≤ e k`, it is the end function of piece `k`: off `G k` every later piece stays above `e k`.
The limit field need not be complete. Rescaling the Liouville form by `exp ∘ f ∞` repairs this
and gives a Weinstein structure.

## Main declarations

* `SymplecticGeometry.SteinInduction.isLocallyEventuallyConst_ω`, `isLocallyEventuallyConst_X`,
  `isLocallyEventuallyConst_f` and `isLocallyEventuallyConst_J`: the ends of the pieces and the
  almost complex structures are eventually constant near each point, by
  `SymplecticGeometry.IsLocallyEventuallyConst.of_forall_apply_eq`.
* `SymplecticGeometry.SteinInduction.limitForm`, `SymplecticGeometry.SteinInduction.limitField`,
  `SymplecticGeometry.SteinInduction.limitFunction` and
  `SymplecticGeometry.SteinInduction.limitJ`: the limit form, field, function and almost complex
  structure, with `val_limitForm`, `coe_limitField`, `limitFunction_def` and `limitJ_def`.
* `SymplecticGeometry.SteinInduction.limitForm_apply_of_mem`, `limitField_apply_of_mem`,
  `limitFunction_apply_of_mem` and `limitJ_apply_of_mem`: on `G k`, the limits are the end of
  piece `k` and `J k`.
* `SymplecticGeometry.SteinInduction.preimage_Iic_limitFunction`: below `e k`, the sublevels of
  the limit function are those of the end of piece `k`.
* `SymplecticGeometry.SteinInduction.isSymplectic_limitForm`,
  `SymplecticGeometry.SteinInduction.isLiouvilleVectorField_limitField`,
  `SymplecticGeometry.SteinInduction.isProperMap_limitFunction`,
  `SymplecticGeometry.SteinInduction.bddBelow_range_limitFunction`,
  `SymplecticGeometry.SteinInduction.isGeneralizedMorse_limitFunction` and
  `SymplecticGeometry.SteinInduction.isGradientLike_limitField`: the properties of a Weinstein
  structure, completeness aside, of the limit triple.
* `SymplecticGeometry.SteinInduction.isWeinsteinStructure_rescale`: the limit triple rescaled by
  `exp ∘ f ∞` is a Weinstein structure.
* `SymplecticGeometry.SteinInduction.isSteinStructureOn_top`: `J ∞`, the limit form and field
  rescaled by `exp ∘ f ∞`, and `exp ∘ f ∞` are a Stein structure on the whole manifold, glued by
  `SymplecticGeometry.IsSteinStructureOn.iSup` from the rescaled Stein structures of the pieces
  (`SymplecticGeometry.IsSteinStructureOn.rescale_comp`).

The plan of the induction, by stages that are glued and whose limit is made complete by a
rescaling, follows the maintainer's addendum to the proposal on issue #14209 of this repository,
<https://github.com/FormalCommons/symplectic-geometry/issues/14209#issuecomment-7413654225>,
which reads the deduction of Theorem 13.9 of [CieliebakEliashberg2012] from the one-level step
for a point as the parameter space. The rescaling by `exp ∘ f` is that of Remark 11.16 of
[CieliebakEliashberg2012], through `SymplecticGeometry.IsWeinsteinStructure.of_rescale_exp_comp`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

open Set Filter TopologicalSpace TauCeti TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]

namespace SteinInduction

variable {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f₀ : M → ℝ}
  {b : ℕ → ℝ} (S : SteinInduction ω₀ X₀ f₀ b)

/-! ### Local eventual constancy -/

/-- The forms of the ends of the pieces are eventually constant near each point. -/
theorem isLocallyEventuallyConst_ω : IsLocallyEventuallyConst fun k ↦ (S.ω k 1).val :=
  .of_forall_apply_eq (fun k ↦ (S.G k).isOpen) S.exists_mem_G fun hkn _ hx ↦
    S.ω_apply_of_le hkn hx

/-- The fields of the ends of the pieces are eventually constant near each point. -/
theorem isLocallyEventuallyConst_X : IsLocallyEventuallyConst fun k ↦ ⇑(S.X k 1) :=
  .of_forall_apply_eq (fun k ↦ (S.G k).isOpen) S.exists_mem_G fun hkn _ hx ↦
    S.X_apply_of_le hkn hx

/-- The functions of the ends of the pieces are eventually constant near each point. -/
theorem isLocallyEventuallyConst_f : IsLocallyEventuallyConst fun k ↦ S.f k 1 :=
  .of_forall_apply_eq (fun k ↦ (S.G k).isOpen) S.exists_mem_G fun hkn _ hx ↦
    S.f_apply_of_le hkn hx

/-- The almost complex structures are eventually constant near each point. -/
theorem isLocallyEventuallyConst_J : SmoothAlmostComplexStructure.IsLocallyEventuallyConst S.J :=
  SmoothAlmostComplexStructure.isLocallyEventuallyConst_iff.2 <|
    .of_forall_apply_eq (f := fun k ↦ ⇑(S.J k).toEndomorphism) (fun k ↦ (S.G k).isOpen)
      S.exists_mem_G fun hkn _ hx ↦ S.J_apply_of_le hkn hx

/-! ### The limits -/

/-- The limit form: at each point, the form of the end of piece `k` for all large `k`. -/
noncomputable def limitForm : SmoothTwoForm 𝓘(ℝ, E) M :=
  ⟨eventualValue fun k ↦ (S.ω k 1).val, mem_smoothBundleForms.2 <|
    (isSmoothBundleForm_def _ _).2 <|
      S.isLocallyEventuallyConst_ω.contMDiff_totalSpaceMk_eventualValue fun k ↦
        (S.ω k 1).contMDiff⟩

/-- The rough form of the limit form is the eventual value of those of the ends of the pieces. -/
theorem val_limitForm : S.limitForm.val = eventualValue fun k ↦ (S.ω k 1).val :=
  (rfl)

/-- The limit field, a smooth section: at each point, the field of the end of piece `k` for all
large `k`. -/
noncomputable def limitField : Cₛ^(⊤ : ℕ∞)⟮𝓘(ℝ, E); E, TangentSpace 𝓘(ℝ, E) (M := M)⟯ :=
  ⟨eventualValue fun k ↦ ⇑(S.X k 1),
    S.isLocallyEventuallyConst_X.contMDiff_totalSpaceMk_eventualValue fun k ↦ (S.X k 1).contMDiff⟩

/-- The limit field is the eventual value of the fields of the ends of the pieces. -/
theorem coe_limitField : ⇑S.limitField = eventualValue fun k ↦ ⇑(S.X k 1) :=
  ContMDiffSection.coeFn_mk _ _

/-- The limit function: at each point, the function of the end of piece `k` for all large
`k`. -/
noncomputable def limitFunction : M → ℝ :=
  eventualValue fun k ↦ S.f k 1

/-- Unfolds `SymplecticGeometry.SteinInduction.limitFunction`. -/
theorem limitFunction_def : S.limitFunction = eventualValue fun k ↦ S.f k 1 :=
  (rfl)

/-- The limit almost complex structure: at each point, `J k` for all large `k`. -/
noncomputable def limitJ : SmoothAlmostComplexStructure 𝓘(ℝ, E) M :=
  SmoothAlmostComplexStructure.eventualValue S.J S.isLocallyEventuallyConst_J

/-- Unfolds `SymplecticGeometry.SteinInduction.limitJ`. -/
theorem limitJ_def :
    S.limitJ = SmoothAlmostComplexStructure.eventualValue S.J S.isLocallyEventuallyConst_J :=
  (rfl)

variable {S}

/-- On `G k`, the limit form is the form of the end of piece `k`. -/
theorem limitForm_apply_of_mem {k : ℕ} {x : M} (hx : x ∈ S.G k) :
    S.limitForm.val x = (S.ω k 1).val x := by
  rw [val_limitForm]
  exact eventualValue_eq_of_forall_ge (fun _ hn ↦ S.ω_apply_of_le hn hx) le_rfl

/-- On `G k`, the limit field is the field of the end of piece `k`. -/
theorem limitField_apply_of_mem {k : ℕ} {x : M} (hx : x ∈ S.G k) :
    S.limitField x = S.X k 1 x := by
  rw [coe_limitField]
  exact eventualValue_eq_of_forall_ge (fun _ hn ↦ S.X_apply_of_le hn hx) le_rfl

/-- On `G k`, the limit function is the function of the end of piece `k`. -/
theorem limitFunction_apply_of_mem {k : ℕ} {x : M} (hx : x ∈ S.G k) :
    S.limitFunction x = S.f k 1 x := by
  rw [limitFunction_def]
  exact eventualValue_eq_of_forall_ge (fun _ hn ↦ S.f_apply_of_le hn hx) le_rfl

/-- On `G k`, the limit almost complex structure is `J k`. -/
theorem limitJ_apply_of_mem {k : ℕ} {x : M} (hx : x ∈ S.G k) :
    S.limitJ.toEndomorphism x = (S.J k).toEndomorphism x := by
  rw [limitJ_def]
  exact SmoothAlmostComplexStructure.toEndomorphism_eventualValue_of_forall_ge _
    (fun _ hn ↦ S.J_apply_of_le hn hx) le_rfl

/-- Near a point of `G k`, the limit form is the form of the end of piece `k`. -/
theorem eventually_limitForm_apply_eq {k : ℕ} {x : M} (hx : x ∈ S.G k) :
    ∀ᶠ y in 𝓝 x, S.limitForm.val y = (S.ω k 1).val y :=
  Filter.mem_of_superset ((S.G k).isOpen.mem_nhds hx) fun _ ↦ limitForm_apply_of_mem

/-- Near a point of `G k`, the limit field is the field of the end of piece `k`. -/
theorem limitField_eventuallyEq {k : ℕ} {x : M} (hx : x ∈ S.G k) :
    ⇑S.limitField =ᶠ[𝓝 x] ⇑(S.X k 1) :=
  Filter.mem_of_superset ((S.G k).isOpen.mem_nhds hx) fun _ ↦ limitField_apply_of_mem

/-- Near a point of `G k`, the limit function is the function of the end of piece `k`. -/
theorem limitFunction_eventuallyEq {k : ℕ} {x : M} (hx : x ∈ S.G k) :
    S.limitFunction =ᶠ[𝓝 x] S.f k 1 :=
  Filter.mem_of_superset ((S.G k).isOpen.mem_nhds hx) fun _ ↦ limitFunction_apply_of_mem

/-- Off `G k`, the limit function is above `e k`. -/
theorem e_lt_limitFunction {k : ℕ} {x : M} (hx : x ∉ S.G k) : S.e k < S.limitFunction x := by
  obtain ⟨n, hn⟩ := S.exists_mem_G x
  have hkn : k < max (k + 1) n := lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_left _ _)
  rw [limitFunction_apply_of_mem (S.monotone_G (le_max_right (k + 1) n) hn)]
  exact S.e_lt_apply hkn 1 hx

/-- Below the level `e k`, the sublevels of the limit function are those of the end of piece
`k`. -/
theorem preimage_Iic_limitFunction {k : ℕ} {c : ℝ} (hc : c ≤ S.e k) :
    S.limitFunction ⁻¹' Iic c = S.f k 1 ⁻¹' Iic c := by
  ext x
  simp only [mem_preimage, mem_Iic]
  constructor
  · intro hx
    have hG : x ∈ S.G k := by_contra fun h ↦ (e_lt_limitFunction h).not_ge (hx.trans hc)
    rwa [← limitFunction_apply_of_mem hG]
  · intro hx
    rwa [limitFunction_apply_of_mem (S.preimage_Iic_e_subset k (hx.trans hc : S.f k 1 x ≤ _))]

/-! ### The properties of a Weinstein structure, completeness aside -/

/-- The limit function is smooth. -/
theorem contMDiff_limitFunction : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ S.limitFunction := by
  rw [limitFunction_def]
  exact S.isLocallyEventuallyConst_f.contMDiff_eventualValue fun k ↦
    (S.isWeinsteinStructure k 1).isGeneralizedMorse.contMDiff

/-- The limit function is bounded below. -/
theorem bddBelow_range_limitFunction : BddBelow (range S.limitFunction) := by
  obtain ⟨m, hm⟩ := (S.isWeinsteinStructure 0 1).bddBelow
  refine ⟨min m (S.e 0), ?_⟩
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ S.G 0
  · rw [limitFunction_apply_of_mem hx]
    exact (min_le_left _ _).trans (hm (mem_range_self x))
  · exact (min_le_right _ _).trans (e_lt_limitFunction hx).le

/-- The limit function is proper. -/
theorem isProperMap_limitFunction : IsProperMap S.limitFunction := by
  refine isProperMap_of_isCompact_preimage_Iic S.contMDiff_limitFunction.continuous fun c ↦ ?_
  obtain ⟨k, hk⟩ := (S.tendsto_e.eventually_ge_atTop c).exists
  rw [preimage_Iic_limitFunction hk]
  exact (S.isWeinsteinStructure k 1).isProperMap.isCompact_preimage_Iic
    (S.isWeinsteinStructure k 1).bddBelow c

/-- The limit function is a generalized Morse function. -/
theorem isGeneralizedMorse_limitFunction : IsGeneralizedMorse E S.limitFunction :=
  .of_forall_exists_eventuallyEq S.contMDiff_limitFunction fun x _ ↦ by
    obtain ⟨k, hk⟩ := S.exists_mem_G x
    exact ⟨S.f k 1, (S.isWeinsteinStructure k 1).isGeneralizedMorse, limitFunction_eventuallyEq hk⟩

/-- The limit form is symplectic. -/
theorem isSymplectic_limitForm : S.limitForm.IsSymplectic := by
  refine ⟨(SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero _).2 fun x ↦ ?_,
    SmoothTwoForm.isNondegenerate_def.2 fun x ↦ ?_⟩
  · obtain ⟨k, hk⟩ := S.exists_mem_G x
    rw [mextDeriv_congr_of_eventuallyEq (eventually_limitForm_apply_eq hk)]
    exact (SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero _).1
      (S.isWeinsteinStructure k 1).isSymplectic.isClosed x
  · obtain ⟨k, hk⟩ := S.exists_mem_G x
    have h : S.limitForm.bilinFormAt x = (S.ω k 1).bilinFormAt x := LinearMap.ext₂ fun v w ↦ by
      rw [SmoothForm.bilinFormAt_apply, SmoothForm.bilinFormAt_apply,
        SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply, limitForm_apply_of_mem hk]
    rw [h]
    exact SmoothTwoForm.isNondegenerate_def.1
      (S.isWeinsteinStructure k 1).isSymplectic.isNondegenerate x

/-- The limit field is a Liouville field of the limit form. -/
theorem isLiouvilleVectorField_limitField :
    IsLiouvilleVectorField S.limitForm.val S.limitField := by
  refine isLiouvilleVectorField_iff.2 (funext fun x ↦ ?_)
  obtain ⟨k, hk⟩ := S.exists_mem_G x
  rw [(limitField_eventuallyEq hk).mlieDerivForm_apply_eq,
    mlieDerivForm_congr_of_eventuallyEq _ (eventually_limitForm_apply_eq hk),
    isLiouvilleVectorField_iff.1 (S.isWeinsteinStructure k 1).isLiouvilleVectorField,
    limitForm_apply_of_mem hk]

/-- The limit field is gradient-like for the limit function. -/
theorem isGradientLike_limitField [T2Space M] :
    IsGradientLike S.limitFunction S.limitField := by
  have : SigmaCompactSpace M := S.isProperMap_limitFunction.sigmaCompactSpace
  refine isGradientLike_iff_forall_isGradientLikeAt.2 fun x ↦ ?_
  obtain ⟨k, hk⟩ := S.exists_mem_G x
  exact (((S.isWeinsteinStructure k 1).isGradientLike.isGradientLikeAt x).congr_of_eventuallyEq
    (limitFunction_eventuallyEq hk)).congr_field (limitField_eventuallyEq hk)

/-! ### The rescaled limit -/

/-- **The rescaled limit of the induction is a Weinstein structure.** For a smooth `h` equal to
`exp ∘ f ∞`, the limit form rescaled to `d(h ι_{X ∞} ω ∞)`, the limit field rescaled to
`(1 + d(f ∞)(X ∞))⁻¹ X ∞` and the limit function `f ∞` form a Weinstein structure. -/
theorem isWeinsteinStructure_rescale [T2Space M] {h : C^(⊤ : ℕ∞)⟮𝓘(ℝ, E), M; ℝ⟯}
    (hh : ⇑h = Real.exp ∘ S.limitFunction) :
    IsWeinsteinStructure (rescaledForm S.limitForm S.limitField h)
      (rescaledField S.limitField (Real.exp ∘ S.limitFunction)) S.limitFunction :=
  IsWeinsteinStructure.of_rescale_exp_comp S.isSymplectic_limitForm
    S.isLiouvilleVectorField_limitField S.isProperMap_limitFunction S.bddBelow_range_limitFunction
    S.isGeneralizedMorse_limitFunction S.isGradientLike_limitField hh

/-- **The rescaled limit of the induction is Stein on the whole manifold.** For a smooth `h` equal
to `exp ∘ f ∞`, the limit almost complex structure `J ∞`, the limit form and field rescaled by
`h`, and the function `exp ∘ f ∞` form a Stein structure on `⊤`. -/
theorem isSteinStructureOn_top {h : C^(⊤ : ℕ∞)⟮𝓘(ℝ, E), M; ℝ⟯}
    (hh : ⇑h = Real.exp ∘ S.limitFunction) :
    IsSteinStructureOn S.limitJ (rescaledForm S.limitForm S.limitField h)
      (rescaledField S.limitField (Real.exp ∘ S.limitFunction)) (Real.exp ∘ S.limitFunction) ⊤ := by
  rw [← S.iSup_G]
  refine IsSteinStructureOn.iSup fun k ↦ ?_
  -- On `G k`, rescale the Stein structure of the end of piece `k` by `κ = exp`, then pass to the
  -- limits, which agree with the end of piece `k` there.
  have hk := (S.isSteinStructureOn k).rescale_comp (κ := Real.exp) isOpen_univ (mapsTo_univ _ _)
    Real.contDiff_exp.contDiffOn (fun t _ ↦ by simpa using Real.exp_pos t)
    (fun t _ ↦ by simpa [iteratedDeriv_eq_iterate] using (Real.exp_pos t).le) (h := h)
    fun x hx ↦ by rw [Real.deriv_exp, hh, Function.comp_apply, limitFunction_apply_of_mem hx]
  refine hk.congr (fun x hx ↦ limitJ_apply_of_mem hx)
    (fun x hx ↦ rescaledForm_apply_eq_of_eventuallyEq (eventually_limitForm_apply_eq hx)
      (limitField_eventuallyEq hx) .rfl) (fun x hx ↦ ?_) fun x hx ↦ ?_
  · rw [← hh, rescaledField_apply, rescaledField_apply, limitField_apply_of_mem hx]
  · rw [Function.comp_apply, Function.comp_apply, limitFunction_apply_of_mem hx]

end SteinInduction

end SymplecticGeometry

end
