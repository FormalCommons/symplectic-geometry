/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.Connection
public import SymplecticGeometry.Geometry.Diffeomorphism.Diffeotopy.Real
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Stabilizer
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.StructureGroup
import SymplecticGeometry.Geometry.Diffeomorphism.Diffeotopy.OfContMDiff
import SymplecticGeometry.Geometry.Diffeomorphism.SmoothFamily
import TauCeti.Algebra.Order.ToIntervalMod
import TauCeti.Geometry.Manifold.Diffeomorph.Family
import TauCeti.Geometry.Manifold.MFDeriv.Slice

/-!
# Symplectic trivializations along loops

Let `proj : M → B` carry an atlas `A` with model fibre `F` and a two-form `σ` on `F`. A
*symplectic trivialization along* a curve `γ : ℝ → B` is a smooth map `Φ : ℝ × F → M`,
`1`-periodic in time, with `Φ (t, v)` over `γ t`, such that each slice `v ↦ Φ (t, v)`, read in a
chart of `A` at `γ t`, is a diffeomorphism of `F` preserving `σ`. For a `1`-periodic loop `γ`
this trivializes the pull-back of the fibration to the circle, compatibly with `σ`.

For an Ehresmann connection `D`, the transport along `γ` from time `0` to time `t`, read in such
a trivialization, `v ↦ Φ_t⁻¹ (P_{0 → t} (Φ (0, v)))`, is a diffeotopy of `F`
(`TauCeti.MapFiber.Atlas.IsSymplecticTrivializationAlong.transportDiffeotopy`). Its slices are
the inverses of the maps `w ↦ Φ_0⁻¹ (P_{t → 0} (Φ (t, w)))`
(`TauCeti.MapFiber.Atlas.IsSymplecticTrivializationAlong.transportBack`), which are jointly smooth
in `(t, w)` because transport depends smoothly on its starting time; so it is the inverse
(Tau Ceti's `TauCeti.Diffeotopy.symm`) of the diffeotopy that these maps form. For a
symplectic connection its slices preserve `σ`, and for a trivialization that starts at a chart
`e₀` its final map is the holonomy of `γ` read in `e₀`. So the holonomy of a symplectic connection
along a loop with a symplectic trivialization lies in the isotopy stabilizer of `σ`.

## Main definitions

* `TauCeti.MapFiber.Atlas.IsSymplecticTrivializationAlong A IM σ γ Φ`: `Φ` is a symplectic
  trivialization along `γ`.
* `TauCeti.MapFiber.Atlas.IsSymplecticTrivializationAlong.diffeomorph`: the slice of `Φ` at time
  `t` read in a chart of `A`, as a diffeomorphism of `F`.
* `TauCeti.MapFiber.Atlas.IsSymplecticTrivializationAlong.diffeomorphIn`: the slice of `Φ` at
  time `t` read in a trivialization `e` of `proj` whose coordinate changes with the charts of `A`
  preserve `σ`, as a diffeomorphism of `F`; when the coordinate changes of `A` preserve `σ`,
  for a chart of `A` it is `diffeomorph` (`diffeomorphIn_trivAt`).
* `TauCeti.MapFiber.Atlas.HasSymplecticTrivializationsAlongLoops A IB IM σ`: every smooth
  `1`-periodic loop of `B` has a symplectic trivialization along it.
* `TauCeti.MapFiber.Atlas.IsSymplecticTrivializationAlong.transportBack`: transport along `γ`
  from time `t` back to time `0`, read in `Φ`, as a diffeomorphism of `F`.
* `TauCeti.MapFiber.Atlas.IsSymplecticTrivializationAlong.transportDiffeotopy`: transport along
  `γ`, read in `Φ`, as a diffeotopy of `F`.

## Main results

* `IsSymplecticTrivializationAlong.mpullback_slice_eq`: for a form `τ` on `M` that restricts to
  `σ` along a smooth atlas, the pull-back of `τ` along each slice `v ↦ Φ (t, v)` is `σ`.
* `IsSymplecticTrivializationAlong.normalize`, `IsSymplecticTrivializationAlong.comp_add_const`,
  `IsSymplecticTrivializationAlong.of_eqOn_Ico`: a trivialization can be made to start at a given
  chart, shifted in time, and only depends on a periodic loop through its values on `[0, 1)`.
* `isSymplecticTrivializationAlong_of_trivialization`: a smooth `1`-periodic loop in the base
  set of a smooth trivialization `Φ` whose coordinate changes with the charts of the atlas
  preserve `σ` (a symplectic trivialization over its base set) is trivialized by `Φ`;
  `HasStructureGroup.isSymplecticTrivializationAlong_trivAt`: for a smooth atlas whose
  coordinate changes preserve `σ`, a loop inside one base set is trivialized by that chart;
  `isSymplecticTrivializationAlong_of_trivialization_subtypeVal`: the same for a loop with values
  in an open set `U` contained in the base set of `Φ`, read as a loop of the base;
  `IsSymplecticTrivializationAlong.coe_diffeomorph_eq_coordChange`: read in another chart, the
  slices of such a trivialization are coordinate changes.
* `HasStructureGroup.exists_family_coordChange`: along a smooth curve inside one base set of a
  smooth atlas with structure group `G`, the coordinate changes into another chart are a family
  in `G`, jointly smooth on the open set of times where they are defined.
* `IsSymplecticTrivializationAlong.diffeomorphIn_mem`,
  `IsSymplecticTrivializationAlong.contMDiffOn_diffeomorphIn`,
  `IsSymplecticTrivializationAlong.contMDiffOn_inv_diffeomorphIn`: the readings in `e` preserve
  `σ`, and they and their inverses are jointly smooth on the open set of times `t` with
  `γ t ∈ e.baseSet`.
* `IsSymplecticTrivializationAlong.diffeomorphIn_mul_inv_mem_isotopyStabilizer`: if `γ` maps the
  interval between `s` and `t` into the base set of `e`, the reading at `t` times the inverse of
  the reading at `s` lies in the isotopy stabilizer of `σ`.
* `IsSymplecticTrivializationAlong.diffeomorphIn_eq_mul_diffeomorphIn`,
  `IsSymplecticTrivializationAlong.diffeomorphIn_add_one`: the readings in two trivializations
  differ by their coordinate change, and the readings are `1`-periodic in time.
* `ContMDiff.contMDiff_periodic_range_subset_comp_add_mul`: a segment of a curve inside a set,
  run forth and back by `t ↦ γ (a + (c - a) * h t)`, is a loop inside that set; by
  `TauCeti.IsEhresmannConnection.parallelTransportIn_comp_add_mul_half`, transport along it up
  to time `1 / 2` is transport along the segment.
* `IsSymplecticTrivializationAlong.apply_transportBack_symm`,
  `IsSymplecticTrivializationAlong.apply_transportDiffeotopy`: the inverses of the transports
  back, and so the transport diffeotopy, move `Φ (0, v)` along the horizontal lift of `γ`.
* `IsSymplecticTrivializationAlong.mfderiv_one_velocity_transportDiffeotopy_mem`: the derivative
  of `Φ` at `(t, v)` sends `(1, X_t v)` into `D`, where `X_t` is the velocity of the transport
  diffeotopy.
* `IsSymplecticTrivializationAlong.timeSlice_transportDiffeotopy_of_eq_trivAt_symm`: for a chart
  trivialization, the slices of the transport diffeotopy are transport read in that chart.
* `IsSymplecticTrivializationAlong.timeSlice_transportDiffeotopy_mem_diffeomorphStabilizer`: for
  a symplectic connection, its slices preserve `σ`.
* `IsSymplecticTrivializationAlong.final_transportDiffeotopy`: for a trivialization starting at
  a chart `e₀`, it ends at the holonomy read in `e₀`.
* `IsSymplecticTrivializationAlong.parallelTransportInDiffeomorph_mem_isotopyStabilizer`: the
  holonomy of a symplectic connection along a loop with a symplectic trivialization lies in the
  isotopy stabilizer of `σ`.
* `TauCeti.IsEhresmannConnection.IsSymplectic.parallelTransportInDiffeomorph_mem_isotopyStabilizer`:
  if every smooth loop has a symplectic trivialization along it, the holonomy of a symplectic
  connection lies in the isotopy stabilizer of `σ`.

## Implementation notes

`mfderiv_one_velocity_transportDiffeotopy_mem` reads the velocity off the curve
`u ↦ (hΦ.transportBack … u).symm y`, which is defined for every real `u`, by
`TauCeti.Diffeotopy.velocity_apply_eq_mfderiv`. So the ends of `[0, 1]` need no separate
argument. This follows the proof of
`TauCeti.IsEhresmannConnection.mfderiv_transportedCylinder_one_apply`. Its image under `Φ` is a
transport curve (`apply_transportBack_symm`), which is horizontal, and the chain rule gives the
claim.

`contMDiffOn_inv_diffeomorphIn` applies the library's
`Diffeomorph.contMDiffOn_inv_apply_of_isOpen` to the readings, over the open set of times at
which `γ` lies in the base set of `e`. `diffeomorphIn_mul_inv_mem_isotopyStabilizer` applies the
library's `TauCeti.SmoothForm.mul_inv_mem_isotopyStabilizer_of_contMDiffOn` to the readings.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.5.
-/

public noncomputable section

open Set Function
open scoped Manifold ContDiff

/-- **Segments as loops.** Let `γ` be a `C^n` curve that maps `[[a, c]]` into a set `s`, and `h`
a `C^n` `1`-periodic function with values in `[0, 1]`. Then the loop `t ↦ γ (a + (c - a) * h t)`
is `C^n` and `1`-periodic, and its range lies in `s`. Transport along it from `0` to `1 / 2` is
transport along `γ` from `a` to `c` when `h 0 = 0` and `h (1 / 2) = 1`
(`TauCeti.IsEhresmannConnection.parallelTransportIn_comp_add_mul_half`). -/
theorem ContMDiff.contMDiff_periodic_range_subset_comp_add_mul {EB : Type*}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
    {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    {n : ℕ∞ω} {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB n γ) {h : ℝ → ℝ} (hh : ContDiff ℝ n h)
    (hhp : Periodic h 1) (hh01 : ∀ t, h t ∈ Icc (0 : ℝ) 1) {a c : ℝ} {s : Set B}
    (hγs : γ '' uIcc a c ⊆ s) :
    ContMDiff 𝓘(ℝ, ℝ) IB n (fun t ↦ γ (a + (c - a) * h t)) ∧
      Periodic (fun t ↦ γ (a + (c - a) * h t)) 1 ∧ range (fun t ↦ γ (a + (c - a) * h t)) ⊆ s := by
  refine ⟨hγ.comp (contMDiff_iff_contDiff.2 (contDiff_const.add (contDiff_const.mul hh))),
    fun t ↦ by simp only [hhp t], ?_⟩
  rintro _ ⟨t, rfl⟩
  refine hγs (mem_image_of_mem γ ?_)
  obtain ⟨h0, h1⟩ := hh01 t
  rcases le_total a c with hac | hac
  · exact mem_uIcc_of_le (by nlinarith) (by nlinarith)
  · exact mem_uIcc_of_ge (by nlinarith) (by nlinarith)

namespace TauCeti

namespace MapFiber.Atlas

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  {proj : M → B} (A : Atlas F proj)

variable (IM) in
/-- A *symplectic trivialization along* a curve `γ : ℝ → B`, for an atlas `A` of `proj` and a
two-form `σ` on its model fibre, is a smooth map `Φ : ℝ × F → M`, `1`-periodic in time, with
`Φ (t, v)` in the fibre over `γ t`, whose slice `v ↦ Φ (t, v)`, read in any chart of `A` whose
base set contains `γ t`, is a diffeomorphism of `F` preserving `σ`. -/
structure IsSymplecticTrivializationAlong (σ : SmoothTwoForm IF F) (γ : ℝ → B)
    (Φ : ℝ × F → M) : Prop where
  /-- The trivialization is smooth. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod IF) IM ∞ Φ
  /-- The trivialization is `1`-periodic in time. -/
  periodic : ∀ t v, Φ (t + 1, v) = Φ (t, v)
  /-- The trivialization lies over `γ`. -/
  proj_apply : ∀ t v, proj (Φ (t, v)) = γ t
  /-- Each slice, read in a chart of the atlas, is a diffeomorphism preserving `σ`. -/
  mem_diffeomorphStabilizer : ∀ t b, γ t ∈ (A.trivAt b).baseSet →
    ∃ φ ∈ SmoothForm.diffeomorphStabilizer σ, ∀ v, ((A.trivAt b) (Φ (t, v))).2 = φ v

variable (IB IM) in
/-- An atlas `A` of `proj` *has symplectic trivializations along loops*, for a two-form `σ` on its
model fibre, when every smooth `1`-periodic loop of `B` has a symplectic trivialization along
it. -/
def HasSymplecticTrivializationsAlongLoops (σ : SmoothTwoForm IF F) : Prop :=
  ∀ γ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ → Periodic γ 1 →
    ∃ Φ : ℝ × F → M, A.IsSymplecticTrivializationAlong IM σ γ Φ

theorem hasSymplecticTrivializationsAlongLoops_def (σ : SmoothTwoForm IF F) :
    A.HasSymplecticTrivializationsAlongLoops IB IM σ ↔
      ∀ γ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ → Periodic γ 1 →
        ∃ Φ : ℝ × F → M, A.IsSymplecticTrivializationAlong IM σ γ Φ :=
  Iff.rfl

namespace IsSymplecticTrivializationAlong

variable {A} {σ : SmoothTwoForm IF F} {γ : ℝ → B} {Φ : ℝ × F → M}
  (hΦ : A.IsSymplecticTrivializationAlong IM σ γ Φ)
include hΦ

/-- The point `Φ (t, v)` lies in the source of a chart of `A` whose base set contains `γ t`. -/
theorem mem_source {t : ℝ} {b : B} (hb : γ t ∈ (A.trivAt b).baseSet) (v : F) :
    Φ (t, v) ∈ (A.trivAt b).source :=
  (A.trivAt b).mem_source.2 (hΦ.proj_apply t v ▸ hb)

/-- The slice of a symplectic trivialization `Φ` at time `t`, read in a chart `A.trivAt b` whose
base set contains `γ t`, as a diffeomorphism of the model fibre: `v ↦ (A.trivAt b (Φ (t, v))).2`
(`coe_diffeomorph`). -/
def diffeomorph (t : ℝ) (b : B) (hb : γ t ∈ (A.trivAt b).baseSet) : F ≃ₘ⟮IF, IF⟯ F :=
  (hΦ.mem_diffeomorphStabilizer t b hb).choose

/-- The slice `hΦ.diffeomorph t b hb` is the slice of `Φ` at time `t` read in `A.trivAt b`. -/
theorem coe_diffeomorph (t : ℝ) (b : B) (hb : γ t ∈ (A.trivAt b).baseSet) :
    ⇑(hΦ.diffeomorph t b hb) = fun v ↦ ((A.trivAt b) (Φ (t, v))).2 :=
  funext fun v ↦ ((hΦ.mem_diffeomorphStabilizer t b hb).choose_spec.2 v).symm

/-- The slice `hΦ.diffeomorph t b hb` sends `v` to the coordinate of `Φ (t, v)` in `A.trivAt b`. -/
@[simp]
theorem diffeomorph_apply (t : ℝ) (b : B) (hb : γ t ∈ (A.trivAt b).baseSet) (v : F) :
    hΦ.diffeomorph t b hb v = ((A.trivAt b) (Φ (t, v))).2 := by
  rw [hΦ.coe_diffeomorph]

/-- The slices of a symplectic trivialization preserve `σ`. -/
theorem diffeomorph_mem (t : ℝ) (b : B) (hb : γ t ∈ (A.trivAt b).baseSet) :
    hΦ.diffeomorph t b hb ∈ SmoothForm.diffeomorphStabilizer σ :=
  (hΦ.mem_diffeomorphStabilizer t b hb).choose_spec.1

/-- The point with coordinates `(γ t, hΦ.diffeomorph t b hb v)` in `A.trivAt b` is `Φ (t, v)`. -/
theorem symm_apply_diffeomorph (t : ℝ) (b : B) (hb : γ t ∈ (A.trivAt b).baseSet) (v : F) :
    (A.trivAt b).toOpenPartialHomeomorph.symm (γ t, hΦ.diffeomorph t b hb v) = Φ (t, v) := by
  rw [hΦ.coe_diffeomorph, ← hΦ.proj_apply t v]
  exact (A.trivAt b).symm_apply_mk_proj (hΦ.mem_source hb v)

/-- The slice of `Φ` at time `t` is the fibre inclusion of a chart `A.trivAt b` at `γ t` after
the slice `hΦ.diffeomorph t b hb` read in that chart. -/
theorem fiberInclusionMap_comp_diffeomorph (t : ℝ) (b : B) (hb : γ t ∈ (A.trivAt b).baseSet) :
    (A.trivAt b).fiberInclusionMap hb ∘ hΦ.diffeomorph t b hb = fun v ↦ Φ (t, v) :=
  funext fun v ↦ by
    rw [comp_apply, Bundle.Trivialization.fiberInclusionMap_apply, hΦ.symm_apply_diffeomorph]

/-- The slices of a symplectic trivialization are injective. -/
theorem injective_slice (t : ℝ) : Injective fun v ↦ Φ (t, v) := fun v w h ↦ by
  have hb := A.mem_baseSet_trivAt (γ t)
  have h' : hΦ.diffeomorph t (γ t) hb v = hΦ.diffeomorph t (γ t) hb w := by
    rw [hΦ.coe_diffeomorph]
    exact congrArg (fun y ↦ ((A.trivAt (γ t)) y).2) h
  exact (hΦ.diffeomorph t (γ t) hb).injective h'

/-- The slices `v ↦ Φ (t, v)` of a symplectic trivialization are smooth. -/
theorem contMDiff_slice (t : ℝ) : ContMDiff IF IM ∞ fun v ↦ Φ (t, v) :=
  hΦ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

/-- The derivatives of a slice `v ↦ Φ (t, v)` are vertical: the slice lies in the fibre over
`γ t`, so the derivative of `proj` kills them. -/
theorem mfderiv_proj_mfderiv_slice (t : ℝ) (v : F) (w : TangentSpace IF v) :
    mfderiv IM IB proj (Φ (t, v)) (mfderiv IF IM (fun u ↦ Φ (t, u)) v w) = 0 :=
  mfderiv_mfderiv_apply_eq_zero_of_comp_eventuallyEq_const
    (.of_forall fun u ↦ hΦ.proj_apply t u) w

/-- The curve `γ` is the projection of the curve `t ↦ Φ (t, v)`, for every `v`. -/
theorem eq_proj_comp (v : F) : γ = proj ∘ fun t ↦ Φ (t, v) :=
  funext fun t ↦ (hΦ.proj_apply t v).symm

/-- If `proj` is smooth and the model fibre is nonempty, the curve `γ` under a symplectic
trivialization is smooth, as the projection of a curve `t ↦ Φ (t, v)` (`eq_proj_comp`). -/
theorem contMDiff_curve [Nonempty F] (hproj : ContMDiff IM IB ∞ proj) :
    ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ := by
  rw [hΦ.eq_proj_comp (Classical.arbitrary F)]
  exact hproj.comp (hΦ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))

/-- **The slices pull back a restricting form to `σ`.** If a two-form `τ` on `M` restricts to
`σ` along a smooth atlas `A`, then its pull-back along each slice `v ↦ Φ (t, v)` of a symplectic
trivialization is `σ`: the slice is the fibre inclusion of the chart at `γ t` composed with a
diffeomorphism preserving `σ`. -/
theorem mpullback_slice_eq [IsManifold IM ∞ M] (hA : A.IsContMDiff ∞ IB IF IM)
    {τ : SmoothTwoForm IM M} (hτ : A.RestrictsTo σ τ) (t : ℝ) :
    TauCeti.mpullback IF IM (fun v ↦ Φ (t, v)) τ.val = σ.val := by
  have hb := A.mem_baseSet_trivAt (γ t)
  rw [← hΦ.fiberInclusionMap_comp_diffeomorph t (γ t) hb,
    TauCeti.mpullback_comp ((hΦ.diffeomorph t (γ t) hb).mdifferentiable (by simp))
    ((A.trivAt (γ t)).mdifferentiable_fiberInclusionMap (hA.mdifferentiable_trivAt (by simp) _)
      hb), restrictsTo_iff.1 hτ _ _ hb]
  exact funext
    (SmoothForm.mem_diffeomorphStabilizer_iff_forall.1 (hΦ.diffeomorph_mem t (γ t) hb))

/-- Composing a symplectic trivialization in the fibre with a diffeomorphism preserving `σ`
gives a symplectic trivialization. -/
theorem comp_diffeomorph {g : F ≃ₘ⟮IF, IF⟯ F} (hg : g ∈ SmoothForm.diffeomorphStabilizer σ) :
    A.IsSymplecticTrivializationAlong IM σ γ fun p ↦ Φ (p.1, g p.2) where
  contMDiff := hΦ.contMDiff.comp (contMDiff_fst.prodMk (g.contMDiff.comp contMDiff_snd))
  periodic t v := hΦ.periodic t (g v)
  proj_apply t v := hΦ.proj_apply t (g v)
  mem_diffeomorphStabilizer t b hb :=
    ⟨hΦ.diffeomorph t b hb * g, mul_mem (hΦ.diffeomorph_mem t b hb) hg, fun v ↦ by
      rw [Diffeomorph.coe_mul, comp_apply, hΦ.coe_diffeomorph]⟩

/-- **Normalization.** Composing a symplectic trivialization in the fibre with the inverse of its
slice at time `0` read in `A.trivAt b₀` gives a symplectic trivialization that starts at that
chart (`normalize_apply_zero`). -/
theorem normalize (b₀ : B) (hb₀ : γ 0 ∈ (A.trivAt b₀).baseSet) :
    A.IsSymplecticTrivializationAlong IM σ γ
      fun p ↦ Φ (p.1, (hΦ.diffeomorph 0 b₀ hb₀).symm p.2) := by
  have h := hΦ.comp_diffeomorph (inv_mem (hΦ.diffeomorph_mem 0 b₀ hb₀))
  rwa [Diffeomorph.inv_def] at h

/-- The normalized trivialization starts at the chart `A.trivAt b₀`: at time `0` it sends `v` to
the point with coordinates `(γ 0, v)`. -/
theorem normalize_apply_zero (b₀ : B) (hb₀ : γ 0 ∈ (A.trivAt b₀).baseSet) (v : F) :
    Φ (0, (hΦ.diffeomorph 0 b₀ hb₀).symm v) =
      (A.trivAt b₀).toOpenPartialHomeomorph.symm (γ 0, v) := by
  rw [← hΦ.symm_apply_diffeomorph 0 b₀ hb₀, Diffeomorph.apply_symm_apply]

/-- If `Φ` starts at the chart `A.trivAt b₀`, then its slice at time `0` read in that chart is
the identity. -/
theorem diffeomorph_zero_eq_one {b₀ : B} (hb₀ : γ 0 ∈ (A.trivAt b₀).baseSet)
    (h₀ : ∀ v, Φ (0, v) = (A.trivAt b₀).toOpenPartialHomeomorph.symm (γ 0, v)) :
    hΦ.diffeomorph 0 b₀ hb₀ = 1 :=
  Diffeomorph.ext fun v ↦ by
    rw [diffeomorph_apply, h₀, (A.trivAt b₀).apply_symm_apply' hb₀, Diffeomorph.one_apply]

/-- Every symplectic trivialization along `γ` can be normalized to start at a chart `A.trivAt b₀`
whose base set contains `γ 0`. -/
theorem exists_apply_zero_eq (b₀ : B) (hb₀ : γ 0 ∈ (A.trivAt b₀).baseSet) :
    ∃ Ψ : ℝ × F → M, A.IsSymplecticTrivializationAlong IM σ γ Ψ ∧
      ∀ v, Ψ (0, v) = (A.trivAt b₀).toOpenPartialHomeomorph.symm (γ 0, v) :=
  ⟨_, hΦ.normalize b₀ hb₀, hΦ.normalize_apply_zero b₀ hb₀⟩

/-- **Time shift.** A symplectic trivialization along `γ`, shifted in time by `c`, is one along
`t ↦ γ (t + c)`. -/
theorem comp_add_const (c : ℝ) :
    A.IsSymplecticTrivializationAlong IM σ (fun t ↦ γ (t + c)) fun p ↦ Φ (p.1 + c, p.2) where
  contMDiff := hΦ.contMDiff.comp
    ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd)
  periodic t v := by simpa only [add_right_comm] using hΦ.periodic (t + c) v
  proj_apply t v := hΦ.proj_apply (t + c) v
  mem_diffeomorphStabilizer t b hb := hΦ.mem_diffeomorphStabilizer (t + c) b hb

/-- A symplectic trivialization along a `1`-periodic loop `γ` is one along every `1`-periodic
loop that agrees with `γ` on `[0, 1)`. -/
theorem of_eqOn_Ico {γ' : ℝ → B} (hγ : Periodic γ 1) (hγ' : Periodic γ' 1)
    (h : EqOn γ γ' (Ico 0 1)) : A.IsSymplecticTrivializationAlong IM σ γ' Φ :=
  hγ.eq_of_eqOn_Ico hγ' one_pos 0 (by simpa using h) ▸ hΦ

/-- **The slices of a chart trivialization are coordinate changes.** If `Φ (t, v)` is the point
with coordinates `(γ t, v)` in the chart `A.trivAt b`, then the slice of `Φ` at time `t`, read in a
chart `A.trivAt b'` whose base set contains `γ t`, is the coordinate change from `A.trivAt b` to
`A.trivAt b'` over `γ t`. -/
theorem coe_diffeomorph_eq_coordChange {b : B}
    (hΦb : ∀ p, Φ p = (A.trivAt b).toOpenPartialHomeomorph.symm (γ p.1, p.2)) (t : ℝ) (b' : B)
    (hb' : γ t ∈ (A.trivAt b').baseSet) :
    ⇑(hΦ.diffeomorph t b' hb') = (A.trivAt b).coordChange (A.trivAt b') (γ t) := by
  funext v
  rw [hΦ.diffeomorph_apply, hΦb, Bundle.Trivialization.coordChange]

/-- The slice of a chart trivialization of `A.trivAt b` at time `t`, read in the same chart, is
the identity. -/
theorem diffeomorph_eq_one {b : B}
    (hΦb : ∀ p, Φ p = (A.trivAt b).toOpenPartialHomeomorph.symm (γ p.1, p.2)) (t : ℝ)
    (hb : γ t ∈ (A.trivAt b).baseSet) : hΦ.diffeomorph t b hb = 1 :=
  DFunLike.ext _ _ fun v ↦ by
    rw [hΦ.coe_diffeomorph_eq_coordChange hΦb, Bundle.Trivialization.coordChange_same_apply _ hb,
      Diffeomorph.one_apply]

end IsSymplecticTrivializationAlong

variable {A} in
/-- **Loops in the base set of a symplectic trivialization.** Let `Φ` be a trivialization of
`proj`, smooth with a smooth inverse, whose coordinate changes with the charts of the atlas `A`
preserve `σ` (a symplectic trivialization over its base set). Then every smooth `1`-periodic loop
`γ` whose range lies in the base set of `Φ` has the symplectic trivialization
`(t, v) ↦ Φ⁻¹ (γ t, v)` along it. The trivialization `Φ` is a hypothesis: this does not say
that one exists. -/
theorem isSymplecticTrivializationAlong_of_trivialization {σ : SmoothTwoForm IF F}
    {Φ : Bundle.Trivialization F proj}
    (hΦ : Φ.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ))
    {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) (hγp : Periodic γ 1)
    (hγΦ : range γ ⊆ Φ.baseSet) :
    A.IsSymplecticTrivializationAlong IM σ γ
      fun p ↦ Φ.toOpenPartialHomeomorph.symm (γ p.1, p.2) where
  contMDiff := Φ.contMDiff_symm_comp_prodMap hΦ.isContMDiff.contMDiffOn_symm hγ hγΦ
  periodic t v := by rw [hγp t]
  proj_apply t v := Φ.proj_symm_apply' (hγΦ (mem_range_self t))
  mem_diffeomorphStabilizer t b hb := by
    obtain ⟨φ, hφ, hφe⟩ :=
      Bundle.Trivialization.coordChangeMem_iff.1 hΦ.coordChangeMem b (γ t)
        (hγΦ (mem_range_self t)) hb
    exact ⟨φ, hφ, fun v ↦ by rw [hφe, Bundle.Trivialization.coordChange]⟩

/-- **Chart trivializations.** Let `A` be a smooth atlas whose coordinate changes preserve `σ`,
and `γ` a smooth `1`-periodic loop whose range lies in the base set of a chart `A.trivAt b`. Then
the map sending `(t, v)` to the point with coordinates `(γ t, v)` in that chart is a symplectic
trivialization along `γ`. Its slices, read in other charts, are coordinate changes
(`IsSymplecticTrivializationAlong.coe_diffeomorph_eq_coordChange`). -/
theorem HasStructureGroup.isSymplecticTrivializationAlong_trivAt {σ : SmoothTwoForm IF F}
    (hS : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ))
    (hA : A.IsContMDiff ∞ IB IF IM) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ)
    (hγp : Periodic γ 1) {b : B} (hγb : range γ ⊆ (A.trivAt b).baseSet) :
    A.IsSymplecticTrivializationAlong IM σ γ
      fun p ↦ (A.trivAt b).toOpenPartialHomeomorph.symm (γ p.1, p.2) :=
  isSymplecticTrivializationAlong_of_trivialization (hA.isContMDiffCoordChangeMem_trivAt hS b) hγ
    hγp hγb

variable {A} in
/-- **Loops in an open set inside the base set of a symplectic trivialization.** Let `Φ` be a
symplectic trivialization over its base set and `U` an open set contained in the base set. Then
every smooth `1`-periodic loop `γ` in `U` has the symplectic trivialization
`(t, v) ↦ Φ⁻¹ (γ t, v)` along it, as a loop of the base. -/
theorem isSymplecticTrivializationAlong_of_trivialization_subtypeVal {σ : SmoothTwoForm IF F}
    {Φ : Bundle.Trivialization F proj}
    (hΦ : Φ.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ))
    {U : TopologicalSpace.Opens B} (hU : (U : Set B) ⊆ Φ.baseSet) {γ : ℝ → U}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) (hγp : Periodic γ 1) :
    A.IsSymplecticTrivializationAlong IM σ (Subtype.val ∘ γ)
      fun p ↦ Φ.toOpenPartialHomeomorph.symm ((Subtype.val ∘ γ) p.1, p.2) :=
  isSymplecticTrivializationAlong_of_trivialization hΦ (contMDiff_subtypeVal.comp hγ)
    (hγp.comp _) (range_subset_iff.2 fun t ↦ hU (γ t).property)

variable {A} in
omit [IsManifold IF ∞ F] in
/-- **Coordinate changes along a curve as a family in the structure group.** Let `A` be a smooth
atlas with structure group `G`, and `γ` a smooth curve inside the base set of a chart
`A.trivAt b`. For another chart `A.trivAt b'`, there is a family `ψ s` of diffeomorphisms of
`F`, which at each time `s` with `γ s` in the base set of `A.trivAt b'` lies in `G` and is the
coordinate change from `A.trivAt b` to `A.trivAt b'` over `γ s`, and which is jointly smooth on
the open set of such times. -/
theorem HasStructureGroup.exists_family_coordChange {G : Subgroup (F ≃ₘ⟮IF, IF⟯ F)}
    (hG : A.HasStructureGroup G) (hA : A.IsContMDiff ∞ IB IF IM) {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) {b : B} (hγb : range γ ⊆ (A.trivAt b).baseSet) (b' : B) :
    ∃ ψ : ℝ → F ≃ₘ⟮IF, IF⟯ F,
      (∀ s, γ s ∈ (A.trivAt b').baseSet →
        ψ s ∈ G ∧ ⇑(ψ s) = (A.trivAt b).coordChange (A.trivAt b') (γ s)) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod IF) IF ∞ (fun p : ℝ × F ↦ ψ p.1 p.2)
        ((γ ⁻¹' (A.trivAt b').baseSet) ×ˢ univ) := by
  obtain ⟨g, hg, hgs, -⟩ :=
    (hA.isContMDiffCoordChangeMem_trivAt hG b).exists_coe_eq_coordChange_contMDiffOn
      (hA.isContMDiffCoordChangeMem_trivAt hG b')
  refine ⟨fun s ↦ g (γ s),
    fun s hs ↦ ⟨(g (γ s)).property, (hg _ ⟨hγb (mem_range_self s), hs⟩).1⟩, ?_⟩
  exact hgs.comp ((hγ.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
    fun q hq ↦ ⟨⟨hγb (mem_range_self _), hq.1⟩, mem_univ _⟩

namespace IsSymplecticTrivializationAlong

/-! ### Readings in a symplectic trivialization over an open set -/

variable {A} {σ : SmoothTwoForm IF F} {γ : ℝ → B} {Φ : ℝ × F → M}
  (hΦ : A.IsSymplecticTrivializationAlong IM σ γ Φ) {e : Bundle.Trivialization F proj}
include hΦ

/-- Read in a trivialization `e` whose coordinate changes with the charts of `A` preserve `σ`,
the slice of `Φ` at a time `t` with `γ t` in the base set of `e` is a diffeomorphism of `F`
preserving `σ`. -/
theorem exists_mem_diffeomorphStabilizer_apply_snd
    (he : e.CoordChangeMem A (SmoothForm.diffeomorphStabilizer σ)) {t : ℝ}
    (ht : γ t ∈ e.baseSet) :
    ∃ φ ∈ SmoothForm.diffeomorphStabilizer σ, ∀ v, (e (Φ (t, v))).2 = φ v := by
  have hb := A.mem_baseSet_trivAt (γ t)
  obtain ⟨ψ, hψ, hψe⟩ := he.exists_mem_coe_eq_coordChange_trivAt (γ t) hb ht
  refine ⟨ψ * hΦ.diffeomorph t (γ t) hb, mul_mem hψ (hΦ.diffeomorph_mem t (γ t) hb), fun v ↦ ?_⟩
  rw [Diffeomorph.coe_mul, comp_apply, hψe, diffeomorph_apply, ← hΦ.proj_apply t v,
    Bundle.Trivialization.coordChange_apply_snd _ _ (hΦ.proj_apply t v ▸ hb)]

/-- The slice of a symplectic trivialization `Φ` at time `t`, read in a trivialization `e` of
`proj` whose coordinate changes with the charts of `A` preserve `σ` and whose base set contains
`γ t`, as a diffeomorphism of the model fibre: `v ↦ (e (Φ (t, v))).2` (`coe_diffeomorphIn`).
For a chart `A.trivAt b` of an atlas with structure group preserving `σ`, it is
`hΦ.diffeomorph t b hb` (`diffeomorphIn_trivAt`). -/
def diffeomorphIn (he : e.CoordChangeMem A (SmoothForm.diffeomorphStabilizer σ)) (t : ℝ)
    (ht : γ t ∈ e.baseSet) : F ≃ₘ⟮IF, IF⟯ F :=
  (hΦ.exists_mem_diffeomorphStabilizer_apply_snd he ht).choose

variable (he : e.CoordChangeMem A (SmoothForm.diffeomorphStabilizer σ))

/-- The reading `hΦ.diffeomorphIn he t ht` is the slice of `Φ` at time `t` read in `e`. -/
theorem coe_diffeomorphIn (t : ℝ) (ht : γ t ∈ e.baseSet) :
    ⇑(hΦ.diffeomorphIn he t ht) = fun v ↦ (e (Φ (t, v))).2 :=
  funext fun v ↦ ((hΦ.exists_mem_diffeomorphStabilizer_apply_snd he ht).choose_spec.2 v).symm

/-- The reading `hΦ.diffeomorphIn he t ht` sends `v` to the coordinate of `Φ (t, v)` in `e`. -/
@[simp]
theorem diffeomorphIn_apply (t : ℝ) (ht : γ t ∈ e.baseSet) (v : F) :
    hΦ.diffeomorphIn he t ht v = (e (Φ (t, v))).2 := by
  rw [hΦ.coe_diffeomorphIn]

/-- The readings of a symplectic trivialization in `e` preserve `σ`. -/
theorem diffeomorphIn_mem (t : ℝ) (ht : γ t ∈ e.baseSet) :
    hΦ.diffeomorphIn he t ht ∈ SmoothForm.diffeomorphStabilizer σ :=
  (hΦ.exists_mem_diffeomorphStabilizer_apply_snd he ht).choose_spec.1

omit he in
/-- For an atlas whose coordinate changes preserve `σ`, the reading of `Φ` in a chart
`A.trivAt b` is the slice `hΦ.diffeomorph t b hb`. -/
theorem diffeomorphIn_trivAt (hS : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ))
    (t : ℝ) (b : B) (hb : γ t ∈ (A.trivAt b).baseSet) :
    hΦ.diffeomorphIn (hS.coordChangeMem_trivAt b) t hb = hΦ.diffeomorph t b hb :=
  DFunLike.coe_injective (by rw [coe_diffeomorphIn, coe_diffeomorph])

omit he in
/-- **The readings are jointly smooth.** For a smooth trivialization `e` compatible with `A`
through the diffeomorphisms preserving `σ`, the map `(t, v) ↦ (e (Φ (t, v))).2`, which at each
time `t` with `γ t ∈ e.baseSet` is `hΦ.diffeomorphIn _ t _`, is smooth on the set of such times
times `F`. -/
theorem contMDiffOn_diffeomorphIn
    (he : e.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod IF) IF ∞ (fun p : ℝ × F ↦ (e (Φ p)).2)
      ((γ ⁻¹' e.baseSet) ×ˢ univ) :=
  contMDiff_snd.comp_contMDiffOn (he.isContMDiff.contMDiffOn.comp hΦ.contMDiff.contMDiffOn
    fun p hp ↦ e.mem_source.2 (hΦ.proj_apply p.1 p.2 ▸ hp.1))

omit he in
/-- **The inverse readings are jointly smooth.** For a smooth trivialization `e` compatible with
`A` through the diffeomorphisms preserving `σ`, and any family `ψ` of diffeomorphisms of `F` that
is the reading of `Φ` in `e` at each time `t` with `γ t ∈ e.baseSet`, the map
`(t, w) ↦ (ψ t)⁻¹ w` is smooth on the set of such times times `F`. -/
theorem contMDiffOn_inv_diffeomorphIn [CompleteSpace EF] [BoundarylessManifold IF F]
    (he : e.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ))
    {ψ : ℝ → F ≃ₘ⟮IF, IF⟯ F}
    (hψ : ∀ t (ht : γ t ∈ e.baseSet), ψ t = hΦ.diffeomorphIn he.coordChangeMem t ht) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod IF) IF ∞ (fun p : ℝ × F ↦ (ψ p.1)⁻¹ p.2)
      ((γ ⁻¹' e.baseSet) ×ˢ univ) := by
  rcases isEmpty_or_nonempty F with hF | ⟨⟨v₀⟩⟩
  · exact fun p _ ↦ isEmptyElim p.2
  -- The set of times over the base set of `e` is the slice of `Φ ⁻¹' e.source` at `v₀`.
  have hopen : IsOpen (γ ⁻¹' e.baseSet) := by
    have h : γ ⁻¹' e.baseSet = (fun t ↦ (t, v₀)) ⁻¹' (Φ ⁻¹' e.source) := by
      ext t
      simp [e.mem_source, hΦ.proj_apply]
    rw [h]
    exact (e.open_source.preimage hΦ.contMDiff.continuous).preimage (by fun_prop)
  refine Diffeomorph.contMDiffOn_inv_apply_of_isOpen hopen (by simp) ?_
  exact (hΦ.contMDiffOn_diffeomorphIn he).congr fun p hp ↦ by simp [hψ _ hp.1]

omit he in
/-- **The isotopy condition over an interval.** If `γ` maps the interval between `s` and `t`
into the base set of a smooth trivialization `e` compatible with `A` through the diffeomorphisms
preserving `σ`, then the reading of `Φ` in `e` at `t`, times the inverse of the reading at `s`,
lies in the isotopy stabilizer of `σ`. -/
theorem diffeomorphIn_mul_inv_mem_isotopyStabilizer [CompleteSpace EF] [BoundarylessManifold IF F]
    (he : e.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ)) {s t : ℝ}
    (hst : γ '' uIcc s t ⊆ e.baseSet) (hs : γ s ∈ e.baseSet) (ht : γ t ∈ e.baseSet) :
    hΦ.diffeomorphIn he.coordChangeMem t ht * (hΦ.diffeomorphIn he.coordChangeMem s hs)⁻¹ ∈
      SmoothForm.isotopyStabilizer σ := by
  classical
  let φ : ℝ → F ≃ₘ⟮IF, IF⟯ F := fun r ↦
    if h : γ r ∈ e.baseSet then hΦ.diffeomorphIn he.coordChangeMem r h else 1
  have hφ (r : ℝ) (h : γ r ∈ e.baseSet) : φ r = hΦ.diffeomorphIn he.coordChangeMem r h :=
    dite_eq_left h
  rw [← hφ t ht, ← hφ s hs]
  refine SmoothForm.mul_inv_mem_isotopyStabilizer_of_contMDiffOn ?_ fun r hr ↦ ?_
  · refine ((hΦ.contMDiffOn_diffeomorphIn he).mono
      (prod_mono (image_subset_iff.1 hst) subset_rfl)).congr fun p hp ↦ ?_
    rw [hφ p.1 (hst (mem_image_of_mem γ hp.1)), diffeomorphIn_apply]
  · rw [hφ r (hst (mem_image_of_mem γ hr))]
    exact hΦ.diffeomorphIn_mem _ _ _

/-- **Readings in two trivializations.** At a time `t` with `γ t` in the base sets of `e` and
`e'`, the reading of `Φ` in `e'` is the reading in `e` followed by a diffeomorphism `g` of `F`
that is the coordinate change from `e` to `e'` over `γ t`. -/
theorem diffeomorphIn_eq_mul_diffeomorphIn {e' : Bundle.Trivialization F proj}
    (he' : e'.CoordChangeMem A (SmoothForm.diffeomorphStabilizer σ)) {t : ℝ}
    (ht : γ t ∈ e.baseSet) (ht' : γ t ∈ e'.baseSet) {g : F ≃ₘ⟮IF, IF⟯ F}
    (hg : ⇑g = e.coordChange e' (γ t)) :
    hΦ.diffeomorphIn he' t ht' = g * hΦ.diffeomorphIn he t ht :=
  DFunLike.ext _ _ fun v ↦ by
    rw [diffeomorphIn_apply, Diffeomorph.coe_mul, comp_apply, diffeomorphIn_apply, hg,
      ← hΦ.proj_apply t v,
      Bundle.Trivialization.coordChange_apply_snd _ _ (hΦ.proj_apply t v ▸ ht)]

/-- The readings of `Φ` in `e` at times `t` and `t + 1` agree, since `Φ` is `1`-periodic. -/
theorem diffeomorphIn_add_one {t : ℝ} (ht : γ t ∈ e.baseSet) (ht₁ : γ (t + 1) ∈ e.baseSet) :
    hΦ.diffeomorphIn he (t + 1) ht₁ = hΦ.diffeomorphIn he t ht :=
  DFunLike.ext _ _ fun v ↦ by rw [diffeomorphIn_apply, diffeomorphIn_apply, hΦ.periodic]

end IsSymplecticTrivializationAlong

section Transport

variable [FiniteDimensional ℝ EB] [IsManifold IB ∞ B] [IB.Boundaryless] [T2Space B]
  [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [IM.Boundaryless] [T2Space M]
  {D : Π x : M, Submodule ℝ (TangentSpace IM x)}

namespace IsSymplecticTrivializationAlong

variable {A} {σ : SmoothTwoForm IF F} {γ : ℝ → B} {Φ : ℝ × F → M}
  (hΦ : A.IsSymplecticTrivializationAlong IM σ γ Φ)
  (hD : IsEhresmannConnection IM IB ∞ proj D) (hfp : IsProperMap proj)
  (hA : A.IsContMDiff ∞ IB IF IM) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ)
include hΦ hD hfp hA hγ

/-- Transport along `γ` from time `t` back to time `0`, read in the symplectic trivialization
`Φ`: the diffeomorphism `w ↦ Φ_0⁻¹ (P_{t → 0} (Φ (t, w)))` of the model fibre
(`transportBack_apply`), where `Φ_s` is the slice of `Φ` at time `s` read in the chart of `A` at
`γ s`. It is the product of the slice at `t`, transport read in the charts at `γ t` and `γ 0`, and
the inverse of the slice at `0` (`transportBack_def`). -/
def transportBack (t : ℝ) : F ≃ₘ⟮IF, IF⟯ F :=
  (hΦ.diffeomorph 0 (γ 0) (A.mem_baseSet_trivAt _))⁻¹ *
    hD.parallelTransportInDiffeomorph (A.trivAt (γ t)) (A.trivAt (γ 0)) γ t 0 le_top
      (hA.contMDiff_proj.of_le (by simp)) hfp (hγ.of_le (by simp)) (hA.isContMDiff_trivAt _)
      (hA.isContMDiff_trivAt _) (A.mem_baseSet_trivAt _) (A.mem_baseSet_trivAt _) *
    hΦ.diffeomorph t (γ t) (A.mem_baseSet_trivAt _)

theorem transportBack_def (t : ℝ) :
    hΦ.transportBack hD hfp hA hγ t =
      (hΦ.diffeomorph 0 (γ 0) (A.mem_baseSet_trivAt _))⁻¹ *
        hD.parallelTransportInDiffeomorph (A.trivAt (γ t)) (A.trivAt (γ 0)) γ t 0 le_top
          (hA.contMDiff_proj.of_le (by simp)) hfp (hγ.of_le (by simp)) (hA.isContMDiff_trivAt _)
          (hA.isContMDiff_trivAt _) (A.mem_baseSet_trivAt _) (A.mem_baseSet_trivAt _) *
        hΦ.diffeomorph t (γ t) (A.mem_baseSet_trivAt _) :=
  (rfl)

/-- `hΦ.transportBack … t` sends `w` to the inverse of the slice of `Φ` at `0` applied to the
coordinate, in the chart at `γ 0`, of the transport of `Φ (t, w)` from `t` back to `0`. -/
theorem transportBack_apply (t : ℝ) (w : F) :
    hΦ.transportBack hD hfp hA hγ t w = (hΦ.diffeomorph 0 (γ 0) (A.mem_baseSet_trivAt _)).symm
      ((A.trivAt (γ 0)) (hD.parallelTransport γ t 0 (Φ (t, w)))).2 := by
  rw [transportBack_def, Diffeomorph.coe_mul, Diffeomorph.coe_mul, comp_apply, comp_apply,
    IsEhresmannConnection.coe_parallelTransportInDiffeomorph,
    IsEhresmannConnection.parallelTransportIn_def, hΦ.symm_apply_diffeomorph,
    Diffeomorph.inv_def]

/-- Transport back to time `0` read in `Φ` is jointly smooth in the time and the point. -/
theorem contMDiff_transportBack :
    ContMDiff (𝓘(ℝ, ℝ).prod IF) IF ∞ fun p : ℝ × F ↦ hΦ.transportBack hD hfp hA hγ p.1 p.2 := by
  have hQ := (hD.contMDiffOn_parallelTransport_startTime le_top
    (hA.contMDiff_proj.of_le (by simp)) hfp (hγ.of_le (by simp)) 0).comp_contMDiff
    (contMDiff_fst.prodMk hΦ.contMDiff) fun p ↦ hΦ.proj_apply p.1 p.2
  have he := (hA.contMDiffOn_trivAt (γ 0)).comp_contMDiff hQ fun p ↦
    hD.parallelTransport_mem_source le_top (hA.contMDiff_proj.of_le (by simp)) hfp
      (hγ.of_le (by simp)) (hΦ.proj_apply p.1 p.2) (A.mem_baseSet_trivAt _)
  exact ((hΦ.diffeomorph 0 (γ 0) (A.mem_baseSet_trivAt _)).symm.contMDiff.comp
    (contMDiff_snd.comp he)).congr fun p ↦ hΦ.transportBack_apply hD hfp hA hγ p.1 p.2

/-- Transport back from time `0` itself, read in `Φ`, is the identity. -/
theorem transportBack_zero (w : F) : hΦ.transportBack hD hfp hA hγ 0 w = w := by
  rw [transportBack_apply, IsEhresmannConnection.parallelTransport_self,
    ← hΦ.diffeomorph_apply 0 (γ 0) (A.mem_baseSet_trivAt _), Diffeomorph.symm_apply_apply]

/-- **Inverted transport back follows horizontal lifts.** For every real time `u`, the point
of `Φ` at time `u` whose fibre coordinate is the inverse of `hΦ.transportBack … u` applied to `w`
is the transport along `γ` from `0` to `u` of `Φ (0, w)`. -/
theorem apply_transportBack_symm (u : ℝ) (w : F) :
    Φ (u, (hΦ.transportBack hD hfp hA hγ u).symm w) =
      hD.parallelTransport γ 0 u (Φ (0, w)) := by
  set w' := (hΦ.transportBack hD hfp hA hγ u).symm w
  have hk : hΦ.transportBack hD hfp hA hγ u w' = w := Diffeomorph.apply_symm_apply _ _
  rw [transportBack_apply] at hk
  have hk' : ((A.trivAt (γ 0)) (hD.parallelTransport γ u 0 (Φ (u, w')))).2 =
      ((A.trivAt (γ 0)) (Φ (0, w))).2 := by
    rw [← hΦ.diffeomorph_apply 0 (γ 0) (A.mem_baseSet_trivAt _), ← hk,
      Diffeomorph.apply_symm_apply]
  have h₁ : hD.parallelTransport γ u 0 (Φ (u, w')) ∈ (A.trivAt (γ 0)).source :=
    hD.parallelTransport_mem_source le_top (hA.contMDiff_proj.of_le (by simp)) hfp
      (hγ.of_le (by simp)) (hΦ.proj_apply u w') (A.mem_baseSet_trivAt _)
  have h₂ := hΦ.mem_source (A.mem_baseSet_trivAt (γ 0)) w
  have hy : hD.parallelTransport γ u 0 (Φ (u, w')) = Φ (0, w) := by
    refine (A.trivAt (γ 0)).toOpenPartialHomeomorph.injOn h₁ h₂ (Prod.ext ?_ hk')
    rw [Bundle.Trivialization.coe_coe, (A.trivAt (γ 0)).coe_fst h₁,
      (A.trivAt (γ 0)).coe_fst h₂, hD.apply_parallelTransport le_top
      (hA.contMDiff_proj.of_le (by simp)) hfp (hγ.of_le (by simp)) (hΦ.proj_apply u w'),
      hΦ.proj_apply]
  rw [← hy, hD.parallelTransport_parallelTransport le_top (hA.contMDiff_proj.of_le (by simp))
    hfp (hγ.of_le (by simp)) (hΦ.proj_apply u w'), IsEhresmannConnection.parallelTransport_self]

variable [CompleteSpace EF] [BoundarylessManifold IF F]

/-- **Transport read in a symplectic trivialization.** For a smooth Ehresmann connection `D` on a
proper map with a smooth atlas `A`, a smooth curve `γ`, and a symplectic trivialization `Φ` along
`γ`, the diffeotopy of the model fibre whose slice at time `t` is transport along `γ` from `0` to
`t` read in `Φ`, `v ↦ Φ_t⁻¹ (P_{0 → t} (Φ (0, v)))` (`apply_transportDiffeotopy`). It is the
inverse of the diffeotopy `(t, w) ↦ hΦ.transportBack … t w` (`transportDiffeotopy_def`). -/
def transportDiffeotopy : Diffeotopy IF ∞ F :=
  (Diffeotopy.ofReal (hΦ.transportBack hD hfp hA hγ) (hΦ.contMDiff_transportBack hD hfp hA hγ)
    (hΦ.transportBack_zero hD hfp hA hγ)).symm

theorem transportDiffeotopy_def :
    hΦ.transportDiffeotopy hD hfp hA hγ =
      (Diffeotopy.ofReal (hΦ.transportBack hD hfp hA hγ)
        (hΦ.contMDiff_transportBack hD hfp hA hγ) (hΦ.transportBack_zero hD hfp hA hγ)).symm :=
  (rfl)

/-- The slice of the transport diffeotopy at time `t` is the inverse of transport back from `t`
to `0`, read in `Φ`. -/
theorem timeSlice_transportDiffeotopy (t : unitInterval) :
    (hΦ.transportDiffeotopy hD hfp hA hγ).timeSlice t = (hΦ.transportBack hD hfp hA hγ t).symm := by
  rw [transportDiffeotopy_def, Diffeotopy.timeSlice_symm, Diffeotopy.timeSlice_ofReal]

/-- **The transport diffeotopy follows horizontal lifts.** The point of `Φ` at time `t` with
fibre coordinate `hΦ.transportDiffeotopy … (t, v)` is the transport along `γ` from `0` to `t` of
`Φ (0, v)`. -/
theorem apply_transportDiffeotopy (p : unitInterval × F) :
    Φ (p.1, hΦ.transportDiffeotopy hD hfp hA hγ p) =
      hD.parallelTransport γ 0 p.1 (Φ (0, p.2)) := by
  rw [transportDiffeotopy_def, Diffeotopy.symm_ofReal_apply, hΦ.apply_transportBack_symm]

/-- The transport diffeotopy read in a chart `A.trivAt b` at `γ t`: its value at `(t, v)` is the
inverse of the slice of `Φ` at `t`, read in that chart, applied to the coordinate of the
transport of `Φ (0, v)` from `0` to `t`. -/
theorem transportDiffeotopy_apply (p : unitInterval × F) {b : B}
    (hb : γ p.1 ∈ (A.trivAt b).baseSet) :
    hΦ.transportDiffeotopy hD hfp hA hγ p = (hΦ.diffeomorph p.1 b hb).symm
      ((A.trivAt b) (hD.parallelTransport γ 0 p.1 (Φ (0, p.2)))).2 := by
  rw [← hΦ.apply_transportDiffeotopy, ← hΦ.diffeomorph_apply p.1 b hb, Diffeomorph.symm_apply_apply]

/-- **Transport inside one chart is a slice of a transport diffeotopy.** If `Φ (t, v)` is the
point with coordinates `(γ t, v)` in the chart `A.trivAt b`, then at a time `t` with `γ t` in the
base set of that chart, the transport diffeotopy of `Φ` sends `v` to the transport along `γ` from
`0` to `t` of `v`, read in that chart at both ends. -/
theorem transportDiffeotopy_apply_of_eq_trivAt_symm {b : B}
    (hΦb : ∀ p, Φ p = (A.trivAt b).toOpenPartialHomeomorph.symm (γ p.1, p.2))
    (p : unitInterval × F) (hb : γ p.1 ∈ (A.trivAt b).baseSet) :
    hΦ.transportDiffeotopy hD hfp hA hγ p =
      hD.parallelTransportIn (A.trivAt b) (A.trivAt b) γ 0 p.1 p.2 := by
  rw [hΦ.transportDiffeotopy_apply hD hfp hA hγ p hb, hΦ.diffeomorph_eq_one hΦb _ hb, hΦb (0, p.2),
    ← Diffeomorph.inv_def, inv_one, Diffeomorph.one_apply,
    IsEhresmannConnection.parallelTransportIn_def]

/-- **Transport inside one chart is a slice of a transport diffeotopy**, as diffeomorphisms: for
the chart trivialization `Φ` of `A.trivAt b` along `γ`, the slice at `t` of the transport
diffeotopy of `Φ` is transport along `γ` from `0` to `t`, read in `A.trivAt b` at both ends. -/
theorem timeSlice_transportDiffeotopy_of_eq_trivAt_symm {b : B}
    (hΦb : ∀ p, Φ p = (A.trivAt b).toOpenPartialHomeomorph.symm (γ p.1, p.2))
    (t : unitInterval) (hb₀ : γ 0 ∈ (A.trivAt b).baseSet) (hb : γ t ∈ (A.trivAt b).baseSet) :
    (hΦ.transportDiffeotopy hD hfp hA hγ).timeSlice t =
      hD.parallelTransportInDiffeomorph (A.trivAt b) (A.trivAt b) γ 0 t le_top
        (hA.contMDiff_proj.of_le (by simp)) hfp (hγ.of_le (by simp)) (hA.isContMDiff_trivAt b)
        (hA.isContMDiff_trivAt b) hb₀ hb :=
  DFunLike.ext _ _ fun v ↦ by
    rw [Diffeotopy.timeSlice_apply, IsEhresmannConnection.coe_parallelTransportInDiffeomorph,
      hΦ.transportDiffeotopy_apply_of_eq_trivAt_symm hD hfp hA hγ hΦb (t, v) hb]

/-- **The velocity of the transport diffeotopy, pushed by `Φ`, is horizontal.** Let `X_t` be the
velocity of the transport diffeotopy at time `t ∈ [0, 1]`, ends included. The derivative of `Φ`
at `(t, v)` sends `(1, X_t v)`, the unit time vector plus `X_t v`, into the horizontal space
`D (Φ (t, v))`. -/
theorem mfderiv_one_velocity_transportDiffeotopy_mem (t : unitInterval) (v : F) :
    mfderiv (𝓘(ℝ, ℝ).prod IF) IM Φ ((t : ℝ), v)
        (1, (hΦ.transportDiffeotopy hD hfp hA hγ).velocity t v) ∈ D (Φ ((t : ℝ), v)) := by
  set ψ := hΦ.transportBack hD hfp hA hγ
  set φ := hΦ.transportDiffeotopy hD hfp hA hγ
  set y := ψ t v
  -- The curve `g u = ψ_u⁻¹ y`, defined for all real `u`, extends the trajectory of `y` under `φ`.
  set g : ℝ → F := fun u ↦ (ψ u).symm y
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ) IF g t :=
    ((Diffeomorph.contMDiff_symm_family (hΦ.contMDiff_transportBack hD hfp hA hγ) (by simp)).comp
      (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have hgφ (s : unitInterval) : g s = φ (s, y) := by
    rw [show φ = _ from hΦ.transportDiffeotopy_def hD hfp hA hγ, Diffeotopy.symm_ofReal_apply]
  have hgt : g t = v := Diffeomorph.symm_apply_apply _ _
  have hX : φ.velocity t v = mfderiv 𝓘(ℝ, ℝ) IF g t 1 := by
    rw [← φ.velocity_apply_eq_mfderiv (by simp) hgφ hg, ← hgφ, hgt]
  -- The curve `u ↦ Φ (u, g u)` is the transport of `Φ (0, y)` along `γ`, so it is horizontal.
  have hc : (fun u ↦ Φ (u, g u)) = fun u ↦ hD.parallelTransport γ 0 u (Φ (0, y)) :=
    funext fun u ↦ hΦ.apply_transportBack_symm hD hfp hA hγ u y
  have hh := ((hc ▸ hD.isHorizontalMap_parallelTransport (by simp)
    (hA.contMDiff_proj.of_le (by simp)) hfp (hγ.of_le (by simp)) (hΦ.proj_apply 0 y) :
    IsHorizontalMap 𝓘(ℝ, ℝ) D fun u ↦ Φ (u, g u))).range_mfderiv_le t
    (LinearMap.mem_range_self _ 1)
  -- The chain rule at `u = t`.
  have hΦd : MDifferentiableAt (𝓘(ℝ, ℝ).prod IF) IM Φ ((t : ℝ), g t) :=
    hΦ.contMDiff.mdifferentiableAt (by simp)
  have hd := (hΦd.hasMFDerivAt.comp (t : ℝ)
    ((hasMFDerivAt_id (t : ℝ)).prodMk hg.hasMFDerivAt)).mfderiv
  rw [hX, ← hgt]
  convert hh using 1
  -- The tangent space of `ℝ × F` is `ℝ × EF` only by definition, so the composite is evaluated
  -- on the unit vector through `exact`, up to that unfolding.
  exact (congrArg (fun L ↦ L 1) hd).symm

/-- **The transport diffeotopy of a symplectic connection is symplectic.** For a symplectic
connection, every slice of the transport diffeotopy read in a symplectic trivialization preserves
`σ`. -/
theorem timeSlice_transportDiffeotopy_mem_diffeomorphStabilizer (h : hD.IsSymplectic A σ)
    (t : unitInterval) :
    (hΦ.transportDiffeotopy hD hfp hA hγ).timeSlice t ∈ SmoothForm.diffeomorphStabilizer σ := by
  rw [timeSlice_transportDiffeotopy, ← Diffeomorph.inv_def, transportBack_def]
  refine inv_mem (mul_mem (mul_mem (inv_mem (hΦ.diffeomorph_mem _ _ _)) ?_)
    (hΦ.diffeomorph_mem _ _ _))
  exact h.parallelTransportInDiffeomorph_mem_diffeomorphStabilizer hfp hA hγ _ _

/-- **The transport diffeotopy ends at the holonomy.** For a symplectic trivialization `Φ` along
`γ` that starts at the chart `A.trivAt b₀`, the final map of the transport diffeotopy is the
holonomy of `γ` read in that chart: transport along `γ` from `0` to `1`, as a diffeomorphism. -/
theorem final_transportDiffeotopy {b₀ : B} (hb₀ : γ 0 ∈ (A.trivAt b₀).baseSet)
    (hb₁ : γ 1 ∈ (A.trivAt b₀).baseSet)
    (h₀ : ∀ v, Φ (0, v) = (A.trivAt b₀).toOpenPartialHomeomorph.symm (γ 0, v)) :
    (hΦ.transportDiffeotopy hD hfp hA hγ).final =
      hD.parallelTransportInDiffeomorph (A.trivAt b₀) (A.trivAt b₀) γ 0 1 le_top
        (hA.contMDiff_proj.of_le (by simp)) hfp (hγ.of_le (by simp)) (hA.isContMDiff_trivAt b₀)
        (hA.isContMDiff_trivAt b₀) hb₀ hb₁ := by
  refine DFunLike.ext _ _ fun v ↦ ?_
  have h := hΦ.apply_transportDiffeotopy hD hfp hA hγ (1, v)
  have hper (x : F) : Φ (1, x) = Φ (0, x) := by simpa using hΦ.periodic 0 x
  rw [Set.Icc.coe_one, hper, h₀, h₀] at h
  rw [Diffeotopy.final_def, Diffeotopy.timeSlice_apply,
    IsEhresmannConnection.coe_parallelTransportInDiffeomorph,
    IsEhresmannConnection.parallelTransportIn_def, ← h, (A.trivAt b₀).apply_symm_apply' hb₀]

/-- **Holonomy along a loop with a symplectic trivialization is symplectically isotopic to the
identity.** Let `D` be a symplectic smooth Ehresmann connection on a proper map with a smooth atlas
`A`, and `γ` a smooth `1`-periodic loop with a symplectic trivialization `Φ` along it. Then the
holonomy of `γ`, read in a chart of `A` at `γ 0`, lies in the isotopy stabilizer of `σ`. -/
theorem parallelTransportInDiffeomorph_mem_isotopyStabilizer (h : hD.IsSymplectic A σ)
    (hγp : Periodic γ 1) {b : B} (hb : γ 0 ∈ (A.trivAt b).baseSet) :
    hD.parallelTransportInDiffeomorph (A.trivAt b) (A.trivAt b) γ 0 1 le_top
        (hA.contMDiff_proj.of_le (by simp)) hfp (hγ.of_le (by simp)) (hA.isContMDiff_trivAt b)
        (hA.isContMDiff_trivAt b) hb (hγp.eq ▸ hb) ∈ SmoothForm.isotopyStabilizer σ := by
  obtain ⟨Ψ, hΨ, h₀⟩ := hΦ.exists_apply_zero_eq b hb
  rw [← hΨ.final_transportDiffeotopy hD hfp hA hγ hb _ h₀]
  exact SmoothForm.final_mem_isotopyStabilizer
    (hΨ.timeSlice_transportDiffeotopy_mem_diffeomorphStabilizer hD hfp hA hγ h)

end IsSymplecticTrivializationAlong

end Transport

end MapFiber.Atlas

namespace IsEhresmannConnection

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [IB.Boundaryless]
  [T2Space B]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [IM.Boundaryless]
  [T2Space M]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [CompleteSpace EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  [BoundarylessManifold IF F]
  {proj : M → B} {D : Π x : M, Submodule ℝ (TangentSpace IM x)} {A : MapFiber.Atlas F proj}
  {σ : SmoothTwoForm IF F}

/-- **Holonomy along loops with symplectic trivializations is symplectically isotopic to the
identity.** Let `D` be a symplectic smooth Ehresmann connection on a proper map with a smooth atlas
`A`, such that every smooth `1`-periodic loop has a symplectic trivialization along it. Then the
holonomy of every smooth `1`-periodic loop `γ`, read in a chart of `A` at `γ 0`, lies in the
isotopy stabilizer of `σ`. -/
theorem IsSymplectic.parallelTransportInDiffeomorph_mem_isotopyStabilizer
    {hD : IsEhresmannConnection IM IB ∞ proj D} (h : hD.IsSymplectic A σ) (hfp : IsProperMap proj)
    (hA : A.IsContMDiff ∞ IB IF IM) (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ)
    {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) (hγp : Periodic γ 1) {b : B}
    (hb : γ 0 ∈ (A.trivAt b).baseSet) :
    hD.parallelTransportInDiffeomorph (A.trivAt b) (A.trivAt b) γ 0 1 le_top
        (hA.contMDiff_proj.of_le (by simp)) hfp (hγ.of_le (by simp)) (hA.isContMDiff_trivAt b)
        (hA.isContMDiff_trivAt b) hb (hγp.eq ▸ hb) ∈ SmoothForm.isotopyStabilizer σ :=
  (hL γ hγ hγp).choose_spec.parallelTransportInDiffeomorph_mem_isotopyStabilizer hD hfp hA hγ h
    hγp hb

end IsEhresmannConnection

end TauCeti

end
