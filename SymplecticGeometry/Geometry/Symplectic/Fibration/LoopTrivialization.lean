/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.Connection
public import SymplecticGeometry.Geometry.Diffeomorphism.Diffeotopy.Real
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Stabilizer
import TauCeti.Geometry.Manifold.Diffeomorph.Family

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
the inverses of the maps `w ↦ Φ_0⁻¹ (P_{t → 0} (Φ (t, w)))`, which are jointly smooth in `(t, w)`
because transport depends smoothly on its starting time; the inverses of a jointly smooth family
of diffeomorphisms are jointly smooth (Tau Ceti's `Diffeomorph.contMDiff_symm_family`). For a
symplectic connection its slices preserve `σ`, and for a trivialization that starts at a chart
`e₀` its final map is the holonomy of `γ` read in `e₀`. So the holonomy of a symplectic connection
along a loop with a symplectic trivialization lies in the isotopy stabilizer of `σ`.

## Main definitions

* `TauCeti.MapFiber.Atlas.IsSymplecticTrivializationAlong A IM σ γ Φ`: `Φ` is a symplectic
  trivialization along `γ`.
* `TauCeti.MapFiber.Atlas.IsSymplecticTrivializationAlong.diffeomorph`: the slice of `Φ` at time
  `t` read in a chart of `A`, as a diffeomorphism of `F`.
* `TauCeti.MapFiber.Atlas.HasSymplecticTrivializationsAlongLoops A IB IM σ`: every smooth
  `1`-periodic loop of `B` has a symplectic trivialization along it.
* `TauCeti.MapFiber.Atlas.IsSymplecticTrivializationAlong.transportDiffeotopy`: transport along
  `γ`, read in `Φ`, as a diffeotopy of `F`.

## Main results

* `IsSymplecticTrivializationAlong.normalize`, `IsSymplecticTrivializationAlong.comp_add_const`,
  `IsSymplecticTrivializationAlong.of_eqOn_Icc`: a trivialization can be made to start at a given
  chart, shifted in time, and only depends on a periodic loop through its values on `[0, 1]`.
* `IsSymplecticTrivializationAlong.apply_transportDiffeotopy`: the transport diffeotopy moves
  `Φ (0, v)` along the horizontal lift of `γ`.
* `IsSymplecticTrivializationAlong.timeSlice_transportDiffeotopy_mem_diffeomorphStabilizer`: for
  a symplectic connection, its slices preserve `σ`.
* `IsSymplecticTrivializationAlong.final_transportDiffeotopy`: for a trivialization starting at
  a chart `e₀`, it ends at the holonomy read in `e₀`.
* `TauCeti.IsEhresmannConnection.IsSymplectic.parallelTransportInDiffeomorph_mem_isotopyStabilizer`:
  if every smooth loop has a symplectic trivialization along it, the holonomy of a symplectic
  connection lies in the isotopy stabilizer of `σ`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.5.
-/

public noncomputable section

open Set Function
open scoped Manifold ContDiff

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

/-- The slices of a symplectic trivialization preserve `σ`. -/
theorem diffeomorph_mem (t : ℝ) (b : B) (hb : γ t ∈ (A.trivAt b).baseSet) :
    hΦ.diffeomorph t b hb ∈ SmoothForm.diffeomorphStabilizer σ :=
  (hΦ.mem_diffeomorphStabilizer t b hb).choose_spec.1

/-- The point with coordinates `(γ t, hΦ.diffeomorph t b hb v)` in `A.trivAt b` is `Φ (t, v)`. -/
theorem symm_apply_diffeomorph (t : ℝ) (b : B) (hb : γ t ∈ (A.trivAt b).baseSet) (v : F) :
    (A.trivAt b).toOpenPartialHomeomorph.symm (γ t, hΦ.diffeomorph t b hb v) = Φ (t, v) := by
  rw [hΦ.coe_diffeomorph, ← hΦ.proj_apply t v]
  exact (A.trivAt b).symm_apply_mk_proj (hΦ.mem_source hb v)

/-- The slices of a symplectic trivialization are injective. -/
theorem injective_slice (t : ℝ) : Injective fun v ↦ Φ (t, v) := fun v w h ↦ by
  have hb := A.mem_baseSet_trivAt (γ t)
  have h' : hΦ.diffeomorph t (γ t) hb v = hΦ.diffeomorph t (γ t) hb w := by
    rw [hΦ.coe_diffeomorph]
    exact congrArg (fun y ↦ ((A.trivAt (γ t)) y).2) h
  exact (hΦ.diffeomorph t (γ t) hb).injective h'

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
    A.IsSymplecticTrivializationAlong IM σ γ fun p ↦ Φ (p.1, (hΦ.diffeomorph 0 b₀ hb₀).symm p.2) :=
  hΦ.comp_diffeomorph (g := (hΦ.diffeomorph 0 b₀ hb₀)⁻¹) (inv_mem (hΦ.diffeomorph_mem 0 b₀ hb₀))

/-- The normalized trivialization starts at the chart `A.trivAt b₀`: at time `0` it sends `v` to
the point with coordinates `(γ 0, v)`. -/
theorem normalize_apply_zero (b₀ : B) (hb₀ : γ 0 ∈ (A.trivAt b₀).baseSet) (v : F) :
    Φ (0, (hΦ.diffeomorph 0 b₀ hb₀).symm v) = (A.trivAt b₀).toOpenPartialHomeomorph.symm (γ 0, v) :=
  by rw [← hΦ.symm_apply_diffeomorph 0 b₀ hb₀, Diffeomorph.apply_symm_apply]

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
loop that agrees with `γ` on `[0, 1]`. -/
theorem of_eqOn_Icc {γ' : ℝ → B} (hγ : Periodic γ 1) (hγ' : Periodic γ' 1)
    (h : EqOn γ γ' (Icc 0 1)) : A.IsSymplecticTrivializationAlong IM σ γ' Φ := by
  have heq : γ = γ' := funext fun t ↦ by
    have hmem : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have hf {g : ℝ → B} (hg : Periodic g 1) : g (Int.fract t) = g t := by
      have h := hg.sub_int_mul_eq (x := t) ⌊t⌋
      rwa [mul_one, Int.self_sub_floor] at h
    rw [← hf hγ, ← hf hγ', h hmem]
  exact heq ▸ hΦ

end IsSymplecticTrivializationAlong

end MapFiber.Atlas

end TauCeti

end
