/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.Handle
import SymplecticGeometry.Data.Set.Function
import SymplecticGeometry.Geometry.Manifold.RegularValue.CriticalSet
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.Union
public import SymplecticGeometry.Topology.Order.Sublevel

/-!
# One stage of the induction over sublevels

Cieliebak–Eliashberg build a Stein structure on a Weinstein manifold `(ω₀, X₀, f₀)` by crossing
its critical levels one at a time with `SymplecticGeometry.SteinSublevelStep`. This file holds
the state of that induction between two steps, and the passage from one state to the next.

## Main declarations

* `SymplecticGeometry.SteinStage ω₀ X₀ f₀`: a stage. It holds a Weinstein structure `(σ, X, f)`,
  an almost complex structure `J` and an open set `O` on which `(J, σ, X, f)` is a Stein
  structure, levels `a < l ≤ c''` with `l` a regular value of `f` and `{f ≤ l} ⊆ O`, and a rate
  `μ`. On `{f₀ ≥ c''}` the structure is `(exp μ • ω₀, X₀, f₀)`; on `{f₀ < c''}` the function `f`
  stays at most `c''`; and every critical point of `f` with value at least `l` lies in
  `{f₀ > c''}`.
* `SymplecticGeometry.SteinStage.preimage_Ioi_of_le`,
  `SymplecticGeometry.SteinStage.mem_criticalPoints_iff_of_lt`,
  `SymplecticGeometry.SteinStage.isManifoldNondegenerateCriticalPoint_of_lt` and
  `SymplecticGeometry.SteinStage.isRegularValue_of_lt`: above `c''` the function `f` has the
  superlevel sets, the critical points (with their nondegeneracy) and the regular values of `f₀`.
* `SymplecticGeometry.SteinStage.finite_criticalPoints_inter_preimage_Ioc` and
  `SymplecticGeometry.SteinStage.criticalPoints_subset_preimage_Iio_l`: below any level, `f₀`
  has finitely many critical points above `c''`; if it has none, every critical point of `f`
  lies below `l`.
* `SymplecticGeometry.SteinStage.sublevelOpens`: the open sublevel `{f < c}` of a stage.
* `SymplecticGeometry.SteinStage.isSteinStructureOn_sublevelOpens`: a stage is Stein on its open
  sublevel `{f < a}`, which lies in `O`.
* `SymplecticGeometry.SteinStage.init`: the stage at the start, with `O = ⊥`, `c'' = l` and
  `μ = 0`, when `f₀ > l` everywhere.
* `SymplecticGeometry.SteinStage.exists_steinSublevelStep`: a step across the next critical point
  `p` of `f₀` above `c''`, with a margin `δ > 0` above its marked level in which every level can
  be the next `l`.
* `SymplecticGeometry.SteinStage.next`: the stage after such a step, at a level of that margin,
  with rate `μ` plus that of the step.
* `SymplecticGeometry.SteinStage.sublevelOpens_le_sublevelOpens`: the open sublevel `{f < a}` of
  a stage lies in that of any stage after a step out of it whose level `a` is not lower.

The stage keeps no index of the critical points: the recursion that uses it reads the next point
and level off its own enumeration.

The plan of the induction, by stages that are glued and whose limit is complete, follows the
maintainer's addendum to the proposal on issue #14209 of this repository,
<https://github.com/FormalCommons/symplectic-geometry/issues/14209#issuecomment-7413654225>,
which reads the deduction of Theorem 13.9 of [CieliebakEliashberg2012] from the one-level step
for a point as the parameter space.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

open Set TopologicalSpace TauCeti TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **A stage of the induction over sublevels**, relative to the data `(ω₀, X₀, f₀)` the
induction starts from. It bundles a Weinstein structure `(σ, X, f)`, an almost complex
structure `J`, an open set `O`, levels `a`, `l`, `c''` and a rate `μ`, such that:
* `(J, σ, X, f)` is a Stein structure on `O`;
* `a < l ≤ c''`, the level `l` is a regular value of `f`, and `{f ≤ l} ⊆ O`;
* on `{f₀ ≥ c''}`, the form is `exp μ • ω₀`, the field is `X₀` and the function is `f₀`;
* on `{f₀ < c''}`, the function `f` is at most `c''`;
* every critical point of `f` with value at least `l` lies in `{f₀ > c''}`. -/
@[ext]
structure SteinStage (ω₀ : SmoothTwoForm 𝓘(ℝ, E) M) (X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x)
    (f₀ : M → ℝ) where
  /-- The form of the stage. -/
  σ : SmoothTwoForm 𝓘(ℝ, E) M
  /-- The vector field of the stage. -/
  X : (x : M) → TangentSpace 𝓘(ℝ, E) x
  /-- The function of the stage. -/
  f : M → ℝ
  /-- The stage is a Weinstein structure. -/
  isWeinsteinStructure : IsWeinsteinStructure σ X f
  /-- The almost complex structure of the stage. -/
  J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M
  /-- The open set on which the stage is Stein. -/
  O : Opens M
  /-- The stage is the Stein structure of `f` for `J` on `O`. -/
  isSteinStructureOn : IsSteinStructureOn J σ X f O
  /-- The level near which the next step is fixed. -/
  a : ℝ
  /-- The regular level whose sublevel lies in `O`. -/
  l : ℝ
  /-- The level above which the stage is that of `(ω₀, X₀, f₀)`, up to scaling the form. -/
  c'' : ℝ
  /-- The rate at which the form is scaled above `c''`. -/
  μ : ℝ
  /-- The level `a` lies below `l`. -/
  a_lt_l : a < l
  /-- The level `l` lies at most at `c''`. -/
  l_le_c'' : l ≤ c''
  /-- The sublevel `{f ≤ l}` lies in `O`. -/
  preimage_Iic_l_subset : f ⁻¹' Iic l ⊆ O
  /-- The level `l` is a regular value of `f`. -/
  isRegularValue_l : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f l
  /-- Above `c''` (for `f₀`) the form is `ω₀` scaled by `exp μ`. -/
  σ_apply_of_le {x : M} (hx : c'' ≤ f₀ x) : σ.val x = Real.exp μ • ω₀.val x
  /-- Above `c''` (for `f₀`) the field is `X₀`. -/
  X_apply_of_le {x : M} (hx : c'' ≤ f₀ x) : X x = X₀ x
  /-- Above `c''` (for `f₀`) the function is `f₀`. -/
  f_apply_of_le {x : M} (hx : c'' ≤ f₀ x) : f x = f₀ x
  /-- Where `f₀ < c''`, the function is at most `c''`. -/
  apply_le_of_lt {x : M} (hx : f₀ x < c'') : f x ≤ c''
  /-- Every critical point of `f` with value at least `l` lies in `{f₀ > c''}`. -/
  criticalPoints_inter_preimage_Ici_subset :
    criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ici l ⊆ f₀ ⁻¹' Ioi c''

namespace SteinStage

variable {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f₀ : M → ℝ}
  (S : SteinStage ω₀ X₀ f₀)

/-- The function of a stage is at most `c''` wherever `f₀` is. -/
theorem apply_le_of_le {x : M} (hx : f₀ x ≤ S.c'') : S.f x ≤ S.c'' := by
  rcases hx.lt_or_eq with h | h
  · exact S.apply_le_of_lt h
  · exact (S.f_apply_of_le h.ge).trans_le h.le

/-- Above any level `v ≥ c''`, the function of a stage has the superlevel set of `f₀`. For
`v = c''`: `f ⁻¹' Ioi c'' = f₀ ⁻¹' Ioi c''`. -/
theorem preimage_Ioi_of_le {v : ℝ} (hv : S.c'' ≤ v) : S.f ⁻¹' Ioi v = f₀ ⁻¹' Ioi v :=
  Set.EqOn.preimage_eq_of_subset (s := Ici S.c'') (fun _ ↦ S.f_apply_of_le) (Ioi_subset_Ici hv)
    fun _ h hx ↦ ((S.apply_le_of_lt (not_le.1 h)).trans hv).not_gt hx

/-- Near a point where `f₀ > c''`, the function of a stage is `f₀`. -/
theorem eventuallyEq_of_lt {x : M} (hx : S.c'' < f₀ x) : S.f =ᶠ[𝓝 x] f₀ := by
  have hcont : Continuous S.f := S.isWeinsteinStructure.isGeneralizedMorse.contMDiff.continuous
  have hx' : x ∈ S.f ⁻¹' Ioi S.c'' := (S.preimage_Ioi_of_le le_rfl).symm ▸ hx
  refine Filter.eventually_of_mem ((isOpen_Ioi.preimage hcont).mem_nhds hx') fun y hy ↦ ?_
  rw [S.preimage_Ioi_of_le le_rfl] at hy
  exact S.f_apply_of_le (le_of_lt hy)

/-- A point where `f₀ > c''` is a critical point of the function of a stage exactly when it is
one of `f₀`. -/
theorem mem_criticalPoints_iff_of_lt {x : M} (hx : S.c'' < f₀ x) :
    x ∈ criticalPoints 𝓘(ℝ, E) S.f ↔ x ∈ criticalPoints 𝓘(ℝ, E) f₀ :=
  (S.eventuallyEq_of_lt hx).mem_criticalPoints_iff

/-- A nondegenerate critical point of `f₀` with value above `c''` is a nondegenerate critical
point of the function of a stage. -/
theorem isManifoldNondegenerateCriticalPoint_of_lt {x : M}
    (hx : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f₀ x) (hxc : S.c'' < f₀ x) :
    IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) S.f x :=
  hx.congr_of_eventuallyEq (S.eventuallyEq_of_lt hxc).symm

/-- A regular value of `f₀` above `c''` is a regular value of the function of a stage. -/
theorem isRegularValue_of_lt {v : ℝ} (hv : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f₀ v) (hcv : S.c'' < v) :
    IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) S.f v :=
  hv.of_eqOn_of_le hcv (fun _ hx ↦ S.f_apply_of_le (le_of_lt hx)) fun _ hx ↦ S.apply_le_of_le hx

/-- Below any level `v`, the function `f₀` has finitely many critical points above the level
`c''` of a stage: they are critical points of the function of the stage, which is proper and
generalized Morse, in the compact set where its values lie in `[c'', v]`. -/
theorem finite_criticalPoints_inter_preimage_Ioc (v : ℝ) :
    (criticalPoints 𝓘(ℝ, E) f₀ ∩ f₀ ⁻¹' Ioc S.c'' v).Finite := by
  have hW := S.isWeinsteinStructure
  refine (hW.isGeneralizedMorse.finite_criticalPoints_inter
    (hW.isProperMap.isCompact_preimage (isCompact_Icc (a := S.c'') (b := v)))).subset
    fun x ⟨hx, hxc, hxv⟩ ↦ ?_
  have hfx : S.f x = f₀ x := S.f_apply_of_le (le_of_lt hxc)
  exact ⟨(S.mem_criticalPoints_iff_of_lt hxc).2 hx, hfx ▸ le_of_lt hxc, hfx ▸ hxv⟩

/-- If `f₀` has no critical point above the level `c''` of a stage, every critical point of the
function of the stage has value below its level `l`. -/
theorem criticalPoints_subset_preimage_Iio_l
    (h : criticalPoints 𝓘(ℝ, E) f₀ ∩ f₀ ⁻¹' Ioi S.c'' = ∅) :
    criticalPoints 𝓘(ℝ, E) S.f ⊆ S.f ⁻¹' Iio S.l := fun x hx ↦ by
  by_contra hxl
  have hxc := S.criticalPoints_inter_preimage_Ici_subset ⟨hx, le_of_not_gt hxl⟩
  exact h.subset ⟨(S.mem_criticalPoints_iff_of_lt hxc).1 hx, hxc⟩

/-- The open sublevel `{f < c}` of the function of a stage. -/
noncomputable def sublevelOpens (c : ℝ) : Opens M :=
  S.isWeinsteinStructure.isGeneralizedMorse.contMDiff.continuous.sublevelOpens c

theorem sublevelOpens_def (c : ℝ) :
    S.sublevelOpens c =
      S.isWeinsteinStructure.isGeneralizedMorse.contMDiff.continuous.sublevelOpens c :=
  (rfl)

@[simp]
theorem coe_sublevelOpens (c : ℝ) : (S.sublevelOpens c : Set M) = S.f ⁻¹' Iio c := by
  rw [sublevelOpens_def, Continuous.coe_sublevelOpens]

@[simp]
theorem mem_sublevelOpens {c : ℝ} {x : M} : x ∈ S.sublevelOpens c ↔ S.f x < c := by
  rw [sublevelOpens_def, Continuous.mem_sublevelOpens]

/-- The open sublevel `{f < c}` of a stage grows with the level `c`. -/
theorem sublevelOpens_mono : Monotone S.sublevelOpens := fun _ _ hcd ↦ by
  simp only [sublevelOpens_def]
  exact Continuous.sublevelOpens_mono _ hcd

/-- The open sublevel `{f < a}` of a stage lies in the open set `O` on which it is Stein. -/
theorem sublevelOpens_le_O : S.sublevelOpens S.a ≤ S.O :=
  fun _ hx ↦ S.preimage_Iic_l_subset (mem_Iic.2 ((S.mem_sublevelOpens.1 hx).trans S.a_lt_l).le)

/-- A stage is a Stein structure on its open sublevel `{f < a}`. -/
theorem isSteinStructureOn_sublevelOpens :
    IsSteinStructureOn S.J S.σ S.X S.f (S.sublevelOpens S.a) :=
  S.isSteinStructureOn.mono S.sublevelOpens_le_O

/-- Below any level `e < a`, the sublevel `{f ≤ e}` of a stage lies in its open sublevel
`{f < a}`. -/
theorem preimage_Iic_subset_sublevelOpens {e : ℝ} (he : e < S.a) :
    S.f ⁻¹' Iic e ⊆ S.sublevelOpens S.a :=
  fun _ hx ↦ S.mem_sublevelOpens.2 ((mem_Iic.1 hx).trans_lt he)

/-- **The stage at the start of the induction.** For a Weinstein structure `(ω₀, X₀, f₀)`, an
almost complex structure `J` and levels `a < l` below every value of `f₀`, the structure
`(ω₀, X₀, f₀)` itself, Stein for `J` on the empty open set, with `c'' = l` and rate `0`. -/
def init (hW₀ : IsWeinsteinStructure ω₀ X₀ f₀) (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M)
    {a l : ℝ} (hal : a < l) (hl : ∀ x, l < f₀ x) : SteinStage ω₀ X₀ f₀ where
  σ := ω₀
  X := X₀
  f := f₀
  isWeinsteinStructure := hW₀
  J := J
  O := ⊥
  isSteinStructureOn := isSteinStructureOn_bot
  a := a
  l := l
  c'' := l
  μ := 0
  a_lt_l := hal
  l_le_c'' := le_rfl
  preimage_Iic_l_subset x hx := absurd (hl x) (mem_Iic.1 hx).not_gt
  isRegularValue_l := isRegularValue_of_notMem_range fun ⟨x, hx⟩ ↦ (hl x).ne' hx
  σ_apply_of_le _ := by simp
  X_apply_of_le _ := rfl
  f_apply_of_le _ := rfl
  apply_le_of_lt {x} hx := absurd (hl x) hx.not_gt
  criticalPoints_inter_preimage_Ici_subset x _ := hl x

section init

variable (hW₀ : IsWeinsteinStructure ω₀ X₀ f₀) (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M)
  {a l : ℝ} (hal : a < l) (hl : ∀ x, l < f₀ x)

@[simp] theorem init_σ : (init hW₀ J hal hl).σ = ω₀ := (rfl)
@[simp] theorem init_X : (init hW₀ J hal hl).X = X₀ := (rfl)
@[simp] theorem init_f : (init hW₀ J hal hl).f = f₀ := (rfl)
@[simp] theorem init_J : (init hW₀ J hal hl).J = J := (rfl)
@[simp] theorem init_O : (init hW₀ J hal hl).O = ⊥ := (rfl)
@[simp] theorem init_a : (init hW₀ J hal hl).a = a := (rfl)
@[simp] theorem init_l : (init hW₀ J hal hl).l = l := (rfl)
@[simp] theorem init_c'' : (init hW₀ J hal hl).c'' = l := (rfl)
@[simp] theorem init_μ : (init hW₀ J hal hl).μ = 0 := (rfl)

end init

/-- **The step out of a stage.** Let `S` be a stage on a Hausdorff manifold, `p` a nondegenerate
critical point of `f₀` with `c'' < f₀ p`, and `b` a regular value of `f₀` such that `p` is the
only critical point of `f₀` with value in `(c'', b]`. Then there is a step
`s : SteinSublevelStep S.J S.σ S.X S.f S.a b p` across `p`, and a `δ > 0` with
`s.ρ 1 + δ ≤ s.c''`, such that every level `l'` in `(s.ρ 1, s.ρ 1 + δ)` has its sublevel of
`s.ft 1` in `s.O'`, is a regular value of `s.ft 1`, and every critical point of `s.ft 1` with
value at least `l'` lies in `{f₀ > b}`. -/
theorem exists_steinSublevelStep [T2Space M] {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f₀ p) (hpc : S.c'' < f₀ p) {b : ℝ}
    (hb : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f₀ b)
    (hcrit : criticalPoints 𝓘(ℝ, E) f₀ ∩ f₀ ⁻¹' Ioc S.c'' b = {p}) :
    ∃ s : SteinSublevelStep S.J S.σ S.X S.f S.a b p, ∃ δ > 0, s.ρ 1 + δ ≤ s.c'' ∧
      ∀ l' ∈ Ioo (s.ρ 1) (s.ρ 1 + δ), s.ft 1 ⁻¹' Iic l' ⊆ s.O' ∧
        IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (s.ft 1) l' ∧
        criticalPoints 𝓘(ℝ, E) (s.ft 1) ∩ s.ft 1 ⁻¹' Ici l' ⊆ f₀ ⁻¹' Ioi b := by
  have hpb : f₀ p ≤ b := (show p ∈ criticalPoints 𝓘(ℝ, E) f₀ ∩ f₀ ⁻¹' Ioc S.c'' b from
    hcrit ▸ rfl).2.2
  have hfp : S.f p = f₀ p := S.f_apply_of_le hpc.le
  -- `p` is the only critical point of `S.f` with value in `[l, b]`.
  have hcrit' : criticalPoints 𝓘(ℝ, E) S.f ∩ S.f ⁻¹' Icc S.l b = {p} := by
    ext x
    refine ⟨fun ⟨hx, hxl, hxb⟩ ↦ ?_, fun hx ↦ ?_⟩
    · have hxc := S.criticalPoints_inter_preimage_Ici_subset ⟨hx, hxl⟩
      rw [mem_preimage, mem_Ioi] at hxc
      rw [← hcrit]
      refine ⟨(S.mem_criticalPoints_iff_of_lt hxc).1 hx, hxc, ?_⟩
      exact (S.f_apply_of_le hxc.le) ▸ hxb
    · rw [mem_singleton_iff.1 hx]
      exact ⟨(S.mem_criticalPoints_iff_of_lt hpc).2 hp.mem_criticalPoints,
        hfp ▸ S.l_le_c''.trans hpc.le, hfp ▸ hpb⟩
  obtain ⟨s⟩ := S.isWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_sublevel
    S.isSteinStructureOn S.preimage_Iic_l_subset S.isRegularValue_l
    (S.isRegularValue_of_lt hb (hpc.trans_le hpb))
    (S.isManifoldNondegenerateCriticalPoint_of_lt hp hpc)
    hcrit' S.a_lt_l
  obtain ⟨δ, hδ, hδc, hδl⟩ := s.exists_pos_forall_mem_Ioo_preimage_Iic_subset hcrit'
  refine ⟨s, δ, hδ, hδc, fun l' hl' ↦ ⟨(hδl l' hl').1, (hδl l' hl').2.1, fun x hx ↦ ?_⟩⟩
  -- Above `b ≥ c''`, the function `S.f` has the superlevel set of `f₀`.
  rw [← S.preimage_Ioi_of_le (hpc.trans_le hpb).le]
  exact ((hδl l' hl').2.2 ▸ hx).2

/-- Let `s` be a step out of a stage `S`, and `S'` a stage whose function is the end `s.ft 1` of
the step and whose level `a` is at least that of `S`. Then the open sublevel `{S.f < S.a}` lies
in the open sublevel `{S'.f < S'.a}`. -/
theorem sublevelOpens_le_sublevelOpens {p : M} {b : ℝ}
    (s : SteinSublevelStep S.J S.σ S.X S.f S.a b p) {S' : SteinStage ω₀ X₀ f₀}
    (hf : S'.f = s.ft 1) (ha : S.a ≤ S'.a) :
    S.sublevelOpens S.a ≤ S'.sublevelOpens S'.a := by
  refine (le_of_eq (Opens.ext ?_)).trans (S'.sublevelOpens_mono ha)
  rw [coe_sublevelOpens, coe_sublevelOpens, hf, s.preimage_Iio_ft_of_le 1 le_rfl]

/-- The level `c''` of a step across a point `p` out of a stage lies above `f₀ p`. -/
theorem apply_lt_c''_of_steinSublevelStep {p : M} (hpc : S.c'' < f₀ p) {b : ℝ}
    (s : SteinSublevelStep S.J S.σ S.X S.f S.a b p) : f₀ p < s.c'' :=
  (S.f_apply_of_le hpc.le ▸ s.apply_lt_m).trans s.m_lt_c''

/-- **The stage after a step.** Let `S` be a stage, `p` a point with `c'' < f₀ p`, and `s` a step
across `p` out of `S`. Let `a' < l' ≤ s.c''` be levels such that the sublevel of `s.ft 1` at `l'`
lies in `s.O'`, `l'` is a regular value of `s.ft 1`, and every critical point of `s.ft 1` with
value at least `l'` lies in `{f₀ > b}`, as
`SymplecticGeometry.SteinStage.exists_steinSublevelStep` gives for `l'` in its margin. Then the
end `(s.ωt 1, s.Xt 1, s.ft 1)` of the step, Stein for `s.J'` on `s.O'`, is a stage with levels
`a'`, `l'` and `s.c''`, and rate `S.μ + s.μ`. -/
def next {p : M} (hpc : S.c'' < f₀ p) {b : ℝ} (s : SteinSublevelStep S.J S.σ S.X S.f S.a b p)
    {a' l' : ℝ} (ha'l' : a' < l') (hl'c : l' ≤ s.c'') (hl'O : s.ft 1 ⁻¹' Iic l' ⊆ s.O')
    (hl' : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (s.ft 1) l')
    (hcrit : criticalPoints 𝓘(ℝ, E) (s.ft 1) ∩ s.ft 1 ⁻¹' Ici l' ⊆ f₀ ⁻¹' Ioi b) :
    SteinStage ω₀ X₀ f₀ :=
  have hSc : S.c'' < s.c'' := hpc.trans (S.apply_lt_c''_of_steinSublevelStep hpc s)
  have hle {x : M} (hx : s.c'' ≤ f₀ x) : S.f x = f₀ x := S.f_apply_of_le (hSc.le.trans hx)
  { σ := s.ωt 1
    X := s.Xt 1
    f := s.ft 1
    isWeinsteinStructure := s.isWeinsteinStructure_one
    J := s.J'
    O := s.O'
    isSteinStructureOn := s.isSteinStructureOn
    a := a'
    l := l'
    c'' := s.c''
    μ := S.μ + s.μ
    a_lt_l := ha'l'
    l_le_c'' := hl'c
    preimage_Iic_l_subset := hl'O
    isRegularValue_l := hl'
    σ_apply_of_le := fun {x} hx ↦ by
      rw [s.ωt_apply_of_le 1 ((hle hx).symm ▸ hx), S.σ_apply_of_le (hSc.le.trans hx), smul_smul,
        ← Real.exp_add]
      simp [add_comm]
    X_apply_of_le := fun {x} hx ↦ by
      rw [s.Xt_apply_of_le 1 ((hle hx).symm ▸ hx), S.X_apply_of_le (hSc.le.trans hx)]
    f_apply_of_le := fun {x} hx ↦ by
      rw [s.ft_apply_of_le 1 ((hle hx).symm ▸ hx), hle hx]
    apply_le_of_lt := fun {x} hx ↦ by
      refine s.ft_apply_le_of_le 1 ?_
      rcases le_or_gt S.c'' (f₀ x) with h | h
      · exact (S.f_apply_of_le h).trans_le hx.le
      · exact (S.apply_le_of_lt h).trans hSc.le
    criticalPoints_inter_preimage_Ici_subset := fun _ hx ↦ s.c''_lt.trans (hcrit hx) }

section next

variable {p : M} (hpc : S.c'' < f₀ p) {b : ℝ} (s : SteinSublevelStep S.J S.σ S.X S.f S.a b p)
  {a' l' : ℝ} (ha'l' : a' < l') (hl'c : l' ≤ s.c'') (hl'O : s.ft 1 ⁻¹' Iic l' ⊆ s.O')
  (hl' : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (s.ft 1) l')
  (hcrit : criticalPoints 𝓘(ℝ, E) (s.ft 1) ∩ s.ft 1 ⁻¹' Ici l' ⊆ f₀ ⁻¹' Ioi b)

@[simp] theorem next_σ : (S.next hpc s ha'l' hl'c hl'O hl' hcrit).σ = s.ωt 1 := (rfl)
@[simp] theorem next_X : (S.next hpc s ha'l' hl'c hl'O hl' hcrit).X = s.Xt 1 := (rfl)
@[simp] theorem next_f : (S.next hpc s ha'l' hl'c hl'O hl' hcrit).f = s.ft 1 := (rfl)
@[simp] theorem next_J : (S.next hpc s ha'l' hl'c hl'O hl' hcrit).J = s.J' := (rfl)
@[simp] theorem next_O : (S.next hpc s ha'l' hl'c hl'O hl' hcrit).O = s.O' := (rfl)
@[simp] theorem next_a : (S.next hpc s ha'l' hl'c hl'O hl' hcrit).a = a' := (rfl)
@[simp] theorem next_l : (S.next hpc s ha'l' hl'c hl'O hl' hcrit).l = l' := (rfl)
@[simp] theorem next_c'' : (S.next hpc s ha'l' hl'c hl'O hl' hcrit).c'' = s.c'' := (rfl)
@[simp] theorem next_μ : (S.next hpc s ha'l' hl'c hl'O hl' hcrit).μ = S.μ + s.μ := (rfl)

end next

end SteinStage

end SymplecticGeometry

end
