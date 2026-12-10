/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
import SymplecticGeometry.Data.Set.Function
import SymplecticGeometry.Geometry.Manifold.RegularValue.CriticalSet
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Homotopy.Collar.Top
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.SteinSublevelIsotopy
import SymplecticGeometry.Topology.Order.Sublevel

/-!
# A Stein structure across one critical level

Cieliebak–Eliashberg's Theorem 13.6 is proved one critical level at a time: starting from a
Weinstein structure `(σ, X, f)` that is the Stein structure of `f` for an almost complex structure
`J` on an open set around a regular sublevel below a critical point `p`, a Weinstein homotopy
makes it the Stein structure of its function, for a new almost complex structure, on an open set
around a sublevel `{f ≤ m}` with `m > f p`. This file holds the outcome of one such step, and
proves that it exists. Only the case of a point as parameter space is proved, and the function is
not kept fixed.

The proof puts two results together. The first,
`IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_preimage_Iic_eq`
(`Weinstein/Handle/SteinSublevelIsotopy.lean`), gives a homotopy that ends Stein around
`{f ≤ m}`, keeps this sublevel along a path `d` of regular values, and moves the function only by
the constant `d t - m` near the level `{f = m}`. The second,
`SymplecticGeometry.IsWeinsteinHomotopy.exists_isWeinsteinHomotopy_exp_smul_above`
(`Weinstein/Handle/Homotopy/Collar/Top.lean`), replaces that homotopy above a collar
`{c' ≤ f ≤ c''}` by the constant structure with a scaled form and keeps it below `c'`. The end is
then still Stein on the part `{f < c'}` of the open set that the first result gives.

## Main declarations

* `SymplecticGeometry.SteinSublevelStep J σ X f a b p`: the data and properties that one step
  produces. Its fields are the Weinstein homotopy `t ↦ (ωt t, Xt t, ft t)` from `(σ, X, f)`, a
  neighbourhood `U` of `{f ≤ a}` on which it is fixed, a marked level `m` and a level `c''` with
  `f p < m < c'' < b`, above which the function and the field are fixed and the form is scaled by
  `exp (μ t)`, a smooth path `ρ` of regular values of `ft t` in `(f p, m]` whose sublevels are
  `{f ≤ m}` throughout, and an almost complex structure `J'`, equal to `J` on an open set `V`
  around `{f ≤ a}`, for which the end structure is a Stein structure on an open set `O'` around
  `{f ≤ m}`.
* `IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_sublevel`: a step exists
  for every `a < l`, when the structure is Stein on an open set around `{f ≤ l}`, `l` and `b` are
  regular values of `f`, and `p` is a nondegenerate critical point, the only one with value in
  `[l, b]`.
* `SymplecticGeometry.SteinSublevelStep.isRegularValue_ft`: the barriers of a step. Every regular
  value of `f` outside `Ioc a c''` is a regular value of every `ft t`, as asked by
  `SymplecticGeometry.IsWeinsteinHomotopy.trans_of_isRegularValue` with `f₀ = f` and
  `S = Ioc a c''`.
* `SymplecticGeometry.SteinSublevelStep.ft_apply_of_apply_le` (and the same for the form, the
  field and `J'`), `SymplecticGeometry.SteinSublevelStep.le_ft_apply_of_le` and
  `SymplecticGeometry.SteinSublevelStep.lt_ft_apply`: a step fixes the sublevel `{f ≤ a}`
  pointwise, keeps `{f ≥ v}` at least `v` for every `v ≤ a`, and keeps `{f > a}` above `a`.
* `SymplecticGeometry.SteinSublevelStep.preimage_Iic_ft_of_le` and
  `SymplecticGeometry.SteinSublevelStep.preimage_Iio_ft_of_le`: at every level `v ≤ a`, each
  function of a step has the sublevel sets of `f`.
* `SymplecticGeometry.SteinSublevelStep.exists_pos_forall_mem_Ioo_preimage_Iic_subset`: what a
  step hands the next one. Every level `l'` slightly above `ρ 1` has its sublevel of `ft 1` inside
  `O'`, is a regular value of `ft 1`, and the critical points of `ft 1` at or above `l'` are those
  of `f` above `b`.

The existence theorem gives the outcome of steps 1 to 12 of the library's proof of
Proposition 13.12 of [CieliebakEliashberg2012], which follows the proof of their Theorem 13.6
with a point as parameter space. Its proof adds step 11 and the end of step 12 to the result of
step 10. Unlike Proposition 13.12, which keeps a given integrable structure on the whole
cobordism, it ends Stein for a new almost complex structure `J'`, and it does not give the
functions as `f` composed with a diffeotopy.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

open Set TopologicalSpace TauCeti TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **One step of a Stein structure across a critical level.** For an almost complex structure
`J`, a two-form `σ`, a vector field `X` and a function `f` on `M`, levels `a` and `b` and a point
`p`, this bundles a Weinstein homotopy `t ↦ (ωt t, Xt t, ft t)` starting at `(σ, X, f)` (the
parent `SymplecticGeometry.WeinsteinHomotopyFrom σ X f`), a set `U`, levels `m`, `c''` and a
constant `μ`, a path `ρ : [0, 1] → ℝ`, an almost complex structure `J'` and open sets
`O'` and `V` of `M`, such that:
* the homotopy is fixed on `U`, a neighbourhood of `{f ≤ a}`;
* every critical point of every `ft t` is a critical point of `f`;
* `f p < m < c'' < b`, and on `{f ≥ c''}` the function and the field are fixed while the form at
  time `t` is `exp (μ t) • σ`;
* every `ft t` maps the band `{a < f ≤ c''}` into `Ioc a c''`;
* `ρ` is smooth, `ρ 0 = m` and `f p < ρ t ≤ m`; each `ρ t` is a regular value of `ft t`, with
  `{ft t ≤ ρ t} = {f ≤ m}`; and `ft 1 p < ρ 1`;
* `(J', ωt 1, Xt 1, ft 1)` is a Stein structure on `O'`, which contains `{f ≤ m}`;
* `J'` equals `J` on `V`, which contains `{f ≤ a}`.

When `p` is the only critical point of `f` in `f ⁻¹' Icc l b` for some `l > a`, the critical
points of `ft 1` in `{f ≤ m}` are therefore among `p` and the critical points of `f` below `l`. -/
structure SteinSublevelStep (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M)
    (σ : SmoothTwoForm 𝓘(ℝ, E) M) (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) (f : M → ℝ)
    (a b : ℝ) (p : M) extends WeinsteinHomotopyFrom σ X f where
  /-- The set near `{f ≤ a}` on which the homotopy is fixed. -/
  U : Set M
  /-- The set `U` is a neighbourhood of `{f ≤ a}`. -/
  U_mem_nhdsSet : U ∈ 𝓝ˢ (f ⁻¹' Iic a)
  /-- The forms are fixed on `U`. -/
  ωt_apply_of_mem (t : unitInterval) {x : M} (hx : x ∈ U) : (ωt t).val x = σ.val x
  /-- The fields are fixed on `U`. -/
  Xt_apply_of_mem (t : unitInterval) {x : M} (hx : x ∈ U) : Xt t x = X x
  /-- The functions are fixed on `U`. -/
  ft_apply_of_mem (t : unitInterval) {x : M} (hx : x ∈ U) : ft t x = f x
  /-- No critical point is created. -/
  criticalPoints_subset (t : unitInterval) :
    criticalPoints 𝓘(ℝ, E) (ft t) ⊆ criticalPoints 𝓘(ℝ, E) f
  /-- The marked level. -/
  m : ℝ
  /-- The level above which the function and the field are fixed. -/
  c'' : ℝ
  /-- The rate at which the form is scaled above `c''`. -/
  μ : ℝ
  /-- The marked level lies above the critical value `f p`. -/
  apply_lt_m : f p < m
  /-- The marked level lies below `c''`. -/
  m_lt_c'' : m < c''
  /-- The level `c''` lies below `b`. -/
  c''_lt : c'' < b
  /-- Above `c''` the form at time `t` is `σ` scaled by `exp (μ t)`. -/
  ωt_apply_of_le (t : unitInterval) {x : M} (hx : c'' ≤ f x) :
    (ωt t).val x = Real.exp (μ * t) • σ.val x
  /-- The fields are fixed above `c''`. -/
  Xt_apply_of_le (t : unitInterval) {x : M} (hx : c'' ≤ f x) : Xt t x = X x
  /-- The functions are fixed above `c''`. -/
  ft_apply_of_le (t : unitInterval) {x : M} (hx : c'' ≤ f x) : ft t x = f x
  /-- Every function of the homotopy maps the band `{a < f ≤ c''}` into `Ioc a c''`. -/
  mapsTo (t : unitInterval) : MapsTo (ft t) (f ⁻¹' Ioc a c'') (Ioc a c'')
  /-- The path of the marked level. -/
  ρ : unitInterval → ℝ
  /-- The path of the marked level is smooth. -/
  contMDiff_ρ : ContMDiff (𝓡∂ 1) 𝓘(ℝ) (⊤ : ℕ∞) ρ
  /-- The path of the marked level starts at `m`. -/
  ρ_zero : ρ 0 = m
  /-- The marked level stays above `f p`. -/
  apply_lt_ρ (t : unitInterval) : f p < ρ t
  /-- The marked level does not rise above `m`. -/
  ρ_le (t : unitInterval) : ρ t ≤ m
  /-- The marked level at time `t` is a regular value of `ft t`. -/
  isRegularValue_ρ (t : unitInterval) : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) (ρ t)
  /-- The sublevel of `ft t` at the marked level is `{f ≤ m}` at every time. -/
  preimage_Iic_ρ (t : unitInterval) : ft t ⁻¹' Iic (ρ t) = f ⁻¹' Iic m
  /-- At the end, `p` lies below the marked level. -/
  ft_one_apply_lt : ft 1 p < ρ 1
  /-- The almost complex structure of the end. -/
  J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) M
  /-- The open set on which the end structure is Stein. -/
  O' : Opens M
  /-- The open set `O'` contains `{f ≤ m}`. -/
  preimage_Iic_m_subset : f ⁻¹' Iic m ⊆ O'
  /-- The end structure is the Stein structure of `ft 1` for `J'` on `O'`. -/
  isSteinStructureOn : IsSteinStructureOn J' (ωt 1) (Xt 1) (ft 1) O'
  /-- The open set around `{f ≤ a}` on which `J'` equals `J`. -/
  V : Opens M
  /-- The open set `V` contains `{f ≤ a}`. -/
  preimage_Iic_a_subset : f ⁻¹' Iic a ⊆ V
  /-- The almost complex structure `J'` equals `J` on `V`. -/
  toEndomorphism_eq (x : M) (hx : x ∈ V) : J'.toEndomorphism x = J.toEndomorphism x

/-- **A Stein structure across one critical level.** Let `(σ, X, f)` be a Weinstein structure on
a Hausdorff manifold which is the Stein structure of `f` for an almost complex structure `J` on
an open set `O ⊇ {f ≤ l}`, with `l` and `b` regular values of `f`, and let `p` be a
nondegenerate critical point of `f`, the only critical point with value in `[l, b]`. Then for
every `a < l` there is a step `SteinSublevelStep J σ X f a b p`: a Weinstein homotopy from
`(σ, X, f)`, fixed near `{f ≤ a}`, and on `{f ≥ c''}` for a level `c'' < b` up to a scaling of
the form, which creates no critical point and keeps the sublevel `{f ≤ m}` of a level `m > f p`
along a path of regular values, and which ends as the Stein structure of its function, on an
open set around `{f ≤ m}`, for an almost complex structure that equals `J` near `{f ≤ a}`. -/
theorem IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_sublevel
    [T2Space M] {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ} {O : Opens M}
    (hW : IsWeinsteinStructure σ X f) (hS : IsSteinStructureOn J σ X f O) {l b : ℝ}
    (hlO : f ⁻¹' Iic l ⊆ O) (hl : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f l)
    (hb : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f b) {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hcrit : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc l b = {p}) {a : ℝ} (ha : a < l) :
    Nonempty (SteinSublevelStep J σ X f a b p) := by
  have hcont : Continuous f := hW.isGeneralizedMorse.contMDiff.continuous
  have hpIcc : f p ∈ Icc l b :=
    (show p ∈ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc l b from hcrit ▸ rfl).2
  have hpb : f p < b := hpIcc.2.lt_of_ne fun h ↦
    isRegularValue_iff_notMem_image_criticalPoints.1 hb ⟨p, hp.mem_criticalPoints, h⟩
  obtain ⟨m, hpm, hmb⟩ := exists_between hpb
  /- Step 10: the homotopy that keeps the marked sublevel `{f ≤ m}`. -/
  obtain ⟨ωt, Xt, ft, hH, hω0, hX0, hf0, ⟨U, hU, hUfix⟩, -, hlow, hcritH, d, hd, hd0, hdm, hreg,
      hp1, ⟨V, hV, hVeq⟩, J', O', hO', hS', G, hG, hJ'⟩ :=
    hW.exists_isWeinsteinHomotopy_isSteinStructureOn_preimage_Iic_eq hS hlO hl hp hcrit ha hpm
      hmb.le
  -- No critical point of `f` has its value in `(m, b)`.
  have hcritm : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioo m b = ∅ := by
    refine eq_empty_of_forall_notMem fun x ⟨hx, hxm, hxb⟩ ↦ ?_
    have hxp : x ∈ ({p} : Set M) :=
      hcrit ▸ ⟨hx, (hpIcc.1.trans hpm.le).trans hxm.le, hxb.le⟩
    rw [mem_singleton_iff.1 hxp] at hxm
    exact (lt_irrefl _) (hpm.trans hxm)
  have hFd (t : unitInterval) (x : M) (hx : f x ≤ m) : ft t x ≤ d t :=
    (Set.ext_iff.1 (hreg t).2 x).2 hx
  /- Step 11: the scaled top above a collar `{c' ≤ f ≤ c''}`. -/
  obtain ⟨c', c'', C, hmc', hc'c'', hc''b, ω', X', F, hH', hω'0, hX'0, hF0, hbelow, habove,
      hFc'', hdF, hcritF⟩ :=
    hH.exists_isWeinsteinHomotopy_exp_smul_above hf0 hmb hcritm hd (fun t ↦ (hdm t).2)
      isOpen_interior (subset_interior_iff_mem_nhdsSet.2 hV)
      (fun t x hx ↦ hVeq t x (interior_subset hx)) hFd
  rw [hω0, hX0] at habove
  have hac' : a < c' := by linarith [hpIcc.1]
  have hFU (t : unitInterval) (x : M) (hx : x ∈ U ∩ hW.sublevelOpens c') :
      (ω' t).val x = σ.val x ∧ X' t x = X x ∧ F t x = f x := by
    obtain ⟨h₁, h₂, h₃⟩ := hbelow t x (hW.mem_sublevelOpens.1 hx.2).le
    obtain ⟨k₁, k₂, k₃⟩ := hUfix t x hx.1
    exact ⟨h₁.trans k₁, h₂.trans k₂, h₃.trans k₃⟩
  -- The sublevel of `F t` at `d t` is that of `ft t`, as `F t > d t` on `{f ≥ c'}`.
  have hFpre (t : unitInterval) : F t ⁻¹' Iic (d t) = f ⁻¹' Iic m := by
    rw [← (hreg t).2]
    ext x
    rcases lt_or_ge (f x) c' with hx | hx
    · simp only [mem_preimage, mem_Iic, (hbelow t x hx.le).2.2]
    · have h₂ : x ∉ ft t ⁻¹' Iic (d t) := by
        rw [(hreg t).2]
        exact fun h ↦ (mem_Iic.1 h).not_gt (hmc'.trans_le hx)
      exact iff_of_false (hdF t x hx).not_ge h₂
  /- End of step 12: the end structure stays Stein on the part `{f < c'}` of `O'`. -/
  refine ⟨{
    ωt := ω'
    Xt := X'
    ft := F
    isWeinsteinHomotopy := hH'
    ωt_zero := hω'0.trans hω0
    Xt_zero := hX'0.trans hX0
    ft_zero := hF0
    U := U ∩ hW.sublevelOpens c'
    U_mem_nhdsSet := Filter.inter_mem hU (hW.sublevelOpens_mem_nhdsSet
      fun x hx ↦ (mem_Iic.1 hx).trans_lt hac')
    ωt_apply_of_mem := fun t x hx ↦ (hFU t x hx).1
    Xt_apply_of_mem := fun t x hx ↦ (hFU t x hx).2.1
    ft_apply_of_mem := fun t x hx ↦ (hFU t x hx).2.2
    criticalPoints_subset := fun t x hx ↦ by
      rcases hcritF t hx with h | h
      exacts [hcritH t h.1, h.1]
    m := m
    c'' := c''
    μ := C
    apply_lt_m := hpm
    m_lt_c'' := hmc'.trans hc'c''
    c''_lt := hc''b
    ωt_apply_of_le := fun t x hx ↦ (habove t x hx).1
    Xt_apply_of_le := fun t x hx ↦ (habove t x hx).2.1
    ft_apply_of_le := fun t x hx ↦ (habove t x hx).2.2
    mapsTo := fun t x hx ↦ ⟨?_, hFc'' t x hx.2⟩
    ρ := d
    contMDiff_ρ := hd
    ρ_zero := hd0
    apply_lt_ρ := fun t ↦ (hdm t).1
    ρ_le := fun t ↦ (hdm t).2
    isRegularValue_ρ := fun t ↦ ?_
    preimage_Iic_ρ := hFpre
    ft_one_apply_lt := by
      rw [(hbelow 1 p (by linarith)).2.2]
      exact hp1
    J' := J'
    O' := O' ⊓ hW.sublevelOpens c'
    preimage_Iic_m_subset := fun x hx ↦
      ⟨hO' hx, hW.mem_sublevelOpens.2 ((mem_Iic.1 hx).trans_lt hmc')⟩
    isSteinStructureOn := (hS'.mono inf_le_left).congr (fun _ _ ↦ rfl)
      (fun x hx ↦ (hbelow 1 x (hW.mem_sublevelOpens.1 hx.2).le).1)
      (fun x hx ↦ (hbelow 1 x (hW.mem_sublevelOpens.1 hx.2).le).2.1)
      (fun x hx ↦ (hbelow 1 x (hW.mem_sublevelOpens.1 hx.2).le).2.2)
    V := G
    preimage_Iic_a_subset := hG
    toEndomorphism_eq := hJ' }⟩
  · -- Below `c'` the function is `ft t`, which stays above `a`; above, it exceeds `d t > a`.
    rcases le_or_gt (f x) c' with h | h
    · rw [(hbelow t x h).2.2]
      exact hlow t x hx.1
    · linarith [hdF t x h.le, (hdm t).1, hpIcc.1]
  · -- The level `d t` of `F t` lies in `{f < c'}`, where `F t = ft t`.
    refine (hreg t).1.of_eqOn_compl (isClosed_Ici.preimage hcont)
      (fun x hx ↦ (hbelow t x (le_of_lt (not_le.1 hx))).2.2) ?_
    rintro ⟨x, hx, hxd⟩
    exact (hdF t x hx).ne' hxd

namespace SteinSublevelStep

variable {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
  {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ} {a b : ℝ} {p : M}
  (s : SteinSublevelStep J σ X f a b p)

/-- The form of the homotopy at time `t` is fixed at every point of `{f ≤ a}`. -/
theorem ωt_apply_of_apply_le (t : unitInterval) {x : M} (hx : f x ≤ a) :
    (s.ωt t).val x = σ.val x :=
  s.ωt_apply_of_mem t (subset_of_mem_nhdsSet s.U_mem_nhdsSet hx)

/-- The field of the homotopy at time `t` is fixed at every point of `{f ≤ a}`. -/
theorem Xt_apply_of_apply_le (t : unitInterval) {x : M} (hx : f x ≤ a) : s.Xt t x = X x :=
  s.Xt_apply_of_mem t (subset_of_mem_nhdsSet s.U_mem_nhdsSet hx)

/-- The function of the homotopy at time `t` is fixed at every point of `{f ≤ a}`. -/
theorem ft_apply_of_apply_le (t : unitInterval) {x : M} (hx : f x ≤ a) : s.ft t x = f x :=
  s.ft_apply_of_mem t (subset_of_mem_nhdsSet s.U_mem_nhdsSet hx)

/-- The almost complex structure `J'` of the end equals `J` at every point of `{f ≤ a}`. -/
theorem toEndomorphism_eq_of_apply_le {x : M} (hx : f x ≤ a) :
    s.J'.toEndomorphism x = J.toEndomorphism x :=
  s.toEndomorphism_eq x (s.preimage_Iic_a_subset hx)

/-- Every function of the homotopy stays at most `c''` where `f` does: on `{f ≤ a}` it is `f`,
and it maps the band `{a < f ≤ c''}` into `Ioc a c''`. -/
theorem ft_apply_le_of_le (t : unitInterval) {x : M} (hx : f x ≤ s.c'') : s.ft t x ≤ s.c'' := by
  rcases le_or_gt (f x) a with h | h
  · rw [s.ft_apply_of_apply_le t h]
    exact hx
  · exact (s.mapsTo t ⟨h, hx⟩).2

/-- Every function of the homotopy stays above `a` where `f` does: it maps the band
`{a < f ≤ c''}` into `Ioc a c''`, and above `c''` it is `f`. -/
theorem lt_ft_apply (t : unitInterval) {x : M} (hx : a < f x) : a < s.ft t x := by
  rcases le_or_gt (f x) s.c'' with h | h
  · exact (s.mapsTo t ⟨hx, h⟩).1
  · rw [s.ft_apply_of_le t h.le]
    exact hx

/-- At every level `v ≤ a`, every function of the homotopy has the sublevel set of `f`: it is
`f` on `{f ≤ a}`, and stays above `a` where `f` does. -/
theorem preimage_Iic_ft_of_le (t : unitInterval) {v : ℝ} (hv : v ≤ a) :
    s.ft t ⁻¹' Iic v = f ⁻¹' Iic v :=
  Set.EqOn.preimage_eq_of_subset (s := Iic a) (fun _ ↦ s.ft_apply_of_apply_le t)
    (Iic_subset_Iic.2 hv)
    fun _ h hx ↦ (hv.trans_lt (s.lt_ft_apply t (not_le.1 h))).not_ge hx

/-- At every level `v ≤ a`, every function of the homotopy has the strict sublevel set of `f`. -/
theorem preimage_Iio_ft_of_le (t : unitInterval) {v : ℝ} (hv : v ≤ a) :
    s.ft t ⁻¹' Iio v = f ⁻¹' Iio v :=
  Set.EqOn.preimage_eq_of_subset (s := Iic a) (fun _ ↦ s.ft_apply_of_apply_le t)
    (Iio_subset_Iic_self.trans (Iic_subset_Iic.2 hv))
    fun _ h hx ↦ (hv.trans_lt (s.lt_ft_apply t (not_le.1 h))).le.not_gt hx

/-- At every level `v ≤ a`, every function of the homotopy stays at least `v` where `f` does. -/
theorem le_ft_apply_of_le (t : unitInterval) {v : ℝ} (hv : v ≤ a) {x : M} (hx : v ≤ f x) :
    v ≤ s.ft t x :=
  not_lt.1 fun h ↦ hx.not_gt ((s.preimage_Iio_ft_of_le t hv).le h)

/-- **The barriers of a step.** Every regular value `v` of `f` outside `Ioc a c''` is a regular
value of every function `ft t` of the homotopy. A level `v ≤ a` is taken by `ft t` only where
`f ≤ a`, near which `ft t = f`; a level `v > c''` only where `f > c''`, where `ft t = f`. -/
theorem isRegularValue_ft {v : ℝ} (hv : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f v)
    (hvS : v ∉ Ioc a s.c'') (t : unitInterval) : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (s.ft t) v := by
  rcases le_or_gt v a with hva | hva
  · -- Near `{f ≤ a}` the function `ft t` is `f`, and above `a` it stays above `a`.
    exact hv.of_eqOn_nhdsSet_of_lt hva s.U_mem_nhdsSet (fun x hx ↦ s.ft_apply_of_mem t hx)
      fun x hx ↦ s.lt_ft_apply t hx
  · -- Above `c''` the function `ft t` is `f`, and on `{f ≤ c''}` it stays at most `c''`.
    have hvc : s.c'' < v := lt_of_not_ge fun h ↦ hvS ⟨hva, h⟩
    exact hv.of_eqOn_of_le hvc (fun x hx ↦ s.ft_apply_of_le t (le_of_lt hx))
      fun x hx ↦ s.ft_apply_le_of_le t hx

/-- **The next level after a step.** Let `p` be the only critical point of `f` with value in
`[l, b]`. Then there is `δ > 0` with `ρ 1 + δ ≤ c''` such that every level `l'` in
`(ρ 1, ρ 1 + δ)` satisfies:
* the sublevel `{ft 1 ≤ l'}` lies in the open set `O'` on which the end structure is Stein;
* `l'` is a regular value of `ft 1`;
* the critical points of `ft 1` in `{ft 1 ≥ l'}` are exactly the critical points of `f` in
  `{f > b}`.

At these points `ft 1 = f`, by `SymplecticGeometry.SteinSublevelStep.ft_apply_of_le`, since
`c'' < b`. The level `l'` and the remaining critical points are what the next step needs. -/
theorem exists_pos_forall_mem_Ioo_preimage_Iic_subset {l : ℝ}
    (hcrit : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc l b = {p}) :
    ∃ δ > 0, s.ρ 1 + δ ≤ s.c'' ∧ ∀ l' ∈ Ioo (s.ρ 1) (s.ρ 1 + δ),
      s.ft 1 ⁻¹' Iic l' ⊆ s.O' ∧ IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (s.ft 1) l' ∧
      criticalPoints 𝓘(ℝ, E) (s.ft 1) ∩ s.ft 1 ⁻¹' Ici l' =
        criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioi b := by
  have hW := s.isWeinsteinStructure_one
  have hcont : Continuous (s.ft 1) := hW.isGeneralizedMorse.contMDiff.continuous
  have hfcont : Continuous f :=
    s.isWeinsteinStructure_start.isGeneralizedMorse.contMDiff.continuous
  have hρc : s.ρ 1 < s.c'' := (s.ρ_le 1).trans_lt s.m_lt_c''
  -- A uniform margin above the compact sublevel `{ft 1 ≤ ρ 1} = {f ≤ m}` inside `O'`.
  obtain ⟨δ, hδ, hδc, hδO⟩ := exists_pos_sublevel_subset_of_isCompact_preimage_Icc hcont hρc
    (hW.isProperMap.isCompact_preimage isCompact_Icc)
    (s.O'.isOpen.mem_nhdsSet.2 ((s.preimage_Iic_ρ 1).trans_subset s.preimage_Iic_m_subset))
  have hpl : l ≤ f p := (show p ∈ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc l b from hcrit ▸ rfl).2.1
  -- The critical points of `ft 1` above a level `l' ∈ (ρ 1, b]`.
  have hkey (l' : ℝ) (h₁ : s.ρ 1 < l') (h₂ : l' ≤ b) :
      criticalPoints 𝓘(ℝ, E) (s.ft 1) ∩ s.ft 1 ⁻¹' Ici l' =
        criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioi b := by
    ext x
    constructor
    · -- Such a point lies outside `{f ≤ m}`, so above `f p`, and `p` is the only critical
      -- point of `f` with value in `[l, b]`.
      rintro ⟨hx, hxl⟩
      have hxm : s.m < f x := lt_of_not_ge fun h ↦
        (show s.ft 1 x ≤ s.ρ 1 from (Set.ext_iff.1 (s.preimage_Iic_ρ 1) x).2 h).not_gt
          (h₁.trans_le hxl)
      have hxf := s.criticalPoints_subset 1 hx
      refine ⟨hxf, lt_of_not_ge fun hxb ↦ ?_⟩
      have hxp : x ∈ ({p} : Set M) := hcrit ▸ ⟨hxf, hpl.trans (s.apply_lt_m.trans hxm).le, hxb⟩
      rw [mem_singleton_iff.1 hxp] at hxm
      exact hxm.not_gt s.apply_lt_m
    · -- Above `c''` the function `ft 1` is `f`, on an open set.
      rintro ⟨hx, hxb⟩
      have hc : s.c'' < f x := s.c''_lt.trans hxb
      have heq : s.ft 1 =ᶠ[𝓝 x] f :=
        (hfcont.continuousAt.eventually_const_lt hc).mono fun y hy ↦
          s.ft_apply_of_le 1 hy.le
      refine ⟨heq.mem_criticalPoints_iff.2 hx, ?_⟩
      rw [mem_preimage, mem_Ici, s.ft_apply_of_le 1 hc.le]
      exact h₂.trans hxb.le
  refine ⟨δ, hδ, by linarith, fun l' ⟨h₁, h₂⟩ ↦ ?_⟩
  have hl'b : l' ≤ b := by linarith [s.c''_lt]
  refine ⟨fun x hx ↦ hδO (show s.ft 1 x ≤ s.ρ 1 + δ from (mem_Iic.1 hx).trans h₂.le),
    isRegularValue_iff_notMem_image_criticalPoints.2 ?_, hkey l' h₁ hl'b⟩
  -- A critical point on the level `l'` would be one of `f` above `b`, where `ft 1 = f > b`.
  rintro ⟨x, hx, hxl⟩
  have hx' : b < f x := by
    have h : x ∈ criticalPoints 𝓘(ℝ, E) (s.ft 1) ∩ s.ft 1 ⁻¹' Ici l' := ⟨hx, hxl.ge⟩
    rw [hkey l' h₁ hl'b] at h
    exact h.2
  have hxb : b < s.ft 1 x := (s.ft_apply_of_le 1 (s.c''_lt.trans hx').le).symm ▸ hx'
  linarith

end SteinSublevelStep

end SymplecticGeometry

end
