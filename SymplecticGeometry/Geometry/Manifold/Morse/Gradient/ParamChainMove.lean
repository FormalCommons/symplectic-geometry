/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainChart

/-!
# Moving the last exit point of a chain of a parametrization when earlier boxes may be broken

`SymplecticGeometry.BoxChainData.HasChainExitGraphs.exists_update_negGradientFlow_eq_of_nonpos`
and `…_of_nonneg` (`ParamChainChart.lean`) move the last exit point of a value `P (τ, y, v)` of a
parametrization with exit graphs along its orbit, and find the moved chain again as a value of
`P`, when every box parameter `τ j` is positive. Their uniqueness step,
`SymplecticGeometry.BoxChainData.eq_of_mem_paramChains_of_chainEnd_eq`, goes back from the last
box and needs equal entrance points at each box of parameter `0`, which a general
`SymplecticGeometry.BoxChainData.IsParamChart` does not give.

This file allows the parameters of the first `k` boxes to vanish, while the last one stays
positive, under one more property of `P`,
`SymplecticGeometry.BoxChainData.IsDeterminedByLastEntrance`: two values of `P` with the same
`y` and the same first `k` box parameters whose last pieces enter box `k` at the same point have
the same first point and the same first `k` pieces. Two last pieces with the same positive
parameter and the same exit point have the same entrance point, whatever their entrance discs
(`SymplecticGeometry.BoxChainData.fst_eq_of_mem_boxPieces_of_snd_eq`), and the property then
gives the rest of the chain. Unlike the theorems for positive parameters, these need no condition
on how the disc `Γ k` depends on its box parameter.

When the last box parameter vanishes, the last piece enters box `k` at a point that depends on
the first point and the first `k` pieces, and leaves it at the point read from `(0, v)`. For
this case the file defines a second property of `P`,
`SymplecticGeometry.BoxChainData.IsIndependentOfExitAtBrokenLast`: the first point and the first
`k` pieces do not depend on `v`. The chart at box `0` has it.

## Main definitions

* `SymplecticGeometry.BoxChainData.IsDeterminedByLastEntrance`: the first point and the first
  `k` pieces of a value of `P` are determined by `y`, the first `k` box parameters and the
  entrance point of the last piece.
* `SymplecticGeometry.BoxChainData.IsIndependentOfExitAtBrokenLast`: when the last box parameter
  vanishes, the first point and the first `k` pieces of a value of `P` do not depend on the
  unstable vector `v`, which gives the exit point of the last piece.

## Main results

* `SymplecticGeometry.BoxChainData.isDeterminedByLastEntrance_zero`: every map whose values are
  chains through one box has the property `IsDeterminedByLastEntrance`, since the first point
  is the entrance point moved back by the transition time `D.T 0`.
* `SymplecticGeometry.BoxChainData.isIndependentOfExitAtBrokenLast_zero`: a map whose values at
  `τ = 0` are the broken chains of `SymplecticGeometry.BoxChainData.exists_isParamChart_zero`
  has the property `IsIndependentOfExitAtBrokenLast`.
* `BoxChainData.IsDeterminedByLastEntrance.exists_update_negGradientFlow_eq_of_nonpos`,
  `BoxChainData.IsDeterminedByLastEntrance.exists_update_negGradientFlow_eq_of_nonneg`:
  the theorems `exists_update_negGradientFlow_eq_of_nonpos` and `…_of_nonneg` for box parameters
  `τ ∈ [0, a] ^ (k + 1)` with `0 < τ k`, under `IsDeterminedByLastEntrance`.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Metric Set TauCeti
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} (D : BoxChainData g hf)
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}

/-- **A map to chains whose first pieces are determined by the last entrance point.** On the
cube `[0, a] ^ (k + 1) × S × closedBall 0 (r k)`, two values `P (τ, y, v)` and `P (τ', y, v')`
with `Fin.init τ = Fin.init τ'` whose last pieces enter box `k` at the same point have the same
first point and the same first `k` pieces. -/
def IsDeterminedByLastEntrance {Y : Type*} (k : ℕ) (a : ℝ) (S : Set Y)
    (P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)) : Prop :=
  ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ τ' ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a),
    Fin.init τ = Fin.init τ' → ∀ y ∈ S, ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k),
      ∀ v' ∈ closedBall (0 : (D.B k).unstable) (D.r k),
        ((P (τ, y, v)).2.2 (Fin.last k)).1 = ((P (τ', y, v')).2.2 (Fin.last k)).1 →
          (P (τ, y, v)).1 = (P (τ', y, v')).1 ∧
            Fin.init (P (τ, y, v)).2.2 = Fin.init (P (τ', y, v')).2.2

theorem isDeterminedByLastEntrance_def {Y : Type*} (k : ℕ) (a : ℝ) (S : Set Y)
    (P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)) :
    D.IsDeterminedByLastEntrance k a S P ↔
      ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a),
        ∀ τ' ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a),
        Fin.init τ = Fin.init τ' → ∀ y ∈ S, ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k),
          ∀ v' ∈ closedBall (0 : (D.B k).unstable) (D.r k),
            ((P (τ, y, v)).2.2 (Fin.last k)).1 = ((P (τ', y, v')).2.2 (Fin.last k)).1 →
              (P (τ, y, v)).1 = (P (τ', y, v')).1 ∧
                Fin.init (P (τ, y, v)).2.2 = Fin.init (P (τ', y, v')).2.2 :=
  Iff.rfl

/-- **Through one box, the first point is determined by the entrance point.** Every map `P`
whose values on the cube `[0, a] × S × closedBall 0 (r 0)` are chains through the first box
with box parameters in some set `I` (`BoxChainData.paramChains`) has the property
`BoxChainData.IsDeterminedByLastEntrance`: the entrance point of the piece of box `0` is the
image of the first point under the flow for the transition time `D.T 0`, and the flow is
injective. -/
theorem isDeterminedByLastEntrance_zero {Y : Type*} {a : ℝ} {S : Set Y} {I : Set ℝ}
    {P : (Fin 1 → ℝ) × Y × (D.B 0).unstable → Chains M 1}
    (hP : ∀ q ∈ (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall 0 (D.r 0)),
      P q ∈ D.paramChains Γ I 1) :
    D.IsDeterminedByLastEntrance 0 a S P := by
  refine (D.isDeterminedByLastEntrance_def 0 a S P).2
    fun τ hτ τ' hτ' _ y hy v hv v' hv' he ↦ ⟨?_, Subsingleton.elim _ _⟩
  have h₁ := (D.mem_pieceChains_succ.1 (hP (τ, y, v) ⟨hτ, hy, hv⟩)).2.2.2
  have h₂ := (D.mem_pieceChains_succ.1 (hP (τ', y, v') ⟨hτ', hy, hv'⟩)).2.2.2
  rw [chainEnd_zero] at h₁ h₂
  rw [h₁, h₂] at he
  exact ((negGradientFlow g hf).toHomeomorph _).injective
    (by simpa only [Flow.toHomeomorph_apply] using he)

/-- **A map to chains whose first pieces do not depend on the exit at a broken last box.** On
the cube `[0, a] ^ (k + 1) × S × closedBall 0 (r k)`, for box parameters `τ` with
`τ (Fin.last k) = 0`, the values `P (τ, y, v)` and `P (τ, y, v')` have the same first point and
the same first `k` pieces. -/
def IsIndependentOfExitAtBrokenLast {Y : Type*} (k : ℕ) (a : ℝ) (S : Set Y)
    (P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)) : Prop :=
  ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), τ (Fin.last k) = 0 → ∀ y ∈ S,
    ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k),
      ∀ v' ∈ closedBall (0 : (D.B k).unstable) (D.r k),
        (P (τ, y, v)).1 = (P (τ, y, v')).1 ∧
          Fin.init (P (τ, y, v)).2.2 = Fin.init (P (τ, y, v')).2.2

theorem isIndependentOfExitAtBrokenLast_def {Y : Type*} (k : ℕ) (a : ℝ) (S : Set Y)
    (P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)) :
    D.IsIndependentOfExitAtBrokenLast k a S P ↔
      ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), τ (Fin.last k) = 0 → ∀ y ∈ S,
        ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k),
          ∀ v' ∈ closedBall (0 : (D.B k).unstable) (D.r k),
            (P (τ, y, v)).1 = (P (τ, y, v')).1 ∧
              Fin.init (P (τ, y, v)).2.2 = Fin.init (P (τ, y, v')).2.2 :=
  Iff.rfl

/-- **At box `0`, the first point does not depend on the exit at a broken box.** A map `P`
whose value at `τ = 0` is the broken chain that `BoxChainData.exists_isParamChart_zero` gives,
whose first point is the point read from `(y, 0)` moved back by the transition time `D.T 0`, has
the property `BoxChainData.IsIndependentOfExitAtBrokenLast`: that first point does not involve
`v`, and a chain through one box has no earlier pieces. -/
theorem isIndependentOfExitAtBrokenLast_zero {a : ℝ} {S : Set (D.B 0).stable}
    {P : (Fin 1 → ℝ) × (D.B 0).stable × (D.B 0).unstable → Chains M 1}
    (hP : ∀ y ∈ S, ∀ v ∈ closedBall (0 : (D.B 0).unstable) (D.r 0),
      P (0, y, v) = (negGradientFlow g hf (-D.T 0) ((D.B 0).read (y, 0)), 0,
        fun _ ↦ ((D.B 0).read (y, 0), (D.B 0).read (0, v)))) :
    D.IsIndependentOfExitAtBrokenLast 0 a S P := by
  refine (D.isIndependentOfExitAtBrokenLast_def 0 a S P).2
    fun τ _ hτ0 y hy v hv v' hv' ↦ ⟨?_, Subsingleton.elim _ _⟩
  obtain rfl : τ = 0 := funext <| Fin.forall_fin_one.2 hτ0
  rw [hP y hy v hv, hP y hy v' hv']

variable {D} in
/-- The common step of
`BoxChainData.IsDeterminedByLastEntrance.exists_update_negGradientFlow_eq_of_nonpos`
and `…_of_nonneg`: for a time `t ≤ 0`, if the point read from
`(h (m (τ, y)) (τ k * Real.exp (-t)) v'', v'')` is the image of the last exit point of
`P (τ, y, v)` under the flow for the time `t`, then moving that exit point by the flow for the
time `t`, and the last box parameter to `τ k * Real.exp (-t)`, gives the chain `P (τ'', y, v'')`,
where `τ''` is `τ` with that last parameter. -/
private theorem IsDeterminedByLastEntrance.update_negGradientFlow_eq_of_read_eq
    (hΦ : D.ReadsFlow)
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hP : D.IsParamChart Γ k a S G P) (hdet : D.IsDeterminedByLastEntrance k a S P)
    (ha₁ : a ≤ 1)
    (hm : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ s ∈ Icc 0 a, ∀ y ∈ S,
      m (Function.update τ (Fin.last k) s, y) = m (τ, y))
    {τ : Fin (k + 1) → ℝ} (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hb : 0 < τ (Fin.last k))
    {y : Y} (hy : y ∈ S)
    {v : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k)) {t : ℝ} (ht : t ≤ 0)
    (hta : τ (Fin.last k) * Real.exp (-t) ≤ a) {v'' : (D.B k).unstable}
    (hv'' : v'' ∈ closedBall 0 (D.r k))
    (hread : (D.B k).read (h (m (τ, y)) (τ (Fin.last k) * Real.exp (-t)) v'', v'') =
      negGradientFlow g hf t ((P (τ, y, v)).2.2 (Fin.last k)).2) :
    ((P (τ, y, v)).1, Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)),
      Function.update (P (τ, y, v)).2.2 (Fin.last k)
        (((P (τ, y, v)).2.2 (Fin.last k)).1,
          negGradientFlow g hf t ((P (τ, y, v)).2.2 (Fin.last k)).2)) =
      P (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y, v'') := by
  set b := τ (Fin.last k) * Real.exp (-t)
  set τ'' := Function.update τ (Fin.last k) b
  have hbt : 0 < b := mul_pos hb (Real.exp_pos _)
  have hτ''k : τ'' (Fin.last k) = b := Function.update_self _ _ _
  have hτ'' : τ'' ∈ univ.pi fun _ ↦ Icc 0 a :=
    (update_mem_pi_iff_of_mem hτ).2 fun _ ↦ ⟨hbt.le, hta⟩
  set x := P (τ, y, v)
  set x'' := P (τ'', y, v'')
  have hx₂ : x.2.1 = τ := hP.snd_fst_apply τ hτ y hy v hv
  have hx''₂ : x''.2.1 = τ'' := hP.snd_fst_apply τ'' hτ'' y hy v'' hv''
  -- The last exit point of `x''` is the moved exit point of `x`.
  have hexit : (x''.2.2 (Fin.last k)).2 = negGradientFlow g hf t (x.2.2 (Fin.last k)).2 := by
    rw [hE.read_exit _ hτ'' y hy v'' hv'', hm τ hτ _ ⟨hbt.le, hta⟩ y hy, hτ''k,
      hread]
  -- The moved last piece of `x` is a piece of box `k` with parameter `b`.
  have hlast := (D.mem_pieceChains_succ.1 (hP.mem_paramChains (τ, y, v) ⟨hτ, hy, hv⟩)).2.2.1
  rw [hx₂, D.boxPieces_of_pos hb] at hlast
  have hlog : -Real.log (τ (Fin.last k)) + t = -Real.log b := by
    rw [Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hb₁ : b ≤ 1 := hta.trans ha₁
  have hmoved := D.mk_negGradientFlow_snd_mem_segmentPieces_add_of_nonpos hΦ ht
    (by rw [hlog]; exact neg_nonneg.2 (Real.log_nonpos hbt.le hb₁)) hlast
  rw [hlog, ← D.boxPieces_of_pos hbt] at hmoved
  have hlast'' :=
    (D.mem_pieceChains_succ.1 (hP.mem_paramChains (τ'', y, v'') ⟨hτ'', hy, hv''⟩)).2.2.1
  rw [hx''₂, hτ''k] at hlast''
  -- So the two last pieces have the same entrance point.
  have hentr := D.fst_eq_of_mem_boxPieces_of_snd_eq hΦ hbt hb₁ hmoved hlast'' hexit.symm
  dsimp only at hentr
  obtain ⟨h₁, hinit⟩ := (D.isDeterminedByLastEntrance_def k a S P).1 hdet τ hτ τ'' hτ''
    (Fin.init_update_last τ b).symm y hy v hv v'' hv'' hentr
  refine Prod.ext h₁ (Prod.ext hx''₂.symm ?_)
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · dsimp only
    rw [Function.update_self]
    exact Prod.ext hentr hexit.symm
  · dsimp only
    rw [Function.update_of_ne (Fin.castSucc_lt_last j).ne]
    exact congr_fun hinit j

variable {D} in
/-- **Moving the last exit of a chain of a parametrization back along its orbit, with earlier
boxes that may be broken.** Under the hypotheses of
`BoxChainData.HasChainExitGraphs.exists_update_negGradientFlow_eq_of_nonpos` on `Φ`, `P`, `h`
and `m`, but with no condition on how the disc `Γ k` depends on its box parameter, let the first
point and the first `k` pieces of a value of `P` be determined by the entrance point of its last
piece (`BoxChainData.IsDeterminedByLastEntrance`).

Let `τ ∈ [0, a] ^ (k + 1)` with `0 < τ k`, `y ∈ S`, `‖v‖ ≤ r k`, and let `t ≤ 0` be a time with
`τ k * Real.exp (-t) ≤ a` and `τ k * Real.exp (-t) ≤ Real.exp (-T₀)`. Then there is `‖v''‖ ≤ r k`
such that the orbit of `(h (m (τ, y)) (τ k * Real.exp (-t)) v'', v'')` under `Φ k` stays in the
box over `[0, -t]` and reaches `(h (m (τ, y)) (τ k) v, v)` at the time `-t`, and such that moving
the last exit point of `P (τ, y, v)` by the flow for the time `t`, and its last box parameter to
`τ k * Real.exp (-t)`, gives the chain `P (τ'', y, v'')`, where `τ''` is `τ` with that last
parameter. -/
theorem IsDeterminedByLastEntrance.exists_update_negGradientFlow_eq_of_nonpos
    (hΦ : D.ReadsFlow)
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hP : D.IsParamChart Γ k a S G P) (hdet : D.IsDeterminedByLastEntrance k a S P)
    (hΦk : IsBoxSemiflow (D.Φ k) (D.r k)) (hρr : D.ρ₀ k ≤ D.r k)
    (hγr : ∀ p ∈ A, MapsTo (γ p) (closedBall 0 (D.ρ₀ k)) (closedBall 0 (D.r k))) (ha₁ : a ≤ 1)
    (hm : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ s ∈ Icc 0 a, ∀ y ∈ S,
      m (Function.update τ (Fin.last k) s, y) = m (τ, y))
    {τ : Fin (k + 1) → ℝ} (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hb : 0 < τ (Fin.last k))
    {y : Y} (hy : y ∈ S)
    {v : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k)) {t : ℝ} (ht : t ≤ 0)
    (hta : τ (Fin.last k) * Real.exp (-t) ≤ a)
    (htT : τ (Fin.last k) * Real.exp (-t) ≤ Real.exp (-T₀)) :
    ∃ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k),
      (∀ u ∈ Icc 0 (-t), D.Φ k u (h (m (τ, y)) (τ (Fin.last k) * Real.exp (-t)) v'', v'') ∈
        closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k)) ∧
      D.Φ k (-t) (h (m (τ, y)) (τ (Fin.last k) * Real.exp (-t)) v'', v'') =
        (h (m (τ, y)) (τ (Fin.last k)) v, v) ∧
      ((P (τ, y, v)).1, Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)),
        Function.update (P (τ, y, v)).2.2 (Fin.last k)
          (((P (τ, y, v)).2.2 (Fin.last k)).1,
            negGradientFlow g hf t ((P (τ, y, v)).2.2 (Fin.last k)).2)) =
        P (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y, v'') := by
  obtain ⟨v'', hv'', hseg, hΦeq⟩ := hE.isBoxExitGraphs.exists_flow_eq_of_mul_exp hΦk hρr hγr
    hE.nonneg (hE.mapsTo (mk_mem_prod hτ hy)) hb (neg_nonneg.2 ht) htT hv
  refine ⟨v'', hv'', hseg, hΦeq,
    hdet.update_negGradientFlow_eq_of_read_eq hΦ hE hP ha₁ hm hτ hb hy hv ht
      hta hv'' ?_⟩
  rw [hE.read_exit τ hτ y hy v hv, ← hΦeq,
    ← D.readsFlow_def.1 hΦ k _ _ (neg_nonneg.2 ht) hseg, ← Flow.map_add, add_neg_cancel,
    Flow.map_zero_apply]

variable {D} in
/-- **Moving the last exit of a chain of a parametrization forward along its orbit, with earlier
boxes that may be broken.** Under the hypotheses of
`BoxChainData.IsDeterminedByLastEntrance.exists_update_negGradientFlow_eq_of_nonpos`
on `Φ`, `P`, `h` and `m`, let `τ ∈ [0, a] ^ (k + 1)` with `0 < τ k ≤ Real.exp (-T₀)`, `y ∈ S`,
`‖v‖ ≤ r k`, and let `t ≥ 0` be a time such that the orbit of `(h (m (τ, y)) (τ k) v, v)` under
`Φ k` stays in the box over `[0, t]`. Then there is `‖v''‖ ≤ r k` such that the image of that
point under `Φ k t` is `(h (m (τ, y)) (τ k * Real.exp (-t)) v'', v'')`, and such that moving the
last exit point of `P (τ, y, v)` by the flow for the time `t`, and its last box parameter to
`τ k * Real.exp (-t)`, gives the chain `P (τ'', y, v'')`, where `τ''` is `τ` with that last
parameter. -/
theorem IsDeterminedByLastEntrance.exists_update_negGradientFlow_eq_of_nonneg
    (hΦ : D.ReadsFlow)
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hP : D.IsParamChart Γ k a S G P) (hdet : D.IsDeterminedByLastEntrance k a S P)
    (hΦk : IsBoxSemiflow (D.Φ k) (D.r k)) (hρr : D.ρ₀ k ≤ D.r k)
    (hγr : ∀ p ∈ A, MapsTo (γ p) (closedBall 0 (D.ρ₀ k)) (closedBall 0 (D.r k))) (ha₁ : a ≤ 1)
    (hm : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ s ∈ Icc 0 a, ∀ y ∈ S,
      m (Function.update τ (Fin.last k) s, y) = m (τ, y))
    {τ : Fin (k + 1) → ℝ} (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hb : 0 < τ (Fin.last k))
    (hτT : τ (Fin.last k) ≤ Real.exp (-T₀)) {y : Y} (hy : y ∈ S)
    {v : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k)) {t : ℝ} (ht : 0 ≤ t)
    (hseg : ∀ u ∈ Icc 0 t, D.Φ k u (h (m (τ, y)) (τ (Fin.last k)) v, v) ∈
      closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k)) :
    ∃ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k),
      D.Φ k t (h (m (τ, y)) (τ (Fin.last k)) v, v) =
        (h (m (τ, y)) (τ (Fin.last k) * Real.exp (-t)) v'', v'') ∧
      ((P (τ, y, v)).1, Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)),
        Function.update (P (τ, y, v)).2.2 (Fin.last k)
          (((P (τ, y, v)).2.2 (Fin.last k)).1,
            negGradientFlow g hf t ((P (τ, y, v)).2.2 (Fin.last k)).2)) =
        P (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)), y, v'') := by
  obtain ⟨v'', hv'', hΦeq⟩ := hE.isBoxExitGraphs.exists_flow_eq hΦk hρr hγr hE.nonneg
    (hE.mapsTo (mk_mem_prod hτ hy)) ⟨hb, hτT⟩ ht hv hseg
  refine ⟨v'', hv'', hΦeq, ?_⟩
  have hbt : τ (Fin.last k) * Real.exp (-t) ∈ Ioc 0 a :=
    ⟨mul_pos hb (Real.exp_pos _), (mul_le_of_le_one_right hb.le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 ht))).trans (hτ _ trivial).2⟩
  have hexp : τ (Fin.last k) * Real.exp (-t) * Real.exp (-(-t)) = τ (Fin.last k) := by
    rw [neg_neg, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hτ'' : Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-t)) ∈
      univ.pi fun _ ↦ Icc 0 a :=
    (update_mem_pi_iff_of_mem hτ).2 fun _ ↦ Ioc_subset_Icc_self hbt
  -- Moving the last exit of `P (τ'', y, v'')` back by the time `t` gives `P (τ, y, v)`.
  have key := hdet.update_negGradientFlow_eq_of_read_eq hΦ hE hP ha₁ hm hτ''
    (by rw [Function.update_self]; exact hbt.1) hy hv''
    (neg_nonpos.2 ht) (by rw [Function.update_self, hexp]; exact (hτ _ trivial).2) hv (v'' := v)
    (by
      rw [hE.read_exit _ hτ'' y hy v'' hv'', hm τ hτ _ (Ioc_subset_Icc_self hbt) y hy,
        Function.update_self, hexp, ← hΦeq, ← D.readsFlow_def.1 hΦ k _ _ ht hseg,
        ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply])
  rw [Function.update_self, hexp, Function.update_idem, Function.update_eq_self] at key
  rw [← key]
  simp only [Function.update_self, Function.update_idem, ← Flow.map_add, add_neg_cancel,
    Flow.map_zero_apply, Prod.mk.eta, Function.update_eq_self]
  exact Prod.ext rfl (Prod.ext (hP.snd_fst_apply _ hτ'' y hy v'' hv'').symm rfl)

end BoxChainData

end SymplecticGeometry

end
