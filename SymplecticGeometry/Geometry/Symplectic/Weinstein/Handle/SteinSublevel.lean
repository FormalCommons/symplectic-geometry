/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
import SymplecticGeometry.Geometry.Manifold.Morse.CriticalPoints
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.SteinSurround
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.SurroundAlmostComplex
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.SurroundConjugation
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.SurroundFunction

/-!
# A Weinstein homotopy across one critical level that ends Stein near a sublevel set

Let `(σ, X, f)` be a Weinstein structure on `M` which is the Stein structure of `f` for an almost
complex structure `J` on an open set around `{f ≤ 0}`, with `0` a regular value of `f`, and let
`p` be the only critical point of `f` with value in `[0, b]`, nondegenerate. For levels `a < 0`
and `m ∈ (f p, b]`,
`IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_sublevel_of_lt`
gives a Weinstein homotopy `(ωt, Xt, ft)` starting at `(σ, X, f)` such that

* it is fixed on a neighbourhood of `{f ≤ a}`, and `ft t > a` wherever `f > a`;
* it is fixed off a compact set `K` on which `f > a`, and for some `B`, every `ft t` maps `K`
  into `(a, B)` and keeps every regular value of `f` outside `(a, B)` regular; these are the
  hypotheses of `SymplecticGeometry.IsWeinsteinHomotopy.trans_of_isRegularValue_of_notMem`;
* every critical point of every `ft t` is one of `f`, `m` is a regular value of every `ft t`,
  and no `ft t` takes the value `m` at a critical point of `f`;
* for some `c₁ ∈ (f p, m)`, `ft 1 p < c₁`, and `ft 1` takes no value in `[c₁, m]` at a critical
  point of `ft 1` or of `f`;
* there are an almost complex structure `J₉` on `M`, compatible with `ωt 1`, and an open set
  around `{ft 1 ≤ c₁}` on which the end structure is the Stein structure of `ft 1` for `J₉`, and
  `J₉ = J` near `{f ≤ a}`.

The proof chains four results of this folder. The relative surrounding
`SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_eqOn_steinSurround`
(`Handle/SteinSurround.lean`) gives the first homotopy and a Stein structure that agrees with
its end near the stable sets;
`SymplecticGeometry.IsWeinsteinStructure.exists_isSteinStructureOn_conjugation`
(`Handle/SurroundConjugation.lean`) conjugates the end onto it;
`SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_sublevel_of_isRegularValue`
(`Handle/SurroundFunction.lean`) changes the function so that its sublevel `c₁` is that of the
conjugated function; and
`SymplecticGeometry.IsWeinsteinStructure.exists_isSteinStructureOn_restrictOpen_localPullback`
(`Handle/SurroundAlmostComplex.lean`) gives `J₉`. The two homotopies are glued by
`SymplecticGeometry.IsWeinsteinHomotopy.trans_of_isRegularValue_of_notMem`, with the bounded set
`(a, B)`, in a private lemma. The critical points of `f` are critical points of the end of the
first homotopy, since that end equals `f` near each of them other than `p`, and the second
homotopy keeps the field, hence the critical points.

The levels: the regular values of the proper map `f` form an open set, so `p` is the only
critical point of `f` with value in `[-s, b]` for some `s > 0`
(`TauCeti.IsRegularValue.exists_pos_criticalPoints_inter_preimage_Icc_sub_eq`). The `ε` of the
surrounding is taken below `f p`, `m - f p`, `s / 12` and `-a / 3`.

This is steps 1 to 9 of the library's proof of Proposition 13.12 of [CieliebakEliashberg2012],
which follows the proof of their Theorem 13.6 with a point as parameter space.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open Set Filter TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

omit [T2Space M] in
/-- Step 10 of the proof of
`IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_sublevel_of_lt`. Let
`(ωt, Xt, ft)` be a Weinstein homotopy fixed off a set `C`, each `ft t` mapping `C` into `(a, b₁)`
and keeping every regular value of `ft 0` outside `(a, b₁)` regular. Let `F` be a Weinstein homotopy
with form `ωt 1` and field `Xt 1` at all times, starting at `ft 1`, with `F t = ft 1` on
`{ft 1 ≤ a'}` and off a compact set `C'`, `a' < F t` on `{a' < ft 1}`, and keeping every regular
value of `ft 1` outside `(a', c₄)` regular, where `a < a'`.

Then there are a compact set `K`, on which `a' ≤ ft 1`, and `B` with `b₁ ≤ B` and `c₄ < B`, such
that the concatenation of the two homotopies is a Weinstein homotopy, equal to `(ωt 0, Xt 0, ft 0)`
off `C ∪ K`, whose functions map `C ∪ K` into `(a, B)` and keep every regular value of `ft 0`
outside `(a, B)` regular. -/
private theorem IsWeinsteinHomotopy.exists_trans_of_isCompact_of_eqOn
    {ωt : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M}
    {Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x} {ft F : unitInterval → M → ℝ}
    (hH : IsWeinsteinHomotopy ωt Xt ft)
    (hF : IsWeinsteinHomotopy (fun _ ↦ ωt 1) (fun _ ↦ Xt 1) F) (hF0 : F 0 = ft 1)
    {C C' : Set M} {a a' b₁ c₄ : ℝ} (haa' : a < a')
    (hCfix : ∀ t, ∀ x ∉ C, (ωt t).val x = (ωt 0).val x ∧ Xt t x = Xt 0 x ∧ ft t x = ft 0 x)
    (hCim : ∀ t, ft t '' C ⊆ Ioo a b₁)
    (hCreg : ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft 0) c → c ∉ Ioo a b₁ →
      ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) c)
    (hFa : ∀ t x, ft 1 x ≤ a' → F t x = ft 1 x) (hFa' : ∀ t x, a' < ft 1 x → a' < F t x)
    (hC' : IsCompact C') (hC'fix : ∀ t, EqOn (F t) (ft 1) C'ᶜ)
    (hFreg : ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft 1) c → c ∉ Ioo a' c₄ →
      ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (F t) c) :
    ∃ (K : Set M) (B : ℝ), IsCompact K ∧ (∀ x ∈ K, a' ≤ ft 1 x) ∧ b₁ ≤ B ∧ c₄ < B ∧
      IsWeinsteinHomotopy (collaredConcat ωt fun _ ↦ ωt 1) (collaredConcat Xt fun _ ↦ Xt 1)
        (collaredConcat ft F) ∧
      (∀ t, ∀ x ∉ C ∪ K, (collaredConcat ωt (fun _ ↦ ωt 1) t).val x = (ωt 0).val x ∧
        collaredConcat Xt (fun _ ↦ Xt 1) t x = Xt 0 x ∧ collaredConcat ft F t x = ft 0 x) ∧
      (∀ t, collaredConcat ft F t '' (C ∪ K) ⊆ Ioo a B) ∧
      ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft 0) c → c ∉ Ioo a B →
        ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (collaredConcat ft F t) c := by
  have hEcont : Continuous (ft 1) :=
    (hH.isWeinsteinStructure 1).isGeneralizedMorse.contMDiff.continuous
  -- `F` moves only the points of `K`, and is bounded on `K` uniformly in time.
  set K := C' ∩ ft 1 ⁻¹' Ici a'
  have hKc : IsCompact K := hC'.inter_right (isClosed_le continuous_const hEcont)
  obtain ⟨B₀, hB₀⟩ := (isCompact_univ.prod hKc).bddAbove_image
    hF.contMDiff_function.continuous.continuousOn
  set B := max (max b₁ c₄) B₀ + 1
  have hb₁ : b₁ ≤ B := by linarith [le_max_left b₁ c₄, le_max_left (max b₁ c₄) B₀]
  have hc₄ : c₄ < B := by linarith [le_max_right b₁ c₄, le_max_left (max b₁ c₄) B₀]
  have hB₀B : B₀ < B := by linarith [le_max_right (max b₁ c₄) B₀]
  have hregS (c : ℝ) (hc : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft 0) c) (hcS : c ∉ Ioo a B)
      (t : unitInterval) : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) c :=
    hCreg c hc (fun h' ↦ hcS ⟨h'.1, h'.2.trans_le hb₁⟩) t
  obtain ⟨hG, -, hGfix, hGimg, hGreg⟩ :=
    hH.trans_of_isRegularValue_of_notMem hF rfl rfl hF0.symm (bddAbove_Ioo (a := a) (b := B))
      (K := K) hCfix
      (fun t x hx ↦ ⟨rfl, rfl, by
        rw [hF0]
        by_cases hxC' : x ∈ C'
        · exact hFa t x (le_of_lt (not_le.1 fun h' ↦ hx ⟨hxC', h'⟩))
        · exact hC'fix t hxC'⟩)
      (fun t ↦ (hCim t).trans (Ioo_subset_Ioo_right hb₁))
      (fun t ↦ by
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨?_, (hB₀ ⟨(t, x), ⟨trivial, hx⟩, rfl⟩).trans_lt hB₀B⟩
        rcases le_or_gt (ft 1 x) a' with h' | h'
        · linarith [mem_Ici.1 hx.2, hFa t x h']
        · linarith [hFa' t x h'])
      hregS
      (fun c hc hcS ↦ hFreg c (hregS c hc hcS 1)
        (fun h' ↦ hcS ⟨haa'.trans h'.1, h'.2.trans hc₄⟩))
  exact ⟨K, B, hKc, fun x hx ↦ mem_Ici.1 hx.2, hb₁, hc₄, hG, hGfix, hGimg, hGreg⟩

/-- **A Weinstein homotopy across one critical level, ending Stein near a sublevel set.** Let
`(σ, X, f)` be a Weinstein structure on a Hausdorff manifold which is the Stein structure of `f`
for `J` on an open set `O ⊇ {f ≤ 0}`, with `0` a regular value of `f`, and let `p` be a
nondegenerate critical point that is the only critical point of `f` with value in `[0, b]`. Let
`a < 0` and `f p < m ≤ b`.

Then there is a Weinstein homotopy `(ωt, Xt, ft)` starting at `(σ, X, f)` such that
* it is fixed on a neighbourhood of `{f ≤ a}`, and `a < ft t x` wherever `a < f x`;
* it is fixed off a compact set `K` on which `a < f`, and for some `B`, each `ft t` maps `K` into
  `(a, B)` and keeps every regular value of `f` outside `(a, B)` regular;
* the critical points of every `ft t` are critical points of `f`, `m` is a regular value of
  every `ft t`, and no `ft t` takes the value `m` at a critical point of `f`;
* there is `c₁` with `f p < c₁ < m` and `ft 1 p < c₁`, such that neither a critical point of
  `ft 1` nor one of `f` has its value under `ft 1` in `[c₁, m]`, and an almost complex structure
  `J₉` compatible with `ωt 1`, such that `(ωt 1, Xt 1, ft 1)` is the Stein structure of `ft 1` for
  `J₉` on an open set containing `{ft 1 ≤ c₁}`, and `J₉ = J` near `{f ≤ a}`. -/
theorem IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_sublevel_of_lt
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}
    (hW : IsWeinsteinStructure σ X f) {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    {O : Opens M} (hS : IsSteinStructureOn J σ X f O) (hO : f ⁻¹' Iic 0 ⊆ O)
    (hl : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f 0) {b : ℝ} {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hcrit : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc 0 b = {p}) {a m : ℝ} (ha : a < 0)
    (hpm : f p < m) (hmb : m ≤ b) :
    ∃ (ωt : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M)
      (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (ft : unitInterval → M → ℝ),
      IsWeinsteinHomotopy ωt Xt ft ∧ ωt 0 = σ ∧ Xt 0 = X ∧ ft 0 = f ∧
      (∃ U ∈ 𝓝ˢ (f ⁻¹' Iic a), ∀ t, ∀ x ∈ U,
        (ωt t).val x = σ.val x ∧ Xt t x = X x ∧ ft t x = f x) ∧
      (∀ t x, a < f x → a < ft t x) ∧
      (∃ (K : Set M) (B : ℝ), IsCompact K ∧ (∀ x ∈ K, a < f x) ∧
        (∀ t, ∀ x ∉ K, (ωt t).val x = σ.val x ∧ Xt t x = X x ∧ ft t x = f x) ∧
        (∀ t, ft t '' K ⊆ Ioo a B) ∧
        ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ Ioo a B →
          ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) c) ∧
      (∀ t, criticalPoints 𝓘(ℝ, E) (ft t) ⊆ criticalPoints 𝓘(ℝ, E) f) ∧
      (∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) m) ∧
      (∀ t, ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, ft t x ≠ m) ∧
      ∃ c₁, f p < c₁ ∧ c₁ < m ∧ ft 1 p < c₁ ∧
        (∀ x ∈ criticalPoints 𝓘(ℝ, E) (ft 1), ft 1 x ∉ Icc c₁ m) ∧
        (∀ x ∈ criticalPoints 𝓘(ℝ, E) f, ft 1 x ∉ Icc c₁ m) ∧
      ∃ J₉ : SmoothAlmostComplexStructure 𝓘(ℝ, E) M, (ωt 1).Compatible J₉ ∧
        (∃ O₉ : Opens M, {x | ft 1 x ≤ c₁} ⊆ O₉ ∧
          IsSteinStructureOn J₉ (ωt 1) (Xt 1) (ft 1) O₉) ∧
        ∀ᶠ x in 𝓝ˢ (f ⁻¹' Iic a), J₉.toEndomorphism x = J.toEndomorphism x := by
  have hcont : Continuous f := hW.isGeneralizedMorse.contMDiff.continuous
  have hpc : p ∈ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc 0 b := hcrit ▸ rfl
  have hfp : 0 < f p := lt_of_le_of_ne hpc.2.1 fun h ↦
    isRegularValue_iff_notMem_image_criticalPoints.1 hl ⟨p, hpc.1, h.symm⟩
  /- Step 1, the levels: for some `s > 0`, `p` is the only critical point of `f` with value in
  `[-s, b]`. -/
  obtain ⟨s, hs0, hs⟩ := hl.exists_pos_criticalPoints_inter_preimage_Icc_sub_eq
    hW.isGeneralizedMorse.contMDiff (by simp) hW.isProperMap.isClosedMap
  simp only [zero_sub] at hs
  have hcritf (x : M) (hx : x ∈ criticalPoints 𝓘(ℝ, E) f) (hfx : f x ∈ Icc (-s) b) : x = p := by
    have hx' : x ∈ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc (-s) b := ⟨hx, hfx⟩
    rw [hs, hcrit] at hx'
    exact mem_singleton_iff.1 hx'
  set ε := min (min (f p / 2) ((m - f p) / 2)) (min (s / 24) (-a / 6))
  have hε1 : ε ≤ f p / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ (m - f p) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ s / 24 := (min_le_right _ _).trans (min_le_left _ _)
  have hε4 : ε ≤ -a / 6 := (min_le_right _ _).trans (min_le_right _ _)
  have hε0 : 0 < ε := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith)
    (by linarith))
  set aS := (a + -3 * ε) / 2 with haS
  /- Steps 2 to 7: the relative surrounding of the Stein germ along the stable disc. -/
  obtain ⟨S⟩ :=
    hW.exists_isWeinsteinHomotopy_eqOn_steinSurround hS hO hp hfp (a₁ := -s / 2) (a₂ := -s / 4)
      (by linarith) hε0 (by linarith) (by linarith)
      fun x hx ↦ hcritf x hx.1 ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  set hE := S.isWeinsteinHomotopy.isWeinsteinStructure 1
  have hoff (x : M) (hx : f x ≤ -ε) : x ∉ S.C := fun hxC ↦ (not_le.2 (S.neg_lt_of_mem_C x hxC)) hx
  have hoffE (x : M) (hx : S.ft 1 x ≤ -ε) : x ∉ S.C := fun hxC ↦
    (not_le.2 (S.image_C_subset 1 ⟨x, hxC, rfl⟩).1) hx
  have hlow1 (t : unitInterval) (x : M) (hx : a < f x) : a < S.ft t x := by
    by_cases hxC : x ∈ S.C
    · linarith [(S.image_C_subset t ⟨x, hxC, rfl⟩).1]
    · rw [(S.eq_of_notMem_C t x hxC).2.2]
      exact hx
  /- Step 8, the conjugation, at the level `-2 * ε`. -/
  have ha' (x : S.W) (hx : S.ψ' x < -2 * ε) : S.ft 1 x < -2 * ε := by
    have hfx : f x < -2 * ε := (Set.ext_iff.1 S.setOf_lt_eq x).1 hx
    rw [(S.eq_of_notMem_C 1 x (hoff x (by linarith))).2.2]
    exact hfx
  have ha'O : {x | S.ft 1 x < -2 * ε} ⊆ S.O₈ := fun x hx ↦ by
    rw [mem_ofPred_eq] at hx
    have hxC := hoffE x (by linarith)
    rw [(S.eq_of_notMem_C 1 x hxC).2.2] at hx
    exact S.subset_O₈ (Or.inl (Or.inl hx))
  have : SigmaCompactSpace M := hW.isProperMap.sigmaCompactSpace
  obtain ⟨R, h, hh, θ, hR⟩ :=
    hE.exists_isSteinStructureOn_conjugation S.isSteinStructureOn_W S.isCompact_sublevel
      S.isOpen_O₈ S.O₈_subset_W S.eq_of_mem_O₈ S.mem_criticalPoints_and_stableSet_subset ha' ha'O
  -- The point `p` is a critical point of the end function, in `O₈`, with the same value.
  have hEp : S.ft 1 p = f p := (S.eq₁_of_mem_N' p S.mem_N').2.2.trans S.f₁_apply
  have hpE : p ∈ criticalPoints 𝓘(ℝ, E) (S.ft 1) :=
    ((hE.isGradientLike.isGradientLikeAt p).eq_zero_iff).1 (by
      rw [(S.eq₁_of_mem_N' p S.mem_N').2.1]
      exact (S.isWeinsteinStructure₁.isGradientLike.isGradientLikeAt p).eq_zero_iff.2
        S.isManifoldNondegenerateCriticalPoint₁.mem_criticalPoints)
  obtain ⟨hpR, -, hθp⟩ :=
    hR.exists_mem_of_mem_criticalPoints p hpE (S.subset_O₈ (Or.inr ⟨0, by simp, S.ι_zero⟩))
  -- Every critical point of `f` is one of `ft 1`: `p`, or a point off `C`, near which `ft 1 = f`.
  have hcritE1 : criticalPoints 𝓘(ℝ, E) f ⊆ criticalPoints 𝓘(ℝ, E) (S.ft 1) := fun x hx ↦ by
    by_cases hxC : x ∈ S.C
    · have h0 := S.image_C_subset 0 ⟨x, hxC, rfl⟩
      rw [S.ft_zero] at h0
      rw [hcritf x hx ⟨by linarith [h0.1], by linarith [h0.2]⟩]
      exact hpE
    · have hev : S.ft 1 =ᶠ[𝓝 x] f := eventuallyEq_of_mem
        (S.isCompact_C.isClosed.isOpen_compl.mem_nhds hxC) fun y hy ↦ (S.eq_of_notMem_C 1 y hy).2.2
      exact hev.mem_criticalPoints_iff.2 hx
  have hpcrit (x : M) (hx : x ∈ criticalPoints 𝓘(ℝ, E) (S.ft 1)) (hxm : S.ft 1 x ∈ Icc (-2 * ε) m) :
      x = p := by
    refine hcritf x (S.criticalPoints_subset 1 hx) ?_
    by_cases hxC : x ∈ S.C
    · have h0 := S.image_C_subset 0 ⟨x, hxC, rfl⟩
      rw [S.ft_zero] at h0
      exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
    · rw [(S.eq_of_notMem_C 1 x hxC).2.2] at hxm
      exact ⟨by linarith [hxm.1], by linarith [hxm.2]⟩
  have hmf : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f m :=
    isRegularValue_iff_notMem_image_criticalPoints.2 fun ⟨x, hx, hxm⟩ ↦ by
      have hxp := hcritf x hx ⟨by linarith, by linarith⟩
      rw [hxp] at hxm
      linarith
  have hmE (t : unitInterval) : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (S.ft t) m :=
    S.isRegularValue m hmf (fun h ↦ by linarith [h.2]) t
  /- Step 8, the function, with `f p < c₁ < c₂ ≤ c₀` and `c₂ < c₄ < m`. -/
  set d := min S.c₀ m
  have hd₀ : d ≤ S.c₀ := min_le_left _ _
  have hdm : d ≤ m := min_le_right _ _
  have hpd : f p < d := lt_min S.lt_c₀ hpm
  set c₁ := f p + (d - f p) / 4 with hc₁
  set c₂ := f p + (d - f p) / 2 with hc₂
  set c₄ := (c₂ + m) / 2 with hc₄
  have hc₂₀ : c₂ ≤ S.c₀ := by linarith
  obtain ⟨F, hFS⟩ :=
    hE.exists_isWeinsteinHomotopy_sublevel_of_isRegularValue
      (contMDiffOn_univ.1 hR.isSteinStructureOn.contMDiffOn)
      (fun y _ ↦ hR.isGradientLikeAt y) (a := aS) (a' := -2 * ε) (c₁ := c₁) (c₂ := c₂) (c₄ := c₄)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (hmE 1)
      (fun x hx ↦ ⟨(hR.exists_mem_of_lt x hx).1, (hR.exists_mem_of_lt x hx).2.2⟩) hR.le_of_le
      (hR.isCompact_sublevel c₂ hc₂₀)
      (fun y hy hyc ↦ (hR.apply_eq_self_of_mem_criticalPoints y hy (hyc.trans hc₂₀)).2) hpR
      hθp.self_of_nhds (by linarith)
      hpcrit
  obtain ⟨C', hC', hC'fix⟩ := hFS.exists_isCompact_eqOn_compl
  -- The field of the second homotopy is that of `ft 1`, and so are its critical points.
  have hcritF (t : unitInterval) : criticalPoints 𝓘(ℝ, E) (F t) = criticalPoints 𝓘(ℝ, E) (S.ft 1) :=
    (hFS.isWeinsteinHomotopy.isWeinsteinStructure t).isGradientLike.criticalPoints_eq
      hE.isGradientLike
  /- Step 9, the almost complex structure. -/
  have hLow (x : M) (hx : f x < aS) :
      ∃ hx : x ∈ R, (h ⟨x, hx⟩ : M) = x ∧ θ x = S.ft 1 x ∧ S.ft 1 x = f x := by
    have hxC := hoff x (by linarith)
    have hE' : S.ft 1 x < -2 * ε := by rw [(S.eq_of_notMem_C 1 x hxC).2.2]; linarith
    obtain ⟨hxR, hhx, hθx⟩ := hR.exists_mem_of_lt x hE'
    exact ⟨hxR, hhx, hθx, (S.eq_of_notMem_C 1 x hxC).2.2⟩
  have hU : {x | f x < aS} ∈ 𝓝ˢ (f ⁻¹' Iic a) :=
    (isOpen_lt hcont continuous_const).mem_nhdsSet.2 fun x hx ↦ by
      rw [mem_preimage, mem_Iic] at hx
      rw [mem_ofPred_eq]
      linarith
  obtain ⟨J₉, hJ₉, ⟨O₉, -, hsubO₉, hSO₉⟩, hJ₉L⟩ :=
    hE.exists_isSteinStructureOn_restrictOpen_localPullback (J := J) hh hR.isSteinStructureOn
      (hR.isCompact_sublevel c₁ (by linarith))
      hFS.eventuallyEq_one (L := f ⁻¹' Iic a) (fun x hx ↦ by
        rw [mem_preimage, mem_Iic] at hx
        obtain ⟨hxR, -, hθx, hfx⟩ := hLow x (by linarith)
        exact ⟨hxR, by linarith⟩)
      (by
        filter_upwards [hU] with x hx
        obtain ⟨hxR, hhx, -, -⟩ := hLow x hx
        exact ⟨hxR, hhx,
          S.toEndomorphism_eq x (S.preimage_Iic_subset_G' (show f x ≤ 0 by linarith))⟩)
  /- Step 10, the gluing, with the bounded set `(a, B)`. -/
  obtain ⟨K, B, hKc, hKa, -, -, hG, hGfix, hGimg, hGreg⟩ :=
    S.isWeinsteinHomotopy.exists_trans_of_isCompact_of_eqOn hFS.isWeinsteinHomotopy hFS.apply_zero
      (a := a) (a' := aS)
      (b₁ := f p + ε) (by linarith)
      (fun t x hx ↦ by rw [S.ωt_zero, S.Xt_zero, S.ft_zero]; exact S.eq_of_notMem_C t x hx)
      (fun t ↦ (S.image_C_subset t).trans (Ioo_subset_Ioo_left (by linarith)))
      (fun c hc hcS ↦ S.isRegularValue c (S.ft_zero ▸ hc) fun h' ↦ hcS ⟨by linarith [h'.1], h'.2⟩)
      hFS.apply_of_le hFS.lt_apply hC' hC'fix hFS.isRegularValue
  refine ⟨collaredConcat S.ωt (fun _ ↦ S.ωt 1), collaredConcat S.Xt (fun _ ↦ S.Xt 1),
    collaredConcat S.ft F, hG, by rw [collaredConcat_zero, S.ωt_zero],
    by rw [collaredConcat_zero, S.Xt_zero],
    by rw [collaredConcat_zero, S.ft_zero], ⟨_, hU, fun t x hx ↦ ?_⟩, fun t x hx ↦ ?_,
    ⟨S.C ∪ K, B, S.isCompact_C.union hKc, fun x hx ↦ ?_, fun t x hx ↦ ?_, hGimg,
      fun c hc hcS ↦ hGreg c (by rwa [S.ft_zero]) hcS⟩,
    collaredConcat_mem (s := {g | criticalPoints 𝓘(ℝ, E) g ⊆ criticalPoints 𝓘(ℝ, E) f})
      S.criticalPoints_subset
      fun t ↦ (hcritF t).trans_subset (S.criticalPoints_subset 1),
    collaredConcat_mem (s := {g | IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) g m}) hmE hFS.isRegularValue_marked,
    fun t ↦ ?_, c₁,
    by linarith, by linarith, ?_, ?_, ?_, J₉, ?_⟩
  · -- Below `aS`, the point is off `C` and off `K`.
    rw [mem_ofPred_eq] at hx
    have hxC := hoff x (by linarith)
    have hxK : x ∉ K := fun hxK ↦ by
      have hKx := hKa x hxK
      rw [(S.eq_of_notMem_C 1 x hxC).2.2] at hKx
      linarith
    have hfix := hGfix t x fun hx' ↦ hx'.elim hxC hxK
    rwa [S.ωt_zero, S.Xt_zero, S.ft_zero] at hfix
  · refine collaredConcat_mem (s := {g : M → ℝ | a < g x}) (fun t ↦ hlow1 t x hx) (fun t ↦ ?_) t
    rw [mem_ofPred_eq]
    rcases le_or_gt (S.ft 1 x) aS with h' | h'
    · rw [hFS.apply_of_le t x h']
      exact hlow1 1 x hx
    · linarith [hFS.lt_apply t x h']
  · rcases hx with hx | hx
    · linarith [S.neg_lt_of_mem_C x hx]
    · by_cases hxC : x ∈ S.C
      · linarith [S.neg_lt_of_mem_C x hxC]
      · have hx2 := hKa x hx
        rw [(S.eq_of_notMem_C 1 x hxC).2.2] at hx2
        linarith
  · have hfix := hGfix t x hx
    rwa [S.ωt_zero, S.Xt_zero, S.ft_zero] at hfix
  · -- On the first piece a critical point of `f` keeps its value below `m` on `C` and its
    -- value `f x ≠ m` off `C`; on the second it is a critical point, and `m` is regular.
    refine collaredConcat_mem (s := {g : M → ℝ | ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, g x ≠ m})
      (fun t ↦ ?_) (fun t ↦ ?_) t <;> rw [mem_ofPred_eq] <;> intro x hx
    · by_cases hxC : x ∈ S.C
      · exact (by linarith [(S.image_C_subset t ⟨x, hxC, rfl⟩).2] : S.ft t x < m).ne
      · rw [(S.eq_of_notMem_C t x hxC).2.2]
        exact fun hxm ↦ isRegularValue_iff_notMem_image_criticalPoints.1 hmf ⟨x, hx, hxm⟩
    · exact fun hxm ↦
        isRegularValue_iff_notMem_image_criticalPoints.1 (hFS.isRegularValue_marked t)
          ⟨x, (hcritF t).symm ▸ hcritE1 hx, hxm⟩
  · rw [collaredConcat_one, hFS.one_apply_eq, hEp]
    linarith
  · rw [collaredConcat_one]
    exact hFS.one_apply_notMem_Icc
  · rw [collaredConcat_one]
    exact fun x hx ↦ hFS.one_apply_notMem_Icc x ((hcritF 1).symm ▸ hcritE1 hx)
  · simp only [collaredConcat_one]
    refine ⟨hJ₉, ⟨O₉, ?_, hSO₉⟩, hJ₉L⟩
    rw [hFS.sublevel_one]
    exact hsubO₉

end SymplecticGeometry

end
