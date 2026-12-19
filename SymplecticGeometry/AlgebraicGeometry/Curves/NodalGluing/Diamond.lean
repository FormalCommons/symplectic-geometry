/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.ContractionStep
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Matching
import SymplecticGeometry.Data.Sigma.Basic

/-!
# Common ground for the diamonds of contraction steps

Each case of the diamond of two contraction steps
(`TauCeti.NodalGluing.AuxiliaryMarkedCurve.ContractionStep`) contracts two different components
`v₁` and `v₂` of a curve `C` in the two orders, and compares the two curves reached. Both have the
components of `C` other than `v₁` and `v₂`, nested as subtypes in the two orders, and their
normalizations map to that of `C`. The components left over in one order and in the other are
matched by `Equiv.subtypeNeSubtypeNeComm`, under which the underlying component of the image of
`i` is `i.val.val` by definition; a point of either normalization is determined by its image in
the normalization of `C` (`Sigma.map_val_map_val_injective`), and the identity of the components
left over lies over the identity there
(`Diffeomorph.sigmaMap_val_sigmaMap_val_sigmaCongr_subtypeNeSubtypeNeComm`). This file gathers
what the cases share on top of these:

* `TauCeti.NodalGluing.AuxiliaryIso.ofSubtypeNeSubtypeNe`: the arrow between two curves on the
  components left over that is the identity on the normalization of `C`, from a matching of flag
  pairs and of marks checked in that normalization. It plays the part of Tau Ceti's
  `TauCeti.DualGraph.Iso.ofSubtypeSubtype` (`DualGraph/Stabilization.lean`) for dual graphs.
* facts about the components of gluing data: a tail and a bridge are different components
  (`TauCeti.NodalGluing.ne_of_tail_of_bridge`), deleting a component keeps the component of each
  remaining flag point (`TauCeti.NodalGluing.coe_fst_flagPoint_deleteComponent`), and contracting
  a bridge keeps the marks of every other component
  (`TauCeti.NodalGluing.Marking.setOf_fst_point_contractBridge_eq`,
  `TauCeti.NodalGluing.AuxiliaryMarkedCurve.subsingleton_contractBridge_of_subsingleton`), and
  contracting a tail keeps the marks of every component that it is not attached to
  (`TauCeti.NodalGluing.Marking.fst_point_contractTail_eq_iff`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], §9.3.
* [F. F. Knudsen, *The projectivity of the moduli space of stable curves, II: The stacks
  `M_{g,n}`*, Math. Scand. 52 (1983), 161–199][Knudsen1983], §2, for the stabilization of
  pointed curves, as cited in Tau Ceti's `DualGraph/Stabilization.lean`.
-/

public noncomputable section

open scoped Manifold ContDiff

namespace TauCeti.NodalGluing

/-! ### A tail and a bridge -/

section TailBridge

variable {ι Flag : Type*} {X : ι → Type*} {d : FlagPairData ι Flag X} {v₁ v₂ : ι}
  {p₀ : Flag × Bool} {p : Fin 2 → Flag × Bool}

/-- A tail and a bridge are different components. -/
theorem ne_of_tail_of_bridge (htail : ∀ q, (flagPoint d q).1 = v₁ ↔ q = p₀)
    (hbridge : ∀ q, (flagPoint d q).1 = v₂ ↔ q = p 0 ∨ q = p 1) (hp : (p 0).1 ≠ (p 1).1) :
    v₁ ≠ v₂ := by
  rintro rfl
  exact hp <| congrArg Prod.fst <| ((htail _).mp ((hbridge _).mpr (.inl rfl))).trans
    ((htail _).mp ((hbridge _).mpr (.inr rfl))).symm

/-- The flag points of the data with a component deleted lie on the components of the flag points
of the original data. -/
@[simp]
theorem coe_fst_flagPoint_deleteComponent {v : ι}
    (q : {f : Flag // d.fst f ≠ v ∧ d.snd f ≠ v} × Bool) :
    ((flagPoint (d.deleteComponent v) q).1 : ι) = (flagPoint d (q.1.val, q.2)).1 :=
  congrArg Sigma.fst (sigmaMap_flagPoint_deleteComponent q)

/-- **Contracting a bridge does not change the marks of another component.** If `v₂` is an
unmarked bridge, contracted at its chosen flag points, then a component `v₁ ≠ v₂` carries the same
marks before and after. -/
theorem Marking.setOf_fst_point_contractBridge_eq {L : Type*} {m : Marking d L}
    (hv : m.IsUnmarkedBridge v₂) (hne : v₁ ≠ v₂) :
    {l | ((m.contractBridge hv.flagPoint_fst_eq_iff hv.fst_flags_zero_ne_fst_flags_one
        hv.point_fst_ne).point l).1 = ⟨v₁, hne⟩} = {l | (m.point l).1 = v₁} := by
  ext l
  simp [Marking.point_contractBridge, Subtype.ext_iff]

/-- **Contracting a tail does not move marks onto or off a far component.** On a component `w`
that is neither the tail `v` nor the component that the tail is attached to, a mark lies on `w`
after the contraction exactly when it does before. -/
theorem Marking.fst_point_contractTail_eq_iff {L : Type*} {m : Marking d L} {v : ι}
    (hv : m.IsContractibleTail v) {w : ι} (hw : w ≠ v)
    (hatt : (flagPoint d (hv.flag.1, !hv.flag.2)).1 ≠ w) (l : L) :
    ((m.contractTail hv.flagPoint_fst_eq_iff hv.subsingleton_marks).point l).1 = ⟨w, hw⟩ ↔
      (m.point l).1 = w := by
  by_cases hl : (m.point l).1 = v
  · rw [Marking.point_contractTail_of_fst_eq _ m _ hl, fst_attachPoint, hl, Subtype.mk.injEq]
    exact iff_of_false hatt hw.symm
  · rw [Marking.point_contractTail_of_fst_ne _ m _ hl, Subtype.mk.injEq]

end TailBridge

namespace AuxiliaryMarkedCurve

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {N R : Type*}

/-- **Contracting a bridge keeps a component with at most one mark.** If `v₁ ≠ v₂` carries at most
one mark and the unmarked bridge `v₂` is contracted at its chosen flag points, then `v₁` still
carries at most one mark. -/
theorem subsingleton_contractBridge_of_subsingleton (C : AuxiliaryMarkedCurve I n N R)
    {v₁ v₂ : C.ι} (hm₁ : {l | (C.marking.point l).1 = v₁}.Subsingleton)
    (hv : C.marking.IsUnmarkedBridge v₂) (hne : v₁ ≠ v₂) :
    {l | ((C.contractBridge hv.flagPoint_fst_eq_iff hv.fst_flags_zero_ne_fst_flags_one
        hv.point_fst_ne).marking.point l).1 = ⟨v₁, hne⟩}.Subsingleton := by
  rwa [contractBridge_marking, Marking.setOf_fst_point_contractBridge_eq hv]

end AuxiliaryMarkedCurve

/-! ### The arrow between the two curves reached -/

namespace AuxiliaryIso

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)]
  {v₁ v₂ : ι} (hne : v₁ ≠ v₂) {Flag Flag' : Type*}
  {d : FlagPairData {i : {i // i ≠ v₁} // i ≠ ⟨v₂, hne.symm⟩} Flag fun i ↦ X i.val.val}
  {d' : FlagPairData {i : {i // i ≠ v₂} // i ≠ ⟨v₁, hne⟩} Flag' fun i ↦ X i.val.val}
  {N R : Type*} {m : Marking d (N ⊕ R)} {m' : Marking d' (N ⊕ R)}

/-- **The arrow that is the identity over the original curve.** Let `d` and `d'` be gluing data on
the components other than `v₁` and `v₂`, nested in the two orders, each component carrying its
manifold `X i`. A matching `φ` of their flag pairs, under which the two points of each flag pair
lie over those of its partner in `Σ i, X i`, and a permutation `π` of the auxiliary labels, under
which each mark lies over its partner, give the arrow from `m` to `m'` that is the identity of
each component. This plays the part of Tau Ceti's `TauCeti.DualGraph.Iso.ofSubtypeSubtype` for
curves. -/
def ofSubtypeNeSubtypeNe (φ : Flag ≃ Flag')
    (h : ∀ q : Flag × Bool, ∃ b,
      Sigma.map Subtype.val (fun _ ↦ id)
          (Sigma.map Subtype.val (fun _ ↦ id) (flagPoint d q) : Σ i : {i // i ≠ v₁}, X i) =
        Sigma.map Subtype.val (fun _ ↦ id)
          (Sigma.map Subtype.val (fun _ ↦ id) (flagPoint d' (φ q.1, b)) :
            Σ i : {i // i ≠ v₂}, X i))
    (π : Equiv.Perm R)
    (hinl : ∀ a,
      Sigma.map Subtype.val (fun _ ↦ id)
          (Sigma.map Subtype.val (fun _ ↦ id) (m.point (.inl a)) : Σ i : {i // i ≠ v₁}, X i) =
        Sigma.map Subtype.val (fun _ ↦ id)
          (Sigma.map Subtype.val (fun _ ↦ id) (m'.point (.inl a)) : Σ i : {i // i ≠ v₂}, X i))
    (hinr : ∀ j,
      Sigma.map Subtype.val (fun _ ↦ id)
          (Sigma.map Subtype.val (fun _ ↦ id) (m.point (.inr j)) : Σ i : {i // i ≠ v₁}, X i) =
        Sigma.map Subtype.val (fun _ ↦ id)
          (Sigma.map Subtype.val (fun _ ↦ id) (m'.point (.inr (π j))) :
            Σ i : {i // i ≠ v₂}, X i)) :
    AuxiliaryIso I n m m' :=
  ofMatching (Equiv.subtypeNeSubtypeNeComm hne) (fun i ↦ Diffeomorph.refl I (X i.val.val) n) φ
    (fun q ↦ (h q).imp fun _ hb ↦ Sigma.map_val_map_val_injective <|
      (Diffeomorph.sigmaMap_val_sigmaMap_val_sigmaCongr_subtypeNeSubtypeNeComm hne _).trans hb)
    π
    (fun a ↦ Sigma.map_val_map_val_injective <|
      (Diffeomorph.sigmaMap_val_sigmaMap_val_sigmaCongr_subtypeNeSubtypeNeComm hne _).trans
        (hinl a))
    (fun j ↦ Sigma.map_val_map_val_injective <|
      (Diffeomorph.sigmaMap_val_sigmaMap_val_sigmaCongr_subtypeNeSubtypeNeComm hne _).trans
        (hinr j))

variable {hne}

/-- The arrow that is the identity over the original curve sends the point `x` of a component to
the same point of the same component, seen in the other order. -/
@[simp]
theorem ofSubtypeNeSubtypeNe_apply (φ : Flag ≃ Flag') (h : _) (π : Equiv.Perm R) (hinl : _)
    (hinr : _) (x : Σ i : {i : {i // i ≠ v₁} // i ≠ ⟨v₂, hne.symm⟩}, X i.val.val) :
    ofSubtypeNeSubtypeNe (I := I) (n := n) (m := m) (m' := m') hne φ h π hinl hinr x =
      ⟨Equiv.subtypeNeSubtypeNeComm hne x.1, x.2⟩ :=
  ofMatching_apply _ _ _ _ x

/-- The arrow that is the identity over the original curve permutes the auxiliary labels by
`π`. -/
@[simp]
theorem perm_ofSubtypeNeSubtypeNe (φ : Flag ≃ Flag') (h : _) (π : Equiv.Perm R) (hinl : _)
    (hinr : _) :
    (ofSubtypeNeSubtypeNe (I := I) (n := n) (m := m) (m' := m') hne φ h π hinl hinr).perm = π :=
  perm_ofMatching ..

/-- The arrow that is the identity over the original curve keeps the underlying point of
`Σ i, X i`. -/
theorem sigmaMap_val_sigmaMap_val_ofSubtypeNeSubtypeNe_apply (φ : Flag ≃ Flag') (h : _)
    (π : Equiv.Perm R) (hinl : _) (hinr : _)
    (x : Σ i : {i : {i // i ≠ v₁} // i ≠ ⟨v₂, hne.symm⟩}, X i.val.val) :
    Sigma.map Subtype.val (fun _ ↦ id) (Sigma.map Subtype.val (fun _ ↦ id)
        (ofSubtypeNeSubtypeNe (I := I) (n := n) (m := m) (m' := m') hne φ h π hinl hinr x) :
          Σ i : {i // i ≠ v₂}, X i) =
      Sigma.map Subtype.val (fun _ ↦ id)
        (Sigma.map Subtype.val (fun _ ↦ id) x : Σ i : {i // i ≠ v₁}, X i) := by
  rw [ofSubtypeNeSubtypeNe_apply]
  -- `simp` cannot reduce `Sigma.map` on the pair `x`, which is not written out; both sides are
  -- `⟨x.1.1.1, x.2⟩` by the definitions of `Sigma.map` and `Equiv.subtypeNeSubtypeNeComm`.
  rfl

end AuxiliaryIso

end TauCeti.NodalGluing

end
