/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Finset.Image
public import TauCeti.Order.Extension.Linear
import SymplecticGeometry.Data.Finset.Image

/-!
# The embedding of a partial order in its linear extension

Mathlib's `toLinearExtension` is a monotone map from a partial order `α` to its linear extension
`LinearExtension α`. Since it is injective, it is strictly monotone
(`strictMono_toLinearExtension`). The identity map back, Tau Ceti's `TauCeti.ofLinearExtension`,
is injective as well (`TauCeti.ofLinearExtension_injective`), and it carries a finite set read in
the linear extension back to itself (`TauCeti.image_ofLinearExtension_map_linearExtensionEquiv`).

An embedding `φ` acts on the linear extensions as Mathlib's
`φ.congr linearExtensionEquiv linearExtensionEquiv`. For linear orders this is strictly monotone
when `φ` is (`Function.Embedding.strictMono_congr_linearExtensionEquiv`), and reading `s.map φ`
in the linear extension is mapping `s`, read there, along it
(`TauCeti.finsetCongr_linearExtensionEquiv_map`).

An equivalence `e : α ≃ β` of partial orders induces the equivalence
`Equiv.linearExtensionCongr e : LinearExtension α ≃ LinearExtension β`, which is `e` read on the
linear extensions through `TauCeti.linearExtensionEquiv` at both ends. It commutes
with `toLinearExtension` and `TauCeti.ofLinearExtension`, with inverses and composites, and as an
embedding it is `e.toEmbedding.congr linearExtensionEquiv linearExtensionEquiv`
(`Equiv.toEmbedding_linearExtensionCongr`).
-/

public section

variable {α : Type*} [PartialOrder α]

/-- The embedding of a partial order in its linear extension is strictly monotone. -/
theorem strictMono_toLinearExtension : StrictMono (toLinearExtension (α := α)) :=
  toLinearExtension.monotone.strictMono_of_injective fun _ _ h ↦ h

/-- The identity map from the linear extension of a partial order back to the order is
injective. -/
theorem TauCeti.ofLinearExtension_injective :
    Function.Injective (TauCeti.ofLinearExtension (S := α)) :=
  Function.LeftInverse.injective TauCeti.toLinearExtension_ofLinearExtension

/-- Carrying a finite set of a partial order to its linear extension along
`TauCeti.linearExtensionEquiv` and back by `TauCeti.ofLinearExtension` gives the set back. Since
`Equiv.finsetCongr_apply` is a `simp` lemma, `simp` uses this one to show
`(Equiv.finsetCongr linearExtensionEquiv s).image ofLinearExtension = s`. -/
@[simp]
theorem TauCeti.image_ofLinearExtension_map_linearExtensionEquiv [DecidableEq α]
    (s : Finset α) :
    (s.map TauCeti.linearExtensionEquiv.toEmbedding).image TauCeti.ofLinearExtension = s := by
  rw [← TauCeti.coe_linearExtensionEquiv_symm, Equiv.symm_image_map_of_finset]

/-- Carrying a finite set of the linear extension of a partial order to the lexicographic copy
`Lex α` along `toLex ∘ TauCeti.ofLinearExtension` and reading it through `ofLex` is the same as
mapping it to `α` by `TauCeti.ofLinearExtension`. -/
theorem TauCeti.image_ofLex_finsetCongr_linearExtensionEquiv_symm_trans_toLex [DecidableEq α]
    (s : Finset (LinearExtension α)) :
    (Equiv.finsetCongr (TauCeti.linearExtensionEquiv.symm.trans toLex) s).image ofLex =
      s.image TauCeti.ofLinearExtension := by
  rw [Equiv.finsetCongr_apply, Equiv.trans_toEmbedding, ← Finset.map_map,
    Finset.image_ofLex_map_toLex, Finset.map_eq_image, Equiv.coe_toEmbedding,
    TauCeti.coe_linearExtensionEquiv_symm]

/-- A strictly monotone embedding `φ` of linear orders stays strictly monotone when read on the
linear extensions, as `φ.congr linearExtensionEquiv linearExtensionEquiv`. -/
theorem Function.Embedding.strictMono_congr_linearExtensionEquiv {α β : Type*} [LinearOrder α]
    [LinearOrder β] {φ : α ↪ β} (hφ : StrictMono φ) :
    StrictMono (φ.congr TauCeti.linearExtensionEquiv TauCeti.linearExtensionEquiv) := by
  intro a b hab
  simp only [Function.Embedding.congr_apply, TauCeti.coe_linearExtensionEquiv,
    TauCeti.coe_linearExtensionEquiv_symm]
  refine strictMono_toLinearExtension (hφ ?_)
  rwa [← TauCeti.toLinearExtension_ofLinearExtension a,
    ← TauCeti.toLinearExtension_ofLinearExtension b,
    (strictMono_toLinearExtension (α := α)).lt_iff_lt] at hab

/-- Mapping a finite set along an embedding `φ` and reading it in the linear extension is reading
it in the linear extension and mapping it along `φ` read on the linear extensions, that is, along
`φ.congr linearExtensionEquiv linearExtensionEquiv`. -/
theorem TauCeti.finsetCongr_linearExtensionEquiv_map {β : Type*} [PartialOrder β] (φ : α ↪ β)
    (s : Finset α) :
    Equiv.finsetCongr TauCeti.linearExtensionEquiv (s.map φ) =
      (Equiv.finsetCongr TauCeti.linearExtensionEquiv s).map
        (φ.congr TauCeti.linearExtensionEquiv TauCeti.linearExtensionEquiv) := by
  rw [Equiv.finsetCongr_apply, Equiv.finsetCongr_apply, Finset.map_map, Finset.map_map]
  refine congrArg (Finset.map · s) (Function.Embedding.ext fun a ↦ ?_)
  simp

namespace Equiv

variable {β γ : Type*} [PartialOrder β] [PartialOrder γ]

/-- The equivalence of linear extensions induced by an equivalence `e : α ≃ β` of partial orders:
`e` read on `LinearExtension α` and `LinearExtension β` through `TauCeti.linearExtensionEquiv`. -/
noncomputable def linearExtensionCongr (e : α ≃ β) : LinearExtension α ≃ LinearExtension β :=
  TauCeti.linearExtensionEquiv.symm.trans (e.trans TauCeti.linearExtensionEquiv)

theorem linearExtensionCongr_def (e : α ≃ β) :
    e.linearExtensionCongr =
      TauCeti.linearExtensionEquiv.symm.trans (e.trans TauCeti.linearExtensionEquiv) :=
  (rfl)

theorem linearExtensionCongr_apply (e : α ≃ β) (a : LinearExtension α) :
    e.linearExtensionCongr a = toLinearExtension (e (TauCeti.ofLinearExtension a)) := by
  rw [linearExtensionCongr_def, trans_apply, trans_apply, TauCeti.coe_linearExtensionEquiv_symm,
    TauCeti.coe_linearExtensionEquiv]

@[simp]
theorem linearExtensionCongr_toLinearExtension (e : α ≃ β) (a : α) :
    e.linearExtensionCongr (toLinearExtension a) = toLinearExtension (e a) := by
  rw [linearExtensionCongr_apply, TauCeti.ofLinearExtension_toLinearExtension]

@[simp]
theorem ofLinearExtension_linearExtensionCongr (e : α ≃ β) (a : LinearExtension α) :
    TauCeti.ofLinearExtension (e.linearExtensionCongr a) = e (TauCeti.ofLinearExtension a) := by
  rw [linearExtensionCongr_apply, TauCeti.ofLinearExtension_toLinearExtension]

@[simp]
theorem linearExtensionCongr_refl : (Equiv.refl α).linearExtensionCongr = Equiv.refl _ :=
  Equiv.ext fun a ↦ by
    rw [linearExtensionCongr_apply, refl_apply, refl_apply,
      TauCeti.toLinearExtension_ofLinearExtension]

@[simp]
theorem linearExtensionCongr_symm (e : α ≃ β) :
    e.linearExtensionCongr.symm = e.symm.linearExtensionCongr := by
  rw [symm_eq_iff_trans_eq_refl]
  ext a
  rw [trans_apply, linearExtensionCongr_apply, ofLinearExtension_linearExtensionCongr,
    symm_apply_apply, TauCeti.toLinearExtension_ofLinearExtension, refl_apply]

@[simp]
theorem linearExtensionCongr_trans (e : α ≃ β) (f : β ≃ γ) :
    e.linearExtensionCongr.trans f.linearExtensionCongr = (e.trans f).linearExtensionCongr :=
  Equiv.ext fun a ↦ by
    rw [trans_apply, linearExtensionCongr_apply, ofLinearExtension_linearExtensionCongr,
      linearExtensionCongr_apply, trans_apply]

/-- As an embedding, the equivalence of linear extensions induced by `e` is the embedding
`e.toEmbedding` read on the linear extensions. -/
theorem toEmbedding_linearExtensionCongr (e : α ≃ β) :
    e.linearExtensionCongr.toEmbedding =
      e.toEmbedding.congr TauCeti.linearExtensionEquiv TauCeti.linearExtensionEquiv :=
  Function.Embedding.ext fun a ↦ by
    rw [coe_toEmbedding, Function.Embedding.congr_apply, coe_toEmbedding,
      linearExtensionCongr_def, trans_apply, trans_apply, Function.comp_apply, Function.comp_apply]

end Equiv

end
