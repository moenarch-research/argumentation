/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Argumentation.Extensions
public import Mathlib.Data.Fintype.Powerset

/-!
# Finite frameworks

For a finite framework with decidable attack all notions are decidable, so that `decide` can prove
that a set is or is not an extension.

* `groundedFinset`: the grounded extension, computed by applying the characteristic function to the
  empty set as many times as there are arguments; `coe_groundedFinset` proves it correct.
* `completeFinset`, `preferredFinset`, `stableFinset`: the list of all extensions of each kind.
-/

@[expose] public section

namespace Argumentation

namespace Framework

variable {A : Type*} (F : Framework A) [Fintype A] [DecidableRel F.attacks] {S : Finset A} {a : A}

instance : Decidable (F.AttackedBy S a) := inferInstanceAs (Decidable (∃ b ∈ S, F.attacks b a))

instance : Decidable (F.Acceptable S a) :=
  inferInstanceAs (Decidable (∀ b, F.attacks b a → F.AttackedBy S b))

omit [Fintype A] [DecidableRel F.attacks] in
theorem conflictFree_coe : F.ConflictFree S ↔ ∀ a ∈ S, ∀ b ∈ S, ¬ F.attacks a b := Iff.rfl

instance : Decidable (F.ConflictFree S) := decidable_of_iff _ F.conflictFree_coe.symm

instance : Decidable (F.Admissible S) :=
  decidable_of_iff (F.ConflictFree S ∧ ∀ a ∈ S, F.Acceptable S a) ⟨fun h => ⟨h.1, h.2⟩,
    fun h => ⟨h.1, h.2⟩⟩

variable [DecidableEq A]

instance : Decidable (F.Complete S) :=
  decidable_of_iff (F.Admissible S ∧ ∀ a, F.Acceptable S a → a ∈ S) ⟨fun h => ⟨h.1, h.2⟩,
    fun h => ⟨h.1, h.2⟩⟩

instance : Decidable (F.Stable S) :=
  decidable_of_iff (F.ConflictFree S ∧ ∀ a, a ∉ S → F.AttackedBy S a) ⟨fun h => ⟨h.1, h.2⟩,
    fun h => ⟨h.1, h.2⟩⟩

omit [DecidableRel F.attacks] [DecidableEq A] in
theorem preferred_coe :
    F.Preferred S ↔ F.Admissible S ∧ ∀ T : Finset A, S ⊆ T → F.Admissible T → T ⊆ S := by
  refine ⟨fun h => ⟨h.prop, fun T hST hT => ?_⟩, fun h => ⟨h.1, fun T hT hST => ?_⟩⟩
  · exact Finset.coe_subset.mp (h.le_of_ge hT (Finset.coe_subset.mpr hST))
  · classical
    have hc : (T.toFinset : Set A) = T := Set.coe_toFinset T
    have := h.2 T.toFinset (by rw [← Finset.coe_subset, hc]; exact hST) (hc.symm ▸ hT)
    rw [← Finset.coe_subset, hc] at this
    exact this

instance : Decidable (F.Preferred S) := decidable_of_iff _ F.preferred_coe.symm

/-! ### The grounded extension -/

/-- The characteristic function on finite sets. -/
def defendedFinset (S : Finset A) : Finset A := Finset.univ.filter fun a => F.Acceptable S a

/-- The grounded extension of a finite framework. -/
def groundedFinset : Finset A := F.defendedFinset^[Fintype.card A] ∅

omit [DecidableEq A] in
theorem coe_defendedFinset (S : Finset A) : (F.defendedFinset S : Set A) = F.defended S := by
  ext a
  simp [defendedFinset]

omit [DecidableEq A] in
theorem coe_iterate_defendedFinset (n : ℕ) :
    ((F.defendedFinset^[n] ∅ : Finset A) : Set A) = F.defended^[n] ∅ := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      coe_defendedFinset, ih]

omit [DecidableEq A] in
/-- The computation of the grounded extension is correct. -/
theorem coe_groundedFinset : (F.groundedFinset : Set A) = F.grounded := by
  have hmono : ∀ n, F.defendedFinset^[n] ∅ ⊆ F.defendedFinset^[n + 1] ∅ := fun n => by
    rw [← Finset.coe_subset, coe_iterate_defendedFinset, coe_iterate_defendedFinset]
    exact F.monotone_iterate_defended n.le_succ
  -- each step is a fixed point or adds an argument
  have key : ∀ n, F.defendedFinset^[n + 1] ∅ = F.defendedFinset^[n] ∅ ∨
      n + 1 ≤ (F.defendedFinset^[n + 1] ∅).card := fun n => by
    induction n with
    | zero =>
      refine or_iff_not_imp_left.mpr fun h => Finset.card_pos.mpr ?_
      exact Finset.ne_empty_iff_nonempty.mp h
    | succ n ih =>
      rcases ih with h | h
      · exact .inl (by
          rw [Function.iterate_succ_apply', h, ← Function.iterate_succ_apply' F.defendedFinset, h])
      · refine or_iff_not_imp_left.mpr fun hne => h.trans_lt (Finset.card_lt_card ?_)
        exact (hmono (n + 1)).ssubset_of_ne (Ne.symm hne)
  have hfix : F.defendedFinset F.groundedFinset = F.groundedFinset := by
    rw [groundedFinset, ← Function.iterate_succ_apply' (f := F.defendedFinset)]
    exact (key _).resolve_right fun h =>
      Nat.lt_irrefl _ (h.trans (Finset.card_le_univ _))
  apply subset_antisymm
  · rw [groundedFinset, coe_iterate_defendedFinset]
    induction Fintype.card A with
    | zero => exact Set.empty_subset _
    | succ n ih => rw [Function.iterate_succ_apply']; exact F.defended.map_le_lfp ih
  · exact F.defended.lfp_le_fixed (by rw [← coe_defendedFinset, hfix])

/-! ### Lists of extensions -/

/-- All complete extensions. -/
def completeFinset : Finset (Finset A) := Finset.univ.filter fun S => F.Complete S

/-- All preferred extensions. -/
def preferredFinset : Finset (Finset A) := Finset.univ.filter fun S => F.Preferred S

/-- All stable extensions. -/
def stableFinset : Finset (Finset A) := Finset.univ.filter fun S => F.Stable S

@[simp]
theorem mem_completeFinset : S ∈ F.completeFinset ↔ F.Complete S := by simp [completeFinset]

@[simp]
theorem mem_preferredFinset : S ∈ F.preferredFinset ↔ F.Preferred S := by simp [preferredFinset]

@[simp]
theorem mem_stableFinset : S ∈ F.stableFinset ↔ F.Stable S := by simp [stableFinset]

end Framework

end Argumentation
