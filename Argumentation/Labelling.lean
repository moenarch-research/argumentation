/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Argumentation.Extensions
public import Mathlib.Data.Fintype.Pi

/-!
# Labellings

A labelling marks each argument as accepted, rejected or undecided. It is complete if an argument is
accepted exactly when all its attackers are rejected, and rejected exactly when some attacker is
accepted.

* `labellingEquiv`: complete labellings and complete extensions correspond one to one.
* `stable_iff_ne_undec`, `preferred_iff_maximal_inn`, `grounded_iff_minimal_inn`: which labellings
  belong to the stable, preferred and grounded extensions.

## References

* M. Caminada, *On the issue of reinstatement in argumentation*, in: Logics in Artificial
  Intelligence, JELIA 2006
* M. Caminada, D. Gabbay, *A logical account of formal argumentation*, Studia Logica 93 (2009)
-/

@[expose] public section

namespace Argumentation

/-- The three labels. -/
inductive Label
  /-- The argument is accepted. -/
  | inn
  /-- The argument is rejected. -/
  | out
  /-- The argument is neither accepted nor rejected. -/
  | undec
  deriving DecidableEq

instance : Fintype Label := ⟨{.inn, .out, .undec}, fun l => by cases l <;> simp⟩

namespace Framework

variable {A : Type*} (F : Framework A) {S T : Set A} {a : A} {l l' : A → Label}

/-- A complete labelling. -/
structure CompleteLabelling (l : A → Label) : Prop where
  /-- An argument is accepted if and only if all its attackers are rejected. -/
  inn_iff : ∀ a, l a = .inn ↔ ∀ b, F.attacks b a → l b = .out
  /-- An argument is rejected if and only if one of its attackers is accepted. -/
  out_iff : ∀ a, l a = .out ↔ ∃ b, F.attacks b a ∧ l b = .inn

open Classical in
/-- The labelling of a set: its members are accepted, what it attacks is rejected. -/
noncomputable def labelling (S : Set A) (a : A) : Label :=
  if a ∈ S then .inn else if F.AttackedBy S a then .out else .undec

/-- The arguments that a labelling accepts. -/
def accepted (l : A → Label) : Set A := {a | l a = .inn}

variable {F}

/-- In a complete labelling an argument is out iff an accepted argument attacks it. -/
theorem CompleteLabelling.out_iff_attackedBy (h : F.CompleteLabelling l) :
    l a = .out ↔ F.AttackedBy (accepted l) a :=
  (h.out_iff a).trans (exists_congr fun _ => and_comm)

/-- The accepted arguments of a complete labelling form a complete extension. -/
theorem CompleteLabelling.complete (h : F.CompleteLabelling l) : F.Complete (accepted l) where
  conflictFree := conflictFree_iff.mpr fun a (ha : l a = .inn) hatt => by
    rw [h.out_iff_attackedBy.mpr hatt] at ha
    exact Label.noConfusion ha
  acceptable a ha b hb := h.out_iff_attackedBy.mp ((h.inn_iff a).mp ha b hb)
  mem_of_acceptable a ha := (h.inn_iff a).mpr fun b hb => h.out_iff_attackedBy.mpr (ha b hb)

@[simp]
theorem labelling_eq_inn : F.labelling S a = .inn ↔ a ∈ S := by
  unfold labelling; split_ifs <;> simp_all

theorem labelling_eq_out (hS : F.ConflictFree S) :
    F.labelling S a = .out ↔ F.AttackedBy S a := by
  have := conflictFree_iff.mp hS a
  unfold labelling; split_ifs <;> simp_all

/-- The arguments accepted by the labelling of a set are the members of the set. -/
@[simp]
theorem accepted_labelling : accepted (F.labelling S) = S := Set.ext fun _ => labelling_eq_inn

/-- The labelling of a complete extension is complete. -/
theorem Complete.completeLabelling (h : F.Complete S) : F.CompleteLabelling (F.labelling S) where
  inn_iff a := by
    simp only [labelling_eq_inn, labelling_eq_out h.conflictFree]
    exact h.mem_iff
  out_iff a := by
    simp only [labelling_eq_inn, labelling_eq_out h.conflictFree]
    exact exists_congr fun _ => and_comm

/-- A complete labelling is determined by the arguments that it accepts. -/
theorem CompleteLabelling.labelling_accepted (h : F.CompleteLabelling l) :
    F.labelling (accepted l) = l := by
  funext a
  cases ha : l a
  · exact labelling_eq_inn.mpr ha
  · exact (labelling_eq_out h.complete.conflictFree).mpr (h.out_iff_attackedBy.mp ha)
  · have h₁ : a ∉ accepted l := fun hn => Label.noConfusion ((hn : l a = .inn).symm.trans ha)
    have h₂ : ¬ F.AttackedBy (accepted l) a := fun hn =>
      Label.noConfusion ((h.out_iff_attackedBy.mpr hn).symm.trans ha)
    unfold labelling
    rw [ite_eq_right h₁, ite_eq_right h₂]

variable (F) in
/-- Complete labellings and complete extensions correspond one to one. -/
@[simps]
noncomputable def labellingEquiv : {l // F.CompleteLabelling l} ≃ {S // F.Complete S} where
  toFun l := ⟨accepted l.1, l.2.complete⟩
  invFun S := ⟨F.labelling S.1, S.2.completeLabelling⟩
  left_inv l := Subtype.ext l.2.labelling_accepted
  right_inv _ := Subtype.ext accepted_labelling

/-- What more is accepted, more is rejected, and less is left undecided. -/
theorem CompleteLabelling.undec_of_subset (h : F.CompleteLabelling l)
    (h' : F.CompleteLabelling l') (hle : accepted l ⊆ accepted l') (ha : l' a = .undec) :
    l a = .undec := by
  cases hl : l a
  · exact Label.noConfusion ((hle hl : l' a = .inn).symm.trans ha)
  · have := h'.out_iff_attackedBy.mpr ((h.out_iff_attackedBy.mp hl).mono hle)
    exact Label.noConfusion (this.symm.trans ha)
  · rfl

/-- Stable extensions belong to the complete labellings that leave nothing undecided. -/
theorem CompleteLabelling.stable_iff_ne_undec (h : F.CompleteLabelling l) :
    F.Stable (accepted l) ↔ ∀ a, l a ≠ .undec := by
  refine ⟨fun hS a ha => ?_, fun hu => ⟨h.complete.conflictFree, fun a ha => ?_⟩⟩
  · by_cases hin : a ∈ accepted l
    · exact Label.noConfusion ((hin : l a = .inn).symm.trans ha)
    · exact Label.noConfusion ((h.out_iff_attackedBy.mpr (hS.attackedBy a hin)).symm.trans ha)
  · cases hl : l a
    · exact absurd hl ha
    · exact h.out_iff_attackedBy.mp hl
    · exact absurd hl (hu a)

/-- Preferred extensions belong to the complete labellings that accept a maximal set. -/
theorem CompleteLabelling.preferred_iff_maximal_inn (h : F.CompleteLabelling l) :
    F.Preferred (accepted l) ↔
      ∀ l', F.CompleteLabelling l' → accepted l ⊆ accepted l' → accepted l' ⊆ accepted l := by
  rw [preferred_iff_maximal_complete]
  refine ⟨fun hm l' hl' => hm.le_of_ge hl'.complete, fun hm => ⟨h.complete, fun T hT hle => ?_⟩⟩
  have := hm _ hT.completeLabelling
  rw [accepted_labelling] at this
  exact this hle

/-- The grounded extension belongs to the complete labelling that accepts the least. -/
theorem CompleteLabelling.grounded_iff_minimal_inn (h : F.CompleteLabelling l) :
    accepted l = F.grounded ↔ ∀ l', F.CompleteLabelling l' → accepted l ⊆ accepted l' := by
  refine ⟨fun he l' hl' => he ▸ hl'.complete.grounded_subset, fun hm => ?_⟩
  refine subset_antisymm ?_ h.complete.grounded_subset
  simpa using hm _ F.complete_grounded.completeLabelling

end Framework

end Argumentation
