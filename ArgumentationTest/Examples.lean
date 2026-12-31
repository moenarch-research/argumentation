/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import Argumentation

/-! Worked examples, most of them from Dung's paper and the literature after it. -/

namespace ArgumentationTest.Examples

open Argumentation Framework

/-- The framework on `Fin n` with the listed attacks. -/
def ofList (n : ℕ) (l : List (Fin n × Fin n)) : Framework (Fin n) := ⟨fun a b => (a, b) ∈ l⟩

instance (n : ℕ) (l : List (Fin n × Fin n)) : DecidableRel (ofList n l).attacks :=
  fun a b => inferInstanceAs (Decidable ((a, b) ∈ l))

/-! ### Dung's opening example

Two people argue about who is to blame that there are no negotiations. `0` and `1` are arguments of
the first, `2` is the one of the second. `0` and `2` attack each other, `1` attacks `2`. -/

/-- The framework of the exchange. -/
def exchange : Framework (Fin 3) := ofList 3 [(0, 2), (2, 0), (1, 2)]

instance : DecidableRel exchange.attacks := inferInstanceAs (DecidableRel (ofList 3 _).attacks)

/-- The first has the last word: both of their arguments are accepted, on every notion. -/
example : exchange.groundedFinset = {0, 1} ∧ exchange.preferredFinset = {{0, 1}} ∧
    exchange.stableFinset = {{0, 1}} := by decide +kernel

example : exchange.grounded = {0, 1} := by
  rw [← coe_groundedFinset, (by decide +kernel : exchange.groundedFinset = {0, 1})]
  simp

/-! ### The Nixon diamond -/

/-- Nixon is a republican and so no pacifist (`0`); he is a quaker and so a pacifist (`1`). -/
def nixon : Framework (Fin 2) := ofList 2 [(0, 1), (1, 0)]

instance : DecidableRel nixon.attacks := inferInstanceAs (DecidableRel (ofList 2 _).attacks)

/-- Two preferred extensions, both stable. The grounded extension is empty. -/
example : nixon.preferredFinset = {{0}, {1}} ∧ nixon.stableFinset = {{0}, {1}} ∧
    nixon.completeFinset = {∅, {0}, {1}} ∧ nixon.groundedFinset = ∅ := by decide +kernel

/-! ### Self-attack -/

/-- One argument that attacks itself. -/
def liar : Framework (Fin 1) := ofList 1 [(0, 0)]

instance : DecidableRel liar.attacks := inferInstanceAs (DecidableRel (ofList 1 _).attacks)

/-- The empty set is the only preferred extension, and there is no stable one. -/
example : liar.preferredFinset = {∅} ∧ liar.stableFinset = ∅ := by decide +kernel

/-! ### Reinstatement -/

/-- `2` attacks `1`, and `1` attacks `0`. -/
def chain : Framework (Fin 3) := ofList 3 [(1, 0), (2, 1)]

instance : DecidableRel chain.attacks := inferInstanceAs (DecidableRel (ofList 3 _).attacks)

/-- The attack on `0` is itself defeated, and so `0` is accepted. -/
example : chain.groundedFinset = {0, 2} ∧ chain.completeFinset = {{0, 2}} := by decide +kernel

/-! ### Floating acceptance -/

/-- `0` and `1` attack each other, both attack `2`, and `2` attacks `3`. -/
def floating : Framework (Fin 4) := ofList 4 [(0, 1), (1, 0), (0, 2), (1, 2), (2, 3)]

instance : DecidableRel floating.attacks := inferInstanceAs (DecidableRel (ofList 4 _).attacks)

theorem floating_preferred : floating.preferredFinset = {{0, 3}, {1, 3}} := by decide +kernel

theorem floating_grounded : floating.groundedFinset = ∅ := by decide +kernel

/-- `3` is in every preferred extension but not in the grounded one. So the framework is not
relatively grounded. -/
example : ¬ floating.RelativelyGrounded := by
  intro h
  have h3 : (3 : Fin 4) ∈ ⋂₀ {E | floating.Preferred E} := by
    intro E hE
    classical
    have hc : (E.toFinset : Set (Fin 4)) = E := Set.coe_toFinset E
    have : E.toFinset ∈ floating.preferredFinset :=
      (mem_preferredFinset _).mpr (show floating.Preferred _ from hc.symm ▸ hE)
    rw [floating_preferred] at this
    have key : ∀ T ∈ ({{0, 3}, {1, 3}} : Finset (Finset (Fin 4))), (3 : Fin 4) ∈ T := by decide
    rw [← hc]
    exact key _ this
  rw [← show floating.grounded = _ from h, ← coe_groundedFinset, floating_grounded] at h3
  simp at h3

/-! ### A preferred extension that is not stable, next to one that is -/

/-- `0` and `1` attack each other, and `1` attacks the first member of the 3-cycle `2, 3, 4`. -/
def ringed : Framework (Fin 5) := ofList 5 [(0, 1), (1, 0), (1, 2), (2, 3), (3, 4), (4, 2)]

instance : DecidableRel ringed.attacks := inferInstanceAs (DecidableRel (ofList 5 _).attacks)

/-- `{0}` cannot be extended because of the odd cycle. Only `{1, 3}` is stable. -/
example : ringed.preferredFinset = {{0}, {1, 3}} ∧ ringed.stableFinset = {{1, 3}} := by
  decide +kernel

/-- So `{0}` is preferred and not semi-stable. -/
example : ringed.Preferred (({0} : Finset (Fin 5)) : Set (Fin 5)) ∧
    ¬ ringed.SemiStable (({0} : Finset (Fin 5)) : Set (Fin 5)) := by
  have hS : ringed.Stable (({1, 3} : Finset (Fin 5)) : Set (Fin 5)) := by decide +kernel
  have h0 : ¬ ringed.Stable (({0} : Finset (Fin 5)) : Set (Fin 5)) := by decide +kernel
  exact ⟨by decide +kernel, fun h => h0 (h.stable hS)⟩

/-! ### Cycles -/

example : ¬ ∃ E, (cycle 3).Stable E := (exists_stable_cycle_iff 3).not.mpr (by decide)

example : ∃ E, (cycle 6).Stable E := (exists_stable_cycle_iff 6).mpr (by decide)

/-- The stable extensions of the first two examples, stated for sets. -/
example : ∀ F ∈ [exchange, chain], ∃ E, F.Stable E := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨⟨(({0, 1} : Finset (Fin 3)) : Set (Fin 3)), by decide +kernel⟩,
    ⟨(({0, 2} : Finset (Fin 3)) : Set (Fin 3)), by decide +kernel⟩⟩

/-! ### Infinite frameworks -/

/-- Each number attacks the next one. -/
def upward : Framework ℕ := ⟨fun a b => b = a + 1⟩

/-- Backwards every sequence of attacks ends at `0`. So there is one extension: the even numbers. -/
example : upward.grounded = {n | Even n} ∧ ∀ E, upward.Preferred E → E = {n | Even n} := by
  have hwf : WellFounded upward.attacks := by
    refine (measure id).wf.mono fun a b (h : b = a + 1) => ?_
    change a < b
    lia
  have hs : upward.Stable {n | Even n} := by
    refine ⟨fun a ha b hb (h : b = a + 1) => ?_, fun a ha => ?_⟩
    · simp only [Set.mem_ofPred_eq] at ha hb
      rw [h, Nat.even_add_one] at hb
      exact hb ha
    · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp ha
      exact ⟨2 * k, even_two_mul k, rfl⟩
  have h := ((wellFounded_unique hwf).2.2.mp hs)
  exact ⟨h.symm, fun E hE => ((wellFounded_unique hwf).2.1.mp hE).trans h.symm⟩

/-- Each number attacks the one before it. -/
def downward : Framework ℕ := ⟨fun a b => a = b + 1⟩

/-- Now the attacks go back for ever. The even and the odd numbers are both stable, and nothing is
grounded. -/
example : downward.Stable {n | Even n} ∧ downward.Stable {n | Odd n} ∧ downward.grounded = ∅ := by
  refine ⟨⟨fun a ha b hb (h : a = b + 1) => ?_, fun a ha => ⟨a + 1, ?_, rfl⟩⟩,
    ⟨fun a ha b hb (h : a = b + 1) => ?_, fun a ha => ⟨a + 1, ?_, rfl⟩⟩,
    grounded_eq_empty_iff.mpr fun a => ⟨a + 1, rfl⟩⟩
  · simp only [Set.mem_ofPred_eq] at ha hb
    rw [h, Nat.even_add_one] at ha; exact ha hb
  · exact Nat.even_add_one.mpr ha
  · simp only [Set.mem_ofPred_eq] at ha hb
    rw [h, Nat.odd_add_one] at ha; exact ha hb
  · exact Nat.odd_add_one.mpr ha

/-! ### Stable marriage

An argument is a possible couple. `(m', w')` attacks `(m, w)` if it is `m` with someone whom he
likes better than `w`, or `w` with someone whom she likes better than `m`. Dung shows that the
stable extensions are the stable matchings. -/

/-- Two men and two women. Each man prefers the woman with his own number, each woman the man with
the other number. -/
def marriage : Framework (Fin 2 × Fin 2) :=
  ⟨fun c d => (c.1 = d.1 ∧ c.2 = d.1 ∧ d.2 ≠ d.1) ∨ (c.2 = d.2 ∧ c.1 ≠ c.2 ∧ d.1 = d.2)⟩

instance : DecidableRel marriage.attacks := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- Both ways to form two couples are stable matchings. -/
example : marriage.stableFinset = {{(0, 0), (1, 1)}, {(0, 1), (1, 0)}} := by decide +kernel

end ArgumentationTest.Examples
