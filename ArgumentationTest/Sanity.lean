/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import Argumentation

/-! Sanity checks: the definitions have instances and non-instances, the notions differ from each
other, and the hypotheses of the main theorems can be met and are needed. -/

namespace ArgumentationTest.Sanity

open Argumentation Framework

/-- `0` and `1` attack each other. -/
def two : Framework (Fin 2) := ⟨fun a b => a ≠ b⟩

instance : DecidableRel two.attacks := fun a b => inferInstanceAs (Decidable (a ≠ b))

/-- `0 → 1 → 2`. -/
def line : Framework (Fin 3) := ⟨fun a b => b.val = a.val + 1⟩

instance : DecidableRel line.attacks :=
  fun a b => inferInstanceAs (Decidable (b.val = a.val + 1))

/-! ### Each definition -/

/-- The direction of attack: `0` is unattacked and attacks `1`. -/
example : line.Acceptable ∅ 0 ∧ ¬ line.Acceptable ∅ 1 ∧ ¬ line.Acceptable ∅ 2 ∧
    line.Acceptable {0} 2 ∧ ¬ line.Acceptable {1} 2 := by
  have h : ∀ (S : Finset (Fin 3)) (a), line.Acceptable S a ↔
      ∀ b, line.attacks b a → ∃ c ∈ S, line.attacks c b := fun _ _ => Iff.rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using (h ∅ 0).mpr (by decide)
  · simpa using (h ∅ 1).not.mpr (by decide)
  · simpa using (h ∅ 2).not.mpr (by decide)
  · simpa using (h {0} 2).mpr (by decide)
  · simpa using (h {1} 2).not.mpr (by decide)

/-- Conflict-free but not admissible: `2` alone does not defend itself. -/
example : line.ConflictFree (({2} : Finset (Fin 3)) : Set (Fin 3)) ∧
    ¬ line.Admissible (({2} : Finset (Fin 3)) : Set (Fin 3)) := by decide +kernel

/-- Admissible but not complete: `0` defends `2`. -/
example : line.Admissible (({0} : Finset (Fin 3)) : Set (Fin 3)) ∧
    ¬ line.Complete (({0} : Finset (Fin 3)) : Set (Fin 3)) := by decide +kernel

/-- Complete but not preferred. -/
example : two.Complete ((∅ : Finset (Fin 2)) : Set (Fin 2)) ∧
    ¬ two.Preferred ((∅ : Finset (Fin 2)) : Set (Fin 2)) := by decide +kernel

/-- A fixed point of the characteristic function need not be conflict-free. So conflict-freeness
cannot be dropped in `complete_iff`. -/
example : two.defended Set.univ = Set.univ ∧ ¬ two.ConflictFree Set.univ := by
  refine ⟨Set.eq_univ_of_forall fun a b hb => ⟨a, trivial, Ne.symm hb⟩, fun h => ?_⟩
  exact h 0 trivial 1 trivial (show (0 : Fin 2) ≠ 1 by decide)

/-- The union of two admissible sets need not be admissible. -/
example : two.Admissible (({0} : Finset (Fin 2)) : Set (Fin 2)) ∧
    two.Admissible (({1} : Finset (Fin 2)) : Set (Fin 2)) ∧
    ¬ two.Admissible (({0, 1} : Finset (Fin 2)) : Set (Fin 2)) := by decide +kernel

/-- Two complete extensions without a common upper bound. The complete extensions form a semilattice
only. -/
example : two.completeFinset = {∅, {0}, {1}} := by decide +kernel

/-- What `0` attacks along the line, and its range. -/
example : line.AttackedBy {0} 1 ∧ ¬ line.AttackedBy {0} 0 ∧ ¬ line.AttackedBy {0} 2 ∧
    line.range {0} = {0, 1} ∧ line.range {2} = {2} := by
  have h : ∀ a b : Fin 3, line.AttackedBy {a} b ↔ b.val = a.val + 1 := fun a b => by
    simp [AttackedBy, line]
  refine ⟨(h 0 1).mpr rfl, (h 0 0).not.mpr (by decide), (h 0 2).not.mpr (by decide), ?_, ?_⟩
  · ext a
    simp only [range, Set.mem_union, Set.mem_ofPred_eq, h, Set.mem_singleton_iff,
      Set.mem_insert_iff]
    revert a; decide
  · ext a
    simp only [range, Set.mem_union, Set.mem_ofPred_eq, h, Set.mem_singleton_iff]
    revert a; decide

/-! ### Finitary and well-founded -/

/-- Among the numbers each attacks the next. In addition `none` is attacked by all odd numbers. -/
def late : Framework (Option ℕ) where
  attacks
    | some a, some b => b = a + 1
    | some a, none => Odd a
    | none, _ => False

/-- `none` is accepted in the end, because all odd numbers are defeated, but at no finite stage. So
`Finitary` is needed in `Finitary.grounded_eq_iUnion`. -/
example : none ∈ late.grounded ∧ ∀ n, none ∉ late.defended^[n] ∅ := by
  have hfix : late.defended late.grounded = late.grounded := late.defended.map_lfp
  have heven : ∀ k, some (2 * k) ∈ late.grounded := fun k => by
    induction k with
    | zero =>
      rw [← hfix]
      rintro (_ | b) hb
      · exact hb.elim
      · have : 2 * 0 = b + 1 := hb
        lia
    | succ k ih =>
      rw [← hfix]
      rintro (_ | b) hb
      · exact hb.elim
      · exact ⟨_, ih, show b = 2 * k + 1 by have : 2 * (k + 1) = b + 1 := hb; lia⟩
  constructor
  · rw [← hfix]
    rintro (_ | b) hb
    · exact hb.elim
    · obtain ⟨k, rfl⟩ := (hb : Odd b)
      exact ⟨_, heven k, rfl⟩
  · -- after `n` steps only numbers below `2 * n` are accepted
    have hbound : ∀ n, ∀ x ∈ late.defended^[n] ∅, ∃ a, x = some a ∧ a < 2 * n := by
      intro n
      induction n with
      | zero => exact fun x hx => absurd hx (Set.notMem_empty x)
      | succ n ih =>
        intro x hx
        rw [Function.iterate_succ_apply'] at hx
        rcases x with _ | a
        · obtain ⟨c, hc, hcb⟩ := hx (some (2 * n + 1)) (show Odd (2 * n + 1) from ⟨n, rfl⟩)
          obtain ⟨a, rfl, ha⟩ := ih c hc
          have : 2 * n + 1 = a + 1 := hcb
          lia
        · refine ⟨a, rfl, ?_⟩
          rcases a with _ | a
          · lia
          · obtain ⟨c, hc, hcb⟩ := hx (some a) (show a + 1 = a + 1 from rfl)
            obtain ⟨d, rfl, hd⟩ := ih c hc
            have : a = d + 1 := hcb
            lia
    intro n h
    obtain ⟨a, ha, -⟩ := hbound n none h
    cases ha

/-- It is well-founded nevertheless, and not finitary. -/
example : ¬ late.Finitary := fun h => by
  have := (h none).preimage (f := fun k : ℕ => some (2 * k + 1)) (fun a _ b _ hab => by
    have : 2 * a + 1 = 2 * b + 1 := Option.some.inj hab
    lia)
  exact Set.infinite_univ (this.subset fun k _ => (⟨k, rfl⟩ : Odd (2 * k + 1)))

/-! ### Controversial arguments -/

/-- Mutual attack is uncontroversial. So Dung's theorem applies to a framework with cycles. -/
example : two.Uncontroversial := by
  have step : ∀ {a b c : Fin 2}, c ≠ b → (¬ b = a ↔ c = a) := by decide
  have key : ∀ {n b a}, two.Path n b a → (Even n ↔ b = a) := by
    intro n b a p
    induction p with
    | nil => simp
    | cons h _ ih =>
      rw [Nat.even_add_one, ih]
      exact step h
  rintro b a ⟨⟨m, hm, p⟩, n, hn, q⟩
  exact Nat.not_even_iff_odd.mpr hm ((key p).mpr ((key q).mp hn))

/-- Along the line `0` indirectly defends `2` and does not attack it, `1` attacks `2` and does not
defend it, and nothing leads back. -/
example : line.IndirectlyDefends 0 2 ∧ ¬ line.IndirectlyAttacks 0 2 ∧
    line.IndirectlyAttacks 1 2 ∧ ¬ line.IndirectlyDefends 1 2 ∧
    ¬ line.IndirectlyDefends 2 0 ∧ ¬ line.IndirectlyAttacks 2 0 := by
  have key : ∀ {n b a}, line.Path n b a → a.val = b.val + n := by
    intro n b a p
    induction p with
    | nil => rfl
    | cons h _ ih => rw [ih, show _ = _ + 1 from h]; lia
  refine ⟨⟨2, even_two, .cons (b := 1) rfl (.cons (b := 2) rfl (.nil 2))⟩, fun ⟨n, hn, p⟩ => ?_,
    ⟨1, odd_one, .cons (b := 2) rfl (.nil 2)⟩, fun ⟨n, hn, p⟩ => ?_, fun ⟨n, _, p⟩ => ?_,
    fun ⟨n, _, p⟩ => ?_⟩
  · obtain rfl : n = 2 := by have : 2 = 0 + n := key p; lia
    exact absurd hn (by decide)
  · obtain rfl : n = 1 := by have : 2 = 1 + n := key p; lia
    exact absurd hn (by decide)
  all_goals
    have : 0 = 2 + n := key p
    lia

/-- The mutual attack is coherent, the cycle of three is not: its preferred extension is not
stable. -/
example : two.Coherent ∧ ¬ (cycle 3).Coherent := by
  refine ⟨fun E hE => ?_, fun h =>
    not_stable_cycle_of_odd (by decide) _ h.exists_stable.choose_spec⟩
  classical
  have key : ∀ S : Finset (Fin 2), two.Preferred S → two.Stable S := by decide +kernel
  have := key E.toFinset
  rw [Set.coe_toFinset] at this
  exact this hE

/-! ### The part that a set leaves open -/

/-- Along a line of four, `{0}` rejects `1` and leaves `2` and `3` open. In the rest `2` still
attacks `3`, and the attack of `1` on `2` is gone. -/
def line₄ : Framework (Fin 4) := ⟨fun a b => b.val = a.val + 1⟩

theorem undecided_line₄ : line₄.undecided {0} = {2, 3} := by
  ext a
  simp only [Framework.undecided, AttackedBy, line₄, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    exists_eq_left, Set.mem_insert_iff]
  revert a; decide

example : (line₄.induce {2, 3}).attacks ⟨2, .inl rfl⟩ ⟨3, .inr rfl⟩ ∧
    ¬ (line₄.induce {2, 3}).attacks ⟨3, .inr rfl⟩ ⟨2, .inl rfl⟩ ∧
    line₄.attacks 1 2 ∧ ∀ b, ¬ (line₄.induce {2, 3}).attacks b ⟨2, .inl rfl⟩ := by
  refine ⟨rfl, (by decide : ¬ 2 = 3 + 1), rfl, ?_⟩
  rintro ⟨b, rfl | rfl⟩ h
  · exact absurd (show 2 = 2 + 1 from h) (by lia)
  · exact absurd (show 2 = 3 + 1 from h) (by lia)

/-- `0` and `1` attack each other and `2` attacks itself. If `{0}` is accepted, only `2` is left
open, and the part that is left open has no stable extension. -/
def pairAndLoop : Framework (Fin 3) := ⟨fun a b => (a, b) ∈ [(0, 1), (1, 0), (2, 2)]⟩

example : pairAndLoop.undecided {0} = {2} ∧
    ¬ ∃ E, (pairAndLoop.induce (pairAndLoop.undecided {0})).Stable E := by
  have h : pairAndLoop.undecided {0} = {2} := by
    ext a
    simp only [Framework.undecided, AttackedBy, pairAndLoop, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, exists_eq_left]
    revert a; decide
  refine ⟨h, ?_⟩
  rw [h]
  rintro ⟨E, hE⟩
  have hloop : ∀ x y : ({2} : Set (Fin 3)), (pairAndLoop.induce {2}).attacks x y := by
    rintro ⟨x, rfl⟩ ⟨y, rfl⟩
    exact (by decide : ((2 : Fin 3), (2 : Fin 3)) ∈ [((0 : Fin 3), (1 : Fin 3)), (1, 0), (2, 2)])
  by_cases hE2 : ⟨2, rfl⟩ ∈ E
  · exact hE.conflictFree _ hE2 _ hE2 (hloop _ _)
  · obtain ⟨⟨b, rfl⟩, hb, -⟩ := hE.attackedBy _ hE2
    exact hE2 hb

/-- `0` attacks `1` and `2`, and `1` attacks `2`. -/
def triangle : Framework (Fin 3) := ⟨fun a b => a < b⟩

/-- Here `0` is controversial with respect to `2`, but the framework is limited controversial. -/
example : ¬ triangle.Uncontroversial ∧ triangle.LimitedControversial := by
  have hlt : ∀ {n b a}, triangle.Path n b a → n ≠ 0 → b < a := by
    intro n b a p
    induction p with
    | nil => exact fun h => absurd rfl h
    | @cons n a b c h p ih =>
      intro _
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · cases p; exact h
      · exact lt_trans (show c < b from h) (ih hn.ne')
  constructor
  · refine fun h => h 0 2 ⟨⟨1, odd_one, .cons ?_ (.nil 2)⟩,
      2, even_two, .cons (b := 1) ?_ (.cons ?_ (.nil 2))⟩
    · exact (by decide : (0 : Fin 3) < 2)
    · exact (by decide : (0 : Fin 3) < 1)
    · exact (by decide : (1 : Fin 3) < 2)
  · refine limitedControversial_of_no_odd_cycle fun a ⟨n, hn, p⟩ => ?_
    exact lt_irrefl a (hlt p hn.pos.ne')

/-- The definition in Dung's words: there is no infinite sequence in which each argument is
controversial with respect to the one before. -/
example {A : Type*} (F : Framework A) :
    F.LimitedControversial ↔ ¬ ∃ f : ℕ → A, ∀ n, F.Controversial (f (n + 1)) (f n) := by
  rw [LimitedControversial, wellFounded_iff_isEmpty_descending_chain, isEmpty_subtype, not_exists]

/-- An argument that attacks itself is controversial with respect to itself. -/
example {A : Type*} {F : Framework A} {a : A} (h : F.attacks a a) : F.Controversial a a :=
  ⟨⟨1, odd_one, .cons h (.nil a)⟩, 0, Even.zero, .nil a⟩

/-- Every number is attacked by all larger ones. -/
def later : Framework ℕ := ⟨fun a b => b < a⟩

/-- Richardson's theorem needs a finite framework or a condition of its kind: here there is no
closed path at all, and still no stable extension. -/
example : (∀ a, ¬ later.IndirectlyAttacks a a) ∧ ¬ ∃ E, later.Stable E := by
  have hlt : ∀ {n b a}, later.Path n b a → a + n ≤ b := by
    intro n b a p
    induction p with
    | nil => exact le_rfl
    | cons h _ ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih h)
  refine ⟨fun a ⟨n, hn, p⟩ => absurd (hlt p) (by have := hn.pos; lia), fun ⟨E, hE⟩ => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a ∈ E := by
    by_contra hn
    obtain ⟨b, hb, -⟩ := hE.attackedBy 0 fun h => hn ⟨0, h⟩
    exact hn ⟨b, hb⟩
  obtain ⟨b, hb, hab⟩ := hE.attackedBy (a + 1) fun h => hE.conflictFree _ h a ha a.lt_succ_self
  exact hE.conflictFree b hb a ha (a.lt_succ_self.trans hab)

/-- In a cycle of three every argument attacks itself indirectly. -/
example (a : ZMod 3) : (cycle 3).IndirectlyAttacks a a := by
  refine ⟨3, by decide, .cons (b := a + 1) rfl (.cons (b := a + 2) ?_ (.cons ?_ (.nil a)))⟩
  · revert a
    change ∀ a : ZMod 3, a + 2 = a + 1 + 1
    decide
  · revert a
    change ∀ a : ZMod 3, a = a + 2 + 1
    decide

/-! ### Semi-stable extensions -/

/-- An argument that attacks itself and an isolated one. There is no stable extension, and the
grounded extension is semi-stable. -/
def selfish : Framework (Fin 2) := ⟨fun a b => a = 0 ∧ b = 0⟩

instance : DecidableRel selfish.attacks := fun a b => inferInstanceAs (Decidable (a = 0 ∧ b = 0))

example : (∃ E, selfish.SemiStable E) ∧ ¬ ∃ E, selfish.Stable E := by
  refine ⟨selfish.exists_semiStable, fun ⟨E, hE⟩ => ?_⟩
  by_cases h : (0 : Fin 2) ∈ E
  · exact hE.conflictFree 0 h 0 h ⟨rfl, rfl⟩
  · obtain ⟨b, hb, hb0, -⟩ := hE.attackedBy 0 h
    exact h (hb0 ▸ hb)

/-! ### Labellings -/

/-- Everything undecided, and the labelling that accepts `i` and rejects the other argument. -/
def undecided : Fin 2 → Label := fun _ => .undec
/-- See `undecided`. -/
def accept (i : Fin 2) : Fin 2 → Label := fun a => if a = i then .inn else .out

/-- The mutual attack has exactly three complete labellings. -/
example (l : Fin 2 → Label) :
    two.CompleteLabelling l ↔ l = undecided ∨ l = accept 0 ∨ l = accept 1 := by
  have key : ∀ x y : Label, ((x = .inn ↔ y = .out) ∧ (x = .out ↔ y = .inn) ∧
      (y = .inn ↔ x = .out) ∧ (y = .out ↔ x = .inn)) ↔
      (x = .undec ∧ y = .undec) ∨ (x = .inn ∧ y = .out) ∨ (x = .out ∧ y = .inn) := by
    rintro (_ | _ | _) (_ | _ | _) <;> simp
  have h01 : ∀ {p : Fin 2 → Prop}, (∀ a, p a) ↔ p 0 ∧ p 1 := Fin.forall_fin_two
  have heq : ∀ m : Fin 2 → Label, l = m ↔ l 0 = m 0 ∧ l 1 = m 1 := fun m => by
    rw [funext_iff, h01]
  have h : two.CompleteLabelling l ↔ (∀ a, l a = .inn ↔ ∀ b, b ≠ a → l b = .out) ∧
      ∀ a, l a = .out ↔ ∃ b, b ≠ a ∧ l b = .inn :=
    ⟨fun h => ⟨h.inn_iff, h.out_iff⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [h, heq, heq, heq]
  simp only [Fin.forall_fin_two, Fin.exists_fin_two, undecided, accept]
  simpa [and_assoc, and_left_comm, and_comm] using key (l 0) (l 1)

/-- Rejecting an argument without a reason does not give a complete labelling, even though every
accepted argument has only rejected attackers. -/
example : let l : Fin 2 → Label := fun a => if a = 0 then .undec else .out
    (∀ a, l a = .inn → ∀ b, two.attacks b a → l b = .out) ∧ ¬ two.CompleteLabelling l := by
  refine ⟨fun a h => ?_, fun h => ?_⟩
  · have key : ∀ a : Fin 2, (if a = 0 then Label.undec else .out) ≠ .inn := by decide
    exact absurd h (key a)
  · have key : ∀ a : Fin 2, (if a = 0 then Label.undec else .out) ≠ .inn := by decide
    obtain ⟨b, -, hb⟩ := (h.out_iff 1).mp (by simp)
    exact key b hb

/-- What a labelling accepts. -/
example : accepted (accept 0) = {0} ∧ accepted (accept 1) = {1} ∧ accepted undecided = ∅ := by
  have h : ∀ i a : Fin 2, accept i a = .inn ↔ a = i := by decide
  exact ⟨Set.ext fun a => h 0 a, Set.ext fun a => h 1 a,
    Set.eq_empty_of_forall_notMem fun a (ha : Label.undec = .inn) => Label.noConfusion ha⟩

/-- The labelling of a set that is not complete: what is neither a member nor attacked is
undecided. -/
example : line.labelling {0} 0 = .inn ∧ line.labelling {0} 1 = .out ∧
    line.labelling {0} 2 = .undec ∧ line.labelling {0, 2} 2 = .inn := by
  simp [labelling, AttackedBy, line]

/-- In a set with a conflict, membership counts more than the attack. -/
example (a : Fin 2) : two.labelling Set.univ a = .inn := by simp [labelling]

theorem labelling_two (i : Fin 2) : two.labelling {i} = accept i := by
  funext a
  have h : two.AttackedBy {i} a ↔ i ≠ a := by simp [AttackedBy, two]
  by_cases ha : a = i
  · simp [labelling, accept, ha]
  · simp [labelling, accept, ha, h, Ne.symm ha]

/-- The bijection on the mutual attack, in both directions. -/
example (i : Fin 2) (hl : two.CompleteLabelling (accept i)) (hS : two.Complete {i}) :
    two.labellingEquiv ⟨accept i, hl⟩ = ⟨{i}, hS⟩ ∧
    two.labellingEquiv.symm ⟨{i}, hS⟩ = ⟨accept i, hl⟩ := by
  have h : two.labellingEquiv.symm ⟨{i}, hS⟩ = ⟨accept i, hl⟩ := Subtype.ext (labelling_two i)
  exact ⟨by rw [← h, Equiv.apply_symm_apply], h⟩

/-- The two hypotheses of the last example hold. -/
example (i : Fin 2) : two.Complete {i} ∧ two.CompleteLabelling (accept i) := by
  have key : ∀ i : Fin 2, two.Complete (({i} : Finset (Fin 2)) : Set (Fin 2)) := by decide +kernel
  have h : two.Complete {i} := by simpa using key i
  exact ⟨h, labelling_two i ▸ h.completeLabelling⟩

end ArgumentationTest.Sanity
