/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Argumentation.Extensions
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.WellFounded

/-!
# Coherence and odd cycles

A framework is *coherent* if all its preferred extensions are stable. Then it has a stable
extension. What can go wrong are attacks along odd cycles.

* `Path n b a`: `b` reaches `a` by `n` attacks. An argument indirectly attacks another if it reaches
  it in an odd number of steps, and indirectly defends it if the number is even.
* `LimitedControversial.coherent`: if there is no infinite sequence of arguments, each both an
  indirect attacker and an indirect defender of the one before, then the framework is coherent.
* `Uncontroversial.coherent_and_relativelyGrounded`: if no argument is both for another one, then
  moreover the grounded extension is the intersection of the preferred ones. These two are Dung's
  theorem.
* `coherent_of_no_odd_cycle`: a finite framework without closed odd path is coherent. So it has a
  stable extension, which is Richardson's theorem on kernels, for finite directed graphs. From a
  vertex outside a kernel an arrow leads into the kernel, while a stable extension attacks what is
  outside. So the stable extensions are the kernels of the graph with all arrows reversed.
* `exists_stable_cycle_iff`: a cycle of `n` arguments has a stable extension if and only if `n` is
  even.

## References

* P. M. Dung, *On the acceptability of arguments and its fundamental role in nonmonotonic reasoning,
  logic programming and n-person games*, Artificial Intelligence 77 (1995)
* M. Richardson, *Solutions of irreflexive relations*, Annals of Mathematics 58 (1953)
-/

@[expose] public section

namespace Argumentation

namespace Framework

variable {A : Type*} (F : Framework A) {S E : Set A} {a b c : A} {m n : ℕ}

/-- `F.Path n b a`: there are `n` attacks in a row that lead from `b` to `a`. Arguments may
repeat. -/
inductive Path : ℕ → A → A → Prop
  /-- The path without attacks. -/
  | nil (a : A) : Path 0 a a
  /-- Put an attack in front of a path. -/
  | cons {n : ℕ} {a b c : A} (h : F.attacks c b) (p : Path n b a) : Path (n + 1) c a

/-- `b` indirectly attacks `a`: it reaches `a` in an odd number of steps. -/
def IndirectlyAttacks (b a : A) : Prop := ∃ n, Odd n ∧ F.Path n b a

/-- `b` indirectly defends `a`: it reaches `a` in an even number of steps. In particular every
argument indirectly defends itself. -/
def IndirectlyDefends (b a : A) : Prop := ∃ n, Even n ∧ F.Path n b a

/-- `b` is controversial with respect to `a`: it both indirectly attacks and indirectly defends
`a`. -/
def Controversial (b a : A) : Prop := F.IndirectlyAttacks b a ∧ F.IndirectlyDefends b a

/-- No argument is controversial with respect to any argument. -/
def Uncontroversial : Prop := ∀ b a, ¬ F.Controversial b a

/-- There is no infinite sequence of arguments, each controversial with respect to the one
before. -/
def LimitedControversial : Prop := WellFounded F.Controversial

/-- Every preferred extension is stable. -/
def Coherent : Prop := ∀ E, F.Preferred E → F.Stable E

/-- The grounded extension is the intersection of the preferred extensions. -/
def RelativelyGrounded : Prop := F.grounded = ⋂₀ {E | F.Preferred E}

variable {F}

theorem Path.trans (p : F.Path m c b) (q : F.Path n b a) : F.Path (m + n) c a := by
  induction p with
  | nil => rwa [Nat.zero_add]
  | cons h _ ih => rw [Nat.add_right_comm]; exact .cons h (ih q)

theorem Path.of_induce {P : Set A} {b a : P} (p : (F.induce P).Path n b a) : F.Path n b a := by
  induction p with
  | nil => exact .nil _
  | cons h _ ih => exact .cons h ih

theorem Controversial.of_induce {P : Set A} {b a : P} (h : (F.induce P).Controversial b a) :
    F.Controversial b a :=
  ⟨h.1.imp fun _ h => ⟨h.1, h.2.of_induce⟩, h.2.imp fun _ h => ⟨h.1, h.2.of_induce⟩⟩

/-- If no argument is controversial, then in particular there is no infinite sequence of arguments,
each controversial with respect to the one before. -/
theorem Uncontroversial.limitedControversial (h : F.Uncontroversial) : F.LimitedControversial :=
  ⟨fun a => ⟨a, fun b hb => absurd hb (h b a)⟩⟩

/-- A coherent framework has a stable extension. -/
theorem Coherent.exists_stable (h : F.Coherent) : ∃ E, F.Stable E :=
  let ⟨E, hE⟩ := F.exists_preferred; ⟨E, h E hE⟩

/-- Suppose every argument is attacked, and nothing is controversial with respect to `a`. Then the
arguments that indirectly defend `a` form an admissible set. -/
theorem admissible_indirectlyDefends (hatt : ∀ b, ∃ c, F.attacks c b)
    (ha : ∀ b, ¬ F.Controversial b a) : F.Admissible {b | F.IndirectlyDefends b a} where
  conflictFree := by
    rintro b hb c ⟨n, hn, p⟩ hbc
    exact ha b ⟨⟨n + 1, hn.add_one, .cons hbc p⟩, hb⟩
  acceptable := by
    rintro b ⟨n, hn, p⟩ c hcb
    obtain ⟨d, hd⟩ := hatt c
    exact ⟨d, ⟨n + 2, hn.add even_two, .cons hd (.cons hcb p)⟩, hd⟩

/-- Suppose `E` is complete and leaves `a` open, and nothing in the part that `E` leaves open is
controversial with respect to `a` there. Then `a` belongs to an admissible set that contains `E`. -/
theorem Complete.exists_admissible_mem (hE : F.Complete E) (a : F.undecided E)
    (ha : ∀ b, ¬ (F.induce (F.undecided E)).Controversial b a) :
    ∃ T, F.Admissible T ∧ E ⊆ T ∧ (a : A) ∈ T :=
  ⟨_, hE.toAdmissible.union_induce (admissible_indirectlyDefends hE.exists_attacks_undecided ha),
    Set.subset_union_left, .inr ⟨a, ⟨0, Even.zero, .nil a⟩, rfl⟩⟩

/-- Dung's theorem, first part: limited controversial frameworks are coherent. -/
theorem LimitedControversial.coherent (h : F.LimitedControversial) : F.Coherent := by
  intro E hE
  refine ⟨hE.admissible.conflictFree, fun a ha => by_contra fun hn => ?_⟩
  -- in the part that `E` leaves open there is an argument about which nothing is controversial
  have hwf : WellFounded (F.induce (F.undecided E)).Controversial :=
    (InvImage.wf Subtype.val h).mono fun _ _ hba => hba.of_induce
  obtain ⟨m, -, hm⟩ := hwf.has_min Set.univ ⟨⟨a, ha, hn⟩, trivial⟩
  obtain ⟨T, hT, hET, hmT⟩ := hE.complete.exists_admissible_mem m fun b => hm b trivial
  exact m.2.1 (hE.eq_of_subset hT hET ▸ hmT)

/-- Dung's theorem, second part: uncontroversial frameworks are coherent and relatively
grounded. -/
theorem Uncontroversial.coherent_and_relativelyGrounded (h : F.Uncontroversial) :
    F.Coherent ∧ F.RelativelyGrounded := by
  refine ⟨h.limitedControversial.coherent, subset_antisymm
    (Set.subset_sInter fun E hE => hE.grounded_subset) fun a ha => by_contra fun hn => ?_⟩
  by_cases hatt : F.AttackedBy F.grounded a
  · obtain ⟨E, hE⟩ := F.exists_preferred
    exact conflictFree_iff.mp hE.admissible.conflictFree a (ha E hE)
      (hatt.mono hE.grounded_subset)
  · -- `a` is left open, so it has an attacker that is left open, and this can be accepted
    obtain ⟨b, hb⟩ := F.complete_grounded.exists_attacks_undecided ⟨a, hn, hatt⟩
    obtain ⟨T, hT, -, hbT⟩ := F.complete_grounded.exists_admissible_mem b
      fun c hc => h c b hc.of_induce
    obtain ⟨E, hE, hTE⟩ := hT.exists_preferred
    exact hE.admissible.conflictFree b (hTE hbT) a (ha E hE) hb

/-- If no argument is controversial, then the grounded extension is the intersection of the
preferred extensions. -/
theorem Uncontroversial.relativelyGrounded (h : F.Uncontroversial) : F.RelativelyGrounded :=
  h.coherent_and_relativelyGrounded.2

/-! ### Odd cycles -/

/-- In a finite framework, if no argument indirectly attacks itself, then the framework is limited
controversial. -/
theorem limitedControversial_of_no_odd_cycle [Finite A] (h : ∀ a, ¬ F.IndirectlyAttacks a a) :
    F.LimitedControversial := by
  have hodd : ∀ {b a}, Relation.TransGen F.Controversial b a → F.IndirectlyAttacks b a := by
    intro b a hba
    induction hba with
    | single h => exact h.1
    | tail _ h ih =>
      obtain ⟨m, hm, p⟩ := ih
      obtain ⟨n, hn, q⟩ := h.2
      exact ⟨m + n, hm.add_even hn, p.trans q⟩
  have : IsTrans A (Relation.TransGen F.Controversial) := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  have : Std.Irrefl (Relation.TransGen F.Controversial) := ⟨fun a ha => h a (hodd ha)⟩
  exact (Finite.wellFounded_of_trans_of_irrefl _).mono fun _ _ => Relation.TransGen.single

/-- A finite framework in which no argument indirectly attacks itself is coherent. -/
theorem coherent_of_no_odd_cycle [Finite A] (h : ∀ a, ¬ F.IndirectlyAttacks a a) : F.Coherent :=
  (limitedControversial_of_no_odd_cycle h).coherent

/-- Richardson's theorem, in terms of attacks: a finite framework without odd cycles has a stable
extension. The hypothesis is that no closed path has odd length. As such a path always contains an
odd cycle without repetitions, this is the usual condition. -/
theorem exists_stable_of_no_odd_cycle [Finite A] (h : ∀ a, ¬ F.IndirectlyAttacks a a) :
    ∃ E, F.Stable E :=
  (coherent_of_no_odd_cycle h).exists_stable

/-- The cycle of `n` arguments, each of which attacks the next. For `n = 1` it is an argument that
attacks itself. For `n = 0` it is the infinite chain of the integers. -/
def cycle (n : ℕ) : Framework (ZMod n) := ⟨fun a b => b = a + 1⟩

/-- A cycle has a stable extension if and only if its length is even. -/
theorem exists_stable_cycle_iff (n : ℕ) : (∃ E, (cycle n).Stable E) ↔ Even n := by
  constructor
  · rintro ⟨E, hE⟩
    -- membership alternates along the cycle
    have hstep : ∀ a, a + 1 ∈ E ↔ a ∉ E := fun a => by
      rw [hE.mem_iff]
      refine not_congr ⟨?_, fun h => ⟨a, h, rfl⟩⟩
      rintro ⟨b, hb, hba⟩
      exact add_right_cancel (hba : a + 1 = b + 1) ▸ hb
    have halt : ∀ k : ℕ, (k : ZMod n) ∈ E ↔ (Even k ↔ 0 ∈ E) := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ, hstep, ih, Nat.even_add_one]; tauto
    have := halt n
    rw [ZMod.natCast_self] at this
    tauto
  · intro hn
    have h2 : 2 ∣ n := hn.two_dvd
    let f := ZMod.castHom h2 (ZMod 2)
    have h01 : ∀ x : ZMod 2, x + 1 = 0 ↔ x ≠ 0 := by decide
    refine ⟨{a | f a = 0}, fun a ha b hb hab => ?_, fun a ha => ⟨a - 1, ?_, ?_⟩⟩
    · rw [Set.mem_ofPred_eq, show b = a + 1 from hab, map_add, map_one, h01] at hb
      exact hb ha
    · have : f (a - 1) + 1 ≠ 0 := by rwa [← map_one f, ← map_add, sub_add_cancel]
      exact not_not.mp fun h => this ((h01 _).mpr h)
    · exact (sub_add_cancel a 1).symm

/-- An odd cycle has no stable extension. -/
theorem not_stable_cycle_of_odd (hn : Odd n) (E : Set (ZMod n)) : ¬ (cycle n).Stable E :=
  fun hE => (Nat.not_even_iff_odd.mpr hn) ((exists_stable_cycle_iff n).mp ⟨E, hE⟩)

end Framework

end Argumentation
