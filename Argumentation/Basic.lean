/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Order.FixedPoints
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Order.Zorn

/-!
# Argumentation frameworks

An argumentation framework is a type of arguments with a relation of attack. What an argument says
does not matter, only what it attacks. This is the notion of Dung (1995).

A set `S` of arguments is

* *conflict-free* if no member attacks a member;
* *admissible* if it is conflict-free and defends each of its members: `S` attacks every attacker of
  a member;
* *complete* if it is admissible and contains every argument that it defends;
* *preferred* if it is a maximal admissible set;
* *stable* if it is conflict-free and attacks everything outside it.

The *grounded* extension is the least fixed point of the characteristic function
`Framework.defended`, which takes `S` to the set of arguments that `S` defends.

## References

* P. M. Dung, *On the acceptability of arguments and its fundamental role in nonmonotonic reasoning,
  logic programming and n-person games*, Artificial Intelligence 77 (1995)
-/

@[expose] public section

namespace Argumentation

/-- An argumentation framework: `attacks a b` means that the argument `a` attacks `b`. -/
@[ext]
structure Framework (A : Type*) where
  /-- The relation of attack. -/
  attacks : A → A → Prop

namespace Framework

variable {A : Type*} (F : Framework A) {S T E : Set A} {a b : A}

/-- Some member of `S` attacks `a`. -/
def AttackedBy (S : Set A) (a : A) : Prop := ∃ b ∈ S, F.attacks b a

/-- No member of `S` attacks a member of `S`. -/
def ConflictFree (S : Set A) : Prop := ∀ a ∈ S, ∀ b ∈ S, ¬ F.attacks a b

/-- The argument `a` is acceptable with respect to `S`: every attacker of `a` is attacked by `S`. -/
def Acceptable (S : Set A) (a : A) : Prop := ∀ b, F.attacks b a → F.AttackedBy S b

/-- The characteristic function of the framework: `S` goes to the set of all arguments that are
acceptable with respect to `S`. It is monotone. -/
def defended : Set A →o Set A where
  toFun S := {a | F.Acceptable S a}
  monotone' _ _ h _ ha b hb := let ⟨c, hc, hcb⟩ := ha b hb; ⟨c, h hc, hcb⟩

/-- A conflict-free set that defends all its members. -/
structure Admissible (S : Set A) : Prop where
  /-- No member attacks a member. -/
  conflictFree : F.ConflictFree S
  /-- Every member is defended. -/
  acceptable : ∀ a ∈ S, F.Acceptable S a

/-- An admissible set that contains all arguments that it defends. -/
structure Complete (S : Set A) : Prop extends F.Admissible S where
  /-- Every defended argument is a member. -/
  mem_of_acceptable : ∀ a, F.Acceptable S a → a ∈ S

/-- A maximal admissible set. -/
def Preferred (S : Set A) : Prop := Maximal F.Admissible S

/-- A conflict-free set that attacks every argument outside it. -/
structure Stable (S : Set A) : Prop where
  /-- No member attacks a member. -/
  conflictFree : F.ConflictFree S
  /-- Everything outside is attacked. -/
  attackedBy : ∀ a ∉ S, F.AttackedBy S a

/-- The grounded extension: the least fixed point of the characteristic function. -/
def grounded : Set A := F.defended.lfp

/-- The part of the framework that consists of the arguments in `P`. -/
def induce (P : Set A) : Framework P := ⟨fun a b => F.attacks a b⟩

variable {F}

theorem AttackedBy.mono (h : F.AttackedBy S a) (hST : S ⊆ T) : F.AttackedBy T a :=
  let ⟨b, hb, hba⟩ := h; ⟨b, hST hb, hba⟩

/-- What is acceptable with respect to a set is acceptable with respect to every larger set. -/
theorem Acceptable.mono (h : F.Acceptable S a) (hST : S ⊆ T) : F.Acceptable T a :=
  fun b hb => (h b hb).mono hST

/-- A subset of a conflict-free set is conflict-free. -/
theorem ConflictFree.mono (h : F.ConflictFree T) (hST : S ⊆ T) : F.ConflictFree S :=
  fun a ha b hb => h a (hST ha) b (hST hb)

/-- A set is conflict-free iff it attacks none of its own members. -/
theorem conflictFree_iff : F.ConflictFree S ↔ ∀ a ∈ S, ¬ F.AttackedBy S a :=
  ⟨fun h a ha ⟨b, hb, hba⟩ => h b hb a ha hba, fun h a ha b hb hab => h b hb ⟨a, ha, hab⟩⟩

@[simp]
theorem mem_defended : a ∈ F.defended S ↔ F.Acceptable S a := Iff.rfl

theorem admissible_iff : F.Admissible S ↔ F.ConflictFree S ∧ S ⊆ F.defended S :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- A conflict-free set is a complete extension if and only if it is a fixed point of the
characteristic function. -/
theorem complete_iff : F.Complete S ↔ F.ConflictFree S ∧ F.defended S = S :=
  ⟨fun h => ⟨h.conflictFree, Set.Subset.antisymm h.mem_of_acceptable h.acceptable⟩,
    fun h => ⟨⟨h.1, h.2.symm.subset⟩, h.2.subset⟩⟩

/-- A complete extension contains exactly the arguments that are acceptable with respect to it. -/
theorem Complete.mem_iff (h : F.Complete S) : a ∈ S ↔ F.Acceptable S a :=
  ⟨h.acceptable a, h.mem_of_acceptable a⟩

/-- The empty set is admissible. -/
theorem admissible_empty : F.Admissible ∅ :=
  ⟨fun _ h => absurd h (Set.notMem_empty _), fun _ h => absurd h (Set.notMem_empty _)⟩

/-- An argument that an admissible set defends is in no conflict with it. -/
theorem Admissible.not_attackedBy (h : F.Admissible S) (ha : F.Acceptable S a) :
    ¬ F.AttackedBy S a := by
  rintro ⟨b, hb, hba⟩
  obtain ⟨c, hc, hcb⟩ := ha b hba
  exact h.conflictFree c hc b hb hcb

/-- Two arguments that are defended by the same admissible set do not attack each other. -/
theorem Admissible.not_attacks (h : F.Admissible S) (ha : F.Acceptable S a)
    (hb : F.Acceptable S b) : ¬ F.attacks a b :=
  fun hab => h.not_attackedBy ha (hb a hab)

/-- Dung's fundamental lemma. If an admissible set `S` defends `a` and `b`, then `S ∪ {a}` is
admissible and still defends `b`. -/
theorem Admissible.fundamental (h : F.Admissible S) (ha : F.Acceptable S a)
    (hb : F.Acceptable S b) :
    F.Admissible (insert a S) ∧ F.Acceptable (insert a S) b := by
  have hacc : ∀ c ∈ insert a S, F.Acceptable S c := by
    rintro c (rfl | hc)
    exacts [ha, h.acceptable c hc]
  exact ⟨⟨fun c hc d hd => h.not_attacks (hacc c hc) (hacc d hd),
    fun c hc => (hacc c hc).mono (Set.subset_insert a S)⟩, hb.mono (Set.subset_insert a S)⟩

/-- Adding everything that is defended keeps a set admissible. -/
theorem Admissible.defended (h : F.Admissible S) : F.Admissible (F.defended S) :=
  ⟨fun _ ha _ hb => h.not_attacks ha hb, fun _ ha => Acceptable.mono ha h.acceptable⟩

/-- The union of a nonempty chain of admissible sets is admissible. -/
theorem admissible_sUnion {c : Set (Set A)} (hc : IsChain (· ⊆ ·) c)
    (h : ∀ S ∈ c, F.Admissible S) : F.Admissible (⋃₀ c) := by
  refine ⟨?_, ?_⟩
  · rintro a ⟨S, hS, ha⟩ b ⟨T, hT, hb⟩
    rcases hc.total hS hT with hST | hTS
    · exact (h T hT).conflictFree a (hST ha) b hb
    · exact (h S hS).conflictFree a ha b (hTS hb)
  · rintro a ⟨S, hS, ha⟩
    exact ((h S hS).acceptable a ha).mono (Set.subset_sUnion_of_mem hS)

/-- Every admissible set is contained in a preferred extension. -/
theorem Admissible.exists_preferred (h : F.Admissible S) : ∃ E, F.Preferred E ∧ S ⊆ E := by
  obtain ⟨E, hSE, hE⟩ := zorn_subset_nonempty {T | F.Admissible T} (fun c hc hchain _ =>
    ⟨⋃₀ c, admissible_sUnion hchain fun _ hT => hc hT, fun _ => Set.subset_sUnion_of_mem⟩) S h
  exact ⟨E, hE, hSE⟩

variable (F) in
/-- Every framework has a preferred extension. -/
theorem exists_preferred : ∃ E, F.Preferred E :=
  let ⟨E, hE, _⟩ := admissible_empty.exists_preferred (F := F); ⟨E, hE⟩

/-- A preferred extension is admissible. -/
theorem Preferred.admissible (h : F.Preferred S) : F.Admissible S := h.prop

/-- A preferred extension is not properly contained in an admissible set. -/
theorem Preferred.eq_of_subset (h : F.Preferred S) (hT : F.Admissible T) (hST : S ⊆ T) : S = T :=
  hST.antisymm (h.le_of_ge hT hST)

/-- Preferred extensions are complete. -/
theorem Preferred.complete (h : F.Preferred S) : F.Complete S where
  toAdmissible := h.admissible
  mem_of_acceptable a ha := by
    rw [h.eq_of_subset (h.admissible.fundamental ha ha).1 (Set.subset_insert a S)]
    exact Set.mem_insert a S

/-- The preferred extensions are also the maximal complete extensions. -/
theorem preferred_iff_maximal_complete : F.Preferred S ↔ Maximal F.Complete S := by
  refine ⟨fun h => ⟨h.complete, fun T hT => h.le_of_ge hT.toAdmissible⟩, fun h => ?_⟩
  obtain ⟨E, hE, hSE⟩ := h.prop.toAdmissible.exists_preferred
  rwa [hSE.antisymm (h.le_of_ge hE.complete hSE)]

/-- A stable extension contains exactly the arguments that it does not attack. -/
theorem Stable.mem_iff (h : F.Stable S) : a ∈ S ↔ ¬ F.AttackedBy S a :=
  ⟨conflictFree_iff.mp h.conflictFree a, fun hn => by_contra fun ha => hn (h.attackedBy a ha)⟩

/-- A set is a stable extension if and only if it consists of the arguments that it does not
attack. -/
theorem stable_iff : F.Stable S ↔ S = {a | ¬ F.AttackedBy S a} :=
  ⟨fun h => Set.ext fun _ => h.mem_iff, fun h =>
    have h' : ∀ a, a ∈ S ↔ ¬ F.AttackedBy S a := fun a => Set.ext_iff.mp h a
    ⟨conflictFree_iff.mpr fun a => (h' a).mp, fun a ha => not_not.mp fun hn => ha ((h' a).mpr hn)⟩⟩

/-- A stable extension is admissible. -/
theorem Stable.admissible (h : F.Stable S) : F.Admissible S where
  conflictFree := h.conflictFree
  acceptable a ha b hb := h.attackedBy b fun hbS => h.conflictFree b hbS a ha hb

/-- A stable extension is a maximal conflict-free set. -/
theorem Stable.eq_of_subset (h : F.Stable S) (hT : F.ConflictFree T) (hST : S ⊆ T) : S = T :=
  hST.antisymm fun a ha => h.mem_iff.mpr fun ⟨b, hb, hba⟩ => hT b (hST hb) a ha hba

/-- Stable extensions are preferred. -/
theorem Stable.preferred (h : F.Stable S) : F.Preferred S :=
  ⟨h.admissible, fun _ hT hST => (h.eq_of_subset hT.conflictFree hST).symm.subset⟩

/-- Stable extensions are complete. -/
theorem Stable.complete (h : F.Stable S) : F.Complete S := h.preferred.complete

/-! ### The part that an admissible set leaves open -/

/-- The arguments that are neither in `E` nor attacked by `E`. -/
def undecided (F : Framework A) (E : Set A) : Set A := {a | a ∉ E ∧ ¬ F.AttackedBy E a}

/-- An admissible set can be combined with an admissible set of the part that it leaves open. -/
theorem Admissible.union_induce (hE : F.Admissible E) {T : Set (F.undecided E)}
    (hT : (F.induce (F.undecided E)).Admissible T) : F.Admissible (E ∪ (↑) '' T) := by
  have h₁ : ∀ a ∈ E, ∀ t : F.undecided E, ¬ F.attacks a t := fun a ha t h => t.2.2 ⟨a, ha, h⟩
  have h₂ : ∀ a ∈ E, ∀ t : F.undecided E, ¬ F.attacks t a := fun a ha t h =>
    t.2.2 (hE.acceptable a ha t h)
  refine ⟨?_, ?_⟩
  · rintro a (ha | ⟨a, ha, rfl⟩) b (hb | ⟨b, hb, rfl⟩)
    exacts [hE.conflictFree a ha b hb, h₁ a ha b, h₂ b hb a, hT.conflictFree a ha b hb]
  · rintro a (ha | ⟨a, ha, rfl⟩) b hb
    · exact (hE.acceptable a ha b hb).mono Set.subset_union_left
    · by_cases hbE : F.AttackedBy E b
      · exact hbE.mono Set.subset_union_left
      · have hbu : b ∈ F.undecided E := ⟨fun h => h₁ b h a hb, hbE⟩
        obtain ⟨c, hc, hcb⟩ := hT.acceptable a ha ⟨b, hbu⟩ hb
        exact ⟨c, .inr ⟨c, hc, rfl⟩, hcb⟩

/-- Every argument that a complete extension leaves open is attacked by another such argument, or by
itself. -/
theorem Complete.exists_attacks_undecided (hE : F.Complete E) (a : F.undecided E) :
    ∃ b : F.undecided E, F.attacks b a := by
  by_contra! hn
  refine a.2.1 (hE.mem_of_acceptable a fun b hb => ?_)
  by_contra hbE
  exact hn ⟨b, fun h => a.2.2 ⟨b, h, hb⟩, hbE⟩ hb

end Framework

end Argumentation
