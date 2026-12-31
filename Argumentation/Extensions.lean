/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Argumentation.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Iterate
public import Mathlib.Order.Preorder.Finite

/-!
# The structure of the extensions

* `isLeast_grounded`: the grounded extension is the least complete extension.
* `Admissible.exists_isLeast_complete` and `exists_isGreatest_complete`: the complete extensions
  form a complete semilattice: every admissible set is contained in a least complete extension, and
  below every nonempty family of complete extensions there is a greatest one.
* `Finitary.grounded_eq_iUnion`: if every argument has finitely many attackers, the grounded
  extension is reached from the empty set in at most `ω` steps.
* `wellFounded_unique`: if there is no infinite sequence of attacks backwards, there is exactly one
  complete extension, and it is grounded, preferred and stable.
* `SemiStable`: extensions that leave as little open as possible.

## References

* P. M. Dung, *On the acceptability of arguments and its fundamental role in nonmonotonic reasoning,
  logic programming and n-person games*, Artificial Intelligence 77 (1995)
* M. Caminada, *Semi-stable semantics*, in: Computational Models of Argument, COMMA 2006
-/

@[expose] public section

namespace Argumentation

namespace Framework

variable {A : Type*} {F : Framework A} {S T E : Set A} {a : A}

/-! ### Complete extensions and the grounded extension -/

/-- Every admissible set is contained in a least complete extension. -/
theorem Admissible.exists_isLeast_complete (h : F.Admissible S) :
    ∃ E, IsLeast {E | F.Complete E ∧ S ⊆ E} E := by
  obtain ⟨P, hP, hSP⟩ := h.exists_preferred
  have hfix : ∀ {E}, F.Complete E → E ∈ Function.fixedPoints F.defended :=
    fun hE => (complete_iff.mp hE).2
  refine ⟨F.defended.nextFixed S h.acceptable, ⟨complete_iff.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact hP.admissible.conflictFree.mono
      (F.defended.nextFixed_le h.acceptable (y := ⟨P, hfix hP.complete⟩) hSP)
  · exact (F.defended.nextFixed S h.acceptable).2
  · exact F.defended.le_nextFixed h.acceptable
  · exact fun E hE => F.defended.nextFixed_le h.acceptable (y := ⟨E, hfix hE.1⟩) hE.2

/-- Below every nonempty family of complete extensions there is a greatest complete extension. -/
theorem exists_isGreatest_complete {𝓔 : Set (Set A)} (hne : 𝓔.Nonempty)
    (h : ∀ E ∈ 𝓔, F.Complete E) : ∃ E, IsGreatest {E | F.Complete E ∧ ∀ T ∈ 𝓔, E ⊆ T} E := by
  have hle : F.defended (⋂₀ 𝓔) ≤ ⋂₀ 𝓔 := fun a ha T hT =>
    (h T hT).mem_of_acceptable a (Acceptable.mono ha (Set.sInter_subset_of_mem hT))
  have hsub : ∀ T ∈ 𝓔, (F.defended.prevFixed _ hle : Set A) ⊆ T := fun T hT =>
    (F.defended.prevFixed_le hle).trans (Set.sInter_subset_of_mem hT)
  obtain ⟨T, hT⟩ := hne
  refine ⟨F.defended.prevFixed _ hle, ⟨complete_iff.mpr
    ⟨(h T hT).conflictFree.mono (hsub T hT), (F.defended.prevFixed _ hle).2⟩, hsub⟩, ?_⟩
  exact fun E hE => F.defended.le_prevFixed hle (y := ⟨E, (complete_iff.mp hE.1).2⟩)
    (Set.subset_sInter hE.2)

variable (F) in
/-- The grounded extension is the least complete extension. -/
theorem isLeast_grounded : IsLeast {E | F.Complete E} F.grounded := by
  obtain ⟨P, hP⟩ := F.exists_preferred
  have hle : ∀ E, F.Complete E → F.grounded ⊆ E := fun E hE =>
    F.defended.lfp_le_fixed (complete_iff.mp hE).2
  exact ⟨complete_iff.mpr ⟨hP.admissible.conflictFree.mono (hle P hP.complete),
    F.defended.map_lfp⟩, hle⟩

variable (F) in
/-- The grounded extension is complete. -/
theorem complete_grounded : F.Complete F.grounded := F.isLeast_grounded.1

/-- The grounded extension is contained in every complete extension. -/
theorem Complete.grounded_subset (h : F.Complete E) : F.grounded ⊆ E := F.isLeast_grounded.2 h

/-- The grounded extension is contained in every preferred extension. -/
theorem Preferred.grounded_subset (h : F.Preferred E) : F.grounded ⊆ E := h.complete.grounded_subset

/-- An argument is in the grounded extension if and only if it is in all complete extensions. -/
theorem mem_grounded_iff : a ∈ F.grounded ↔ ∀ E, F.Complete E → a ∈ E :=
  ⟨fun h _ hE => hE.grounded_subset h, fun h => h _ F.complete_grounded⟩

/-- An argument is in some preferred extension if and only if it is in some admissible set. -/
theorem exists_preferred_mem_iff :
    (∃ E, F.Preferred E ∧ a ∈ E) ↔ ∃ S, F.Admissible S ∧ a ∈ S :=
  ⟨fun ⟨E, hE, ha⟩ => ⟨E, hE.admissible, ha⟩, fun ⟨_, hS, ha⟩ =>
    let ⟨E, hE, hSE⟩ := hS.exists_preferred; ⟨E, hE, hSE ha⟩⟩

/-- The grounded extension is empty if and only if every argument is attacked. -/
theorem grounded_eq_empty_iff : F.grounded = ∅ ↔ ∀ a, ∃ b, F.attacks b a := by
  constructor
  · intro h a
    by_contra! hn
    have : a ∈ F.grounded := F.complete_grounded.mem_of_acceptable a fun b hb => absurd hb (hn b)
    exact Set.notMem_empty a (h ▸ this)
  · refine fun h => Set.subset_empty_iff.mp (F.defended.lfp_le fun a ha => ?_)
    obtain ⟨b, hb⟩ := h a
    obtain ⟨c, hc, -⟩ := ha b hb
    exact absurd hc (Set.notMem_empty c)

/-! ### Finitary frameworks -/

variable (F) in
/-- Every argument has only finitely many attackers. -/
def Finitary : Prop := ∀ a, {b | F.attacks b a}.Finite

variable (F) in
/-- The sets that arise from the empty set by taking the defended arguments again and again grow. -/
theorem monotone_iterate_defended : Monotone fun n => F.defended^[n] ∅ :=
  F.defended.monotone.monotone_iterate_of_le_map (Set.empty_subset _)

/-- In a finitary framework the grounded extension is the union of the sets that are reached from
the empty set by applying the characteristic function finitely often. -/
theorem Finitary.grounded_eq_iUnion (h : F.Finitary) :
    F.grounded = ⋃ n, F.defended^[n] ∅ := by
  apply subset_antisymm
  · refine F.defended.lfp_le fun a ha => ?_
    choose! c hc hcb using ha
    have hstage : ∀ b, ∃ n, F.attacks b a → c b ∈ F.defended^[n] ∅ := fun b => by
      by_cases hb : F.attacks b a
      · exact (Set.mem_iUnion.mp (hc b hb)).imp fun _ h _ => h
      · exact ⟨0, fun h => absurd h hb⟩
    choose n hn using hstage
    obtain ⟨N, hN⟩ := ((h a).image n).bddAbove
    refine Set.mem_iUnion.mpr ⟨N + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact fun b hb => ⟨c b, F.monotone_iterate_defended (hN ⟨b, hb, rfl⟩) (hn b hb), hcb b hb⟩
  · refine Set.iUnion_subset fun n => ?_
    induction n with
    | zero => exact Set.empty_subset _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact F.defended.map_le_lfp ih

/-! ### Well-founded frameworks -/

/-- If there is no infinite sequence in which each argument is attacked by the next, then the
grounded extension is stable. -/
theorem stable_grounded (h : WellFounded F.attacks) : F.Stable F.grounded where
  conflictFree := F.complete_grounded.conflictFree
  attackedBy a := by
    induction a using h.induction with
    | _ a ih =>
      intro ha
      by_contra hn
      exact ha <| F.complete_grounded.mem_of_acceptable a fun b hb =>
        ih b hb fun hbG => hn ⟨b, hbG, hb⟩

/-- A well-founded framework has exactly one complete extension. It is the grounded one, the only
preferred and the only stable one. -/
theorem wellFounded_unique (h : WellFounded F.attacks) :
    (F.Complete E ↔ E = F.grounded) ∧ (F.Preferred E ↔ E = F.grounded) ∧
      (F.Stable E ↔ E = F.grounded) := by
  have hs := stable_grounded h
  have key : F.Complete E → E = F.grounded := fun hE =>
    (hs.eq_of_subset hE.conflictFree hE.grounded_subset).symm
  exact ⟨⟨key, fun h => h ▸ hs.complete⟩, ⟨fun hE => key hE.complete, fun h => h ▸ hs.preferred⟩,
    ⟨fun hE => key hE.complete, fun h => h ▸ hs⟩⟩

/-! ### Semi-stable extensions -/

variable (F) in
/-- The range of `S`: its members and the arguments that it attacks. -/
def range (S : Set A) : Set A := S ∪ {a | F.AttackedBy S a}

variable (F) in
/-- A complete extension whose range is maximal among those of the complete extensions. -/
def SemiStable (E : Set A) : Prop :=
  F.Complete E ∧ ∀ T, F.Complete T → F.range E ⊆ F.range T → F.range T ⊆ F.range E

/-- A larger set has a larger range. -/
theorem range_mono (h : S ⊆ T) : F.range S ⊆ F.range T :=
  Set.union_subset_union h fun _ ha => AttackedBy.mono ha h

/-- The stable extensions are the conflict-free sets with everything in their range. -/
theorem stable_iff_range : F.Stable S ↔ F.ConflictFree S ∧ F.range S = Set.univ := by
  refine ⟨fun h => ⟨h.conflictFree, Set.eq_univ_of_forall fun a => ?_⟩,
    fun h => ⟨h.1, fun a ha => ?_⟩⟩
  · exact (em (a ∈ S)).imp id (h.attackedBy a)
  · exact (h.2.symm.subset (Set.mem_univ a)).resolve_left ha

/-- Every stable extension is semi-stable. -/
theorem Stable.semiStable (h : F.Stable E) : F.SemiStable E :=
  ⟨h.complete, fun _ _ _ => (stable_iff_range.mp h).2 ▸ Set.subset_univ _⟩

/-- Every semi-stable extension is preferred. -/
theorem SemiStable.preferred (h : F.SemiStable E) : F.Preferred E := by
  refine preferred_iff_maximal_complete.mpr ⟨h.1, fun T hT hET a ha => ?_⟩
  refine (h.2 T hT (range_mono hET) (.inl ha)).resolve_right fun ⟨b, hb, hba⟩ => ?_
  exact hT.conflictFree b (hET hb) a ha hba

/-- If there is a stable extension, the semi-stable extensions are the stable ones. -/
theorem SemiStable.stable (h : F.SemiStable E) (hS : F.Stable S) : F.Stable E := by
  have hr := (stable_iff_range.mp hS).2
  exact stable_iff_range.mpr ⟨h.1.conflictFree, Set.univ_subset_iff.mp
    (hr ▸ h.2 S hS.complete (hr ▸ Set.subset_univ _))⟩

variable (F) in
/-- A finite framework has a semi-stable extension. -/
theorem exists_semiStable [Finite A] : ∃ E, F.SemiStable E := by
  obtain ⟨E, hE⟩ := {E | F.Complete E}.toFinite.exists_maximalFor F.range _ ⟨_, F.complete_grounded⟩
  exact ⟨E, hE.1, fun T hT => hE.2 hT⟩

end Framework

end Argumentation
