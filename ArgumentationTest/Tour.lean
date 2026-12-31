/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import Argumentation
import Mathlib.Tactic.DeriveFintype

/-!
# Who has the last word?

Three friends talk about the weekend.

* Ada: “Let us go to the lake.”
* Ben: “But the forecast says that it will rain.”
* Cem: “That is the forecast for last week.”

Should they go to the lake? As far as this conversation goes, yes. Ben’s argument attacks Ada’s,
but Cem’s argument attacks Ben’s, and nobody attacks Cem’s. Notice that one can see this without
knowing anything about lakes or weather. It is enough to know which argument attacks which.

That was the idea of Phan Minh Dung in 1995. An **argumentation framework** consists of arguments
and arrows, and an arrow says that one argument attacks another. The question is which arguments one
can accept together.
-/

namespace ArgumentationTest.Tour

open Argumentation Framework

/-!
# An attacked argument can be defended

```figure
c (0,0) "Cem" "last week" .accent
b (1.3,0) "Ben" "rain"
a (2.6,0) "Ada" "lake" .accent
c -> b
b -> a
caption: Cem defends Ada against Ben. The two accepted arguments are filled.
```

A set of arguments **defends** an argument if it attacks every attacker of it. A reasonable
position is a set in which no member attacks another one and which defends all its members. Such a
set is called **admissible**.
-/

/-- The framework in which the listed pairs attack: the first attacks the second. -/
def fromList {A : Type} (attacks : List (A × A)) : Framework A :=
  ⟨fun a b => (a, b) ∈ attacks⟩

instance {A : Type} [DecidableEq A] (l : List (A × A)) :
    DecidableRel (fromList l).attacks :=
  fun a b => inferInstanceAs (Decidable ((a, b) ∈ l))

/-- The three friends stand for their arguments. -/
inductive Friend | ada | ben | cem
  deriving DecidableEq, Fintype

open Friend

abbrev weekend : Framework Friend := fromList [(ben, ada), (cem, ben)]

/-- Ada alone is not admissible, because she does not answer Ben. With Cem she is. -/
example : ¬ weekend.Admissible (({ada} : Finset Friend) : Set Friend) ∧
    weekend.Admissible (({ada, cem} : Finset Friend) : Set Friend) := by decide

/-!
Which arguments must everybody accept? Begin with those that nobody attacks. Add what they defend,
then what the larger set defends, and so on. For a finite framework this ends after finitely many
steps, and the result is the **grounded extension**. Here it contains Cem after the first step, and
Cem and Ada after the second.
-/

example : weekend.groundedFinset = {ada, cem} := by decide +kernel

/-!
# Two forecasts

Now suppose that Cem says something else: “My forecast says that the sun will shine.” Ben’s and
Cem’s arguments attack each other.

```figure
c (0,0) "Cem" "sun"
b (1.3,0) "Ben" "rain"
a (2.6,0) "Ada" "lake"
c <-> b
b -> a
caption: Two arguments that attack each other. One can take either side.
```

Now there is no argument that nobody attacks, and the grounded extension is empty. But one may take
sides. Those who trust Cem go to the lake. Those who trust Ben stay at home. Both positions are
admissible, and neither can be enlarged. The admissible sets that cannot be enlarged are the
**preferred extensions**.
-/

abbrev forecasts : Framework Friend := fromList [(ben, ada), (cem, ben), (ben, cem)]

example : forecasts.groundedFinset = ∅ ∧
    forecasts.preferredFinset = {{ada, cem}, {ben}} := by decide +kernel

/-!
So there are two attitudes. The cautious one accepts only what is in the grounded extension. The
bolder one takes a preferred extension. Whatever side the bold take, they accept all that the
cautious accept: the grounded extension is contained in every preferred one.
-/

example {A : Type} {F : Framework A} {E : Set A} (h : F.Preferred E) :
    F.grounded ⊆ E :=
  h.grounded_subset

/-!
# One can always take a side

Does every framework have a preferred extension, even an infinite one? Yes. The key is what Dung
called the **fundamental lemma**: if an admissible set defends two arguments, then one can add the
first, the set is still admissible, and it still defends the second. So a position can grow step by
step, and nothing that was acceptable gets lost on the way.
-/

example {A : Type} {F : Framework A} {S : Set A} {a b : A} (h : F.Admissible S)
    (ha : F.Acceptable S a) (hb : F.Acceptable S b) :
    F.Admissible (insert a S) ∧ F.Acceptable (insert a S) b := h.fundamental ha hb

/-- `Acceptable S a` says that `S` defends `a`. Every framework has a preferred extension. -/
example {A : Type} (F : Framework A) : ∃ E, F.Preferred E := F.exists_preferred

/-!
But a preferred extension may be the empty set. This happens in the next example.

# Three accusations

Something was stolen, and the three friends are no longer friends. Ada says that Ben is a liar, Ben
says that Cem is a liar, and Cem says that Ada is a liar. Each statement attacks the credibility of
the next person.

```figure
a (0,0) "Ada"
b (1.4,0) "Ben"
c (0.7,1) "Cem"
a -> b
b -> c
c -> a
caption: Three attacks in a circle.
```

Whom can we believe? If we believe Ada, we do not believe Ben. Then nothing speaks against Cem any
more, so we believe Cem. But Cem says that Ada is a liar. There is no way out. The only admissible
set is the empty one.

A set is **stable** if no member attacks another one and every argument outside is attacked by a
member. A stable extension takes a side on every argument. Here there is none.
-/

abbrev accusations : Framework Friend := fromList [(ada, ben), (ben, cem), (cem, ada)]

example : accusations.preferredFinset = {∅} ∧ accusations.stableFinset = ∅ := by
  decide +kernel

/-!
With four people in a circle the problem disappears. One believes the first and the third, or the
second and the fourth. What matters is whether the number is even. This also covers the circle with
one member, an argument that attacks itself.
-/

/-- In `cycle n` there are `n` arguments in a circle, for `n` from 1 on. Each attacks the next. -/
example (n : ℕ) : (∃ E, (cycle n).Stable E) ↔ Even n := exists_stable_cycle_iff n

/-!
In a finite framework, odd circles are the only thing that can prevent a stable extension. If no
argument reaches itself by an odd number of attacks, there is one. This is a theorem that Richardson
proved in 1953 about directed graphs, long before there were argumentation frameworks. In such a
framework even every preferred extension is stable (`coherent_of_no_odd_cycle`).
-/

example {A : Type} [Finite A] {F : Framework A}
    (h : ∀ a, ¬ F.IndirectlyAttacks a a) : ∃ E, F.Stable E :=
  exists_stable_of_no_odd_cycle h

/-!
# When there is nothing to quarrel about

In the first conversation all notions gave the same answer. The reason is that somebody had the last
word. If one goes from an argument to an attacker, from there to an attacker of the attacker, and so
on, one always comes to an end. The attacks are **well-founded**. Then one set is the grounded
extension and the only preferred and the only stable one. The theorem also holds for infinitely many
arguments.
-/

example {A : Type} {F : Framework A} (h : WellFounded F.attacks) :
    (∀ E, F.Preferred E ↔ E = F.grounded) ∧ ∀ E, F.Stable E ↔ E = F.grounded :=
  ⟨fun _ => (wellFounded_unique h).2.1, fun _ => (wellFounded_unique h).2.2⟩

/-!
For finite frameworks the library computes all these extensions. It goes through all sets of
arguments, so it is meant for small examples and not as a tool for large ones.
-/

end ArgumentationTest.Tour
