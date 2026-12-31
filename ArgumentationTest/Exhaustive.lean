/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import Argumentation

/-! All 512 frameworks on three arguments.

The decision procedures of `Argumentation.Finite` are run on each of them, and the totals are
compared with those of a separate program, which finds the complete extensions through labellings.
`#guard` runs compiled code; the 16 frameworks on two arguments are also checked in the kernel. -/

namespace ArgumentationTest.Exhaustive

open Argumentation Framework

/-- The framework on `n` arguments whose attacks are the binary digits of `m`. -/
def ofBits (n m : ℕ) : Framework (Fin n) := ⟨fun a b => m.testBit (n * a + b) = true⟩

instance (n m : ℕ) : DecidableRel (ofBits n m).attacks :=
  fun _ _ => inferInstanceAs (Decidable (_ = true))

/-- The sum of a number over all frameworks on three arguments. -/
def total (f : (m : ℕ) → ℕ) : ℕ := ((List.range 512).map f).sum

-- The number of extensions of each kind.
#guard total (fun m => (ofBits 3 m).completeFinset.card) = 734
#guard total (fun m => (ofBits 3 m).preferredFinset.card) = 562
#guard total (fun m => (ofBits 3 m).stableFinset.card) = 265

-- The size of the grounded extensions, and how often they are empty.
#guard total (fun m => (ofBits 3 m).groundedFinset.card) = 216
#guard total (fun m => if (ofBits 3 m).groundedFinset = ∅ then 1 else 0) = 343

-- Frameworks without a stable extension, coherent and relatively grounded ones.
#guard total (fun m => if (ofBits 3 m).stableFinset = ∅ then 1 else 0) = 282
#guard total (fun m =>
  if (ofBits 3 m).preferredFinset = (ofBits 3 m).stableFinset then 1 else 0) = 218
#guard total (fun m =>
  if (ofBits 3 m).groundedFinset = (ofBits 3 m).preferredFinset.inf id then 1 else 0) = 389

-- The inclusions between the kinds of extension.
#guard (List.range 512).all fun m =>
  let F := ofBits 3 m
  decide (F.stableFinset ⊆ F.preferredFinset ∧ F.preferredFinset ⊆ F.completeFinset ∧
    F.groundedFinset ∈ F.completeFinset ∧ ∀ E ∈ F.completeFinset, F.groundedFinset ⊆ E)

/-- The same for two arguments, checked in the kernel. -/
example : ∀ m < 16, (ofBits 2 m).stableFinset ⊆ (ofBits 2 m).preferredFinset ∧
    (ofBits 2 m).preferredFinset ⊆ (ofBits 2 m).completeFinset ∧
    (ofBits 2 m).groundedFinset ∈ (ofBits 2 m).completeFinset ∧
    ∀ E ∈ (ofBits 2 m).completeFinset, (ofBits 2 m).groundedFinset ⊆ E := by decide +kernel

end ArgumentationTest.Exhaustive
