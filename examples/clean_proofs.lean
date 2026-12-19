prelude
import Init.Data.Nat.Basic
import Init.Data.Nat.Lemmas

/-
  Clean zero-Mathlib, minimal-prelude Lean 4 proof fixture for lean-forge.
  Demonstrates induction, algebraic identities, and structural recursion
  using only `Init.Data.Nat.Basic` + `Init.Data.Nat.Lemmas` so `leanchecker --fresh`
  replays the entire transitive kernel closure in ~1–2 seconds.
-/

namespace LeanForgeExamples

/-- Sum of the first `n` positive natural numbers: `1 + 2 + ... + n`. -/
def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo n + (n + 1)

/-- Gauss summation identity: `2 * (1 + ... + n) = n * (n + 1)`. -/
theorem gauss_sum_twice (n : Nat) : 2 * sumTo n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumTo]
    rw [Nat.mul_add, ih]
    have h : k * (k + 1) + 2 * (k + 1) = (k + 2) * (k + 1) := (Nat.add_mul k 2 (k + 1)).symm
    rw [h, Nat.mul_comm]

/-- Sum of the first `n` odd natural numbers: `1 + 3 + ... + (2n - 1)`. -/
def sumOdd : Nat → Nat
  | 0 => 0
  | n + 1 => sumOdd n + (2 * n + 1)

/-- Classic identity: sum of the first `n` odd numbers equals `n^2`. -/
theorem sum_odd_eq_sq (n : Nat) : sumOdd n = n * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumOdd, ih]
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    rw [Nat.two_mul, ← Nat.add_assoc, ← Nat.add_assoc]
    rfl

/-- Simple polymorphic binary tree with structural mirror involution. -/
inductive BinTree (α : Type) where
  | leaf : BinTree α
  | node : α → BinTree α → BinTree α → BinTree α

def BinTree.mirror {α : Type} : BinTree α → BinTree α
  | .leaf => .leaf
  | .node x l r => .node x r.mirror l.mirror

theorem binTree_mirror_mirror {α : Type} (t : BinTree α) : t.mirror.mirror = t := by
  induction t with
  | leaf => rfl
  | node x l r ihl ihr =>
    simp [BinTree.mirror, ihl, ihr]

end LeanForgeExamples
