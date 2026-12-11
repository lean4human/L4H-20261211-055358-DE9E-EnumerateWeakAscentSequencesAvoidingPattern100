import Mathlib

def wishpool_target_prop : Prop :=
  let isWeakAscent (x : List ℕ) : Prop :=
    x.getD 0 0 = 0 ∧
      ∀ i : ℕ, 0 < i → i < x.length →
        x.getD i 0 ≤
          ((Finset.range (i - 1)).filter
            (fun j => x.getD j 0 ≤ x.getD (j + 1) 0)).card + 1
  let avoids100 (x : List ℕ) : Prop :=
    ¬ ∃ i j k : ℕ, i < j ∧ j < k ∧ k < x.length ∧
      x.getD j 0 < x.getD i 0 ∧ x.getD j 0 = x.getD k 0
  let countFromLabel : ℕ → ℕ → ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun _ _ _ => 1)
      (fun _ previous u d h =>
        (Finset.range u).sum (fun r =>
          previous (u - 1) r (h + (if d ≤ r then 1 else 0))) +
        (Finset.range (h + 1)).sum (fun j =>
          previous (u + j) (u + j) (h + 1 - j)))
  ∀ n : ℕ,
    Nat.card {x : List ℕ // x.length = n ∧ isWeakAscent x ∧ avoids100 x} =
      match n with
      | 0 => 1
      | t + 1 => countFromLabel t 0 0 1
