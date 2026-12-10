import Mathlib

open Filter
open scoped Topology BigOperators

noncomputable def kimStolarskyCompleteQuotient (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => kimStolarskyCompleteQuotient (Int.fract x)⁻¹ n

noncomputable def kimStolarskyTriangular (j : ℕ) : ℝ := (j : ℝ) * ((j : ℝ) + 1) / 2

noncomputable def kimStolarskyLOdd (m : ℕ) (x : ℝ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 m, (2 * (j : ℝ) - 1) ^ 3) + x ^ 3 +
    ∑ j ∈ Finset.Icc 2 m, (2 * (j : ℝ) - 2 + ((j : ℝ) - 1) * x) ^ 3

noncomputable def kimStolarskyROdd (m : ℕ) (x : ℝ) : ℝ :=
  (kimStolarskyTriangular (2 * m - 1) + (1 + kimStolarskyTriangular (m - 1)) * x) ^ 2

noncomputable def kimStolarskyPOdd (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 0 m,
    (4 * (j : ℝ) + 1 + (j : ℝ) * x) *
      (((j : ℝ) + 1) * ((j : ℝ) - 2) + (j : ℝ) ^ 2 * x)

noncomputable def kimStolarskyQOdd (m : ℕ) (x : ℝ) : ℝ := x * kimStolarskyPOdd m x - x ^ 2 + x ^ 3

def kimStolarskyParameter (n : ℕ) : ℕ := 10 ^ (4 * n + 2)

def kimStolarskyHasPrefix (x : ℝ) (digits : List ℝ) : Prop :=
  ∀ i (hi : i < digits.length),
    (⌊kimStolarskyCompleteQuotient x i⌋ : ℝ) = digits[i] ∧
      (i + 1 < digits.length → Int.fract (kimStolarskyCompleteQuotient x i) ≠ 0)

noncomputable def kimStolarskyLDigits (n : ℕ) : List ℝ :=
  [4, 75 * 10 ^ (4 * n), 3, 4, 1, ((15 * 10 ^ (2 * n)) ^ 2 - 23) / 101]

noncomputable def kimStolarskyRDigits (n : ℕ) : List ℝ :=
  [4, 50 * 10 ^ (4 * n) + 2, (⌊(kimStolarskyParameter n : ℝ) / 7⌋ : ℝ) - 1]

noncomputable def kimStolarskyQDigits (n : ℕ) : List ℝ :=
  [4, 75 * 10 ^ (4 * n), 3, (⌈(6 * (kimStolarskyParameter n : ℝ) + 100) / 35⌉ : ℝ)]

def wishpool_target_prop : Prop :=
  ∃ (l r q : ℕ → ℝ) (N : ℕ), 1 ≤ N ∧
    Tendsto l atTop (𝓝 (-4)) ∧ Tendsto r atTop (𝓝 (-4)) ∧
    Tendsto q atTop (𝓝 (-4)) ∧
    ∀ n, N ≤ n →
      kimStolarskyLOdd (kimStolarskyParameter n + 1) (l n) = 0 ∧
      kimStolarskyROdd (kimStolarskyParameter n + 1) (r n) = 0 ∧
      kimStolarskyQOdd (kimStolarskyParameter n) (q n) = 0 ∧
      kimStolarskyHasPrefix (-l n) (kimStolarskyLDigits n) ∧
      kimStolarskyHasPrefix (-r n) (kimStolarskyRDigits n) ∧
      kimStolarskyHasPrefix (-q n) (kimStolarskyQDigits n)
