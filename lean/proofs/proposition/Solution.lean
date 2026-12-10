import Target

/-!
Refutation of the eventual three-prefix statement through its R branch.

Write `m = 10 ^ (4 * n + 2)`. A real root `x` of the shifted R polynomial at
`m + 1` satisfies a linear equation, and for `y = -x` one gets
`y - 4 = (2 * m - 6) / (m ^ 2 + m + 2)`. If the first two prescribed digits
are `4` and `50 * 10 ^ (4 * n) + 2 = m / 2 + 2`, then the next complete
quotient is `(m - 3) / 7`. When `m % 7 = 4` its floor equals `⌊m / 7⌋`, not the
prescribed `⌊m / 7⌋ - 1`. The residue condition holds at every `n = 3 * N + 2`,
so no common threshold `N` exists. The argument follows the TrureTuring
declaration `KimStolarskyEventualPrefixRefutation.result` and is restated here
against the frozen target definitions.
-/

open Filter
open scoped Topology BigOperators

private theorem kimStolarsky_residue (k : ℕ) :
    kimStolarskyParameter (3 * k + 2) % 7 = 4 := by
  unfold kimStolarskyParameter
  have he : 4 * (3 * k + 2) + 2 = 12 * k + 10 := by omega
  rw [he, pow_add, pow_mul]
  norm_num [Nat.mul_mod, Nat.pow_mod]

private theorem kimStolarsky_parameter_large (n : ℕ) : 10 < kimStolarskyParameter n := by
  have h : (100 : ℕ) ≤ kimStolarskyParameter n := by
    unfold kimStolarskyParameter
    calc
      100 = 10 ^ 2 := by norm_num
      _ ≤ 10 ^ (4 * n + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem kimStolarsky_r_failure (n : ℕ) (hres : kimStolarskyParameter n % 7 = 4)
    (x : ℝ) (hroot : kimStolarskyROdd (kimStolarskyParameter n + 1) x = 0) :
    ¬ kimStolarskyHasPrefix (-x) (kimStolarskyRDigits n) := by
  intro hp
  let m : ℕ := kimStolarskyParameter n
  let y : ℝ := -x
  let A : ℝ := 50 * 10 ^ (4 * n) + 2
  have hm : (10 : ℝ) < m := by exact_mod_cast kimStolarsky_parameter_large n
  have hD : 0 < (m : ℝ) ^ 2 + m + 2 := by positivity
  have hshift : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have hlinear :
      ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2) / 2 +
        (1 + (m : ℝ) * ((m : ℝ) + 1) / 2) * x) = 0 := by
    have hsq := (sq_eq_zero_iff).mp hroot
    norm_num [kimStolarskyTriangular, m, hshift, Nat.cast_add, Nat.cast_mul] at hsq
    nlinarith [hsq]
  have hy : y - 4 = (2 * (m : ℝ) - 6) / ((m : ℝ) ^ 2 + m + 2) := by
    apply (eq_div_iff (ne_of_gt hD)).2
    dsimp [y]
    nlinarith [hlinear]
  have hA : A = (m : ℝ) / 2 + 2 := by
    dsimp [A, m, kimStolarskyParameter]
    push_cast
    rw [pow_add]
    norm_num
    ring
  have hf0 : (⌊y⌋ : ℝ) = 4 := (hp 0 (by simp [kimStolarskyRDigits])).1
  have hy0 : Int.fract y = y - 4 := by rw [Int.fract, hf0]
  have hf1 : (⌊(y - 4)⁻¹⌋ : ℝ) = A := by
    have h := (hp 1 (by simp [kimStolarskyRDigits])).1
    change (⌊kimStolarskyCompleteQuotient y 1⌋ : ℝ) = A at h
    simpa only [kimStolarskyCompleteQuotient, hy0] using h
  have hm3 : (m : ℝ) - 3 ≠ 0 := by linarith
  have hm6 : 2 * (m : ℝ) - 6 ≠ 0 := by linarith
  have hinv : (y - 4)⁻¹ = A + 7 / ((m : ℝ) - 3) := by
    rw [hy, hA]
    field_simp [hm3, hm6]
    <;> ring
  have hnext : (Int.fract (y - 4)⁻¹)⁻¹ = ((m : ℝ) - 3) / 7 := by
    rw [Int.fract, hf1, hinv]
    simp only [add_sub_cancel_left, inv_div]
  have hf2 : (⌊((m : ℝ) - 3) / 7⌋ : ℝ) = (⌊(m : ℝ) / 7⌋ : ℝ) - 1 := by
    have h := (hp 2 (by simp [kimStolarskyRDigits])).1
    change (⌊kimStolarskyCompleteQuotient y 2⌋ : ℝ) = (⌊(m : ℝ) / 7⌋ : ℝ) - 1 at h
    simpa only [kimStolarskyCompleteQuotient, hy0, hnext] using h
  let q : ℕ := m / 7
  have hm_eq : m = 7 * q + 4 := by
    have hd := Nat.mod_add_div m 7
    dsimp [m] at hd ⊢
    omega
  have hm_real : (m : ℝ) = 7 * (q : ℝ) + 4 := by exact_mod_cast hm_eq
  have f1 : ⌊((m : ℝ) - 3) / 7⌋ = (q : ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    rw [hm_real]
    constructor <;> linarith
  have f2 : ⌊(m : ℝ) / 7⌋ = (q : ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    rw [hm_real]
    constructor <;> linarith
  rw [f1, f2] at hf2
  linarith

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rintro ⟨l, r, q, N, hN, hl, hr, hq, h⟩
  have hs := h (3 * N + 2) (by omega)
  exact kimStolarsky_r_failure (3 * N + 2) (kimStolarsky_residue N) (r (3 * N + 2))
    hs.2.1 hs.2.2.2.2.1
