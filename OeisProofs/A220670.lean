import Mathlib

/-!
# OEIS A220670

Coefficient triangle for powers of x^2 of polynomials appearing in a generalized Melham conjecture on alternating sums of third powers of Chebyshev's S polynomials with odd indices. a(n,p) = [x^(2p)] (2 + (-1)^n * S(2n,x)), 0 <= p <= n, read by rows: 3, 3,-1, 3,-3,1, ...

Conjecture (Wolfdieter Lang): with H(1,n,x^2) := (-3+x^2) * (Sum_{k=0..n} (-1)^k (S(2k-1,x)/x)^3) / ((1-(-1)^n S(2n,x))/x^2)^2 for n >= 1, one has H(1,n,x^2) = Sum_{p=0..n} a(n,p) x^(2p) (= 2 + (-1)^n S(2n,x)). Checked by Maple for n=1..100.
-/

/- Coefficient of x^j in the Chebyshev S polynomial S(n,x): S(0)=1, S(1)=x, S(n)=x S(n-1) - S(n-2). -/
def Scoef : ℕ → ℕ → ℤ
  | 0, j => if j = 0 then 1 else 0
  | 1, j => if j = 1 then 1 else 0
  | (n+2), j => (match j with
      | 0 => 0
      | j' + 1 => Scoef (n+1) j') - Scoef n j

/- S(n,x) evaluated at a rational x, by the same recurrence. -/
def Sch (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => x
  | (n+2) => x * Sch x (n+1) - Sch x n

/- a(n,p) = [x^(2p)] (2 + (-1)^n S(2n,x)). -/
def a (n p : ℕ) : ℤ :=
  (if p = 0 then 2 else 0) + (-1) ^ n * Scoef (2 * n) (2 * p)

/- H(1,n,x^2) = 2 + (-1)^n S(2n,x) in the form of the stated rational-function expression, for n >= 1 and x where it is defined (S(-1)=0 so the k=0 term vanishes). -/

section
theorem A220670_conjecture_cassini (x : ℚ) (m : ℕ) : Sch x (m + 1) ^ 2 - x * Sch x (m + 1) * Sch x m + Sch x m ^ 2 = 1 := by
  induction m with
  | zero =>
    show Sch x 1 ^ 2 - x * Sch x 1 * Sch x 0 + Sch x 0 ^ 2 = 1
    rw [show Sch x 1 = x from rfl, show Sch x 0 = 1 from rfl]
    ring
  | succ k ih =>
    have h2 : Sch x (k+1+1) = x * Sch x (k+1) - Sch x k := rfl
    rw [h2]
    linear_combination ih
end

section
theorem A220670_step_aux (x σ s0 s1 T : ℚ) (hσ : σ ^ 2 = 1)
    (c : s1 ^ 2 - x * s1 * s0 + s0 ^ 2 = 1)
    (ih : x * (x ^ 2 - 3) * T = (2 + σ * s0) * (1 - σ * s0) ^ 2) :
    x * (x ^ 2 - 3) * (T + (-σ) * s1 ^ 3)
      = (2 + (-σ) * (x * s1 - s0)) * (1 - (-σ) * (x * s1 - s0)) ^ 2 := by
  linear_combination ih + (x * (x ^ 2 - 3) * σ * s1 ^ 3 + 3 * x * σ * s1) * hσ
    + (3 * x * σ * s1 * σ ^ 2) * c

theorem A220670_conjecture_closed (x : ℚ) (n : ℕ) : x * (x ^ 2 - 3) * (∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ k * Sch x (2 * k - 1) ^ 3) = (2 + (-1 : ℚ) ^ n * Sch x (2 * n)) * (1 - (-1 : ℚ) ^ n * Sch x (2 * n)) ^ 2 := by
  induction n with
  | zero =>
    rw [Finset.Icc_eq_empty (show ¬ (1:ℕ) ≤ 0 by norm_num)]
    norm_num [Sch]
  | succ n ih =>
    have hσ : ((-1:ℚ) ^ n) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have c := A220670_conjecture_cassini x (2 * n)
    have h2n : Sch x (2 * (n + 1)) = x * Sch x (2 * n + 1) - Sch x (2 * n) := by
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]; rfl
    have hp : (-1:ℚ) ^ (n + 1) = -(-1) ^ n := by
      rw [pow_succ]; ring
    have hT : ∑ k ∈ Finset.Icc 1 (n + 1), (-1:ℚ) ^ k * Sch x (2 * k - 1) ^ 3
        = ∑ k ∈ Finset.Icc 1 n, (-1:ℚ) ^ k * Sch x (2 * k - 1) ^ 3
          + (-(-1:ℚ) ^ n) * Sch x (2 * n + 1) ^ 3 := by
      simp only [Finset.sum_Icc_succ_top (show 1 ≤ n + 1 by omega),
        (by omega : 2 * (n + 1) - 1 = 2 * n + 1), hp]
    rw [hT, hp, h2n]
    have := A220670_step_aux x ((-1:ℚ) ^ n) (Sch x (2 * n)) (Sch x (2 * n + 1))
      (∑ k ∈ Finset.Icc 1 n, (-1:ℚ) ^ k * Sch x (2 * k - 1) ^ 3) hσ c ih
    linear_combination this
end

section
theorem A220670_conjecture_scoef_zero (m j : ℕ) : (m < j → Scoef m j = 0) ∧ ((m + j) % 2 = 1 → Scoef m j = 0) := by
  induction m using Nat.strong_induction_on generalizing j with
  | _ m ih =>
    rcases m with _ | _ | k
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · show (if j = 0 then (1:ℤ) else 0) = 0
        rw [if_neg (show ¬ (j = 0) by omega)]
      · show (if j = 0 then (1:ℤ) else 0) = 0
        rw [if_neg (show ¬ (j = 0) by omega)]
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · show (if j = 1 then (1:ℤ) else 0) = 0
        rw [if_neg (show ¬ (j = 1) by omega)]
      · show (if j = 1 then (1:ℤ) else 0) = 0
        rw [if_neg (show ¬ (j = 1) by omega)]
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases j with _ | j'
        · omega
        · show Scoef (k+1) j' - Scoef k (j'+1) = 0
          have h1 : Scoef (k+1) j' = 0 := (ih (k+1) (by omega) j').1 (by omega)
          have h2 : Scoef k (j'+1) = 0 := (ih k (by omega) (j'+1)).1 (by omega)
          simp [h1, h2]
      · rcases j with _ | j'
        · have h1 : Scoef k 0 = 0 := (ih k (by omega) 0).2 (by omega)
          have e : Scoef (k+1+1) 0 = 0 - Scoef k 0 := by simp [Scoef]
          simp [e, h1]
        · show Scoef (k+1) j' - Scoef k (j'+1) = 0
          have h1 : Scoef (k+1) j' = 0 := (ih (k+1) (by omega) j').2 (by omega)
          have h2 : Scoef k (j'+1) = 0 := (ih k (by omega) (j'+1)).2 (by omega)
          simp [h1, h2]
end

section
theorem A220670_conjecture_sch_tail (x : ℚ) (m : ℕ) :
    ∑ j ∈ Finset.range (m+1+1+1), (Scoef m j : ℚ) * x ^ j
      = ∑ j ∈ Finset.range (m+1), (Scoef m j : ℚ) * x ^ j := by
  have h1 : Scoef m (m+1) = 0 := (A220670_conjecture_scoef_zero m (m+1)).1 (by omega)
  have h2 : Scoef m (m+1+1) = 0 := (A220670_conjecture_scoef_zero m (m+1+1)).1 (by omega)
  rw [Finset.sum_range_succ _ (m+1+1), Finset.sum_range_succ _ (m+1), h1, h2]
  simp

theorem A220670_conjecture_sch_eval (x : ℚ) (m : ℕ) : Sch x m = ∑ j ∈ Finset.range (m + 1), (Scoef m j : ℚ) * x ^ j := by
  have key : ∀ n : ℕ, Sch x n = ∑ j ∈ Finset.range (n + 1), (Scoef n j : ℚ) * x ^ j ∧
      Sch x (n+1) = ∑ j ∈ Finset.range (n + 1 + 1), (Scoef (n+1) j : ℚ) * x ^ j := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp [Sch, Scoef]
      · simp [Sch, Scoef, Finset.sum_range_succ]
    | succ k ih =>
      obtain ⟨h0, h1⟩ := ih
      refine ⟨h1, ?_⟩
      have hrec : Sch x (k+1+1) = x * Sch x (k+1) - Sch x k := rfl
      have hc : ∀ i : ℕ, Scoef (k+1+1) (i+1) = Scoef (k+1) i - Scoef k (i+1) := fun i => rfl
      have hcQ : ∀ i : ℕ, (Scoef (k+1+1) (i+1) : ℚ) = (Scoef (k+1) i : ℚ) - (Scoef k (i+1) : ℚ) := by
        intro i
        rw [hc i, Int.cast_sub]
      have h00 : Scoef (k+1+1) 0 = 0 - Scoef k 0 := rfl
      have H0 : (Scoef (k+1+1) 0 : ℚ) = -(Scoef k 0 : ℚ) := by
        rw [h00, Int.cast_sub, Int.cast_zero, zero_sub]
      have e1 : ∑ j ∈ Finset.range (k+1+1+1), (Scoef (k+1+1) j : ℚ) * x ^ j
          = ∑ i ∈ Finset.range (k+1+1), (Scoef (k+1+1) (i+1) : ℚ) * x ^ (i+1)
            + (Scoef (k+1+1) 0 : ℚ) * x ^ 0 := Finset.sum_range_succ' _ _
      have e4 : ∑ j ∈ Finset.range (k+1+1+1), (Scoef k j : ℚ) * x ^ j
          = ∑ i ∈ Finset.range (k+1+1), (Scoef k (i+1) : ℚ) * x ^ (i+1)
            + (Scoef k 0 : ℚ) * x ^ 0 := Finset.sum_range_succ' _ _
      have e3 := A220670_conjecture_sch_tail x k
      have e2 : x * ∑ j ∈ Finset.range (k+1+1), (Scoef (k+1) j : ℚ) * x ^ j
          = ∑ i ∈ Finset.range (k+1+1), (Scoef (k+1) i : ℚ) * x ^ (i+1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
      have hsum : ∑ i ∈ Finset.range (k+1+1), (Scoef (k+1+1) (i+1) : ℚ) * x ^ (i+1)
          = ∑ i ∈ Finset.range (k+1+1), (Scoef (k+1) i : ℚ) * x ^ (i+1)
            - ∑ i ∈ Finset.range (k+1+1), (Scoef k (i+1) : ℚ) * x ^ (i+1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [hcQ]
        ring
      rw [hrec, h0, h1]
      linear_combination e2 - e1 - hsum - H0 - e4 + e3
  exact (key m).1
end

section
theorem A220670_conjecture (n : ℕ) (hn : 1 ≤ n) (x : ℚ) (hx : x ≠ 0)
    (hd : 1 - (-1 : ℚ) ^ n * Sch x (2 * n) ≠ 0) :
    (x ^ 2 - 3) * (∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ k * (Sch x (2 * k - 1) / x) ^ 3)
        / ((1 - (-1 : ℚ) ^ n * Sch x (2 * n)) / x ^ 2) ^ 2
      = ∑ p ∈ Finset.range (n + 1), (a n p : ℚ) * x ^ (2 * p) := by
  have hcl := A220670_conjecture_closed x n
  have hodd : ∀ (f : ℕ → ℚ), (∀ p : ℕ, f (2 * p + 1) = 0) →
      ∀ N : ℕ, ∑ j ∈ Finset.range (2 * N + 1), f j = ∑ p ∈ Finset.range (N + 1), f (2 * p) := by
    intro f hf N
    induction N with
    | zero => simp
    | succ N ih =>
      have h1 : ∑ j ∈ Finset.range (2 * (N + 1) + 1), f j
          = ∑ j ∈ Finset.range (2 * N + 1), f j + f (2 * N + 1) + f (2 * (N + 1)) := by
        rw [show 2 * (N + 1) + 1 = 2 * N + 1 + 1 + 1 by ring,
          Finset.sum_range_succ _ (2 * N + 1 + 1), Finset.sum_range_succ _ (2 * N + 1),
          show 2 * N + 1 + 1 = 2 * (N + 1) by ring]
      rw [h1, ih, hf N, add_zero, Finset.sum_range_succ _ (N + 1)]
  have hev : Sch x (2 * n) = ∑ p ∈ Finset.range (n + 1), (Scoef (2 * n) (2 * p) : ℚ) * x ^ (2 * p) := by
    have hf : ∀ p : ℕ, (Scoef (2 * n) (2 * p + 1) : ℚ) * x ^ (2 * p + 1) = 0 := by
      intro p
      simp [(A220670_conjecture_scoef_zero (2 * n) (2 * p + 1)).2 (by omega)]
    rw [A220670_conjecture_sch_eval x (2 * n)]
    exact hodd (fun j : ℕ => (Scoef (2 * n) j : ℚ) * x ^ j) hf n
  have hsplit : ∀ p : ℕ, (a n p : ℚ) * x ^ (2 * p)
      = (if p = 0 then 2 else 0) * x ^ (2 * p)
        + (-1 : ℚ) ^ n * ((Scoef (2 * n) (2 * p) : ℚ) * x ^ (2 * p)) := by
    intro p
    unfold a
    split_ifs <;> push_cast <;> ring
  have hpoly : ∑ p ∈ Finset.range (n + 1), (a n p : ℚ) * x ^ (2 * p)
      = 2 + (-1 : ℚ) ^ n * Sch x (2 * n) := by
    rw [Finset.sum_congr rfl (fun p _ => hsplit p), Finset.sum_add_distrib, ← Finset.mul_sum, ← hev]
    simp [ite_mul]
  have hsum : ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ k * (Sch x (2 * k - 1) / x) ^ 3
      = (∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ k * Sch x (2 * k - 1) ^ 3) / x ^ 3 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have hd2 : (1 - (-1 : ℚ) ^ n * Sch x (2 * n)) / x ^ 2 ≠ 0 :=
    div_ne_zero hd (pow_ne_zero 2 hx)
  rw [hpoly, hsum, div_eq_iff (pow_ne_zero 2 hd2)]
  have hy : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
  linear_combination (x⁻¹) ^ 4 * hcl
    - (x ^ 2 - 3) * (∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ k * Sch x (2 * k - 1) ^ 3) * (x⁻¹) ^ 3 * hy
end

#print axioms A220670_conjecture
