import Mathlib

/-!
OEIS A180049: Coefficient triangle of the numerators of the (n-th convergents to) the continued fraction 1/(w+2/(w+3/(w+4/...))).
Sequence: 1,0,1,3,0,1,0,7,0,1,15,0,12,0,1,... (triangle read by rows, offset 1).
Conjecture: b(0)=1; b(1)=w; b(n) = w*b(n-1) + (n+1)*b(n-2), where b(n) is the n-th row polynomial (numerator of the convergent).
-/

/- addition of polynomials given as coefficient lists (lowest degree first) -/
def padd : List ℤ → List ℤ → List ℤ
  | [], l => l
  | l, [] => l
  | a :: s, b :: t => (a + b) :: padd s t

/- multiply a polynomial by a constant -/
def pscale (c : ℤ) (l : List ℤ) : List ℤ := l.map (fun x => c * x)

/- multiply a polynomial by w -/
def pmulw (l : List ℤ) : List ℤ := 0 :: l

/- the fraction p/q is sent to k/(w + p/q) = (k q)/(w q + p) -/
def step (k : ℤ) (f : List ℤ × List ℤ) : List ℤ × List ℤ :=
  (pscale k f.2, padd (pmulw f.2) f.1)

/- g k d : the fraction k/(w+(k+1)/(w+ ... + (k+d)/w)) as (numerator, denominator) -/
def g : ℕ → ℕ → List ℤ × List ℤ
  | k, 0 => ([(k : ℤ)], [0, 1])
  | k, d + 1 => step (k : ℤ) (g (k + 1) d)

/- numerator polynomial (coefficient list) of the convergent 1/(w+2/(w+...+(n+1)... )) with n+1 levels: row n of the triangle -/
def rowNum (n : ℕ) : List ℤ := (g 1 n).1

/- the triangle read by rows, offset 1 -/
def a (m : ℕ) : ℤ := ((List.range m).flatMap rowNum).getD (m - 1) 0

section
theorem A180049_conjecture_padd_getD : ∀ (l m : List ℤ) (j : ℕ), (padd l m).getD j 0 = l.getD j 0 + m.getD j 0 := by
  intro l
  induction l with
  | nil =>
    intro m j
    simp [padd]
  | cons a s ih =>
    intro m j
    cases m with
    | nil =>
      simp [padd]
    | cons b t =>
      cases j with
      | zero => simp [padd]
      | succ j =>
        simp only [padd, List.getD_cons_succ]
        exact ih t j
end

section
theorem A180049_conjecture_pscale_pmulw_getD : ∀ (c : ℤ) (l : List ℤ) (j : ℕ), (pscale c l).getD j 0 = c * l.getD j 0 ∧ (pmulw l).getD j 0 = if j = 0 then 0 else l.getD (j - 1) 0 := by
  intro c l j
  constructor
  · induction l generalizing j with
    | nil => simp [pscale]
    | cons a s ih =>
      cases j with
      | zero => simp [pscale]
      | succ j =>
        simp only [pscale, List.map_cons, List.getD_cons_succ]
        exact ih j
  · cases j with
    | zero => simp [pmulw]
    | succ j => simp [pmulw]
end

section
theorem A180049_conjecture_small_values : ∀ k : ℕ, g k 0 = ([(k:ℤ)], [0, 1]) ∧ g k 1 = ([0, (k:ℤ)], [(k:ℤ) + 1, 0, 1]) ∧ g k 2 = ([(k:ℤ) * ((k:ℤ) + 2), 0, (k:ℤ)], [0, 2 * (k:ℤ) + 3, 0, 1]) := by
  have h0 : ∀ k : ℕ, g k 0 = ([(k:ℤ)], [0, 1]) := fun k => rfl
  have h1 : ∀ k : ℕ, g k 1 = step (k:ℤ) (g (k+1) 0) := fun k => rfl
  have h2 : ∀ k : ℕ, g k 2 = step (k:ℤ) (g (k+1) 1) := fun k => rfl
  intro k
  refine ⟨h0 k, ?_, ?_⟩
  · rw [h1 k, h0 (k+1)]
    simp [step, pscale, pmulw, padd] <;> (repeat' constructor) <;> ring
  · rw [h2 k, h1 (k+1), h0 (k+1+1)]
    simp [step, pscale, pmulw, padd] <;> (repeat' constructor) <;> ring
end

section
theorem A180049_conjecture_rec : ∀ d k j : ℕ, ((g k (d + 2)).1.getD j 0 = (if j = 0 then 0 else (g k (d + 1)).1.getD (j - 1) 0) + ((k:ℤ) + (d:ℤ) + 2) * (g k d).1.getD j 0) ∧ ((g k (d + 2)).2.getD j 0 = (if j = 0 then 0 else (g k (d + 1)).2.getD (j - 1) 0) + ((k:ℤ) + (d:ℤ) + 2) * (g k d).2.getD j 0) := by
  have hN : ∀ k d j : ℕ, (g k (d+1)).1.getD j 0 = (k:ℤ) * (g (k+1) d).2.getD j 0 := by
    intro k d j
    have e : g k (d+1) = step (k:ℤ) (g (k+1) d) := rfl
    rw [e]
    show (pscale (k:ℤ) (g (k+1) d).2).getD j 0 = _
    exact (A180049_conjecture_pscale_pmulw_getD (k:ℤ) (g (k+1) d).2 j).1
  have hD : ∀ k d j : ℕ, (g k (d+1)).2.getD j 0 = (if j = 0 then 0 else (g (k+1) d).2.getD (j-1) 0) + (g (k+1) d).1.getD j 0 := by
    intro k d j
    have e : g k (d+1) = step (k:ℤ) (g (k+1) d) := rfl
    rw [e]
    show (padd (pmulw (g (k+1) d).2) (g (k+1) d).1).getD j 0 = _
    rw [A180049_conjecture_padd_getD, (A180049_conjecture_pscale_pmulw_getD (k:ℤ) (g (k+1) d).2 j).2]
  intro d
  induction d with
  | zero =>
    intro k j
    obtain ⟨h0, h1, h2⟩ := A180049_conjecture_small_values k
    simp only [Nat.zero_add, h0, h1, h2]
    constructor <;> rcases j with _ | _ | _ | j <;> simp <;> ring
  | succ d ih =>
    intro k j
    have key1 : (if j = 0 then 0 else (g k (d+1+1)).1.getD (j-1) 0) = (k:ℤ) * (if j = 0 then 0 else (g (k+1) (d+1)).2.getD (j-1) 0) := by
      by_cases h : j = 0
      · simp [h]
      · simp only [if_neg h]
        exact hN k (d+1) (j-1)
    have hS2 : (if j = 0 then 0 else (g (k+1) (d+2)).2.getD (j-1) 0) = (if j = 0 then 0 else (if j - 1 = 0 then 0 else (g (k+1) (d+1)).2.getD (j-1-1) 0)) + (((k+1:ℕ):ℤ) + (d:ℤ) + 2) * (if j = 0 then 0 else (g (k+1) d).2.getD (j-1) 0) := by
      by_cases h : j = 0
      · simp [h]
      · simp only [if_neg h]
        exact (ih (k+1) (j-1)).2
    have hS4 : (if j = 0 then 0 else (g k (d+1+1)).2.getD (j-1) 0) = (if j = 0 then 0 else (if j - 1 = 0 then 0 else (g (k+1) (d+1)).2.getD (j-1-1) 0)) + (if j = 0 then 0 else (g (k+1) (d+1)).1.getD (j-1) 0) := by
      by_cases h : j = 0
      · simp [h]
      · simp only [if_neg h]
        exact hD k (d+1) (j-1)
    have hA : (g k (d+1+2)).1.getD j 0 = (k:ℤ) * (g (k+1) (d+2)).2.getD j 0 := hN k (d+2) j
    have hA' : (g k (d+1+2)).2.getD j 0 = (if j = 0 then 0 else (g (k+1) (d+2)).2.getD (j-1) 0) + (g (k+1) (d+2)).1.getD j 0 := hD k (d+2) j
    have hB : (g (k+1) (d+2)).2.getD j 0 = (if j = 0 then 0 else (g (k+1) (d+1)).2.getD (j-1) 0) + (((k+1:ℕ):ℤ) + (d:ℤ) + 2) * (g (k+1) d).2.getD j 0 := (ih (k+1) j).2
    have hN2 : (g (k+1) (d+2)).1.getD j 0 = (if j = 0 then 0 else (g (k+1) (d+1)).1.getD (j-1) 0) + (((k+1:ℕ):ℤ) + (d:ℤ) + 2) * (g (k+1) d).1.getD j 0 := (ih (k+1) j).1
    have hd : (g k (d+1)).1.getD j 0 = (k:ℤ) * (g (k+1) d).2.getD j 0 := hN k d j
    have hD1 : (g k (d+1)).2.getD j 0 = (if j = 0 then 0 else (g (k+1) d).2.getD (j-1) 0) + (g (k+1) d).1.getD j 0 := hD k d j
    have hc : ((k+1:ℕ):ℤ) + (d:ℤ) + 2 = (k:ℤ) + ((d+1:ℕ):ℤ) + 2 := by
      push_cast
      ring
    constructor
    · linear_combination hA + (k:ℤ) * hB - key1 - ((k:ℤ) + ((d+1:ℕ):ℤ) + 2) * hd + (k:ℤ) * (g (k+1) d).2.getD j 0 * hc
    · linear_combination hA' + hS2 + hN2 - hS4 - ((k:ℤ) + ((d+1:ℕ):ℤ) + 2) * hD1 + ((if j = 0 then 0 else (g (k+1) d).2.getD (j-1) 0) + (g (k+1) d).1.getD j 0) * hc
end

section
theorem A180049_conjecture :
    rowNum 0 = [1] ∧ rowNum 1 = [0, 1] ∧
    ∀ n k : ℕ, (rowNum (n + 2)).getD k 0 =
      (if k = 0 then 0 else (rowNum (n + 1)).getD (k - 1) 0) + ((n : ℤ) + 3) * (rowNum n).getD k 0 := by
  exact ⟨by simp [rowNum, g], by unfold rowNum; rw [(A180049_conjecture_small_values 1).2.1]; norm_num, fun n k => by have h := (A180049_conjecture_rec n 1 k).1; unfold rowNum; rw [h]; push_cast; ring⟩
end

#print axioms A180049_conjecture
