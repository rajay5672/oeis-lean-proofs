import Mathlib

/-!
OEIS A260876: Number of m-shape set partitions, square array read by ascending antidiagonals, A(m,n) for m, n >= 0.
Sequence: 1,1,1,1,1,2,1,1,2,3,1,1,4,5,5,1,1,11,31,15,7,...
A set partition of m-shape is a partition of a set of size m*n whose block sizes are m times the parts of an integer partition of n.

Conjecture (Petros Hadjicostas, Aug 12 2019): A(m, n) = Sum_{k = 0..n-1} binomial(m*n - 1, m*k) * A(m, k)
with A(m, 0) = 1 for m >= 1 and n >= 0 (the recurrence does not hold for m = 0).
-/

open Nat

/- Number of set partitions of an (m*n)-set of m-shape: sum over integer partitions p of n of the
number of set partitions of an (m*n)-set with block sizes m*(parts of p), which is
(m*n)! / (prod of (m*part)! * prod of (multiplicity)!). For m = 0 all sizes are zero, and the count
is the number of integer partitions of n. -/
def A260876 (m n : ℕ) : ℕ :=
  if m = 0 then Fintype.card (Nat.Partition n)
  else ∑ p : Nat.Partition n,
    (m * n)! / ((p.parts.map (fun i => (m * i)!)).prod *
      ∏ j ∈ p.parts.toFinset, (p.parts.count j)!)

section
theorem A260876_recurrence_pow_dvd (x c : ℕ) (hx : 0 < x) : (x)! ^ c * (c)! ∣ (x * c)! := by
  have h := Nat.uniformBell_mul_eq c hx.ne'
  rw [mul_comm x c, ← h]
  exact ⟨Nat.uniformBell c x, by ring⟩
end

section
theorem A260876_recurrence_dvd (m : ℕ) (hm : 0 < m) (s : Multiset ℕ) (hs : ∀ i ∈ s, 0 < i) : ((s.map (fun i => (m * i)!)).prod * ∏ i ∈ s.toFinset, (s.count i)!) ∣ (m * s.sum)! := by
  rw [Finset.prod_multiset_map_count, ← Finset.prod_mul_distrib]
  have h1 : ∏ j ∈ s.toFinset, ((m*j)! ^ s.count j * (s.count j)!) ∣
      ∏ j ∈ s.toFinset, (m*j*s.count j)! :=
    Finset.prod_dvd_prod_of_dvd _ _ (fun j hj => A260876_recurrence_pow_dvd (m*j) (s.count j)
      (Nat.mul_pos hm (hs j (Multiset.mem_toFinset.mp hj))))
  have h2 := Nat.prod_factorial_dvd_factorial_sum s.toFinset (fun j => m*j*s.count j)
  have h3 : m * s.sum = ∑ j ∈ s.toFinset, m*j*s.count j := by
    rw [Finset.sum_multiset_count, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [smul_eq_mul]; ring
  rw [h3]
  exact h1.trans h2
end

section
theorem A260876_recurrence_count_prod_cons (j : ℕ) (t : Multiset ℕ) : ∏ i ∈ (j ::ₘ t).toFinset, ((j ::ₘ t).count i)! = (t.count j + 1) * ∏ i ∈ t.toFinset, (t.count i)! := by
  rw [Multiset.toFinset_cons]
  by_cases h : j ∈ t
  · have hm : j ∈ t.toFinset := Multiset.mem_toFinset.mpr h
    rw [Finset.insert_eq_of_mem hm,
      ← Finset.mul_prod_erase t.toFinset (fun i => ((j ::ₘ t).count i)!) hm,
      ← Finset.mul_prod_erase t.toFinset (fun i => (t.count i)!) hm]
    have : ∏ i ∈ t.toFinset.erase j, ((j ::ₘ t).count i)!
        = ∏ i ∈ t.toFinset.erase j, (t.count i)! :=
      Finset.prod_congr rfl (fun i hi => by
        rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hi)])
    simp only [Multiset.count_cons_self, Nat.factorial_succ]
    rw [this]
    ring
  · have hj : j ∉ t.toFinset := by simpa using h
    rw [Finset.prod_insert hj, Multiset.count_cons_self, Multiset.count_eq_zero.mpr h]
    have : ∏ i ∈ t.toFinset, ((j ::ₘ t).count i)!
        = ∏ i ∈ t.toFinset, (t.count i)! :=
      Finset.prod_congr rfl (fun i hi => by
        have hne : i ≠ j := by
          rintro rfl
          exact h (Multiset.mem_toFinset.mp hi)
        rw [Multiset.count_cons_of_ne hne])
    rw [this]
    simp
end

section
theorem A260876_recurrence_D_cons (m j : ℕ) (t : Multiset ℕ) : (((j ::ₘ t).map (fun i => (m * i)!)).prod * ∏ i ∈ (j ::ₘ t).toFinset, ((j ::ₘ t).count i)!) = (m * j)! * (t.count j + 1) * ((t.map (fun i => (m * i)!)).prod * ∏ i ∈ t.toFinset, (t.count i)!) := by
  rw [Multiset.map_cons, Multiset.prod_cons, A260876_recurrence_count_prod_cons j t]
  ring
end

section
theorem A260876_recurrence_weight (s : Multiset ℕ) : ∑ j ∈ s.toFinset, j * s.count j = s.sum := by
  rw [Finset.sum_multiset_count]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [smul_eq_mul, mul_comm]
end

section
theorem A260876_recurrence_local_q (m j S c E : ℕ) (hm : 0 < m) (hj : 0 < j) (hE : E ≠ 0) : (((m * (j + S) - 1).choose (m * j - 1) : ℕ) : ℚ) * ((((m * S)! : ℕ) : ℚ) / (E : ℚ)) = (((m * (j + S))! : ℕ) : ℚ) / ((((m * j)! : ℕ) : ℚ) * ((c : ℚ) + 1) * (E : ℚ)) * ((j : ℚ) * ((c : ℚ) + 1)) / ((j : ℚ) + (S : ℚ)) := by
  have hmj := Nat.mul_pos hm hj
  obtain ⟨a, ha⟩ : ∃ a, m * j = a + 1 := ⟨m * j - 1, by omega⟩
  have h1 : m * (j + S) - 1 = a + m * S := by rw [mul_add, ha]; omega
  have h2 : m * (j + S) = a + m * S + 1 := by rw [mul_add, ha]; ring
  have h3 : m * j - 1 = a := by omega
  have ha' : ((a : ℚ) + 1) = (m : ℚ) * (j : ℚ) := by exact_mod_cast ha.symm
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hjq : (j : ℚ) = ((a : ℚ) + 1) / m := by
    rw [ha']; field_simp
  rw [h1, h3, h2, ha, Nat.cast_add_choose, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  rw [hjq]
  have hEq : (E : ℚ) ≠ 0 := by exact_mod_cast hE
  have hc : (c : ℚ) + 1 ≠ 0 := by positivity
  have hf1 : ((a)! : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hf2 : (((m * S))! : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hf2' : ((((m : ℕ) * S : ℕ))! : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hf3 : (((a + m * S))! : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hA : (a : ℚ) + 1 ≠ 0 := by positivity
  have hB : (a : ℚ) + (m : ℚ) * (S : ℚ) + 1 ≠ 0 := by positivity
  have hC : ((a : ℚ) + 1) / m + (S : ℚ) ≠ 0 := by positivity
  have hD : (a : ℚ) + 1 + (S : ℚ) * m ≠ 0 := by positivity
  have hD' : (a : ℚ) + 1 + m * (S : ℚ) ≠ 0 := by positivity
  field_simp
  ring
end

section
theorem A260876_recurrence_summand (m : ℕ) (hm : 0 < m) (s : Multiset ℕ) (hs : ∀ i ∈ s, 0 < i) (j : ℕ) (hj : j ∈ s) : (((m * s.sum - 1).choose (m * j - 1) * ((m * (s.erase j).sum)! / (((s.erase j).map (fun i => (m * i)!)).prod * ∏ i ∈ (s.erase j).toFinset, ((s.erase j).count i)!)) : ℕ) : ℚ) = ((((m * s.sum)! / ((s.map (fun i => (m * i)!)).prod * ∏ i ∈ s.toFinset, (s.count i)!) : ℕ) : ℚ) * ((j : ℚ) * (s.count j : ℚ))) / (s.sum : ℚ) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = j ::ₘ t := ⟨s.erase j, (Multiset.cons_erase hj).symm⟩
  have ht : ∀ i ∈ t, 0 < i := fun i hi => hs i (Multiset.mem_cons_of_mem hi)
  have hj0 : 0 < j := hs j (by simp)
  have h1 := A260876_recurrence_dvd m hm t ht
  have h2 := A260876_recurrence_dvd m hm (j ::ₘ t) hs
  rw [A260876_recurrence_D_cons, Multiset.sum_cons] at h2
  rw [Multiset.erase_cons_head, A260876_recurrence_D_cons, Multiset.sum_cons,
    Multiset.count_cons_self]
  generalize (t.map (fun i => (m * i)!)).prod * ∏ i ∈ t.toFinset, (t.count i)! = E at h1 h2 ⊢
  have hE : E ≠ 0 := by
    intro h
    rw [h, zero_dvd_iff] at h1
    exact Nat.factorial_ne_zero _ h1
  have hE2 : (m * j)! * (t.count j + 1) * E ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.succ_ne_zero _)) hE
  rw [Nat.cast_mul, Nat.cast_div h1 (by exact_mod_cast hE),
    Nat.cast_div h2 (by exact_mod_cast hE2)]
  have key := A260876_recurrence_local_q m j t.sum (t.count j) E hm hj0 hE
  push_cast at key ⊢
  first
    | exact key
    | (rw [key]; ring)
    | (field_simp at key ⊢; linarith)
end

section
theorem A260876_recurrence_local (m : ℕ) (hm : 0 < m) (s : Multiset ℕ) (hs : ∀ i ∈ s, 0 < i) (hsum : 0 < s.sum) : (m * s.sum)! / ((s.map (fun i => (m * i)!)).prod * ∏ i ∈ s.toFinset, (s.count i)!) = ∑ j ∈ s.toFinset, (m * s.sum - 1).choose (m * j - 1) * ((m * (s.erase j).sum)! / (((s.erase j).map (fun i => (m * i)!)).prod * ∏ i ∈ (s.erase j).toFinset, ((s.erase j).count i)!)) := by
  rw [← Nat.cast_inj (R := ℚ), Nat.cast_sum]
  rw [Finset.sum_congr rfl (fun j hj => A260876_recurrence_summand m hm s hs j (Multiset.mem_toFinset.mp hj))]
  rw [← Finset.sum_div, ← Finset.mul_sum]
  have hw : ∑ j ∈ s.toFinset, (j:ℚ) * (s.count j : ℚ) = (s.sum : ℚ) := by
    exact_mod_cast A260876_recurrence_weight s
  rw [hw]
  have hne : (s.sum : ℚ) ≠ 0 := by exact_mod_cast hsum.ne'
  rw [mul_div_assoc, div_self hne, mul_one]
end

section
theorem A260876_recurrence_A_eq (m k : ℕ) (hm : 0 < m) : A260876 m k = ∑ q : Nat.Partition k, (m * q.parts.sum)! / ((q.parts.map (fun i => (m * i)!)).prod * ∏ i ∈ q.parts.toFinset, (q.parts.count i)!) := by
  unfold A260876
  rw [if_neg (by omega)]
  exact Finset.sum_congr rfl (fun q _ => by rw [q.parts_sum])
end

section
def A260876_reindex_fwd (n : ℕ) (x : Σ _p : Nat.Partition n, ℕ) (h : x.2 ∈ x.1.parts) :
    Σ j : ℕ, Nat.Partition (n - j) :=
  ⟨x.2, { parts := x.1.parts.erase x.2,
          parts_pos := fun hi => x.1.parts_pos (Multiset.mem_of_mem_erase hi),
          parts_sum := by
            have h1 := Multiset.sum_erase h
            have h2 := x.1.parts_sum
            omega }⟩

def A260876_reindex_bwd (n : ℕ) (y : Σ j : ℕ, Nat.Partition (n - j)) (h1 : 1 ≤ y.1)
    (h2 : y.1 ≤ n) : Σ _p : Nat.Partition n, ℕ :=
  ⟨{ parts := y.1 ::ₘ y.2.parts,
     parts_pos := fun {i} hi => by
       rcases Multiset.mem_cons.mp hi with rfl | hi
       · omega
       · exact y.2.parts_pos hi,
     parts_sum := by
       rw [Multiset.sum_cons, y.2.parts_sum]
       omega }, y.1⟩

theorem A260876_recurrence_reindex (n : ℕ) (F : ℕ → Multiset ℕ → ℕ) : ∑ p : Nat.Partition n, ∑ j ∈ p.parts.toFinset, F j (p.parts.erase j) = ∑ j ∈ Finset.Icc 1 n, ∑ q : Nat.Partition (n - j), F j q.parts := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun x hx => A260876_reindex_fwd n x
      (Multiset.mem_toFinset.mp (Finset.mem_sigma.mp hx).2))
    (fun y hy => A260876_reindex_bwd n y
      (Finset.mem_Icc.mp (Finset.mem_sigma.mp hy).1).1
      (Finset.mem_Icc.mp (Finset.mem_sigma.mp hy).1).2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have h : x.2 ∈ x.1.parts := Multiset.mem_toFinset.mp (Finset.mem_sigma.mp hx).2
    rw [Finset.mem_sigma, Finset.mem_Icc]
    refine ⟨⟨x.1.parts_pos h, ?_⟩, Finset.mem_univ _⟩
    have h1 := Multiset.sum_erase h
    have h2 := x.1.parts_sum
    show x.2 ≤ n
    omega
  · intro y hy
    refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩
    exact Multiset.mem_toFinset.mpr (Multiset.mem_cons.mpr (Or.inl rfl))
  · intro x hx
    have h : x.2 ∈ x.1.parts := Multiset.mem_toFinset.mp (Finset.mem_sigma.mp hx).2
    rcases x with ⟨p, j⟩
    apply Sigma.ext
    · apply Nat.Partition.ext
      exact Multiset.cons_erase h
    · exact HEq.rfl
  · intro y hy
    rcases y with ⟨j, q⟩
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Nat.Partition.ext
      exact Multiset.erase_cons_head _ _
  · intro x hx
    rfl
end

section
theorem A260876_recurrence_step1 (m n : ℕ) (hm : 0 < m) (hn : 0 < n) : A260876 m n = ∑ j ∈ Finset.Icc 1 n, (m * n - 1).choose (m * j - 1) * A260876 m (n - j) := by
  rw [A260876_recurrence_A_eq m n hm]
  have hloc : ∀ p : Nat.Partition n,
      (m * p.parts.sum)! / ((p.parts.map (fun i => (m * i)!)).prod * ∏ i ∈ p.parts.toFinset, (p.parts.count i)!)
      = ∑ j ∈ p.parts.toFinset, (m * n - 1).choose (m * j - 1) *
          ((m * (p.parts.erase j).sum)! / (((p.parts.erase j).map (fun i => (m * i)!)).prod *
            ∏ i ∈ (p.parts.erase j).toFinset, ((p.parts.erase j).count i)!)) := by
    intro p
    have h := A260876_recurrence_local m hm p.parts (fun i hi => p.parts_pos hi)
      (by rw [p.parts_sum]; exact hn)
    rw [p.parts_sum] at h ⊢
    exact h
  rw [Finset.sum_congr rfl (fun p _ => hloc p)]
  refine (A260876_recurrence_reindex n (fun j t => (m * n - 1).choose (m * j - 1) *
    ((m * t.sum)! / ((t.map (fun i => (m * i)!)).prod * ∏ i ∈ t.toFinset, (t.count i)!)))).trans ?_
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [A260876_recurrence_A_eq m (n - j) hm, Finset.mul_sum]
end

section
theorem A260876_recurrence_reflect (m n : ℕ) (hm : 0 < m) (g : ℕ → ℕ) : ∑ j ∈ Finset.Icc 1 n, (m * n - 1).choose (m * j - 1) * g (n - j) = ∑ k ∈ Finset.range n, (m * n - 1).choose (m * k) * g k := by
  refine Finset.sum_nbij' (fun j => n - j) (fun k => n - k) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Icc, Finset.coe_Icc, Set.mem_Icc, Finset.mem_coe] at hj
    simp only [Finset.mem_range, Finset.coe_range, Set.mem_Iio, Finset.mem_coe]
    omega
  · intro k hk
    simp only [Finset.mem_range, Finset.coe_range, Set.mem_Iio, Finset.mem_coe] at hk
    simp only [Finset.mem_Icc, Finset.coe_Icc, Set.mem_Icc, Finset.mem_coe]
    omega
  · intro j hj
    simp only [Finset.mem_Icc, Finset.coe_Icc, Set.mem_Icc, Finset.mem_coe] at hj
    show n - (n - j) = j
    omega
  · intro k hk
    simp only [Finset.mem_range, Finset.coe_range, Set.mem_Iio, Finset.mem_coe] at hk
    show n - (n - k) = k
    omega
  · intro j hj
    simp only [Finset.mem_Icc, Finset.coe_Icc, Set.mem_Icc, Finset.mem_coe] at hj
    have h1 : m * n = m * j + m * (n - j) := by
      rw [← mul_add, Nat.add_sub_cancel' hj.2]
    have h2 : 1 ≤ m * j := Nat.mul_pos hm (by omega)
    have h3 : (m * n - 1).choose (m * j - 1) = (m * n - 1).choose (m * (n - j)) :=
      Nat.choose_symm_of_eq_add (by omega)
    rw [h3]
end

section
theorem A260876_recurrence (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    A260876 m n = ∑ k ∈ Finset.range n, Nat.choose (m * n - 1) (m * k) * A260876 m k := by
  rw [A260876_recurrence_step1 m n (by omega) (by omega)]
  exact A260876_recurrence_reflect m n (by omega) (A260876 m)
end

#print axioms A260876_recurrence
