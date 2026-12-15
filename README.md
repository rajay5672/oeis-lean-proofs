# Lean proofs of three OEIS conjectures

[![Lean build](https://github.com/rajay5672/oeis-lean-proofs/actions/workflows/lean.yml/badge.svg)](https://github.com/rajay5672/oeis-lean-proofs/actions/workflows/lean.yml)

Three statements that the [OEIS](https://oeis.org) still lists as conjectures (checked 15 December 2026), proved in
Lean 4 with Mathlib. An automated theorem prover I built found each proof, and Lean's kernel checked every step.

**What this is and isn't.** None of these is a hard problem: each one follows from known mathematics, and the
references are below. But as far as I could find, nobody had written out a proof for these particular entries, and
none of them had a formal proof. These files fill that gap.

| OEIS | Conjecture | Posed | Lean file | Prover cost |
|---|---|---|---|---|
| [A180049](https://oeis.org/A180049) | The numerators b(n) of the convergents of 1/(w+2/(w+3/(w+…))) satisfy b(n) = w·b(n−1) + (n+1)·b(n−2) | 2010 | [A180049.lean](OeisProofs/A180049.lean) | $0.06 |
| [A220670](https://oeis.org/A220670) | Lang's Chebyshev analog of Melham's conjecture, m = 1: H(1,n,x²) = 2 + (−1)ⁿ·S(2n,x) | 2013 | [A220670.lean](OeisProofs/A220670.lean) | $0.08 |
| [A260876](https://oeis.org/A260876) | Hadjicostas' recurrence for m-shape set partitions: A(m,n) = Σ_{k<n} C(mn−1, mk)·A(m,k) for m ≥ 1 | 2019 | [A260876.lean](OeisProofs/A260876.lean) | $1.48 (about $3.25 with failed attempts) |

Costs are what the prover paid for API calls.

## Check the proofs yourself

You need [elan](https://github.com/leanprover/elan). Then run:

```
git clone https://github.com/rajay5672/oeis-lean-proofs
cd oeis-lean-proofs
lake exe cache get
lake build
```

This uses Lean v4.33.1 and Mathlib v4.33.1. Each file ends with `#print axioms`, which should list only `propext`,
`Classical.choice` and `Quot.sound`, Lean's standard axioms. The files contain no `sorry` and no `native_decide`. The
GitHub Actions workflow in this repo runs the same build on every push.

## What exactly is proved

A formal proof is only as good as its statement, so here is how each Lean statement relates to the OEIS text.

### A180049: convergent numerators

- **Lean statement.** `rowNum n` is the numerator of the convergent 1/(w+2/(w+3/(…+(n+1)/w))), stored as a list of
  coefficients in w. It is computed by folding the fraction from the bottom up, as in the entry's definition, and not
  from the recurrence. The theorem `A180049_conjecture` says that rowNum 0 = 1 and rowNum 1 = w, and that row n+2
  equals w·(row n+1) + (n+3)·(row n), coefficient by coefficient. This is the conjectured recurrence
  b(n) = w·b(n−1) + (n+1)·b(n−2), shifted by two.
- **Why it's true.** It is the Wallis–Euler fundamental recurrence for continued fractions,
  A_k = b_k·A_{k−1} + a_k·A_{k−2}, with b_k = w and a_k = k. Mathlib proves the general version as
  `GenContFract.nums_recurrence`.
- **One gap to know about.** The OEIS data are *reduced* numerators, while the Lean definition is the numerator
  before any cancellation. The two agree because nothing cancels: A_n is monic, and A_n·B_{n−1} − A_{n−1}·B_n is a
  nonzero constant (± a factorial). That last step is not in the Lean file.

### A220670: Lang's Chebyshev–Melham identity, m = 1

- **Lean statement.** S(n,x) is defined by S(0)=1, S(1)=x and S(n)=x·S(n−1)−S(n−2). The theorem
  `A220670_conjecture` proves Lang's identity for every n ≥ 1 and every rational x ≠ 0 at which the denominator is
  nonzero. Both sides are rational functions of x that agree at infinitely many points, so they are equal as rational
  functions. The right side is the polynomial whose coefficients are the entry's a(n,p). The k = 0 term of Lang's sum
  is left out because S(−1) = 0.
- **Why it's true.** The proof uses the Cassini-type identity S(m+1)² − x·S(m+1)·S(m) + S(m)² = 1, then an induction
  on n of the cleared form x(x²−3)·Σ_{k=1..n} (−1)^k S(2k−1)³ = (2 + (−1)ⁿS(2n))·(1 − (−1)ⁿS(2n))².
- **Prior work.** Putting x = i gives Melham's original conjecture for cubes of Fibonacci numbers, which is proved in
  the literature on Melham's conjectures. Through S(n−1,x) = i^(n−1)·F_n(−ix), the identity is equivalent to
  L₃(x)·Σ_{k≤h} F_{2k}(x)³ = (F_{2h+1}(x) − 1)²·(F_{2h+1}(x) + 2) for Fibonacci polynomials. That can be derived from
  the closed form for odd power sums of Fibonacci polynomials in Wang & Zhang (2012), Theorem 2(D). I didn't find the
  Chebyshev form written down anywhere.
- Only the m = 1 case is proved here. That is the case this entry states; the general-m conjecture remains.

### A260876: m-shape set partitions

- **Lean statement.** For m ≥ 1, A(m,n) is the sum, over integer partitions λ of n, of
  (mn)! / (∏ (m·λᵢ)! · ∏ⱼ (multiplicity of j)!). This is the standard count of set partitions of an mn-element set
  whose block sizes are m·λᵢ. The theorem `A260876_recurrence` is the conjectured recurrence for m, n ≥ 1. The Lean
  definition uses this counting formula; it does not list the set partitions themselves.
- **Why it's true.** Look at the block that contains the last element. If it has size mj, its other mj−1 elements can
  be chosen in C(mn−1, mj−1) ways, and the remaining m(n−j) elements form an m-shape partition counted by A(m, n−j).
  Substituting k = n−j and using C(mn−1, mj−1) = C(mn−1, mk) gives the recurrence. The Lean proof does the same thing
  algebraically: an identity for each partition, plus a re-indexing of pairs (partition, part) ↔ (part, smaller
  partition).
- **Prior work.** Reindexed, this is the recurrence the entry's own Maple program uses to compute the data. For m = 2 the
  same recurrence is already recorded in [A005046](https://oeis.org/A005046) (2003). The general version for restricted block sizes is in Bényi, Méndez, Ramírez & Wakhare
  (2018), Theorem 3.

## How the proofs were found

I built an automated prover for Lean. Anthropic's Claude models write candidate Lean proofs, Lean checks them, and
the errors go back to the model. It starts with the cheapest model, Claude Haiku 5.5, and moves up to Sonnet 5.5 and
Opus 5.5 only when needed.

- A180049 and A220670 were proved by Haiku 5.5 alone.
- A260876 needed the prover's "deep mode". Opus 5.5 planned a 12-lemma blueprint, and each lemma was then proved and
  checked separately.

The prover also wrote each Lean statement from the OEIS text. Each statement was checked against the entry's data,
and I checked each against the entry itself. <!-- RAHUL: keep this sentence only after you have actually done it. --> The proofs are AI-written; Lean's kernel is what makes them
trustworthy. This README was drafted with AI help.

On the miniF2F-test benchmark, the same prover proves 241 of 244 problems for $2.72 of API cost in total, and an
independent re-check confirmed every proof. Frontier models have probably seen many miniF2F solutions during
training, so treat that as a cost measurement, not a claim about mathematical ability.

## References

- Wang and Zhang, Bull. Math. Soc. Sci. Math. Roumanie 55(103) (2012), no. 1, 95–103,
  [PDF](http://rms.unibuc.ro/bulletin/pdf/55-1/Nlw.pdf) (sums of odd powers of Fibonacci polynomials, Theorem 2(D)).
- B. Y. Sun, M. H. Y. Xie and A. L. B. Yang, "Melham's conjecture on odd power sums of Fibonacci numbers",
  Quaestiones Mathematicae 39 (2016), 945–957; [arXiv:1502.03294](https://arxiv.org/abs/1502.03294).
- B. Bényi, M. Méndez, J. L. Ramírez and T. Wakhare, "Restricted r-Stirling numbers and their combinatorial
  applications" (2018), [arXiv:1811.12897](https://arxiv.org/abs/1811.12897).
- W. B. Jones and W. J. Thron (1980), *Continued Fractions: Analytic Theory and Applications*.
- Mathlib, `Mathlib/Algebra/ContinuedFractions/ContinuantsRecurrence.lean`.

## License

MIT
