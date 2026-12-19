# Chip-firing on N², part 2: shape of F_n, the number of rows, and what else is open in the paper

Source paper: R. Inagaki, T. Khovanova, A. Luo, "Chip-firing on the lattice of nonnegative integer points",
arXiv:2601.09125v2. Companion: the same authors,
"Labeled chip-firing on ordered directed graphs", arXiv:2611.25137v1 (18 Nov 2026, only version).
Part 1 (Conjecture 7.3) is in `../proof.md`; its notation is used here.

## 0. Bottom line

New here, all for every n ≥ 1, all kernel-checked in Lean 4 (axioms `[propext, Classical.choice, Quot.sound]`):

1. **Shape theorem** (`rectangle`). With N rows, longest length L, f/s the first/last longest row: rows before f
   are shorter than L; rows f..s alternate L, L−1, L, …, L (the paper's "rectangle"); rows s..N−1 lose one entry
   per row (bottom triangle); ℓ_{i+2} ≥ ℓ_i for all i ≤ s−2; and **N = s + L − 1**. This proves the paper's
   observations "F_n ends with the rectangle followed by the bottom triangle" and "the rectangle is the widest
   part", and the Example 6 remark that alternate row lengths weakly increase.
2. **Row-count upper bound** (`numRows_le`, `F_le_binom`, `numRows_sq`, `numRows_lt`). N ≤ 2x + F_n(x,x) for every
   x ≥ 1; F_n(x,y)·2^(x+y) ≤ 2^n·C(x+y,x); hence (N−2x)²(3x+1) ≤ 4^n for every x ≥ 1, and **N < 3·4^⌈n/3⌉**.
   The paper's bound (Prop. 6.5) is N ≤ n + C(n, n/2) ≈ 2^n/√n.
3. **Chip-count inequality** (`chips_le`). **2^n ≤ (N−1)·L.**

Human corollaries (not in Lean): N < 1.651·4^(n/3) + 2; L > 0.6·2^(n/3); and, using Hoeffding's inequality,
L ≤ 2 + √(2 ln2 (n−1)(N−2)) and N ≥ (4^n/(2n))^(1/3). So **N^(1/n) → 4^(1/3) and L^(1/n) → 2^(1/3)**: the growth
rates of OEIS A390129 and A390355 are 4^(1/3) ≈ 1.587 and 2^(1/3) ≈ 1.260. Numerically N/4^(n/3) ≈ 1.3932 and
L/2^(n/3) ≈ 1.4135 at n = 39 (whether these converge is open).

Found by computation, not proved: **Conjecture T** (§4), an explicit description of the last 4L−10 rows before
the end of F_n as four "tents" (verified n = 7, 8, 10..36 by an independent program; false for n = 9); and one
informal observation of the paper that is special to its example n = 9 (§1, item 4).

No literature search was done beyond confirming the arXiv versions. Novelty is not established by this report.

## 1. Every conjecture / open question / "we observe" in arXiv:2601.09125v2, with status

ℓ_i = length (number of nonzero entries) of row i; "edge" = leftmost nonzero entry of a row.
Computation: `stats.c` (row process, exact 64-bit, heavy per-entry checks n ≤ 33, row-length checks n ≤ 39),
cross-checked by `indep.py` (2-D recurrence, Python integers, n ≤ 14) and `tent.c` (2-D recurrence, 128-bit, n ≤ 36
for N, L, s). All three agree on N, L, s wherever they overlap.

| # | Statement in the paper | Status |
|---|---|---|
| 1 | Conj. 7.3: bottom triangle has L−1 rows | Proved, Lean (part 1). Recomputed n ≤ 39: holds. |
| 2 | §7: "F_n ends with the long rectangle followed by the bottom triangle" (their data n ≤ 12) | **Proved, Lean** (`rectangle`) in the form: rows f..s alternate L, L−1, …, L and the triangle starts at s. "Long" is numerical only: (rows in rectangle)/N = 0.784 at n = 39, increasing slowly from 0.72 at n = 12. |
| 3 | §6.2/§7: "the length of the longest row is the width of the rectangle"; "the rectangle is the widest part" | **Proved, Lean** (same theorem). |
| 4 | §4.3 (Fig. 5, n = 9): in the rectangle "filled and unfilled dots alternate along its upper and lower boundaries" | True for n = 9 only as stated. In the rectangle, rows of length L have edge 1 (filled) and rows of length L−1 have edge 2 (unfilled) or 3 (filled). For n = 9 all 29 such rows have edge 2. For other n most have edge 3: first failure n = 6 (rows 7 and 9 of F_6 start with 3), n = 10: 39 of 52, n = 39: 36,646,649 of 36,658,226. Two programs agree (stats.c n ≤ 39; indep.py n ≤ 14). Observed for 10 ≤ n ≤ 39: exactly L−2 rows of the rectangle have edge 2, namely its first row and (checked on n = 10, 13, 17, 20, 23) its last L−3 rows of length L−1; this is what Conjecture T predicts. |
| 5 | §4.3: "the pattern becomes more regular on the right" of the rectangle; §9: runs of equal values in the difference table "look like triangles" towards the bottom | Made precise as Conjecture T (§4): computer-verified n = 7, 8, 10..36; fails n = 9. Not proved. Also observed (n ≤ 33): the left half of every row of F′_n has at most 2 maximal runs (length ≥ 2) of equal entries. |
| 6 | Example 6: after the top triangle "alternating terms slowly and weakly increase" | **Proved, Lean**: ℓ_{i+2} ≥ ℓ_i for all i ≤ s−2. |
| 7 | §6.3: number of rows (A390129); only an upper bound n + C(n,n/2) is proved | **Improved, Lean**: N < 3·4^⌈n/3⌉; human: (4^n/(2n))^(1/3) ≤ N < 1.651·4^(n/3)+2. Values n ≤ 39 in `stats.out`; they extend the paper's list (n ≤ 15) and agree with it. Exact formula: none found. N(n+3)/N(n) → 4 numerically. |
| 8 | §6.2: longest row (A390355), no bounds given | Lean: L ≥ 2^n/(N−1); human: 0.6·2^(n/3) < L < 2 + 1.52·√n·2^(n/3). Values n ≤ 39 agree with the paper's 18 terms. Whether L = O(2^(n/3)) is open (numerically L/2^(n/3) ≈ 1.4135). |
| 9 | Example 7: L = n+1 for n ≤ 7 | Recomputed: L = n+1 exactly for 1 ≤ n ≤ 7, L > n+1 for 8 ≤ n ≤ 39. |
| 10 | §3: T(n) (A389565), μ′₂ = 2T (their Prop. 3.1) | Recomputed n ≤ 33: identity holds; T(1..10) agree with the paper. No conjecture there. |
| 11 | §3/Fig. 3: shape of the distance distribution D_n | No claim in the paper. Observed: D_n(0) = 0 (their Cor. 4.5); max of D_n is at |i| = L−1 for n = 10 and 12 ≤ n ≤ 33; D_n is not unimodal on i > 0. |
| 12 | §8: rows "become flatter", last rows are two arithmetic progressions | The last L−1 rows are the paper's Lemma 7.1; Conjecture T extends the explicit description to 4L−10 rows. |
| 13 | §9: Prop. 9.2, Thm. 9.4 (proved in the paper); Remark: not strictly unimodal | Recomputed n ≤ 33: no violations. Thm. 9.4 is the "bell shape" of part 1 for F instead of firing counts. |
| 14 | Thm. 6.1 (proved in the paper) | Firing-count version re-proved in Lean (`U_mono`) because the row bound needs it. |

Companion paper arXiv:2611.25137v1: it states no conjecture and no explicit open question. One quantity is left
undetermined: h(a) = max{b : μ(a,b) = b+1}, for which they prove a+2 ≤ h(a) ≤ 2a+1 (Prop. 29).
`hbound.c` computes h(a) for a ≤ 1461 from their recurrence (Lemma 19, Thm. 21): the bounds hold, increments are in
{1, 2} (their Lemma 28), and **h(a) − a ≈ √a** (ratio (h(a)−a)/√a = 1.00, 0.99, 0.98, 0.97 at a = 100, 200, 600,
1461). So the upper bound 2a+1 appears far from sharp; h(a) = a + Θ(√a) is a natural conjecture. Single program,
not cross-checked, not proved.

## 2. Theorems and proofs

Notation from part 1: u_r(j) = ⌊F_n(j, r−j)/2⌋, u_{r+1}(j) = ⌊(u_r(j−1)+u_r(j))/2⌋, a_r = left end of the support
of u_r, W_r = r+2−2a_r = ℓ_{r+1} while W_r ≥ 2. Part 1 proved: ℓ_0 = 1, ℓ_1 = 2, steps ±1, ℓ_{N−1} = 2, and no
"down, down, up" (Lemma 8).

**Theorem A (shape).** [human + Lean `rectangle`] Let n ≥ 1, L = max ℓ, f and s the first and last i with
ℓ_i = L. Then (a) ℓ_{i+2} ≥ ℓ_i for i+2 ≤ s; (b) ℓ_{f+2k} = L and ℓ_{f+2k+1} = L−1 for all such indices ≤ s;
(c) ℓ_{i+1} = ℓ_i − 1 for s ≤ i < N−1; (d) N = s + L − 1.

*Proof.* If two consecutive steps i, i+1 go down, then by Lemma 8 and induction every later step goes down, so
ℓ_j = ℓ_i − (j−i) for all j ≥ i. (a) If ℓ_{i+2} < ℓ_i with i+2 ≤ s, steps i, i+1 are both down, so
ℓ_s = ℓ_i − (s−i) < ℓ_i ≤ L, a contradiction. (b) ℓ_f = L; by (a) ℓ_{f+2k+2} ≥ ℓ_{f+2k} = L, so equality; and a
step from a row of length L cannot go up. (c) Step s is down (L is the maximum); step s+1 is down (else
ℓ_{s+2} = L contradicts the choice of s); then all later steps are down. (d) ℓ_{N−1} = 2 = L − (N−1−s). ∎

**Theorem B (rows from a diagonal entry).** [human + Lean `numRows_le`] For n ≥ 1 and x ≥ 1: N ≤ 2x + F_n(x,x).

*Proof.* This is the paper's proof of Prop. 6.5 started from an arbitrary diagonal entry. F_n(x,x) is even, and by
the paper's Prop. 6.4, F_n(x+1,x+1) ≤ F_n(x,x) − 2 whenever F_n(x,x) > 0. So F_n(x+d, x+d) = 0 for d = F_n(x,x)/2.
A nonzero row is positive on a symmetric interval, so row 2(x+d) is zero, and N ≤ 2x + 2d. ∎
(In Lean, Prop. 6.4 is derived from `U_mono`: u_r(j) < u_r(j+1) in the left half unless both are 0, which is
Thm. 6.1 of the paper for firing counts.)

**Theorem C (Pascal majorant).** [human + Lean `F_le_binom`] F_n(x,y)·2^(x+y) ≤ 2^n·C(x+y, x).
*Proof.* Induction on x+y: ⌊A/2⌋ + ⌊B/2⌋ ≤ (A+B)/2 and Pascal's rule. ∎

**Lemma D.** [human + Lean `centralBinom_sq`] C(2x,x)²(3x+1) ≤ 16^x.
*Proof.* Induction with (x+1)C(2x+2,x+1) = 2(2x+1)C(2x,x) and 4(2x+1)²(3x+4) + 4x = 16(x+1)²(3x+1). ∎

**Theorem E.** [human + Lean `numRows_sq`, `numRows_lt`] For n ≥ 1, x ≥ 1: (N − 2x)²(3x+1) ≤ 4^n (truncated
subtraction), i.e. N ≤ 2x + 2^n/√(3x+1). Consequently N < 3·4^k whenever n ≤ 3k.
*Proof.* B, C (with y = x) and D. For the last claim take x = 4^k: if N ≥ 3·4^k then
16^k(3·4^k+1) ≤ 4^n ≤ 64^k, which is false. ∎

**Corollary E′.** [human only] N < 6·48^(−1/3)·4^(n/3) + 2 < 1.651·4^(n/3) + 2.
*Proof.* Put x₀ = 4^(n/3)/48^(1/3), so 2^n = 4√3·x₀^(3/2), and x = ⌈x₀⌉ ≥ 1. By E,
N < 2(x₀+1) + 2^n/√(3x₀) = 6x₀ + 2. ∎ (Checked against the data for n ≤ 39; the optimal-x bound is 1.185·N there.)

**Theorem F (chip count).** [human + Lean `chips_le`] For n ≥ 1: 2^n ≤ (N−1)·L.
*Proof.* Let S_r = Σ_j u_r(j), S_0 = 2^(n−1). Row r+1 of F_n has entries p_j = u_r(j−1)+u_r(j), so
2S_r − 2S_{r+1} = Σ_j (p_j − 2⌊p_j/2⌋) ≤ #{j : p_j ≠ 0} = ℓ_{r+1} ≤ L. The row process dies at r = N−1
(S_{N−1} = 0), so 2^n = 2S_0 ≤ (N−1)L. (Equivalently: the 2^n chips end on distinct vertices of rows 1..N−1.) ∎

**Corollary F′.** [human only] L ≥ 2^n/(N−1) > 0.6·2^(n/3) (E′ for n ≥ 9; table for n ≤ 8).

**Theorem G (row lengths, upper bound).** [human only; uses Hoeffding's inequality]
ℓ_{r+1} ≤ 2 + √(2 ln2·(n−1)·r) for every row. Hence L ≤ 2 + √(2 ln2 (n−1)(N−2)) < 2 + 1.52·√n·2^(n/3), and
N ≥ (4^n/(2n))^(1/3).
*Proof.* By C, 1 ≤ u_r(a_r) ≤ 2^(n−1)·C(r,a_r)/2^r, and by Hoeffding C(r,a)/2^r ≤ P(Bin(r,½) ≤ a) ≤
exp(−(r−2a)²/(2r)) for a ≤ r/2. So (r−2a_r)² ≤ 2r(n−1)ln2 and ℓ_{r+1} = r−2a_r+2. The largest row index is N−1,
so r ≤ N−2; with E′, N−2 < 1.651·4^(n/3). For the last claim, F gives 2^n < N(2 + √(1.3863·n·N)); if
N < M := (4^n/(2n))^(1/3) the right side is < 2M + 0.8326·2^n ≤ 2^n for n ≥ 7 (2M ≤ 0.167·2^n there); n ≤ 6 from
the table. ∎
Checked numerically: every row for n ∈ {10, 13, 17, 20, 23}; L and N for n ≤ 39 (`verify_bounds.py`).

**Consequence.** lim N^(1/n) = 4^(1/3), lim L^(1/n) = 2^(1/3). (Upper bound for N and lower bound for L rest on
Lean theorems plus E′; the other two directions rest on the human-only Theorem G.)

## 3. Lean (kernel-checked)

`lean/ChipFire2.lean` (604 lines) is new; it imports part 1 (`../lean/ChipFireCore.lean`, `ChipFireModel.lean`,
`ChipFire.lean`), which `lean/check.sh` rebuilds first. Definitions `F`, `rowLen`, `NumRows`, `Longest` are those of part 1.

```lean
theorem rectangle (n N L : ℕ) (hn : 1 ≤ n) (hN : NumRows n N) (hL : Longest n L) :
    ∃ f s, f ≤ s ∧ s < N ∧ (∀ i, i < f → rowLen n i < L) ∧
      (∀ k, f + 2 * k ≤ s → rowLen n (f + 2 * k) = L) ∧
      (∀ k, f + 2 * k + 1 ≤ s → rowLen n (f + 2 * k + 1) + 1 = L) ∧
      (∀ i, s ≤ i → i + 1 < N → rowLen n (i + 1) + 1 = rowLen n i) ∧
      (∀ i, i + 2 ≤ s → rowLen n i ≤ rowLen n (i + 2)) ∧ s + L = N + 1
theorem numRows_le (n N x : ℕ) (hn : 1 ≤ n) (hx : 1 ≤ x) (hN : NumRows n N) : N ≤ 2 * x + F n x x
theorem F_le_binom (n : ℕ) : ∀ s x y : ℕ, x + y = s → F n x y * 2 ^ s ≤ 2 ^ n * s.choose x
theorem centralBinom_sq (x : ℕ) : (Nat.centralBinom x) ^ 2 * (3 * x + 1) ≤ 16 ^ x
theorem numRows_sq (n N x : ℕ) (hn : 1 ≤ n) (hx : 1 ≤ x) (hN : NumRows n N) :
    (N - 2 * x) ^ 2 * (3 * x + 1) ≤ 4 ^ n
theorem numRows_lt (n N k : ℕ) (hn : 1 ≤ n) (hk : n ≤ 3 * k) (hN : NumRows n N) : N < 3 * 4 ^ k
theorem chips_le (n N L : ℕ) (hn : 1 ≤ n) (hN : NumRows n N) (hL : Longest n L) : 2 ^ n ≤ (N - 1) * L
```

`#print axioms` (from `lean/check.sh`, full rebuild; output in `lean/check.out`):

```
'ChipFire.rectangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChipFire.numRows_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChipFire.F_le_binom' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChipFire.numRows_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChipFire.numRows_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChipFire.chips_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by`, `extern`, `unsafe`, `opaque` (script greps).

Faithfulness notes.
- Same caveat as part 1: `F` is the recurrence, not the chip-firing game; that they agree is the paper's own remark.
- In `rectangle`, f is the first longest row only in the sense "rows before f are shorter and row f has length L";
  s is the last longest row because every later row is strictly shorter. `N - 2 * x` and `N - 1` are truncated
  natural-number subtractions (harmless: the inequalities are trivial when they truncate, and N ≥ 2).
- The hypotheses are satisfiable: part 1's `conjecture_7_3_nonvacuous` gives N and L for every n ≥ 1.
- Checked with `lake env lean` (elaborator + kernel). No separate `leanchecker` replay.
- E′, F′, G and the limit statement are **not** in Lean.

## 4. Conjecture T (explicit end of the rectangle). Computer evidence only

Define the *tent* T_m of frame L (m = 1..4), written as its left half (the row is symmetric):

- L = 2h+1 odd (length L): 1, then 2mk − m + 2 for 1 ≤ k < h, centre 2mh − 2m + 2.
- L = 2h even: T_1 (length L): 2k+1, 0 ≤ k < h. T_3 (length L): 1, then 6k−1 for 1 ≤ k ≤ h−2, then 6(h−1)−2.
  T_2 (length L−1): 4k+2 for 0 ≤ k ≤ h−2, centre 4(h−1). T_4 (length L−1): 3, then 8k+2 for 1 ≤ k ≤ h−2,
  centre 8(h−1)−2.

T_1 is the paper's minimal row R(L−1). Away from the edge and the centre, T_m has constant slope 2m.

**Conjecture T.** For n ≥ 10, row s − (m−1)(L−3) of F_n is the tent T_m of frame L, for m = 1, 2, 3, 4
(s = last longest row). Equivalently (given the forward lemma below) row s − 3(L−3) is T_4.

**Forward lemma** [computer-checked for every frame 8 ≤ L ≤ 400 by `tentfwd.py`; not proved]: starting from T_m
(m = 2, 3, 4), the firing rule gives rows of lengths in {L−1, L} and after exactly L−3 rows the row is T_{m−1}.
In between, a front crosses the row (from the centre outwards for 4→3 and 2→1, from the edge inwards for 3→2),
lowering the slope by 2; these are the triangles of equal values the paper sees in the difference table.

Evidence for Conjecture T: `tent.c` (independent 2-D implementation) finds each of T_1..T_4 exactly once among the
rows of maximal length for its type, at exactly the predicted row, for n = 7, 8 and every 10 ≤ n ≤ 36
(`tent.out`). It fails for n = 9 (T_4 does not occur; T_1..T_3 do) and is not meaningful for n ≤ 6 (L < 8).
The pattern does not continue to m = 5: the rows at s − 4(L−3) for n = 10..13 are close to slope-10 tents but
differ near the edge, and not in a uniform way.

Why it is not proved: the predecessor of a row is not unique, so the tents cannot be obtained by stepping
backwards from R(L−1) with a counting argument as in the paper's Prop. 7.2. A proof would need a backward
propagation argument like Lemma 4 of part 1 for each front. Not attempted.

## 5. What failed or was not done

- No formula for N (A390129) or L (A390355) was found; only bounds and growth rates.
- The lower bound for N and the upper bound for L carry a factor n^(1/3) resp. √n that the data do not show. Removing
  it needs L = O(2^(n/3)), which I could not prove.
- Convergence of N/4^(n/3) and L/2^(n/3) is not proved. Data: 1.39316 and 1.41345 at n = 39, still drifting down in
  the 4th–5th digit.
- Theorem G and Corollaries E′, F′ are not formalized.
- Conjecture T and the forward tent lemma are computational only.
- Companion paper: only the h(a) computation; nothing proved.
- First attempt at the chip-count sum in Lean rewrote the wrong side of an inequality; fixed by stating the split
  sum explicitly. No mathematical dead ends in the Lean part.
- `stats.c` for n = 40 finished after the rest of this report was written: N = 148409256, L = 14588, all row-length checks pass, all proved bounds hold, N/4^(n/3) = 1.39314, L/2^(n/3) = 1.41339. `stats.out` holds n = 1..40; statements above that say "n ≤ 39" also hold at n = 40 (edge-2 count = L−2 = 14586).

## 6. Re-run

```
cd extension                       # this folder; set FC first (see the top-level README)
lean/check.sh                      # Lean rebuild of part 1 + ChipFire2, with axioms (about 1 minute, 1 core, ~7 GB)
gcc -O3 -march=native -o stats stats.c -lm && ./run.sh      # n = 1..40, 4 processes, < 1 GB each; hours for n ≥ 39
gcc -O3 -march=native -o tent tent.c && for n in $(seq 1 36); do nice ./tent $n; done   # Conjecture T
python3 tentfwd.py 400             # forward tent lemma, frames 8..400 (about a minute)
python3 indep.py 12                # independent statistics for one n (Python, n ≤ 14 is quick)
python3 verify_bounds.py stats.out # proved bounds against the data
gcc -O3 -o hbound hbound.c && ./hbound 1500 > hbound.out    # companion paper, h(a)
python3 show.py 13 380 545 4       # first differences of rows 380..544 (step 4) of F_13: the fronts
```

Files: `stats.out` (one line per n), `tent.out`, `hbound.out`, `lean/check.out`.
