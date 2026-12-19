# Chip-firing on N²: Conjecture 7.3 of Inagaki–Khovanova–Luo is true for every n ≥ 1

Source: R. Inagaki, T. Khovanova, A. Luo, "Chip-firing on the lattice of nonnegative integer points",
arXiv:2601.09125v2, Conjecture 7.3:

> "The number of rows in the bottom triangle of F_n equals the length of the longest row of F_n minus 1."

**Status: proved for all n ≥ 1, and the whole proof is checked by Lean 4 (Mathlib), axioms
`[propext, Classical.choice, Quot.sound]`.** A complete human proof is written out below. Nothing is left open.
(The paper's Section 7 assumes n ≥ 1. For n = 0 the statement is false: F_0 is the single row (1), so the bottom
triangle has 1 row and the longest row has length 1.)

Literature check (2026-12-18: arXiv, zbMATH, Zenodo, Semantic Scholar citing papers, OEIS, AI-proof trackers on GitHub): no
proof found. The authors' follow-up arXiv:2611.25137 does not address it; Google DeepMind's formal-papers-2026 formalises the
statement and checks n ≤ 9 only. No search proves novelty.

## 1. Definitions (from the paper)

- 2^n chips start at the origin of N². A vertex holding M chips fires ⌊M/2⌋ times, each firing sending one chip to
  (x+1, y) and one to (x, y+1). F_n(x, y) is the number of chips at (x, y) just before its row fires. Hence
  F_n(0,0) = 2^n and **F_n(x, y) = ⌊F_n(x−1, y)/2⌋ + ⌊F_n(x, y−1)/2⌋** (terms outside N² are 0). This recurrence is
  what the paper's Lemma 2.3 proof uses, and it is the definition used here and in Lean.
- Row i is {x + y = i}. Its *length* ℓ_i is its number of nonzero entries (paper §6.2).
- The *bottom triangle* is "the largest set of rows at the bottom of F_n such that each next row has one fewer entry
  than the previous one" (paper §7). With N nonzero rows (rows 0..N−1), it has J rows where J is the largest number
  such that ℓ_{i+1} = ℓ_i − 1 for all N−J ≤ i < N−1.
- L is the largest ℓ_i. **Conjecture 7.3: J = L − 1.**

## 2. The proof (human; every step is also in Lean, see §3)

Throughout n ≥ 1. Sequences are functions Z → Z with finite support.

**Row process.** Let u_r(j) = ⌊F_n(j, r−j)/2⌋ be the number of firings of the j-th vertex of row r (0 ≤ j ≤ r, and
0 otherwise). Then F_n(x, r+1−x) = u_r(x−1) + u_r(x), so

  u_0 = (2^{n−1} at position 0),  u_{r+1} = step(u_r),  where **step(v)(j) = ⌊(v(j−1) + v(j))/2⌋**.

Write D¹v(i) = v(i+1) − v(i) and D²v(i) = v(i+1) − 2v(i) + v(i−1) = D¹v(i) − D¹v(i−1).

**Definition (bell shape).** v is *bell-shaped* if there are no i < j < k with D²v(i) < 0 < D²v(j) and D²v(k) < 0
(the second differences never go negative, positive, negative).

**Lemma 1 (local).** For integers a, b, c, d put Δ = ⌊(c+d)/2⌋ − 2⌊(b+c)/2⌋ + ⌊(a+b)/2⌋.
(i) If a − 2b + c ≥ 0 and b − 2c + d ≥ 0 then Δ ≥ 0. (ii) If both are ≤ 0 then Δ ≤ 0.

*Proof.* (i) Adding the hypotheses gives (a+b) + (c+d) ≥ 2(b+c). Put X = a+b, Y = c+d, Z = b+c. Then
⌊X/2⌋ + ⌊Y/2⌋ ≥ (X+Y−2)/2 ≥ Z − 1. If Z is odd, 2⌊Z/2⌋ = Z − 1 and we are done. If Z is even we need
⌊X/2⌋ + ⌊Y/2⌋ ≥ Z, which can only fail if X, Y are both odd and X + Y = 2Z. Then both hypotheses are equalities,
so a, b, c, d is an arithmetic progression with difference δ; X = 2b − δ odd forces δ odd, and then Z = 2b + δ is odd,
a contradiction. (ii) is symmetric: ⌊X/2⌋ + ⌊Y/2⌋ ≤ (X+Y)/2 ≤ Z; if Z is even we are done; if Z is odd, failure needs
X, Y even and X + Y = 2Z, again an arithmetic progression with δ even, so Z is even, a contradiction. ∎

**Lemma 2 (bell shape is preserved).** If v is bell-shaped then step(v) is bell-shaped.

*Proof.* With w = step(v), D²w(i) is the Δ of Lemma 1 for (a,b,c,d) = (v(i−2), v(i−1), v(i), v(i+1)), and the two
hypotheses there are D²v(i−1) and D²v(i). So D²w(i) < 0 implies D²v(i') < 0 for some i' ∈ {i−1, i}, and D²w(j) > 0
implies D²v(j') > 0 for some j' ∈ {j−1, j}. If w had i < j < k with signs −, +, −, choose i', j', k' accordingly.
Then i' ≤ i ≤ j−1 ≤ j', and i' = j' is impossible because D²v cannot be both negative and positive at the same
index; so i' < j', and likewise j' < k'. That contradicts bell shape of v. ∎

The one-point sequence u_0 is bell-shaped (its second differences are +, −, + at positions −1, 0, 1). So **every
u_r is bell-shaped**. Every u_r is also nonnegative and finitely supported.

**Lemma 3 (key consequence).** Let v be bell-shaped with v(j) = 0 for all large j. If D²v(i) < 0 then for every
k > i: D¹v(k) ≤ max(D¹v(i), 0).

*Proof.* Suppose D¹v(k) > D¹v(i) and D¹v(k) > 0. Since D¹ increased somewhere on (i, k], some j ∈ (i, k] has
D²v(j) > 0. Since D¹v is eventually 0 < D¹v(k), it decreases somewhere after k: some l > k has D²v(l) < 0. Then
i < j < l carry signs −, +, −. ∎

**Definition (pattern B_k at a).** v is zero left of a, v(a+i) = i+1 for 0 ≤ i < k, and v(a+k) ≥ k+2. In words:
the row starts 1, 2, …, k and then jumps by at least 2.

**Lemma 4 (backward propagation).** Let v be bell-shaped, nonnegative, finitely supported, and k ≥ 2. If step(v)
has pattern B_k at b, then v has pattern B_{k+1} at b−1.

*Proof.* Let w = step(v); so w(j) = 0 for j < b, w(b) = 1, w(b+1) = 2, w(b+i) = i+1 for i < k, w(b+k) ≥ k+2.

*v vanishes left of b−1.* If v(p) ≥ 1 with p ≤ b−2, then w(p) = w(p+1) = 0 force v(p) = 1, v(p−1) = v(p+1) = 0. So
D²v(p) = −2 < 0 and D¹v(p) = −1; by Lemma 3 all later first differences are ≤ 0, so v ≤ v(p+1) = 0 from p+1 on,
giving w(b) = 0, a contradiction.

Since w(b−1) = ⌊v(b−1)/2⌋ = 0, v(b−1) ∈ {0, 1}.

*Case v(b−1) = 0.* Then w(b) = ⌊v(b)/2⌋ = 1 gives v(b) ∈ {2,3}, and w(b+1) = 2 gives v(b) + v(b+1) ≤ 5, so
v(b+1) ≤ 3. Hence D²v(b) = v(b+1) − 2v(b) < 0 and D¹v(b) ≤ 1. By Lemma 3, D¹v ≤ 1 after b, so v(b+1+m) ≤ 3 + m.
Then w(b+k) = ⌊(v(b+k−1) + v(b+k))/2⌋ ≤ ⌊((k+1) + (k+2))/2⌋ = k+1 < k+2 (this uses k ≥ 2). Contradiction.

*Case v(b−1) = 1.* Put a = b−1. We show v(a+i) = i+1 for 0 ≤ i ≤ k by induction. For i = 0 it holds. Given it
up to i ≤ k−1: w(b+i) = ⌊((i+1) + v(a+i+1))/2⌋ = i+1 gives v(a+i+1) ∈ {i+1, i+2}. If v(a+i+1) = i+1, then
D²v(a+i) = (i+1) − 2(i+1) + i = −1 < 0 (for i = 0 the left neighbour is v(a−1) = 0) and D¹v(a+i) = 0; by Lemma 3,
v ≤ i+1 from a+i+1 on, so w(b+k) ≤ i+1 ≤ k < k+2. Contradiction; hence v(a+i+1) = i+2. Finally
w(b+k) = ⌊((k+1) + v(a+k+1))/2⌋ ≥ k+2 gives v(a+k+1) ≥ k+3. So v has pattern B_{k+1} at a. ∎

**Corollary 5.** No u_r has a pattern B_k with k ≥ 2.

*Proof.* Otherwise, by Lemma 4 applied r times, u_0 has pattern B_{k+r}, which needs two nonzero entries (1 and
2 at consecutive positions), but u_0 has one. ∎

**Lemma 6 (shape of the rows).** Define a_0 = 0 and a_{r+1} = a_r if u_r(a_r) ≥ 2, else a_r + 1. Then u_r is
symmetric (u_r(j) = u_r(r−j)), and u_r(j) > 0 exactly for a_r ≤ j ≤ r − a_r.

*Proof.* Symmetry is immediate by induction. For the support: if u_r > 0 exactly on [a, b] with b = r − a ≥ a, then
step(u_r)(j) ≥ 1 for a+1 ≤ j ≤ b (both summands are ≥ 1), step(u_r)(a) = ⌊u_r(a)/2⌋, step(u_r)(b+1) = ⌊u_r(b)/2⌋ with
u_r(b) = u_r(a), and it is 0 elsewhere. So the support of u_{r+1} is [a, b+1] if u_r(a) ≥ 2 and [a+1, b] otherwise.
If the interval is empty it stays empty. ∎

Put **W_r = r + 2 − 2a_r**. By Lemma 6: W_0 = 2; W_{r+1} = W_r + 1 if u_r(a_r) ≥ 2 and W_r − 1 otherwise; u_r ≠ 0
iff W_r ≥ 2; and since F_n(x, r+1−x) = u_r(x−1) + u_r(x), **row r+1 of F_n has ℓ_{r+1} = W_r nonzero entries if
W_r ≥ 2 and none otherwise**. (ℓ_0 = 1.)

**Lemma 7 (termination).** Some u_r is zero.

*Proof.* Let S_r = Σ_j u_r(j). Since 2⌊t/2⌋ ≤ t, S_{r+1} ≤ S_r. If u_r(a_r) = 1 the term j = a_r is ⌊(0+1)/2⌋ = 0,
so S_{r+1} < S_r. If u_r(a_r) = e ≥ 2 then a_{r+1} = a_r and u_{r+1}(a_r) = ⌊e/2⌋ < e. So from any nonzero row one
reaches, without increasing S, a nonzero row with edge value 1, and then S strictly drops. S ≥ 0, so this ends. ∎

Let R be the first index with W_R ≤ 1. Then W_r ≥ 2 for r < R, W_R = 1, W_{R−1} = 2, and W_r ≤ 1 for r ≥ R. So F_n
has exactly N = R + 1 nonzero rows, and the last one has length ℓ_R = W_{R−1} = 2.

**Lemma 8 (no down-down-up).** There is no r with W_{r+1} = W_r − 1, W_{r+2} = W_r − 2, W_{r+3} = W_r − 1 and
W_{r+2} ≥ 2.

*Proof.* Let a = a_r, v = u_r. The first step down gives v(a) = 1 and a_{r+1} = a+1. The second gives
u_{r+1}(a+1) = ⌊(1 + v(a+1))/2⌋ = 1, so v(a+1) ∈ {1, 2}, and a_{r+2} = a+2. The step up gives
u_{r+2}(a+2) = ⌊(1 + ⌊(v(a+1) + v(a+2))/2⌋)/2⌋ ≥ 2, so v(a+1) + v(a+2) ≥ 6.
If v(a+1) = 2 then v(a+2) ≥ 4 and v has pattern B_2 at a, contradicting Corollary 5.
If v(a+1) = 1 then v(a+2) ≥ 5; D²v(a) = 1 − 2 + 0 < 0 and D¹v(a) = 0, so Lemma 3 gives D¹v(a+1) ≤ 0, but
D¹v(a+1) ≥ 4. ∎

**Theorem (Conjecture 7.3).** For n ≥ 1, J = L − 1.

*Proof.* The lengths satisfy: ℓ_0 = 1, ℓ_1 = 2, ℓ_{i+1} = ℓ_i ± 1 for i + 1 < N, ℓ_{N−1} = 2, and by Lemma 8 there
is no i with i+3 < N and (ℓ_i, ℓ_{i+1}, ℓ_{i+2}, ℓ_{i+3}) = (m, m−1, m−2, m−1) (for i = 0 this is excluded by
ℓ_1 = ℓ_0 + 1). Let s be the last index with ℓ_s = L. We claim ℓ decreases by 1 at every step from s to N−1.
Step s: ℓ_{s+1} = L + 1 is impossible, so ℓ_{s+1} = L − 1. Suppose the steps s, …, s+d−1 are down (d ≥ 1) and
step s+d is up. If d = 1 then ℓ_{s+2} = L, contradicting the choice of s. If d ≥ 2 then steps s+d−2, s+d−1, s+d
are down, down, up, contradicting Lemma 8. So ℓ_{s+d} = L − d for s + d ≤ N − 1; at the end 2 = L − (N−1−s).
The last N − s rows therefore form a decreasing run; it cannot be extended upward because ℓ_{s−1} ≤ L = ℓ_s
(s ≥ 1 since L ≥ 2). So J = N − s = L − 1. ∎

**Remark (what the proof does and does not use).** The paper's Theorem 6.1, Lemma 7.1 and Prop. 7.2 are not
needed. The conjecture is *not* a consequence of the local row conditions (symmetric, increasing by ≥ 2 up to the
middle, even centre), nor of bell shape of a single row: the row (2,4,8,10,10,8,4,2) satisfies all of them, and
under the firing rule it is followed by rows of lengths 9, 8, 7, 8, 7, 6, … (down-down-up; checked by direct
computation). Its firing counts (1,2,4,5,5,4,2,1) have pattern B_2. What excludes it is Lemma 4 applied all the way
back: every ancestor would have to be a longer staircase B_3, B_4, …, and the single starting pile is not one.
The proof never uses that the starting pile is a power of two: the row process, Lemmas 1–8 and the final argument
work for any starting pile. In Lean the 1-D results are stated for an arbitrary starting value c ≥ 1 of the
firing-count process; the 2-D bridge and the final theorem are only written for 2^n chips.

## 3. Lean (kernel-checked)

Files in `lean/` (Lean v4.33.1 and Mathlib; 1120 lines in all):

| file | content |
|---|---|
| `ChipFireCore.lean` | `step`, `D2`, `Bell`, `IsB`; `local_pos`, `local_neg` (Lemma 1), `bell_step` (Lemma 2), `bell_key` (Lemma 3), `isB_back` (Lemma 4), `no_isB` (Corollary 5) |
| `ChipFireModel.lean` | `U`, `edge`, `W`, `S`; `U_symm`, `U_shape` (Lemma 6), `terminates` (Lemma 7), `no_DDU` (Lemma 8) |
| `ChipFire.lean` | `F`, `rowLen`, `NumRows`, `Longest`, `Decr`, `BottomTriangle`; bridge `F_half`, `F_eq`, `rowLen_succ`; `combi`; `conjecture_7_3`, `conjecture_7_3_nonvacuous` |
| `Sanity.lean` | `#eval` of F_4 (equals the paper's Figure 4) and of the row lengths for n = 4, 5; tests, not proofs |

Final statements, verbatim:

```lean
def F (n : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 2 ^ n
  | x + 1, 0 => F n x 0 / 2
  | 0, y + 1 => F n 0 y / 2
  | x + 1, y + 1 => F n x (y + 1) / 2 + F n (x + 1) y / 2
def rowLen (n i : ℕ) : ℕ := ((Finset.range (i + 1)).filter (fun x => F n x (i - x) ≠ 0)).card
def NumRows (n N : ℕ) : Prop := ∀ i, rowLen n i ≠ 0 ↔ i < N
def Longest (n L : ℕ) : Prop := (∀ i, rowLen n i ≤ L) ∧ ∃ i, rowLen n i = L
def Decr (n N J : ℕ) : Prop := ∀ i, N - J ≤ i → i + 1 < N → rowLen n (i + 1) + 1 = rowLen n i
def BottomTriangle (n N J : ℕ) : Prop := J ≤ N ∧ Decr n N J ∧ ∀ J', J < J' → J' ≤ N → ¬ Decr n N J'

theorem conjecture_7_3 (n N L J : ℕ) (hn : 1 ≤ n) (hN : NumRows n N) (hL : Longest n L)
    (hJ : BottomTriangle n N J) : J = L - 1
theorem conjecture_7_3_nonvacuous (n : ℕ) (hn : 1 ≤ n) :
    ∃ N L J, NumRows n N ∧ Longest n L ∧ BottomTriangle n N J
```

`#print axioms` output (from `lean/check.sh`, which deletes the oleans and rebuilds everything):

```
'ChipFire.bell_step' depends on axioms: [propext, Quot.sound]
'ChipFire.isB_back' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChipFire.no_isB' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChipFire.no_DDU' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChipFire.terminates' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChipFire.conjecture_7_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChipFire.conjecture_7_3_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by`, `extern`, `unsafe` or `opaque` (the script greps).
No `decide`-style finite case checks are used; the proof is uniform in n.

**What the Lean theorem does and does not cover (faithfulness).**
- `F` is the recurrence F_n(x,y) = ⌊F_n(x−1,y)/2⌋ + ⌊F_n(x,y−1)/2⌋ with F_n(0,0) = 2^n. That this recurrence equals
  the paper's process definition ("chips at (x,y) before its row fires") is the paper's own observation (proof of
  Lemma 2.3) and is **not formalized**; the chip-firing game itself is not modelled in Lean.
- "Bottom triangle" is formalized as the maximal J such that the last J nonzero rows lose one entry per row. A single
  last row counts as J = 1, matching the paper (R(1) is the last row of the triangle).
- `conjecture_7_3` is stated with truncated subtraction `L - 1`; L ≥ 2 holds whenever the hypotheses do (the proof
  establishes J + 1 = L).
- The check was done with `lake env lean` (elaborator plus kernel). No separate `leanchecker`/`lean4checker` replay
  was run.

## 4. Computation (computer-checked outside Lean; evidence only, not used by the proof)

`code/check.c` (exact 128-bit integers) runs the row process for a given n and checks, for every row: bell shape, no
pattern B_k (k ≥ 2), interval support, symmetry; and for the length sequence: steps ±1, no down-down-up, and
Conjecture 7.3. Output for n = 1..33 is in `code/check.out`: all checks pass, and the row counts agree with OEIS A390129
as listed in the paper (n ≤ 15) and with an earlier independent computation (n ≤ 33; not included here), which had verified the conjecture
itself for n ≤ 38.

`code/lemmas.py`: Lemma 1 for all (a,b,c,d) ∈ [−12,12]⁴ (0 violations); Lemma 2 exhaustively for the 10,914 bell-shaped
sequences of length ≤ 6 with values ≤ 7, and Lemmas 2 and 4 on 3,333,585 random bell-shaped sequences (0 violations;
164,430 of them had step(v) of type B_k).

## 5. How it was found; what failed

- Reformulating the conjecture as "the length sequence never goes down, down, up" (true for all n ≤ 33) and then, in
  firing counts, as "no row starts 1, 2, ≥ 4".
- First idea that failed: deriving this from the paper's row conditions (Theorem 6.1, symmetry, parity). It cannot
  work; see the explicit row in the Remark of §2. Bell shape of a single row is not enough either (same example);
  the backward induction of Lemma 4 is needed.
- Looking at the rows of F_9 suggested that first differences are unimodal. That is bell shape; it turned out to be
  preserved by floor-averaging for arbitrary integer sequences (Lemma 2), which made the backward induction
  (Lemma 4) close.
- One attempted kernel-checked sanity example (the list of row lengths of F_4 by `simp`/`decide`) did not go through
  because `F` is defined by well-founded recursion; it was dropped and replaced by `#eval` tests plus two small
  `simp [F]` examples. This does not affect the theorem.

## 6. Re-run

```
# from the repository root; set FC first (see README)
lean/check.sh                                   # full Lean rebuild + axioms (about 1 minute, 1 core)
gcc -O2 -o check code/check.c && for n in $(seq 1 33); do nice ./check $n; done   # a few minutes, 1 core, small memory
nice python3 code/lemmas.py                     # about 2 minutes
python3 code/rows.py 9                          # print the rows of F_9 (left halves)
```
