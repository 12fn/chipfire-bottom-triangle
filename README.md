# The bottom triangle of the intermediate firing configuration on N^2

## BLUF

R. Inagaki, T. Khovanova and A. Luo, "Chip-firing on the lattice of nonnegative integer points", arXiv:2601.09125v2
(2026), Conjecture 7.3, states that for 2^n chips started at the origin of the directed lattice N^2, the number of rows
in the bottom triangle of the intermediate firing configuration F_n equals the length of the longest row of F_n minus 1.
We prove this for every n >= 1, and the whole proof of that statement is kernel-checked in Lean 4 with Mathlib. The
paper also proves the same conclusion for any initial pile of M >= 2 chips (Theorem 1.3); that generalisation is proved
on paper and checked by computer for M <= 3000, but it is not formalised in Lean. An extension (`extension/`) adds Lean-checked results on the shape of F_n (the
"rectangle" followed by the bottom triangle) and the bounds N < 3·4^⌈n/3⌉ and 2^n <= (N-1)L, hand-proved growth rates
N^(1/n) -> 4^(1/3) and L^(1/n) -> 2^(1/3), and a "tent" conjecture supported by computation only. Status: preprint
draft, not peer reviewed; no human mathematician has checked the argument line by line.

## Main results

Notation (Inagaki-Khovanova-Luo). Start M chips at (0, 0) of N^2; a vertex with k chips fires floor(k/2) times, each
firing sending one chip to (x+1, y) and one to (x, y+1). F^(M)(x, y) is the number of chips that reach (x, y), so
F(0, 0) = M and F(x, y) = floor(F(x-1, y)/2) + floor(F(x, y-1)/2). F_n = F^(2^n). Row i is the antidiagonal x + y = i;
l_i is its number of nonzero entries, N the number of nonzero rows, L = max l_i. The bottom triangle is "the largest set
of rows at the bottom of F_n such that each next row has one fewer entry than the previous one".

**Theorem 1.2 (Conjecture 7.3 of IKL).** For every n >= 1, the number of rows in the bottom triangle of F_n equals
L - 1. (For n = 0 the statement fails trivially: F_0 is the single row (1). IKL's Section 7 assumes n >= 1.)

**Theorem 1.3.** Let M >= 2. Then (a) N is finite, l_0 = 1, l_1 = 2, l_{N-1} = 2 and l_{i+1} - l_i is +1 or -1;
(b) the lengths never go down, down, up; (c) if s is the last index with l_s = L, then l_i = L - (i - s) for
s <= i <= N - 1, and the bottom triangle consists of the L - 1 rows s, ..., N - 1.

The Lean statement (`lean/ChipFire.lean`, namespace `ChipFire`):

```lean
def F (n : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 2 ^ n
  | x + 1, 0 => F n x 0 / 2
  | 0, y + 1 => F n 0 y / 2
  | x + 1, y + 1 => F n x (y + 1) / 2 + F n (x + 1) y / 2
def rowLen (n i : ℕ) : ℕ :=
  ((Finset.range (i + 1)).filter (fun x => F n x (i - x) ≠ 0)).card
def NumRows (n N : ℕ) : Prop := ∀ i, rowLen n i ≠ 0 ↔ i < N
def Longest (n L : ℕ) : Prop := (∀ i, rowLen n i ≤ L) ∧ ∃ i, rowLen n i = L
def Decr (n N J : ℕ) : Prop :=
  ∀ i, N - J ≤ i → i + 1 < N → rowLen n (i + 1) + 1 = rowLen n i
def BottomTriangle (n N J : ℕ) : Prop :=
  J ≤ N ∧ Decr n N J ∧ ∀ J', J < J' → J' ≤ N → ¬ Decr n N J'

theorem conjecture_7_3 (n N L J : ℕ) (hn : 1 ≤ n) (hN : NumRows n N)
    (hL : Longest n L) (hJ : BottomTriangle n N J) : J = L - 1
theorem conjecture_7_3_nonvacuous (n : ℕ) (hn : 1 ≤ n) :
    ∃ N L J, NumRows n N ∧ Longest n L ∧ BottomTriangle n N J
```

Proof idea. The firing counts u_r(j) = floor(F(j, r-j)/2) of each row evolve by floor-averaging,
u_{r+1}(j) = floor((u_r(j-1) + u_r(j))/2). A "bell shape" condition (second differences never go -, +, -) is preserved
by floor-averaging for arbitrary integer sequences. A down-down-up in the row lengths would force a row of firing counts
to start 1, 2, >= 4; bell shape forces each earlier row to start with a longer staircase, back to row 0, which is a
single pile: contradiction.

## Verification status

| Claim | Proof | Lean 4 (kernel-checked) | Computer checks (evidence only) |
|---|---|---|---|
| Theorem 1.2 (Conjecture 7.3), every n >= 1 | paper, Sections 2-6 | yes: `conjecture_7_3`, `conjecture_7_3_nonvacuous`; uniform in n, no finite case checks | `code/check.c`, n <= 33; `code/indep_check.py`, n <= 24 |
| Theorem 1.3, any M >= 2 | paper, Sections 2-6 | no (the sequence results are formalised for every start value, but the bridge to the table F only for M = 2^n) | `code/extra_checks.py`: all three parts for 2 <= M <= 3000 |
| Bell shape preserved by floor-averaging; backward induction | paper, Proposition 3.3, Lemma 4.2 | yes: `bell_step`, `isB_back`, `no_isB` | `code/lemmas.py` (exhaustive small cases, 3.3 million random sequences) |
| Extension: shape theorem (`rectangle`: rows before the first longest row are shorter; rows f..s alternate L, L-1; then the bottom triangle; alternate lengths weakly increase; N = s + L - 1), every n >= 1 | `extension/REPORT.md`, Section 2 | yes: `rectangle` | `extension/stats.c`, n <= 40 |
| Extension: N < 3·4^⌈n/3⌉ and (N-2x)^2(3x+1) <= 4^n; 2^n <= (N-1)L, every n >= 1 | `extension/REPORT.md`, Section 2 | yes: `numRows_lt`, `numRows_sq`, `numRows_le`, `F_le_binom`, `chips_le` | `extension/verify_bounds.py` against data n <= 40 |
| Extension: growth rates N^(1/n) -> 4^(1/3), L^(1/n) -> 2^(1/3) (OEIS A390129, A390355) | human proof only (`extension/REPORT.md`, Section 2) | no | consistent with data n <= 40 |
| Extension: Conjecture T ("tents" describe the last 4L-10 rows) | none: a conjecture | no | computer only: `extension/tent.c` for n = 7, 8, 10..36 (false at n = 9); forward tent lemma by `extension/tentfwd.py` for frames 8..400 |
| F is the chip-firing process | IKL, Lemma 2.3 and Section 4.1 | no (the Lean `F` is the recurrence) | `code/extra_checks.py`: random-order game equals the recurrence for n <= 7 |

`#print axioms` reports `[propext, Classical.choice, Quot.sound]` for both main theorems (`bell_step`:
`[propext, Quot.sound]`). The sources contain no `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by`,
`extern`, `unsafe` or `opaque`. The files were checked by the Lean elaborator and kernel; no separate replay with an
external checker was run. The trusted base is the Lean kernel, Mathlib, and the faithfulness of the definitions above
to IKL's (paper, Section 7, "Faithfulness").

## Guide to this repository

| Path | Contents |
|---|---|
| `paper/` | `paper.tex`, `paper.pdf`: the preprint. Start here. |
| `lean/` | `ChipFireCore.lean` (floor-averaging, bell shape, backward induction, for arbitrary integer sequences), `ChipFireModel.lean` (the firing-count process, termination, no down-down-up), `ChipFire.lean` (the table F_n, row lengths, bottom triangle, main theorem), `Sanity.lean` (`#eval` tests against IKL's Figure 4), `check.sh` (clean rebuild). 1120 lines. |
| `code/` | `check.c` (exact 128-bit check of every invariant, n <= 33) and `check.out`; `indep_check.py` (independent computation of F_n from the recurrence, n <= 24) and `.out`; `extra_checks.py` (Theorem 1.3 for M <= 3000, the game itself for n <= 7, the example of Remark 6.1) and `.out`; `lemmas.py` and `lemmas.out`; `rows.py` (prints rows of F_n). |
| `extension/` | Further results: `lean/ChipFire2.lean` (604 lines; imports the main development) and `lean/check.sh`, `lean/check.out`; `REPORT.md` (statements, human proofs of the growth rates, Conjecture T, status of every observation in IKL); `stats.c` + `stats.out` (n <= 40), `tent.c` + `tent.out`, `tentfwd.py`, `verify_bounds.py`, `indep.py`, `show.py`, `hbound.c` + `hbound.out` (a computation for the authors' companion paper arXiv:2611.25137). |
| `proof.md` | The working write-up from which the paper was produced: the full human proof, the Lean file map, and notes on what failed. The paper is the definitive version. |

## How to verify

Requirements: Lean 4.33.1 with Mathlib for the formal proof; Python 3 (standard library) and a C compiler with
`__int128` (gcc or clang) for the computations.

### Lean

`lean/check.sh` compiles each file with `lean` inside an existing Mathlib project, without building anything there.
Set `FC` to a Lean 4.33.1 + Mathlib project directory in which `lake env` works (for example a fresh `lake new <name>
math` project pinned to `leanprover/lean4:v4.33.1`, after `lake exe cache get`); `elan` must be on `PATH` (the script
adds `$HOME/.elan/bin`).

```sh
export FC=/path/to/lean-4.33.1-mathlib-project
lean/check.sh
```

Expected: the forbidden-token scan prints nothing; seven `depends on axioms` lines, all
`[propext, Classical.choice, Quot.sound]` except `bell_step` (`[propext, Quot.sound]`); then the `#eval` output of
`Sanity.lean`, whose first list is the table of F_4 (`[[16], [8, 8], [4, 8, 4], [2, 6, 6, 2], [1, 4, 6, 4, 1], ...]`).
Measured: about 80 s wall clock on one core, peak memory about 6.7 GB (mostly loading Mathlib). Oleans go to
`lean/olean/` (ignored by git).

### Extension

```sh
extension/lean/check.sh                                     # part 1 + ChipFire2.lean: about 65 s, peak about 6.8 GB, 1 core
cd extension
python3 tentfwd.py 400                                      # "forward tent lemma, ... 0 failures" (about 10 s)
python3 verify_bounds.py stats.out                          # "violations: 0" (< 1 s)
gcc -O3 -o tent tent.c && for n in $(seq 1 36); do ./tent $n; done > tent.new    # identical to tent.out (about 10 min; n = 35, 36 dominate)
gcc -O3 -o stats stats.c -lm && for n in $(seq 1 32); do ./stats $n 1; done > stats.new   # identical to lines 1-32 of stats.out (about 35 s)
./run.sh                                                    # stats for n = 1..40 with 4 processes (< 1 GB each); hours for n >= 39
```

`extension/lean/check.sh` prints the axiom report of the main development and then six lines for `rectangle`,
`numRows_le`, `F_le_binom`, `numRows_sq`, `numRows_lt`, `chips_le`, all `[propext, Classical.choice, Quot.sound]`
(stored in `extension/lean/check.out`).

### Computations

Run from the repository root.

| Command | Checks | Expected | Time |
|---|---|---|---|
| `gcc -O2 -o check code/check.c && for n in $(seq 1 33); do ./check $n; done > check.out` | invariants and Conjecture 7.3, n <= 33 | identical to `code/check.out` (every line `conj7.3=holds`, all counters 0) | about 2 min |
| `python3 code/indep_check.py 24` | independent computation, n <= 24 | identical to `code/indep_check.out` | about 20 s |
| `python3 code/extra_checks.py 3000` | Theorem 1.3 for 2 <= M <= 3000; the game for n <= 7; Remark 6.1 | identical to `code/extra_checks.out` (`failures = 0`) | about 10 s |
| `python3 code/lemmas.py` | Lemma 3.2 on [-12,12]^4; Proposition 3.3 exhaustively for small sequences and on random sequences, and Lemma 4.2 | identical to `code/lemmas.out` (0 violations; fixed random seed) | about 1 min |
| `python3 code/rows.py 9` | prints the left halves of the rows of F_9 | - | < 1 s |

Memory use of all computations is small (under 1 GB).

## How to build the paper

```sh
tectonic paper/paper.tex
```

The paper uses the XeTeX engine (selected automatically by tectonic) and the DejaVu Sans Mono font for the Unicode
Lean listing; install that font (for example the `fonts-dejavu` package) if it is missing.

## Prior work and credit

**Prior-work audit (audited 19 December 2026).**

[Inagaki, Khovanova and Luo](https://arxiv.org/pdf/2601.09125v2#page=15) reported observations through n = 12 and proved properties of minimal rows and one-step length changes. [Formal Papers](https://github.com/google-deepmind/formal-papers-2026/blob/74af66e0efa81b88015ad1a417c9749fe05e2636/arxiv/2601.09125/Papers/arxiv_2601_09125/BottomTriangle.lean#L739-L754) ([5 and 7 December 2026](https://github.com/google-deepmind/formal-papers-2026/commits/main/arxiv/2601.09125)) stated the general proposition in Lean and proved it for 1 ≤ n ≤ 9. [A390129](https://oeis.org/A390129) and [A390355](https://oeis.org/A390355) give row counts through 37 and maximum lengths through 36 without determining intermediate shapes.

The audit found no earlier general proof of the bottom-triangle equality or the [extension](extension/) giving the alternating rectangle, N = s + L − 1, N < 3·4^⌈n/3⌉ and both root-growth limits. The auxiliary bound 2ⁿ ≤ (N−1)L follows directly by counting stable chips.

The conjecture, the definitions and the computations that motivated it are due to R. Inagaki, T. Khovanova and A. Luo
(arXiv:2601.09125v2); part (a) of Theorem 1.3 for M = 2^n is their Theorem 6.2 and the discussion after their
Proposition 7.2 (our proof of it is independent). The sequences of N and L are OEIS A390129 and A390355. We are not
aware of a previous proof of the conjecture. The authors' follow-up arXiv:2611.25137 does not address it, and a public
formalisation of the statement (Google DeepMind, formal-papers-2026) checks it for n <= 9 only.

## What remains open

- A Lean formalisation of Theorem 1.3 for general M (the sequence-level results are already stated for every start
  value; only the bridge to the table F is specific to M = 2^n).
- A formal link between the recurrence F and the chip-firing game (IKL, Lemma 2.3).
- Conjecture T (the tent description of the last 4L-10 rows) and the forward tent lemma; convergence of N/4^(n/3)
  and L/2^(n/3); formulas for N and L; a Lean formalisation of the growth-rate proofs (see `extension/REPORT.md`,
  Section 5).
- The other conjectures and questions of IKL are not addressed here; `extension/REPORT.md`, Section 1, lists the status
  of each of the paper's observations.

## AI-use disclosure

The proof, the programs and the Lean formalisation in this repository were produced by AI agents (Anthropic's Claude
models) under the direction of the author, Finnegan Norris. The paper was drafted by an AI agent. Verification rests on
the Lean kernel for Theorem 1.2, and on the independent programs in `code/` for the computational evidence and for
Theorem 1.3 with M <= 3000. No human mathematician has checked the argument line by line. The author takes
responsibility for the content.

## How to cite

```bibtex
@misc{Norris2026Chipfire,
  author       = {Finnegan Norris},
  title        = {The bottom triangle of the intermediate firing configuration on $\mathbb{N}^2$},
  year         = {2026},
  note         = {Preprint draft, not peer reviewed},
  howpublished = {\url{https://github.com/12fn/chipfire-bottom-triangle}}
}
```

See also `CITATION.cff`. Please also cite Inagaki, Khovanova and Luo for the problem and the conjecture.

## License

Code, data and Lean sources: Apache License 2.0 (`LICENSE`). Paper text (`paper/`): CC BY 4.0 (`LICENSE-paper`).
