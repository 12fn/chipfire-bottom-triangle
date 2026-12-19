import Mathlib
import ChipFireCore
import ChipFireModel

/-!
# Conjecture 7.3 of Inagaki–Khovanova–Luo, "Chip-firing on the lattice of nonnegative integer points"
(arXiv:2601.09125v2): *the number of rows in the bottom triangle of `F_n` equals the length of the longest
row of `F_n` minus 1.*

`F n x y` is the intermediate firing configuration: the total number of chips that ever reach the vertex `(x, y)`
when `2 ^ n` chips start at the origin and a vertex holding `M` chips sends `⌊M/2⌋` chips to each of `(x+1, y)` and
`(x, y+1)`. Row `i` is `x + y = i`; its length `rowLen n i` is its number of nonzero entries.
-/

namespace ChipFire

/-- The intermediate firing configuration `F_n` of the paper (Section 4):
`F_n(0,0) = 2^n` and `F_n(x,y) = ⌊F_n(x-1,y)/2⌋ + ⌊F_n(x,y-1)/2⌋`. -/
def F (n : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 2 ^ n
  | x + 1, 0 => F n x 0 / 2
  | 0, y + 1 => F n 0 y / 2
  | x + 1, y + 1 => F n x (y + 1) / 2 + F n (x + 1) y / 2
termination_by x y => x + y

theorem F_zero_zero (n : ℕ) : F n 0 0 = 2 ^ n := by rw [F]
theorem F_succ_zero (n x : ℕ) : F n (x + 1) 0 = F n x 0 / 2 := by rw [F]
theorem F_zero_succ (n y : ℕ) : F n 0 (y + 1) = F n 0 y / 2 := by rw [F]
theorem F_succ_succ (n x y : ℕ) : F n (x + 1) (y + 1) = F n x (y + 1) / 2 + F n (x + 1) y / 2 := by rw [F]

/-- Length of row `i` of `F_n`: the number of nonzero entries `F_n(x, i - x)`, `0 ≤ x ≤ i`. -/
def rowLen (n i : ℕ) : ℕ := ((Finset.range (i + 1)).filter (fun x => F n x (i - x) ≠ 0)).card

/-- `F_n` has exactly `N` nonzero rows (rows `0, …, N-1`). -/
def NumRows (n N : ℕ) : Prop := ∀ i, rowLen n i ≠ 0 ↔ i < N

/-- `L` is the length of the longest row of `F_n`. -/
def Longest (n L : ℕ) : Prop := (∀ i, rowLen n i ≤ L) ∧ ∃ i, rowLen n i = L

/-- In the last `J` of the `N` nonzero rows, each next row has one fewer entry than the previous one. -/
def Decr (n N J : ℕ) : Prop := ∀ i, N - J ≤ i → i + 1 < N → rowLen n (i + 1) + 1 = rowLen n i

/-- The bottom triangle of `F_n` (which has `N` nonzero rows) consists of `J` rows: the largest set of rows at the
bottom such that each next row has one fewer entry than the previous one. -/
def BottomTriangle (n N J : ℕ) : Prop := J ≤ N ∧ Decr n N J ∧ ∀ J', J < J' → J' ≤ N → ¬ Decr n N J'

/-! ### Bridge to the row process -/

/-- Half of the starting pile. -/
abbrev cc (n : ℕ) : ℤ := 2 ^ (n - 1)

theorem cc_pos (n : ℕ) : 1 ≤ cc n := by
  unfold cc; exact_mod_cast Nat.one_le_two_pow

theorem F_eq_of_half (n r : ℕ) (h : ∀ x, x ≤ r → ((F n x (r - x) : ℕ) : ℤ) / 2 = U (cc n) r x) :
    ∀ x, x ≤ r + 1 → ((F n x (r + 1 - x) : ℕ) : ℤ) = U (cc n) r ((x : ℤ) - 1) + U (cc n) r x := by
  intro x hx
  rcases x with _ | x
  · have z : U (cc n) r (((0 : ℕ) : ℤ) - 1) = 0 := U_supp _ r _ (by simp)
    have h0 := h 0 (by omega)
    simp only [Nat.sub_zero] at h0 ⊢
    rw [z, ← h0, F_zero_succ]
    push_cast
    ring
  · have e : r + 1 - (x + 1) = r - x := by omega
    rw [e]
    have e1 : (((x + 1 : ℕ) : ℤ) - 1) = (x : ℤ) := by push_cast; ring
    rw [e1]
    rcases Nat.eq_or_lt_of_le (show x ≤ r by omega) with hxr | hxr
    · subst hxr
      have z : U (cc n) x ((x + 1 : ℕ) : ℤ) = 0 := U_supp _ x _ (by simp)
      have h0 := h x (le_refl _)
      simp only [Nat.sub_self] at h0 ⊢
      rw [z, ← h0, F_succ_zero]
      push_cast
      ring
    · obtain ⟨y, hy⟩ : ∃ y, r - x = y + 1 := ⟨r - x - 1, by omega⟩
      have hy2 : r - (x + 1) = y := by omega
      have h0 := h x (by omega)
      have h1 := h (x + 1) (by omega)
      rw [hy] at h0
      rw [hy2] at h1
      rw [hy, F_succ_succ, ← h0, ← h1]
      push_cast
      ring

theorem F_half (n : ℕ) (hn : 1 ≤ n) (r : ℕ) :
    ∀ x, x ≤ r → ((F n x (r - x) : ℕ) : ℤ) / 2 = U (cc n) r x := by
  induction r with
  | zero =>
    intro x hx
    have : x = 0 := by omega
    subst this
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.sub_zero, F_zero_zero, U_zero, delta, cc]
    simp [pow_succ]
  | succ r ih =>
    intro x hx
    rw [F_eq_of_half n r ih x hx, U_succ_apply]

theorem F_eq (n : ℕ) (hn : 1 ≤ n) (r : ℕ) :
    ∀ x, x ≤ r + 1 → ((F n x (r + 1 - x) : ℕ) : ℤ) = U (cc n) r ((x : ℤ) - 1) + U (cc n) r x :=
  F_eq_of_half n r (F_half n hn r)

theorem rowLen_zero (n : ℕ) : rowLen n 0 = 1 := by
  unfold rowLen
  have : (Finset.range (0 + 1)).filter (fun x => F n x (0 - x) ≠ 0) = {0} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · intro h; omega
    · rintro rfl
      refine ⟨by omega, ?_⟩
      rw [F_zero_zero]
      positivity
  rw [this]; rfl

/-- Row `r + 1` of `F_n` has `W r` nonzero entries if `W r ≥ 2`, and none otherwise. -/
theorem rowLen_succ (n : ℕ) (hn : 1 ≤ n) (r : ℕ) :
    rowLen n (r + 1) = if 2 ≤ W (cc n) r then (W (cc n) r).toNat else 0 := by
  have hc := cc_pos n
  have key : ∀ x ∈ Finset.range (r + 1 + 1), (F n x (r + 1 - x) ≠ 0 ↔
      (edge (cc n) r ≤ x ∧ x + edge (cc n) r ≤ r + 1 ∧ 2 * edge (cc n) r ≤ r)) := by
    intro x hx
    rw [Finset.mem_range] at hx
    have hF := F_eq n hn r x (by omega)
    have n1 := U_nonneg (cc n) (by omega) r ((x : ℤ) - 1)
    have n2 := U_nonneg (cc n) (by omega) r (x : ℤ)
    have s1 := U_shape (cc n) hc r ((x : ℤ) - 1)
    have s2 := U_shape (cc n) hc r (x : ℤ)
    constructor
    · intro hne
      have hpos : 0 < ((F n x (r + 1 - x) : ℕ) : ℤ) := by
        have : 0 < F n x (r + 1 - x) := Nat.pos_of_ne_zero hne
        exact_mod_cast this
      rcases (show 0 < U (cc n) r ((x : ℤ) - 1) ∨ 0 < U (cc n) r (x : ℤ) by omega) with h | h
      · have := s1.mp h; omega
      · have := s2.mp h; omega
    · rintro ⟨h1, h2, h3⟩
      have : 0 < U (cc n) r ((x : ℤ) - 1) ∨ 0 < U (cc n) r (x : ℤ) := by
        rcases (show x + edge (cc n) r ≤ r ∨ x + edge (cc n) r = r + 1 by omega) with h | h
        · right; exact s2.mpr ⟨by omega, by omega⟩
        · left; exact s1.mpr ⟨by omega, by omega⟩
      intro h0
      rw [h0] at hF
      push_cast at hF
      omega
  unfold rowLen
  rw [Finset.filter_congr key]
  unfold W
  split_ifs with h
  · have : (Finset.range (r + 1 + 1)).filter (fun x => edge (cc n) r ≤ x ∧ x + edge (cc n) r ≤ r + 1 ∧
        2 * edge (cc n) r ≤ r) = Finset.Icc (edge (cc n) r) (r + 1 - edge (cc n) r) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [this, Nat.card_Icc]
    omega
  · have : (Finset.range (r + 1 + 1)).filter (fun x => edge (cc n) r ≤ x ∧ x + edge (cc n) r ≤ r + 1 ∧
        2 * edge (cc n) r ≤ r) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      omega
    rw [this]; rfl

/-! ### The combinatorial step: from "no down-down-up" to the conjecture -/

theorem combi (ℓ : ℕ → ℕ) (N : ℕ) (hN2 : 2 ≤ N)
    (hstep : ∀ i, i + 1 < N → ℓ (i + 1) = ℓ i + 1 ∨ ℓ (i + 1) + 1 = ℓ i)
    (hlast : ℓ (N - 1) = 2)
    (hzero : ∀ i, N ≤ i → ℓ i = 0)
    (hddu : ∀ i, i + 3 < N → ¬ (ℓ (i + 1) + 1 = ℓ i ∧ ℓ (i + 2) + 1 = ℓ (i + 1) ∧ ℓ (i + 3) = ℓ (i + 2) + 1)) :
    ∃ L J, (∀ i, ℓ i ≤ L) ∧ (∃ i, ℓ i = L) ∧ J ≤ N ∧
      (∀ i, N - J ≤ i → i + 1 < N → ℓ (i + 1) + 1 = ℓ i) ∧
      (∀ J', J < J' → J' ≤ N → ¬ ∀ i, N - J' ≤ i → i + 1 < N → ℓ (i + 1) + 1 = ℓ i) ∧ J + 1 = L := by
  classical
  obtain ⟨m, hm_mem, hm⟩ := Finset.exists_max_image (Finset.range N) ℓ ⟨0, by simp; omega⟩
  rw [Finset.mem_range] at hm_mem
  have hmax : ∀ i, ℓ i ≤ ℓ m := by
    intro i
    rcases Nat.lt_or_ge i N with h | h
    · exact hm i (Finset.mem_range.mpr h)
    · rw [hzero i h]; exact Nat.zero_le _
  obtain ⟨s, hs, hs_le, hgreat⟩ : ∃ s, ℓ s = ℓ m ∧ s ≤ N - 1 ∧ ∀ i, s < i → i ≤ N - 1 → ℓ i ≠ ℓ m :=
    ⟨Nat.findGreatest (fun i => ℓ i = ℓ m) (N - 1),
      Nat.findGreatest_spec (P := fun i => ℓ i = ℓ m) (show m ≤ N - 1 by omega) rfl,
      Nat.findGreatest_le _,
      fun i h1 h2 => Nat.findGreatest_is_greatest (P := fun i => ℓ i = ℓ m) h1 h2⟩
  have hdec : ∀ d, s + d + 1 < N → ℓ (s + d + 1) + 1 = ℓ (s + d) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hd
      rcases hstep (s + d) hd with h | h
      swap
      · exact h
      exfalso
      rcases (show d = 0 ∨ d = 1 ∨ 2 ≤ d by omega) with rfl | rfl | h2
      · have h' : ℓ (s + 1) = ℓ s + 1 := h
        have := hmax (s + 1)
        omega
      · have a0 : ℓ (s + 1) + 1 = ℓ s := ih 0 (by omega) (by omega)
        have a1 : ℓ (s + 2) = ℓ (s + 1) + 1 := h
        exact hgreat (s + 2) (by omega) (by omega) (by omega)
      · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
        have a0 : ℓ (s + d' + 1) + 1 = ℓ (s + d') := ih d' (by omega) (by omega)
        have a1 : ℓ (s + d' + 2) + 1 = ℓ (s + d' + 1) := ih (d' + 1) (by omega) (by omega)
        have a2 : ℓ (s + d' + 3) = ℓ (s + d' + 2) + 1 := h
        exact hddu (s + d') (by omega) ⟨a0, a1, a2⟩
  have hform : ∀ d, s + d < N → ℓ (s + d) + d = ℓ m := by
    intro d
    induction d with
    | zero => intro _; simpa using hs
    | succ d ih =>
      intro hd
      have h1 := hdec d (by omega)
      have h2 := ih (by omega)
      have e : s + (d + 1) = s + d + 1 := by omega
      rw [e]
      omega
  have hend := hform (N - 1 - s) (by omega)
  have e : s + (N - 1 - s) = N - 1 := by omega
  rw [e, hlast] at hend
  refine ⟨ℓ m, N - s, hmax, ⟨s, hs⟩, by omega, ?_, ?_, by omega⟩
  · intro i hi hi2
    obtain ⟨d, rfl⟩ : ∃ d, i = s + d := ⟨i - s, by omega⟩
    exact hdec d hi2
  · intro J' hJ' hJ'N hD
    have h := hD (s - 1) (by omega) (by omega)
    have e' : s - 1 + 1 = s := by omega
    rw [e'] at h
    have := hmax (s - 1)
    omega

/-! ### The theorem -/

theorem exists_bottom (n : ℕ) (hn : 1 ≤ n) :
    ∃ N L J, NumRows n N ∧ Longest n L ∧ BottomTriangle n N J ∧ J + 1 = L := by
  classical
  have hc := cc_pos n
  have hterm := terminates (cc n) hc
  -- R: the first zero row of the row process
  have hR : W (cc n) (Nat.find hterm) ≤ 1 := Nat.find_spec hterm
  have hmin : ∀ r, r < Nat.find hterm → 2 ≤ W (cc n) r := by
    intro r hr
    have := Nat.find_min hterm hr
    omega
  generalize Nat.find hterm = R at hR hmin
  have hR1 : 1 ≤ R := by
    rcases Nat.eq_zero_or_pos R with h | h
    · subst h; rw [W_zero] at hR; omega
    · exact h
  have hafter : ∀ d, W (cc n) (R + d) ≤ 1 := by
    intro d
    induction d with
    | zero => simpa using hR
    | succ d ih =>
      have := W_succ_of_le_one (cc n) hc (R + d) ih
      have e : R + (d + 1) = R + d + 1 := by omega
      rw [e]; omega
  have hlen : ∀ r, rowLen n (r + 1) = if 2 ≤ W (cc n) r then (W (cc n) r).toNat else 0 :=
    rowLen_succ n hn
  have hlenpos : ∀ r, r < R → (rowLen n (r + 1) : ℤ) = W (cc n) r := by
    intro r hr
    have h2 := hmin r hr
    rw [hlen r, if_pos h2, Int.toNat_of_nonneg (by omega)]
  have hlenzero : ∀ i, R + 1 ≤ i → rowLen n i = 0 := by
    intro i hi
    obtain ⟨d, rfl⟩ : ∃ d, i = R + d + 1 := ⟨i - R - 1, by omega⟩
    have := hafter d
    rw [hlen (R + d), if_neg (by omega)]
  have hWlast : W (cc n) (R - 1) = 2 := by
    have h1 := hmin (R - 1) (by omega)
    have h2 := W_step (cc n) (R - 1)
    have e : R - 1 + 1 = R := by omega
    rw [e] at h2
    omega
  obtain ⟨L, J, h1, h2, h3, h4, h5, h6⟩ := combi (rowLen n) (R + 1) (by omega)
    (by
      intro i hi
      rcases i with _ | r
      · left
        have := hlenpos 0 (by omega)
        rw [W_zero] at this
        rw [rowLen_zero]
        have e : (0 : ℕ) + 1 = 1 := rfl
        rw [e] at this ⊢
        omega
      · have a := hlenpos r (by omega)
        have b := hlenpos (r + 1) (by omega)
        rcases W_step (cc n) r with h | h
        · left; omega
        · right; omega)
    (by
      have := hlenpos (R - 1) (by omega)
      have e : R - 1 + 1 = R := by omega
      rw [e, hWlast] at this
      have e' : R + 1 - 1 = R := by omega
      rw [e']
      omega)
    hlenzero
    (by
      intro i hi
      rcases i with _ | r
      · rintro ⟨a, _, _⟩
        have := hlenpos 0 (by omega)
        rw [W_zero] at this
        rw [rowLen_zero] at a
        have e : (0 : ℕ) + 1 = 1 := rfl
        rw [e] at this a
        omega
      · rintro ⟨a, b, d⟩
        have a' : rowLen n (r + 2) + 1 = rowLen n (r + 1) := a
        have b' : rowLen n (r + 3) + 1 = rowLen n (r + 2) := b
        have d' : rowLen n (r + 4) = rowLen n (r + 3) + 1 := d
        have p0 : (rowLen n (r + 1) : ℤ) = W (cc n) r := hlenpos r (by omega)
        have p1 : (rowLen n (r + 2) : ℤ) = W (cc n) (r + 1) := hlenpos (r + 1) (by omega)
        have p2 : (rowLen n (r + 3) : ℤ) = W (cc n) (r + 2) := hlenpos (r + 2) (by omega)
        have p3 : (rowLen n (r + 4) : ℤ) = W (cc n) (r + 3) := hlenpos (r + 3) (by omega)
        exact no_DDU (cc n) hc r (by omega) (by omega) (by omega) (hmin (r + 2) (by omega)))
  refine ⟨R + 1, L, J, ?_, ⟨h1, h2⟩, ⟨h3, h4, h5⟩, h6⟩
  intro i
  constructor
  · intro hne
    by_contra hcon
    exact hne (hlenzero i (by omega))
  · intro hi
    rcases i with _ | r
    · rw [rowLen_zero]; omega
    · have := hlenpos r (by omega)
      have := hmin r (by omega)
      omega

/-- **Conjecture 7.3 of Inagaki–Khovanova–Luo (arXiv:2601.09125v2), for every `n ≥ 1`.**
If `F_n` has `N` nonzero rows, its longest row has length `L`, and its bottom triangle has `J` rows,
then `J = L - 1`. -/
theorem conjecture_7_3 (n N L J : ℕ) (hn : 1 ≤ n) (hN : NumRows n N) (hL : Longest n L)
    (hJ : BottomTriangle n N J) : J = L - 1 := by
  obtain ⟨N', L', J', hN', hL', hJ', h⟩ := exists_bottom n hn
  have eN : N = N' := by
    rcases Nat.lt_trichotomy N N' with h1 | h1 | h1
    · exact absurd ((hN N).mp ((hN' N).mpr h1)) (lt_irrefl _)
    · exact h1
    · exact absurd ((hN' N').mp ((hN N').mpr h1)) (lt_irrefl _)
  subst eN
  have eL : L = L' := by
    obtain ⟨i, hi⟩ := hL.2
    obtain ⟨i', hi'⟩ := hL'.2
    have a := hL.1 i'
    have b := hL'.1 i
    omega
  subst eL
  have eJ : J = J' := by
    rcases Nat.lt_trichotomy J J' with h1 | h1 | h1
    · exact absurd hJ'.2.1 (hJ.2.2 J' h1 hJ'.1)
    · exact h1
    · exact absurd hJ.2.1 (hJ'.2.2 J h1 hJ.1)
  subst eJ
  omega

/-- The objects in `conjecture_7_3` exist (so the statement is not vacuous). -/
theorem conjecture_7_3_nonvacuous (n : ℕ) (hn : 1 ≤ n) :
    ∃ N L J, NumRows n N ∧ Longest n L ∧ BottomTriangle n N J := by
  obtain ⟨N, L, J, a, b, c, _⟩ := exists_bottom n hn
  exact ⟨N, L, J, a, b, c⟩

end ChipFire

open ChipFire in
#print axioms conjecture_7_3
open ChipFire in
#print axioms conjecture_7_3_nonvacuous
