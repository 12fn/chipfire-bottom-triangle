import Mathlib
import ChipFireCore
import ChipFireModel
import ChipFire

/-!
# Further results on `F_n` (Inagaki–Khovanova–Luo, arXiv:2601.09125v2)

1. `rectangle`: the shape of the sequence of row lengths. Up to the last longest row the lengths weakly increase
   along every second row; from the first longest row to the last one they alternate `L, L-1, L, …, L`
   ("the rectangle is the widest part and is followed by the bottom triangle"); after the last longest row they
   decrease by one per row; and `N = s + L - 1` where `s` is the index of the last longest row.
2. `numRows_le`: `N ≤ 2x + F_n(x,x)` for every `x ≥ 1` (this generalises Proposition 6.5 of the paper, which is
   the case `x = ⌊n/2⌋`), `F_le_binom`: `F_n(x,y) 2^(x+y) ≤ 2^n C(x+y,x)`, and the consequences
   `numRows_sq`: `(N - 2x)^2 (3x+1) ≤ 4^n` and `numRows_lt`: `N < 3 · 4^k` whenever `n ≤ 3k`.
-/

namespace ChipFire

/-! ### Strict growth towards the middle (firing-count version of Theorem 6.1 of the paper) -/

theorem U_mono (c : ℤ) (hc : 0 ≤ c) (r : ℕ) : ∀ j : ℤ, 2 * j + 2 ≤ r →
    (U c r j < U c r (j + 1) ∨ (U c r j = 0 ∧ U c r (j + 1) = 0)) := by
  induction r with
  | zero =>
    intro j hj
    rw [U_zero]
    simp only [delta]
    push_cast at hj
    split_ifs <;> omega
  | succ r ih =>
    intro j hj
    push_cast at hj
    have n0 := U_nonneg c hc r (j - 1)
    rw [U_succ_apply, U_succ_apply]
    have e : j + 1 - 1 = j := by ring
    rw [e]
    have q1 := ih (j - 1) (by omega)
    have e' : j - 1 + 1 = j := by ring
    rw [e'] at q1
    rcases (show 2 * j + 2 ≤ (r : ℤ) ∨ (r : ℤ) = 2 * j + 1 by omega) with h | h
    · have q2 := ih j h
      omega
    · have hs := U_symm c r (j + 1)
      have e2 : (r : ℤ) - (j + 1) = j := by omega
      rw [e2] at hs
      omega

/-- The central value of the odd row `2k+1` of the firing-count process; `F_n(k+1,k+1) = 2 * mid k`. -/
def mid (c : ℤ) (k : ℕ) : ℤ := U c (2 * k + 1) k

theorem mid_nonneg (c : ℤ) (hc : 0 ≤ c) (k : ℕ) : 0 ≤ mid c k := U_nonneg c hc _ _

theorem mid_succ_le (c : ℤ) (hc : 0 ≤ c) (k : ℕ) :
    mid c (k + 1) ≤ mid c k - 1 ∨ (mid c k = 0 ∧ mid c (k + 1) = 0) := by
  unfold mid
  have e0 : 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 := by ring
  rw [e0]
  have a1 := U_succ_apply c (2 * k + 1 + 1) ((k + 1 : ℕ) : ℤ)
  have a2 := U_succ_apply c (2 * k + 1) (k : ℤ)
  have a3 := U_succ_apply c (2 * k + 1) ((k : ℤ) + 1)
  have e3 : (k : ℤ) + 1 - 1 = k := by ring
  push_cast at a1
  rw [e3] at a1 a3
  have hs := U_symm c (2 * k + 1) ((k : ℤ) + 1)
  have e1 : ((2 * k + 1 : ℕ) : ℤ) - ((k : ℤ) + 1) = k := by push_cast; ring
  rw [e1] at hs
  have q := U_mono c hc (2 * k + 1) ((k : ℤ) - 1) (by push_cast; omega)
  have e2 : (k : ℤ) - 1 + 1 = k := by ring
  rw [e2] at q
  have n0 := U_nonneg c hc (2 * k + 1) ((k : ℤ) - 1)
  push_cast
  omega

theorem mid_add_le (c : ℤ) (hc : 0 ≤ c) (k : ℕ) :
    ∀ d : ℕ, mid c (k + d) + d ≤ mid c k ∨ mid c (k + d) = 0 := by
  intro d
  induction d with
  | zero => left; simp
  | succ d ih =>
    have h := mid_succ_le c hc (k + d)
    have n1 := mid_nonneg c hc (k + d + 1)
    have e : k + (d + 1) = k + d + 1 := by omega
    rw [e]
    push_cast
    omega

theorem W_le_one_of_mid_zero (c : ℤ) (hc : 1 ≤ c) (k : ℕ) (h : mid c k = 0) : W c (2 * k + 1) ≤ 1 := by
  have s := U_shape c hc (2 * k + 1) (k : ℤ)
  unfold mid at h
  rw [h] at s
  unfold W
  by_contra hcon
  push_cast at s hcon
  exact s.mpr ⟨by omega, by omega⟩

/-- Some row of index at most `2 (k + mid k) + 1` of the firing-count process is zero. -/
theorem W_le_one_mid (c : ℤ) (hc : 1 ≤ c) (k : ℕ) : W c (2 * (k + (mid c k).toNat) + 1) ≤ 1 := by
  apply W_le_one_of_mid_zero c hc
  have h := mid_add_le c (by omega) k (mid c k).toNat
  have n0 := mid_nonneg c (by omega) k
  have n1 := mid_nonneg c (by omega) (k + (mid c k).toNat)
  rw [Int.toNat_of_nonneg n0] at h
  omega

/-! ### Bounds on the number of rows -/

/-- **Row bound.** `N ≤ 2x + F_n(x,x)` for every `x ≥ 1`. (Proposition 6.5 of the paper is the case
`x = ⌊n/2⌋`, where `F_n(x,x)` is known from Pascal's triangle.) -/
theorem numRows_le (n N x : ℕ) (hn : 1 ≤ n) (hx : 1 ≤ x) (hN : NumRows n N) : N ≤ 2 * x + F n x x := by
  obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by omega⟩
  have hc := cc_pos n
  have hF := F_eq n hn (2 * k + 1) (k + 1) (by omega)
  have e : 2 * k + 1 + 1 - (k + 1) = k + 1 := by omega
  rw [e] at hF
  have hs := U_symm (cc n) (2 * k + 1) ((k : ℤ) + 1)
  have e1 : ((2 * k + 1 : ℕ) : ℤ) - ((k : ℤ) + 1) = k := by push_cast; ring
  rw [e1] at hs
  push_cast at hF
  have e3 : (k : ℤ) + 1 - 1 = k := by ring
  rw [e3, hs] at hF
  have hm : ((F n (k + 1) (k + 1) : ℕ) : ℤ) = 2 * mid (cc n) k := by rw [hF]; unfold mid; ring
  have hW := W_le_one_mid (cc n) hc k
  have hlen := rowLen_succ n hn (2 * (k + (mid (cc n) k).toNat) + 1)
  rw [if_neg (by omega)] at hlen
  have hnot : ¬ (2 * (k + (mid (cc n) k).toNat) + 1 + 1 < N) := fun hlt => (hN _).mpr hlt hlen
  have n0 := mid_nonneg (cc n) (by omega) k
  have ht : (((mid (cc n) k).toNat : ℕ) : ℤ) = mid (cc n) k := Int.toNat_of_nonneg n0
  zify
  omega

/-- **Pascal majorant.** `F_n(x,y) · 2^(x+y) ≤ 2^n · C(x+y, x)`. -/
theorem F_le_binom (n : ℕ) : ∀ s x y : ℕ, x + y = s → F n x y * 2 ^ s ≤ 2 ^ n * s.choose x := by
  intro s
  induction s with
  | zero =>
    intro x y h
    obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := by omega
    simp [F_zero_zero]
  | succ s ih =>
    intro x y h
    rcases x with _ | x
    · obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
      have h1 := ih 0 y' (by omega)
      rw [F_zero_succ]
      simp only [Nat.choose_zero_right, mul_one] at h1 ⊢
      have := Nat.div_mul_le_self (F n 0 y') 2
      calc F n 0 y' / 2 * 2 ^ (s + 1) = (F n 0 y' / 2 * 2) * 2 ^ s := by ring
        _ ≤ F n 0 y' * 2 ^ s := Nat.mul_le_mul_right _ this
        _ ≤ 2 ^ n := h1
    · rcases y with _ | y
      · have hxs : x = s := by omega
        subst hxs
        have h1 := ih x 0 (by omega)
        rw [F_succ_zero]
        simp only [Nat.choose_self, mul_one] at h1 ⊢
        have := Nat.div_mul_le_self (F n x 0) 2
        calc F n x 0 / 2 * 2 ^ (x + 1) = (F n x 0 / 2 * 2) * 2 ^ x := by ring
          _ ≤ F n x 0 * 2 ^ x := Nat.mul_le_mul_right _ this
          _ ≤ 2 ^ n := h1
      · have h1 := ih x (y + 1) (by omega)
        have h2 := ih (x + 1) y (by omega)
        rw [F_succ_succ, Nat.choose_succ_succ]
        have t1 := Nat.div_mul_le_self (F n x (y + 1)) 2
        have t2 := Nat.div_mul_le_self (F n (x + 1) y) 2
        calc (F n x (y + 1) / 2 + F n (x + 1) y / 2) * 2 ^ (s + 1)
            = (F n x (y + 1) / 2 * 2) * 2 ^ s + (F n (x + 1) y / 2 * 2) * 2 ^ s := by ring
          _ ≤ F n x (y + 1) * 2 ^ s + F n (x + 1) y * 2 ^ s :=
              Nat.add_le_add (Nat.mul_le_mul_right _ t1) (Nat.mul_le_mul_right _ t2)
          _ ≤ 2 ^ n * s.choose x + 2 ^ n * s.choose (x + 1) := Nat.add_le_add h1 h2
          _ = 2 ^ n * (s.choose x + s.choose (x + 1)) := by ring

/-- `C(2x,x)^2 (3x+1) ≤ 16^x`, i.e. `C(2x,x) ≤ 4^x / √(3x+1)`. -/
theorem centralBinom_sq (x : ℕ) : (Nat.centralBinom x) ^ 2 * (3 * x + 1) ≤ 16 ^ x := by
  induction x with
  | zero => simp
  | succ x ih =>
    have hrec := Nat.succ_mul_centralBinom_succ x
    have key : 4 * (2 * x + 1) ^ 2 * (3 * x + 4) ≤ 16 * (x + 1) ^ 2 * (3 * x + 1) := by
      have : 16 * (x + 1) ^ 2 * (3 * x + 1) = 4 * (2 * x + 1) ^ 2 * (3 * x + 4) + 4 * x := by ring
      omega
    have main : (x + 1) ^ 2 * ((Nat.centralBinom (x + 1)) ^ 2 * (3 * (x + 1) + 1))
        ≤ (x + 1) ^ 2 * 16 ^ (x + 1) := by
      calc (x + 1) ^ 2 * ((Nat.centralBinom (x + 1)) ^ 2 * (3 * (x + 1) + 1))
          = ((x + 1) * Nat.centralBinom (x + 1)) ^ 2 * (3 * x + 4) := by ring
        _ = (2 * (2 * x + 1) * Nat.centralBinom x) ^ 2 * (3 * x + 4) := by rw [hrec]
        _ = (Nat.centralBinom x) ^ 2 * (4 * (2 * x + 1) ^ 2 * (3 * x + 4)) := by ring
        _ ≤ (Nat.centralBinom x) ^ 2 * (16 * (x + 1) ^ 2 * (3 * x + 1)) := Nat.mul_le_mul_left _ key
        _ = (x + 1) ^ 2 * (16 * ((Nat.centralBinom x) ^ 2 * (3 * x + 1))) := by ring
        _ ≤ (x + 1) ^ 2 * (16 * 16 ^ x) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
        _ = (x + 1) ^ 2 * 16 ^ (x + 1) := by ring
    exact Nat.le_of_mul_le_mul_left main (by positivity)

/-- **Row bound, closed form.** `(N - 2x)^2 (3x+1) ≤ 4^n` for every `x ≥ 1`, i.e. `N ≤ 2x + 2^n / √(3x+1)`. -/
theorem numRows_sq (n N x : ℕ) (hn : 1 ≤ n) (hx : 1 ≤ x) (hN : NumRows n N) :
    (N - 2 * x) ^ 2 * (3 * x + 1) ≤ 4 ^ n := by
  have h1 := numRows_le n N x hn hx hN
  have h2 := F_le_binom n (x + x) x x rfl
  have h3 := centralBinom_sq x
  have e : (x + x).choose x = Nat.centralBinom x := by rw [Nat.centralBinom, two_mul]
  rw [e] at h2
  have hle : N - 2 * x ≤ F n x x := by omega
  have step1 : (N - 2 * x) ^ 2 ≤ (F n x x) ^ 2 := Nat.pow_le_pow_left hle 2
  have step2 : (F n x x * 2 ^ (x + x)) ^ 2 ≤ (2 ^ n * Nat.centralBinom x) ^ 2 := Nat.pow_le_pow_left h2 2
  have e16 : (2 ^ (x + x)) ^ 2 = 16 ^ x := by
    rw [← pow_mul, show (x + x) * 2 = 4 * x by ring, pow_mul]; norm_num
  have e4 : (2 ^ n) ^ 2 = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have main : 16 ^ x * ((N - 2 * x) ^ 2 * (3 * x + 1)) ≤ 16 ^ x * 4 ^ n := by
    calc 16 ^ x * ((N - 2 * x) ^ 2 * (3 * x + 1))
        ≤ 16 ^ x * ((F n x x) ^ 2 * (3 * x + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ step1)
      _ = (F n x x * 2 ^ (x + x)) ^ 2 * (3 * x + 1) := by rw [mul_pow, e16]; ring
      _ ≤ (2 ^ n * Nat.centralBinom x) ^ 2 * (3 * x + 1) := Nat.mul_le_mul_right _ step2
      _ = 4 ^ n * ((Nat.centralBinom x) ^ 2 * (3 * x + 1)) := by rw [mul_pow, e4]; ring
      _ ≤ 4 ^ n * 16 ^ x := Nat.mul_le_mul_left _ h3
      _ = 16 ^ x * 4 ^ n := by ring
  exact Nat.le_of_mul_le_mul_left main (by positivity)

/-- **The number of rows is `O(4^(n/3))`.** If `n ≤ 3k` then `F_n` has fewer than `3 · 4^k` nonzero rows. -/
theorem numRows_lt (n N k : ℕ) (hn : 1 ≤ n) (hk : n ≤ 3 * k) (hN : NumRows n N) : N < 3 * 4 ^ k := by
  by_contra hcon
  have h := numRows_sq n N (4 ^ k) hn (Nat.succ_le_of_lt (by positivity)) hN
  have hpos : 0 < 4 ^ k := by positivity
  have hle : 4 ^ k ≤ N - 2 * 4 ^ k := by omega
  have h4 : 4 ^ n ≤ (4 ^ k) ^ 3 := by
    rw [← pow_mul, mul_comm]
    exact Nat.pow_le_pow_right (by norm_num) hk
  have h5 : (4 ^ k) ^ 2 * (3 * 4 ^ k + 1) ≤ (4 ^ k) ^ 3 :=
    le_trans (le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle 2)) h) h4
  generalize 4 ^ k = a at hpos h5
  nlinarith [pow_pos hpos 2, pow_pos hpos 3]

/-! ### Chip count: `2^n ≤ (N - 1) · L` -/

theorem U_eq_zero_of_not (c : ℤ) (hc : 1 ≤ c) (r : ℕ) (j : ℤ)
    (h : ¬ ((edge c r : ℤ) ≤ j ∧ j ≤ r - edge c r)) : U c r j = 0 := by
  by_contra hne
  have h0 := U_nonneg c (by omega) r j
  exact h ((U_shape c hc r j).mp (by omega))

/-- One row loses at most `W r / 2` firings: each vertex of the next row keeps at most one chip. -/
theorem S_drop (c : ℤ) (hc : 1 ≤ c) (r : ℕ) (hW : 2 ≤ W c r) : 2 * S c r ≤ 2 * S c (r + 1) + W c r := by
  have e1 := S_succ_eq c r
  have e2 := sum_pairs c r
  have hterm : ∀ j ∈ Finset.range (r + 2), (U c r ((j : ℤ) - 1) + U c r (j : ℤ))
      ≤ 2 * ((U c r ((j : ℤ) - 1) + U c r (j : ℤ)) / 2) +
        (if edge c r ≤ j ∧ j ≤ r + 1 - edge c r then (1 : ℤ) else 0) := by
    intro j _
    unfold W at hW
    split_ifs with h
    · omega
    · have z1 := U_eq_zero_of_not c hc r ((j : ℤ) - 1) (by omega)
      have z2 := U_eq_zero_of_not c hc r (j : ℤ) (by omega)
      rw [z1, z2]; norm_num
  have hsum : ∑ j ∈ Finset.range (r + 2), (U c r ((j : ℤ) - 1) + U c r (j : ℤ))
      ≤ ∑ j ∈ Finset.range (r + 2), 2 * ((U c r ((j : ℤ) - 1) + U c r (j : ℤ)) / 2) +
        ∑ j ∈ Finset.range (r + 2), (if edge c r ≤ j ∧ j ≤ r + 1 - edge c r then (1 : ℤ) else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hterm
  have hcard : ∑ j ∈ Finset.range (r + 2), (if edge c r ≤ j ∧ j ≤ r + 1 - edge c r then (1 : ℤ) else 0)
      = W c r := by
    rw [← Finset.sum_filter]
    have : (Finset.range (r + 2)).filter (fun j => edge c r ≤ j ∧ j ≤ r + 1 - edge c r)
        = Finset.Icc (edge c r) (r + 1 - edge c r) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [this, Finset.sum_const, Nat.card_Icc]
    unfold W at hW ⊢
    simp only [nsmul_eq_mul, mul_one]
    omega
  rw [hcard] at hsum
  omega

theorem S_zero_of_W (c : ℤ) (hc : 1 ≤ c) (r : ℕ) (hW : W c r ≤ 1) : S c r = 0 := by
  unfold S
  apply Finset.sum_eq_zero
  intro j _
  apply U_eq_zero_of_not c hc
  unfold W at hW
  omega

/-- **Chip count.** `2^n ≤ (N - 1) · L`: the `2^n` chips end on distinct vertices of rows `1, …, N-1`, and each
row has at most `L` occupied vertices. -/
theorem chips_le (n N L : ℕ) (hn : 1 ≤ n) (hN : NumRows n N) (hL : Longest n L) : 2 ^ n ≤ (N - 1) * L := by
  have hc := cc_pos n
  have hN1 : 1 ≤ N := by
    have := (hN 0).mp (by rw [rowLen_zero]; omega)
    omega
  have hlen := rowLen_succ n hn
  have hWbig : ∀ r, r + 1 < N → 2 ≤ W (cc n) r ∧ W (cc n) r ≤ L := by
    intro r hr
    have h1 := (hN (r + 1)).mpr hr
    have h2 := hlen r
    have h3 := hL.1 (r + 1)
    by_cases h : 2 ≤ W (cc n) r
    · rw [if_pos h] at h2
      refine ⟨h, ?_⟩
      have := Int.toNat_of_nonneg (show 0 ≤ W (cc n) r by omega)
      omega
    · rw [if_neg h] at h2; exact absurd h2 h1
  have hWlast : W (cc n) (N - 1) ≤ 1 := by
    by_contra h
    have h2 := hlen (N - 1)
    rw [if_pos (by omega)] at h2
    have e : N - 1 + 1 = N := by omega
    rw [e] at h2
    have h3 : rowLen n N = 0 := by
      by_contra h4
      exact absurd ((hN N).mp h4) (lt_irrefl _)
    have := Int.toNat_of_nonneg (show 0 ≤ W (cc n) (N - 1) by omega)
    omega
  have key : ∀ r : ℕ, r + 1 ≤ N → 2 * cc n ≤ 2 * S (cc n) r + (r : ℤ) * L := by
    intro r
    induction r with
    | zero =>
      intro _
      have : S (cc n) 0 = cc n := by simp [S, U_zero, delta]
      rw [this]; simp
    | succ r ih =>
      intro hr
      have h1 := ih (by omega)
      obtain ⟨h2, h3⟩ := hWbig r (by omega)
      have h4 := S_drop (cc n) hc r h2
      push_cast
      nlinarith
  have hfin := key (N - 1) (by omega)
  rw [S_zero_of_W (cc n) hc (N - 1) hWlast] at hfin
  have e2 : (2 : ℤ) * cc n = ((2 ^ n : ℕ) : ℤ) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold cc
    simp [pow_succ]; ring
  rw [e2] at hfin
  have : ((2 ^ n : ℕ) : ℤ) ≤ (((N - 1) * L : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hN1] at hfin ⊢
    linarith
  exact_mod_cast this

/-! ### The shape of the sequence of row lengths -/

theorem combi2 (ℓ : ℕ → ℕ) (N : ℕ) (hN2 : 2 ≤ N)
    (hstep : ∀ i, i + 1 < N → ℓ (i + 1) = ℓ i + 1 ∨ ℓ (i + 1) + 1 = ℓ i)
    (hlast : ℓ (N - 1) = 2)
    (hzero : ∀ i, N ≤ i → ℓ i = 0)
    (hddu : ∀ i, i + 3 < N → ¬ (ℓ (i + 1) + 1 = ℓ i ∧ ℓ (i + 2) + 1 = ℓ (i + 1) ∧ ℓ (i + 3) = ℓ (i + 2) + 1)) :
    ∃ L f s, (∀ i, ℓ i ≤ L) ∧ f ≤ s ∧ s < N ∧ (∀ i, i < f → ℓ i < L) ∧
      (∀ k, f + 2 * k ≤ s → ℓ (f + 2 * k) = L) ∧
      (∀ k, f + 2 * k + 1 ≤ s → ℓ (f + 2 * k + 1) + 1 = L) ∧
      ℓ s = L ∧
      (∀ i, s ≤ i → i + 1 < N → ℓ (i + 1) + 1 = ℓ i) ∧
      (∀ i, i + 2 ≤ s → ℓ i ≤ ℓ (i + 2)) ∧ s + L = N + 1 := by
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
  have hex : ∃ i, ℓ i = ℓ m := ⟨m, rfl⟩
  have hf : ℓ (Nat.find hex) = ℓ m := Nat.find_spec hex
  have hfmin : ∀ i, i < Nat.find hex → ℓ i ≠ ℓ m := fun i hi => Nat.find_min hex hi
  have hfs : Nat.find hex ≤ s := Nat.find_min' hex hs
  generalize Nat.find hex = f at hf hfmin hfs
  -- once two consecutive steps go down, every later step goes down
  have desc : ∀ i, ℓ (i + 1) + 1 = ℓ i → ℓ (i + 2) + 1 = ℓ (i + 1) →
      ∀ d, i + d + 1 < N → ℓ (i + d + 1) + 1 = ℓ (i + d) := by
    intro i a0 a1 d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hd
      rcases (show d = 0 ∨ d = 1 ∨ 2 ≤ d by omega) with rfl | rfl | h2
      · exact a0
      · exact a1
      · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
        have b0 : ℓ (i + d' + 1) + 1 = ℓ (i + d') := ih d' (by omega) (by omega)
        have b1 : ℓ (i + d' + 2) + 1 = ℓ (i + d' + 1) := ih (d' + 1) (by omega) (by omega)
        rcases hstep (i + d' + 2) (by omega) with h | h
        · exact absurd ⟨b0, b1, h⟩ (hddu (i + d') (by omega))
        · exact h
  have descform : ∀ i, ℓ (i + 1) + 1 = ℓ i → ℓ (i + 2) + 1 = ℓ (i + 1) →
      ∀ d, i + d < N → ℓ (i + d) + d = ℓ i := by
    intro i a0 a1 d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      have h1 := desc i a0 a1 d (by omega)
      have h2 := ih (by omega)
      have e : i + (d + 1) = i + d + 1 := by omega
      rw [e]; omega
  -- alternate rows weakly increase up to the last longest row
  have halt : ∀ i, i + 2 ≤ s → ℓ i ≤ ℓ (i + 2) := by
    intro i hi
    by_contra hcon
    have s0 := hstep i (by omega)
    have s1 : ℓ (i + 2) = ℓ (i + 1) + 1 ∨ ℓ (i + 2) + 1 = ℓ (i + 1) := hstep (i + 1) (by omega)
    have a0 : ℓ (i + 1) + 1 = ℓ i := by omega
    have a1 : ℓ (i + 2) + 1 = ℓ (i + 1) := by omega
    have := descform i a0 a1 (s - i) (by omega)
    have e : i + (s - i) = s := by omega
    rw [e, hs] at this
    have := hmax i
    omega
  -- after the last longest row every step goes down
  have hdown : ∀ i, s ≤ i → i + 1 < N → ℓ (i + 1) + 1 = ℓ i := by
    have d0 : s + 1 < N → ℓ (s + 1) + 1 = ℓ s := by
      intro h
      rcases hstep s h with h' | h'
      · have := hmax (s + 1); omega
      · exact h'
    have d1 : s + 2 < N → ℓ (s + 2) + 1 = ℓ (s + 1) := by
      intro h
      have a0 := d0 (by omega)
      have st : ℓ (s + 2) = ℓ (s + 1) + 1 ∨ ℓ (s + 2) + 1 = ℓ (s + 1) := hstep (s + 1) h
      rcases st with h' | h'
      · exact absurd (by omega) (hgreat (s + 2) (by omega) (by omega))
      · exact h'
    intro i hi hi2
    rcases (show i = s ∨ s + 1 ≤ i by omega) with rfl | h
    · exact d0 hi2
    · have := desc s (d0 (by omega)) (d1 (by omega)) (i - s) (by omega)
      have e : s + (i - s) = i := by omega
      rw [e] at this
      exact this
  have hform : ∀ d, s + d < N → ℓ (s + d) + d = ℓ m := by
    intro d
    induction d with
    | zero => intro _; simpa using hs
    | succ d ih =>
      intro hd
      have h1 := hdown (s + d) (by omega) (by omega)
      have h2 := ih (by omega)
      have e : s + (d + 1) = s + d + 1 := by omega
      rw [e]; omega
  have hend := hform (N - 1 - s) (by omega)
  have e : s + (N - 1 - s) = N - 1 := by omega
  rw [e, hlast] at hend
  have heven : ∀ k, f + 2 * k ≤ s → ℓ (f + 2 * k) = ℓ m := by
    intro k
    induction k with
    | zero => intro _; simpa using hf
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := halt (f + 2 * k) (by omega)
      have e : f + 2 * (k + 1) = f + 2 * k + 2 := by ring
      rw [e]
      have := hmax (f + 2 * k + 2)
      omega
  refine ⟨ℓ m, f, s, hmax, hfs, by omega, ?_, heven, ?_, hs, hdown, halt, by omega⟩
  · intro i hi
    have := hmax i
    have := hfmin i hi
    omega
  · intro k hk
    have h1 := heven k (by omega)
    have := hmax (f + 2 * k + 1)
    rcases hstep (f + 2 * k) (by omega) with h | h
    · omega
    · omega

/-- The facts about the row lengths of `F_n` that the combinatorial arguments use. -/
theorem len_facts (n : ℕ) (hn : 1 ≤ n) : ∃ N, 2 ≤ N ∧ NumRows n N ∧
    (∀ i, i + 1 < N → rowLen n (i + 1) = rowLen n i + 1 ∨ rowLen n (i + 1) + 1 = rowLen n i) ∧
    rowLen n (N - 1) = 2 ∧ (∀ i, N ≤ i → rowLen n i = 0) ∧
    (∀ i, i + 3 < N → ¬ (rowLen n (i + 1) + 1 = rowLen n i ∧ rowLen n (i + 2) + 1 = rowLen n (i + 1) ∧
      rowLen n (i + 3) = rowLen n (i + 2) + 1)) := by
  classical
  have hc := cc_pos n
  have hterm := terminates (cc n) hc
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
  refine ⟨R + 1, by omega, ?_, ?_, ?_, hlenzero, ?_⟩
  · intro i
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
  · intro i hi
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
      · right; omega
  · have := hlenpos (R - 1) (by omega)
    have e : R - 1 + 1 = R := by omega
    rw [e, hWlast] at this
    have e' : R + 1 - 1 = R := by omega
    rw [e']
    omega
  · intro i hi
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
      exact no_DDU (cc n) hc r (by omega) (by omega) (by omega) (hmin (r + 2) (by omega))

/-- **The shape of `F_n` (n ≥ 1).** Let `F_n` have `N` nonzero rows and longest row length `L`. There are row
indices `f ≤ s < N` (the first and the last longest row) such that
* rows before `f` are shorter than `L`;
* from `f` to `s` the lengths alternate `L, L-1, L, …, L` (the "rectangle");
* from `s` on, each next row has one fewer entry (the bottom triangle), and `N = s + L - 1`;
* for all `i ≤ s - 2`, row `i + 2` is at least as long as row `i`. -/
theorem rectangle (n N L : ℕ) (hn : 1 ≤ n) (hN : NumRows n N) (hL : Longest n L) :
    ∃ f s, f ≤ s ∧ s < N ∧ (∀ i, i < f → rowLen n i < L) ∧
      (∀ k, f + 2 * k ≤ s → rowLen n (f + 2 * k) = L) ∧
      (∀ k, f + 2 * k + 1 ≤ s → rowLen n (f + 2 * k + 1) + 1 = L) ∧
      (∀ i, s ≤ i → i + 1 < N → rowLen n (i + 1) + 1 = rowLen n i) ∧
      (∀ i, i + 2 ≤ s → rowLen n i ≤ rowLen n (i + 2)) ∧ s + L = N + 1 := by
  obtain ⟨N', hN2, hN', h1, h2, h3, h4⟩ := len_facts n hn
  have eN : N = N' := by
    rcases Nat.lt_trichotomy N N' with h | h | h
    · exact absurd ((hN N).mp ((hN' N).mpr h)) (lt_irrefl _)
    · exact h
    · exact absurd ((hN' N').mp ((hN N').mpr h)) (lt_irrefl _)
  subst eN
  obtain ⟨L', f, s, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := combi2 (rowLen n) N hN2 h1 h2 h3 h4
  have eL : L = L' := by
    obtain ⟨i, hi⟩ := hL.2
    have := hL.1 s
    have := a1 i
    omega
  subst eL
  exact ⟨f, s, a2, a3, a4, a5, a6, a8, a9, a10⟩

end ChipFire

open ChipFire in
#print axioms rectangle
open ChipFire in
#print axioms numRows_le
open ChipFire in
#print axioms F_le_binom
open ChipFire in
#print axioms numRows_sq
open ChipFire in
#print axioms numRows_lt
open ChipFire in
#print axioms chips_le
