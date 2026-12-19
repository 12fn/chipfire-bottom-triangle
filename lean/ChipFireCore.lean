import Mathlib

/-!
# Chip-firing on ℕ²: the one-dimensional core of Conjecture 7.3 of Inagaki–Khovanova–Luo (arXiv:2601.09125v2)

Firing counts along the rows `x + y = r` obey `u_{r+1}(j) = ⌊(u_r(j-1) + u_r(j)) / 2⌋` ("floor-averaging", `step`),
starting from a single nonzero entry. This file proves, for arbitrary integer sequences:

* `bell_step`  : floor-averaging preserves "bell shape" (the second differences contain no `(-,+,-)` subsequence);
* `isB_back`   : if `step v` starts `1,2,…,k, ≥ k+2` (`k ≥ 2`) then `v` starts `1,2,…,k+1, ≥ k+3`, one place to the left;
* `no_isB`     : no iterate of `step` on a one-point sequence starts `1,2,…,k, ≥ k+2` with `k ≥ 2`.
-/

namespace ChipFire

/-- One step of floor-averaging: `step v j = ⌊(v (j-1) + v j) / 2⌋`. -/
def step (v : ℤ → ℤ) : ℤ → ℤ := fun j => (v (j - 1) + v j) / 2

/-- Second difference. -/
def D2 (v : ℤ → ℤ) (i : ℤ) : ℤ := v (i + 1) - 2 * v i + v (i - 1)

/-- First difference. -/
def D1 (v : ℤ → ℤ) (i : ℤ) : ℤ := v (i + 1) - v i

/-- Bell shape: the second differences contain no `(-,+,-)` subsequence. -/
def Bell (v : ℤ → ℤ) : Prop :=
  ∀ i j k : ℤ, i < j → j < k → D2 v i < 0 → 0 < D2 v j → ¬ D2 v k < 0

/-- `v` vanishes to the right of some point. -/
def RightFin (v : ℤ → ℤ) : Prop := ∃ M : ℤ, ∀ j, M ≤ j → v j = 0

/-- `v` is zero left of `a`, then reads `1,2,…,k` at `a, …, a+k-1`, and is at least `k+2` at `a+k`. -/
def IsB (v : ℤ → ℤ) (a : ℤ) (k : ℕ) : Prop :=
  (∀ j, j < a → v j = 0) ∧ (∀ i : ℕ, i < k → v (a + i) = i + 1) ∧ (k : ℤ) + 2 ≤ v (a + k)

theorem D2_step (v : ℤ → ℤ) (i : ℤ) :
    D2 (step v) i = (v i + v (i + 1)) / 2 - 2 * ((v (i - 1) + v i) / 2) + (v (i - 2) + v (i - 1)) / 2 := by
  unfold D2 step
  have h1 : i + 1 - 1 = i := by ring
  have h2 : i - 1 - 1 = i - 2 := by ring
  rw [h1, h2]

/-- Local lemma, convex case. -/
theorem local_pos (a b c d : ℤ) (h1 : 0 ≤ c - 2 * b + a) (h2 : 0 ≤ d - 2 * c + b) :
    0 ≤ (c + d) / 2 - 2 * ((b + c) / 2) + (a + b) / 2 := by omega

/-- Local lemma, concave case. -/
theorem local_neg (a b c d : ℤ) (h1 : c - 2 * b + a ≤ 0) (h2 : d - 2 * c + b ≤ 0) :
    (c + d) / 2 - 2 * ((b + c) / 2) + (a + b) / 2 ≤ 0 := by omega

theorem D2_step_neg (v : ℤ → ℤ) (i : ℤ) (h : D2 (step v) i < 0) : D2 v (i - 1) < 0 ∨ D2 v i < 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  rw [D2_step] at h
  unfold D2 at h1 h2
  have e1 : i - 1 + 1 = i := by ring
  have e2 : i - 1 - 1 = i - 2 := by ring
  rw [e1, e2] at h1
  have := local_pos (v (i - 2)) (v (i - 1)) (v i) (v (i + 1)) h1 h2
  omega

theorem D2_step_pos (v : ℤ → ℤ) (i : ℤ) (h : 0 < D2 (step v) i) : 0 < D2 v (i - 1) ∨ 0 < D2 v i := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  rw [D2_step] at h
  unfold D2 at h1 h2
  have e1 : i - 1 + 1 = i := by ring
  have e2 : i - 1 - 1 = i - 2 := by ring
  rw [e1, e2] at h1
  have := local_neg (v (i - 2)) (v (i - 1)) (v i) (v (i + 1)) h1 h2
  omega

/-- **Bell shape is preserved by floor-averaging.** -/
theorem bell_step (v : ℤ → ℤ) (h : Bell v) : Bell (step v) := by
  intro i j k hij hjk hi hj hk
  rcases D2_step_neg v i hi with hi' | hi' <;>
  rcases D2_step_pos v j hj with hj' | hj' <;>
  rcases D2_step_neg v k hk with hk' | hk'
  · exact h (i - 1) (j - 1) (k - 1) (by omega) (by omega) hi' hj' hk'
  · exact h (i - 1) (j - 1) k (by omega) (by omega) hi' hj' hk'
  · by_cases e : j = k - 1
    · subst e; omega
    · exact h (i - 1) j (k - 1) (by omega) (by omega) hi' hj' hk'
  · exact h (i - 1) j k (by omega) (by omega) hi' hj' hk'
  · by_cases e : i = j - 1
    · subst e; omega
    · exact h i (j - 1) (k - 1) (by omega) (by omega) hi' hj' hk'
  · by_cases e : i = j - 1
    · subst e; omega
    · exact h i (j - 1) k (by omega) (by omega) hi' hj' hk'
  · by_cases e : j = k - 1
    · subst e; omega
    · exact h i j (k - 1) (by omega) (by omega) hi' hj' hk'
  · exact h i j k (by omega) (by omega) hi' hj' hk'

theorem step_nonneg (v : ℤ → ℤ) (h : ∀ j, 0 ≤ v j) : ∀ j, 0 ≤ step v j := by
  intro j
  unfold step
  have := h (j - 1); have := h j
  omega

theorem step_rightFin (v : ℤ → ℤ) (h : RightFin v) : RightFin (step v) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M + 1, fun j hj => ?_⟩
  unfold step
  rw [hM (j - 1) (by omega), hM j (by omega)]
  rfl

theorem D2_eq (v : ℤ → ℤ) (j : ℤ) : D2 v j = D1 v j - D1 v (j - 1) := by
  unfold D2 D1
  have e : j - 1 + 1 = j := by ring
  rw [e]; ring

/-- If all second differences on `(i, k]` are `≤ 0`, the first difference does not increase. -/
theorem D1_antitone (v : ℤ → ℤ) (i k : ℤ) (hik : i ≤ k) (h : ∀ j, i < j → j ≤ k → D2 v j ≤ 0) :
    D1 v k ≤ D1 v i := by
  induction k, hik using Int.leInduction with
  | base => exact le_refl _
  | succ k hk ih =>
    have h1 := ih (fun j hj hjk => h j hj (by omega))
    have h2 := h (k + 1) (by omega) (le_refl _)
    rw [D2_eq] at h2
    have e : k + 1 - 1 = k := by ring
    rw [e] at h2
    omega

/-- If all second differences on `(i, k]` are `≥ 0`, the first difference does not decrease. -/
theorem D1_monotone (v : ℤ → ℤ) (i k : ℤ) (hik : i ≤ k) (h : ∀ j, i < j → j ≤ k → 0 ≤ D2 v j) :
    D1 v i ≤ D1 v k := by
  induction k, hik using Int.leInduction with
  | base => exact le_refl _
  | succ k hk ih =>
    have h1 := ih (fun j hj hjk => h j hj (by omega))
    have h2 := h (k + 1) (by omega) (le_refl _)
    rw [D2_eq] at h2
    have e : k + 1 - 1 = k := by ring
    rw [e] at h2
    omega

/-- **Key consequence of bell shape.** After a negative second difference at `i`, every later first
difference is at most `max (D1 v i) 0`. -/
theorem bell_key (v : ℤ → ℤ) (hb : Bell v) (hf : RightFin v) (i : ℤ) (hi : D2 v i < 0)
    (k : ℤ) (hik : i < k) : D1 v k ≤ D1 v i ∨ D1 v k ≤ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  -- some j in (i, k] has positive second difference
  have hj : ∃ j, i < j ∧ j ≤ k ∧ 0 < D2 v j := by
    by_contra hn
    push Not at hn
    have := D1_antitone v i k (le_of_lt hik) (fun j a b => hn j a b)
    omega
  obtain ⟨j, hij, hjk, hjpos⟩ := hj
  obtain ⟨M, hM⟩ := hf
  -- some l in (k, max M (k+1)] has negative second difference
  have hl : ∃ l, k < l ∧ l ≤ max M (k + 1) ∧ D2 v l < 0 := by
    by_contra hn
    push Not at hn
    have h3 := D1_monotone v k (max M (k + 1)) (by omega) (fun j a b => hn j a b)
    have h4 : D1 v (max M (k + 1)) = 0 := by
      unfold D1
      rw [hM _ (by omega), hM _ (by omega)]
      ring
    omega
  obtain ⟨l, hkl, _, hlneg⟩ := hl
  exact hb i j l hij (by omega) hi hjpos hlneg

/-- If all first differences after `i` are at most `c`, then `v` grows at most linearly after `i+1`. -/
theorem growth (v : ℤ → ℤ) (i c : ℤ) (h : ∀ k, i < k → D1 v k ≤ c) (m : ℕ) :
    v (i + 1 + m) ≤ v (i + 1) + c * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := h (i + 1 + m) (by omega)
    unfold D1 at h1
    have e : i + 1 + ((m + 1 : ℕ) : ℤ) = i + 1 + (m : ℤ) + 1 := by push_cast; ring
    rw [e]
    push_cast
    nlinarith

/-- **Backward propagation of the pattern `1,2,…,k, ≥ k+2`.** -/
theorem isB_back (v : ℤ → ℤ) (hb : Bell v) (hnn : ∀ j, 0 ≤ v j) (hf : RightFin v)
    (b : ℤ) (k : ℕ) (hk : 2 ≤ k) (hB : IsB (step v) b k) : IsB v (b - 1) (k + 1) := by
  obtain ⟨hz, hs, hbig⟩ := hB
  have sdef : ∀ j, step v j = (v (j - 1) + v j) / 2 := fun j => rfl
  have hsb : step v b = 1 := by simpa using hs 0 (by omega)
  have hsb1 : step v (b + 1) = 2 := by
    have := hs 1 (by omega)
    simpa using this
  -- v vanishes left of b - 1
  have hzero : ∀ p, p < b - 1 → v p = 0 := by
    intro p hp
    by_contra hne
    have hp1 : 1 ≤ v p := by have := hnn p; omega
    have z1 := hz p (by omega)
    have z2 := hz (p + 1) (by omega)
    rw [sdef] at z1 z2
    have e : p + 1 - 1 = p := by ring
    rw [e] at z2
    have n1 := hnn (p - 1); have n2 := hnn (p + 1)
    have hvp : v p = 1 := by omega
    have hvm : v (p - 1) = 0 := by omega
    have hvq : v (p + 1) = 0 := by omega
    have hD2 : D2 v p < 0 := by unfold D2; omega
    have hD1 : D1 v p = -1 := by unfold D1; omega
    have hle : ∀ k', p < k' → D1 v k' ≤ 0 := by
      intro k' hk'
      rcases bell_key v hb hf p hD2 k' hk' with h | h <;> omega
    have g1 := growth v p 0 hle (b - 1 - (p + 1)).toNat
    have g2 := growth v p 0 hle (b - (p + 1)).toNat
    have t1 : p + 1 + ((b - 1 - (p + 1)).toNat : ℤ) = b - 1 := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    have t2 : p + 1 + ((b - (p + 1)).toNat : ℤ) = b := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    rw [t1] at g1
    rw [t2] at g2
    have n3 := hnn (b - 1); have n4 := hnn b
    rw [sdef] at hsb
    omega
  have hva : v (b - 1) = 0 ∨ v (b - 1) = 1 := by
    have z := hz (b - 1) (by omega)
    rw [sdef] at z
    have e : b - 1 - 1 = b - 2 := by ring
    rw [e, hzero (b - 2) (by omega)] at z
    have := hnn (b - 1)
    omega
  have hbigv : (k : ℤ) + 2 ≤ (v (b + k - 1) + v (b + k)) / 2 := by
    have := hbig
    rw [sdef] at this
    exact this
  rcases hva with hva | hva
  · -- "short predecessor": impossible
    exfalso
    rw [sdef] at hsb hsb1
    have e : b + 1 - 1 = b := by ring
    rw [e] at hsb1
    rw [hva] at hsb
    have n1 := hnn (b + 1)
    have hD2 : D2 v b < 0 := by unfold D2; omega
    have hD1 : D1 v b ≤ 1 := by unfold D1; omega
    have hle : ∀ k', b < k' → D1 v k' ≤ 1 := by
      intro k' hk'
      rcases bell_key v hb hf b hD2 k' hk' with h | h <;> omega
    have g1 := growth v b 1 hle (k - 2)
    have g2 := growth v b 1 hle (k - 1)
    have t1 : b + 1 + ((k - 2 : ℕ) : ℤ) = b + k - 1 := by
      have : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
      rw [this]; ring
    have t2 : b + 1 + ((k - 1 : ℕ) : ℤ) = b + k := by
      have : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      rw [this]; ring
    rw [t1] at g1
    rw [t2] at g2
    have c1 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
    have c2 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    rw [c1] at g1
    rw [c2] at g2
    omega
  · -- "long predecessor": v reads 1,2,…,k+1 from b-1
    have hstair : ∀ i : ℕ, i ≤ k → ∀ i' : ℕ, i' ≤ i → v (b - 1 + i') = i' + 1 := by
      intro i
      induction i with
      | zero =>
        intro _ i' hi'
        have : i' = 0 := by omega
        subst this
        simpa using hva
      | succ i ih =>
        intro hik i' hi'
        rcases Nat.lt_or_ge i' (i + 1) with hlt | hge
        · exact ih (by omega) i' (by omega)
        · have hi'eq : i' = i + 1 := by omega
          subst hi'eq
          have hi := ih (by omega) i (le_refl _)
          have hsi := hs i (by omega)
          rw [sdef] at hsi
          have e1 : b + (i : ℤ) - 1 = b - 1 + i := by ring
          rw [e1, hi] at hsi
          have e2 : b - 1 + ((i + 1 : ℕ) : ℤ) = b + i := by push_cast; ring
          rw [e2]
          have n1 := hnn (b + i)
          have hcases : v (b + i) = i + 1 ∨ v (b + i) = i + 2 := by omega
          rcases hcases with hc | hc
          · exfalso
            have hprev : v (b - 1 + i - 1) = i := by
              rcases Nat.eq_zero_or_pos i with h0 | hpos
              · subst h0
                have := hzero (b - 2) (by omega)
                have e : b - 1 + ((0 : ℕ) : ℤ) - 1 = b - 2 := by push_cast; ring
                rw [e]; simpa using this
              · have hp := ih (by omega) (i - 1) (by omega)
                have c : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
                rw [c] at hp
                have e : b - 1 + (i : ℤ) - 1 = b - 1 + ((i : ℤ) - 1) := by ring
                rw [e, hp]; ring
            have e3 : b - 1 + (i : ℤ) + 1 = b + i := by ring
            have hD2 : D2 v (b - 1 + i) < 0 := by
              unfold D2; rw [e3, hc, hi, hprev]; omega
            have hD1 : D1 v (b - 1 + i) = 0 := by
              unfold D1; rw [e3, hc, hi]; ring
            have hle : ∀ k', b - 1 + (i : ℤ) < k' → D1 v k' ≤ 0 := by
              intro k' hk'
              rcases bell_key v hb hf _ hD2 k' hk' with h | h <;> omega
            have g1 := growth v (b - 1 + i) 0 hle (k - i - 1)
            have g2 := growth v (b - 1 + i) 0 hle (k - i)
            have c1 : ((k - i - 1 : ℕ) : ℤ) = (k : ℤ) - i - 1 := by omega
            have c2 : ((k - i : ℕ) : ℤ) = (k : ℤ) - i := by omega
            rw [c1] at g1
            rw [c2] at g2
            have t1 : b - 1 + (i : ℤ) + 1 + ((k : ℤ) - i - 1) = b + k - 1 := by ring
            have t2 : b - 1 + (i : ℤ) + 1 + ((k : ℤ) - i) = b + k := by ring
            rw [t1, e3, hc] at g1
            rw [t2, e3, hc] at g2
            omega
          · rw [hc]; push_cast; ring
    have hk1 := hstair k (le_refl _) k (le_refl _)
    have e4 : b + (k : ℤ) - 1 = b - 1 + k := by ring
    rw [e4, hk1] at hbigv
    refine ⟨hzero, fun i hi => hstair k (le_refl _) i (by omega), ?_⟩
    have e5 : b - 1 + ((k + 1 : ℕ) : ℤ) = b + k := by push_cast; ring
    rw [e5]
    push_cast
    omega

/-- The one-point sequence with value `c` at `0`. -/
def delta (c : ℤ) : ℤ → ℤ := fun j => if j = 0 then c else 0

theorem delta_bell (c : ℤ) (hc : 0 ≤ c) : Bell (delta c) := by
  intro i j k hij hjk hi _ hk
  have hi0 : i = 0 := by
    unfold D2 delta at hi
    split_ifs at hi <;> omega
  have hk0 : k = 0 := by
    unfold D2 delta at hk
    split_ifs at hk <;> omega
  omega

theorem iter_props (c : ℤ) (hc : 0 ≤ c) (r : ℕ) :
    Bell (step^[r] (delta c)) ∧ (∀ j, 0 ≤ step^[r] (delta c) j) ∧ RightFin (step^[r] (delta c)) := by
  induction r with
  | zero =>
    refine ⟨delta_bell c hc, fun j => ?_, ⟨1, fun j hj => ?_⟩⟩
    · simp only [Function.iterate_zero, id]; unfold delta; split_ifs <;> omega
    · simp only [Function.iterate_zero, id]; unfold delta; split_ifs <;> omega
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨bell_step _ ih.1, step_nonneg _ ih.2.1, step_rightFin _ ih.2.2⟩

/-- **No row of the floor-averaging process started from one point reads `1,2,…,k, ≥ k+2` with `k ≥ 2`.** -/
theorem no_isB (c : ℤ) (hc : 0 ≤ c) (r : ℕ) : ∀ (a : ℤ) (k : ℕ), 2 ≤ k → ¬ IsB (step^[r] (delta c)) a k := by
  induction r with
  | zero =>
    intro a k hk hB
    obtain ⟨_, hs, _⟩ := hB
    have h0 := hs 0 (by omega)
    have h1 := hs 1 (by omega)
    simp only [Function.iterate_zero, id] at h0 h1
    unfold delta at h0 h1
    split_ifs at h0 h1 <;> simp at h0 h1 <;> omega
  | succ r ih =>
    intro a k hk hB
    rw [Function.iterate_succ_apply'] at hB
    obtain ⟨h1, h2, h3⟩ := iter_props c hc r
    exact ih (a - 1) (k + 1) (by omega) (isB_back _ h1 h2 h3 a k hk hB)

end ChipFire

open ChipFire in
#print axioms bell_step
open ChipFire in
#print axioms isB_back
open ChipFire in
#print axioms no_isB
