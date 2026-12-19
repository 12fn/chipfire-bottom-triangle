import Mathlib
import ChipFireCore

/-!
# The row process: shape, edge, row widths, termination, and the absence of the pattern down-down-up
-/

namespace ChipFire

/-- Row `r` of the floor-averaging process started from the value `c` at position `0`. -/
def U (c : ℤ) (r : ℕ) : ℤ → ℤ := step^[r] (delta c)

theorem U_zero (c : ℤ) : U c 0 = delta c := rfl

theorem U_succ (c : ℤ) (r : ℕ) : U c (r + 1) = step (U c r) := by
  unfold U; rw [Function.iterate_succ_apply']

theorem U_succ_apply (c : ℤ) (r : ℕ) (j : ℤ) : U c (r + 1) j = (U c r (j - 1) + U c r j) / 2 := by
  rw [U_succ]; rfl

theorem U_nonneg (c : ℤ) (hc : 0 ≤ c) (r : ℕ) (j : ℤ) : 0 ≤ U c r j := (iter_props c hc r).2.1 j

theorem U_bell (c : ℤ) (hc : 0 ≤ c) (r : ℕ) : Bell (U c r) := (iter_props c hc r).1

theorem U_rightFin (c : ℤ) (hc : 0 ≤ c) (r : ℕ) : RightFin (U c r) := (iter_props c hc r).2.2

theorem U_supp (c : ℤ) (r : ℕ) : ∀ j : ℤ, (j < 0 ∨ (r : ℤ) < j) → U c r j = 0 := by
  induction r with
  | zero =>
    intro j hj
    rw [U_zero]; unfold delta
    split_ifs with h
    · subst h; simp at hj
    · rfl
  | succ r ih =>
    intro j hj
    push_cast at hj
    rw [U_succ_apply, ih (j - 1) (by omega), ih j (by omega)]
    rfl

theorem U_symm (c : ℤ) (r : ℕ) : ∀ j : ℤ, U c r j = U c r (r - j) := by
  induction r with
  | zero =>
    intro j
    rw [U_zero]; unfold delta
    by_cases h : j = 0
    · subst h; simp
    · have : ¬ ((0 : ℕ) : ℤ) - j = 0 := by push_cast; omega
      rw [if_neg h, if_neg this]
  | succ r ih =>
    intro j
    rw [U_succ_apply, U_succ_apply, ih (j - 1), ih j]
    have e1 : ((r + 1 : ℕ) : ℤ) - j - 1 = r - j := by push_cast; ring
    have e2 : ((r + 1 : ℕ) : ℤ) - j = r - (j - 1) := by push_cast; ring
    rw [e1, e2, add_comm]

/-- Left end of the support of row `r` (when the row is nonzero). -/
def edge (c : ℤ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => if 2 ≤ U c r (edge c r) then edge c r else edge c r + 1

theorem edge_succ (c : ℤ) (r : ℕ) :
    edge c (r + 1) = if 2 ≤ U c r (edge c r) then edge c r else edge c r + 1 := rfl

/-- **Shape.** Row `r` is positive exactly on `[edge r, r - edge r]`. -/
theorem U_shape (c : ℤ) (hc : 1 ≤ c) (r : ℕ) :
    ∀ j : ℤ, 0 < U c r j ↔ ((edge c r : ℤ) ≤ j ∧ j ≤ r - edge c r) := by
  induction r with
  | zero =>
    intro j
    rw [U_zero]; unfold delta
    simp only [edge]
    by_cases h : j = 0
    · subst h; simp; omega
    · rw [if_neg h]
      constructor
      · intro h'; exact absurd h' (lt_irrefl _)
      · rintro ⟨h1, h2⟩; push_cast at h1 h2; omega
  | succ r ih =>
    intro j
    have hnn : ∀ j, 0 ≤ U c r j := U_nonneg c (by omega) r
    have hpos : ∀ j : ℤ, (edge c r : ℤ) ≤ j → j ≤ r - edge c r → 1 ≤ U c r j :=
      fun j h1 h2 => (ih j).mpr ⟨h1, h2⟩
    have hzer : ∀ j : ℤ, (j < (edge c r : ℤ) ∨ (r : ℤ) - edge c r < j) → U c r j = 0 := by
      intro j hj
      by_contra hne
      have h0 := hnn j
      have : 0 < U c r j := by omega
      have := (ih j).mp this
      omega
    have hsym := U_symm c r (edge c r)
    rw [U_succ_apply, edge_succ]
    split_ifs with h
    · -- the row grows
      have hne : (edge c r : ℤ) ≤ r - edge c r := ((ih _).mp (by omega)).2
      push_cast
      constructor
      · intro hp
        by_contra hcon
        have hj : j < (edge c r : ℤ) ∨ (r : ℤ) + 1 - edge c r < j := by omega
        rw [hzer (j - 1) (by omega), hzer j (by omega)] at hp
        simp at hp
      · rintro ⟨h1, h2⟩
        rcases (show j = (edge c r : ℤ) ∨ j = (r : ℤ) - edge c r + 1 ∨
            ((edge c r : ℤ) < j ∧ j ≤ r - edge c r) by omega) with e | e | e
        · subst e
          have := hzer ((edge c r : ℤ) - 1) (by omega)
          omega
        · subst e
          have z := hzer ((r : ℤ) - edge c r + 1) (by omega)
          have e' : (r : ℤ) - edge c r + 1 - 1 = r - edge c r := by ring
          rw [e', z, ← hsym]
          omega
        · have := hpos (j - 1) (by omega) (by omega)
          have := hpos j (by omega) (by omega)
          omega
    · -- the row shrinks
      push_cast
      constructor
      · intro hp
        by_contra hcon
        rcases (show j < (edge c r : ℤ) ∨ j = (edge c r : ℤ) ∨ j = (r : ℤ) - edge c r + 1 ∨
            (r : ℤ) - edge c r + 1 < j by omega) with e | e | e | e
        · rw [hzer (j - 1) (by omega), hzer j (by omega)] at hp
          simp at hp
        · subst e
          have := hzer ((edge c r : ℤ) - 1) (by omega)
          omega
        · subst e
          have z := hzer ((r : ℤ) - edge c r + 1) (by omega)
          have e' : (r : ℤ) - edge c r + 1 - 1 = r - edge c r := by ring
          rw [e', z, ← hsym] at hp
          omega
        · rw [hzer (j - 1) (by omega), hzer j (by omega)] at hp
          simp at hp
      · rintro ⟨h1, h2⟩
        have := hpos (j - 1) (by omega) (by omega)
        have := hpos j (by omega) (by omega)
        omega

/-- Width of row `r + 1` of the chip configuration (when it is at least `2`): `r + 2 - 2 * edge r`. -/
def W (c : ℤ) (r : ℕ) : ℤ := r + 2 - 2 * edge c r

theorem W_zero (c : ℤ) : W c 0 = 2 := by simp [W, edge]

theorem W_succ (c : ℤ) (r : ℕ) :
    W c (r + 1) = if 2 ≤ U c r (edge c r) then W c r + 1 else W c r - 1 := by
  unfold W
  rw [edge_succ]
  split_ifs <;> push_cast <;> ring

theorem W_ge_two_iff (c : ℤ) (hc : 1 ≤ c) (r : ℕ) : 2 ≤ W c r ↔ 0 < U c r (edge c r) := by
  rw [U_shape c hc r]
  unfold W
  constructor
  · intro h; omega
  · intro h; omega

theorem U_left_zero (c : ℤ) (hc : 1 ≤ c) (r : ℕ) (j : ℤ) (hj : j < edge c r) : U c r j = 0 := by
  by_contra hne
  have h0 := U_nonneg c (by omega) r j
  have : 0 < U c r j := by omega
  have := (U_shape c hc r j).mp this
  omega

/-- **No down-down-up.** The widths never go `w, w-1, w-2, w-1` (while the rows are nonzero). -/
theorem no_DDU (c : ℤ) (hc : 1 ≤ c) (r : ℕ) (h1 : W c (r + 1) = W c r - 1)
    (h2 : W c (r + 2) = W c r - 2) (h3 : W c (r + 3) = W c r - 1) (hne : 2 ≤ W c (r + 2)) : False := by
  have hc0 : (0 : ℤ) ≤ c := by omega
  -- first step: down
  have s1 := W_succ c r
  have hA : ¬ 2 ≤ U c r (edge c r) := by
    intro h; rw [if_pos h] at s1; omega
  have e1 : edge c (r + 1) = edge c r + 1 := by rw [edge_succ, if_neg hA]
  -- second step: down
  have s2 := W_succ c (r + 1)
  have hB : ¬ 2 ≤ U c (r + 1) (edge c (r + 1)) := by
    intro h; rw [if_pos h] at s2
    have : r + 1 + 1 = r + 2 := rfl
    rw [this] at s2; omega
  have e2 : edge c (r + 2) = edge c r + 2 := by
    have : edge c (r + 1 + 1) = edge c (r + 1) + 1 := by rw [edge_succ, if_neg hB]
    rw [e1] at this; exact this
  -- third step: up
  have s3 := W_succ c (r + 2)
  have hC : 2 ≤ U c (r + 2) (edge c (r + 2)) := by
    by_contra h; rw [if_neg h] at s3
    have : r + 2 + 1 = r + 3 := rfl
    rw [this] at s3; omega
  have p1 : 0 < U c r (edge c r) := (W_ge_two_iff c hc r).mp (by omega)
  have p2 : 0 < U c (r + 1) (edge c (r + 1)) := (W_ge_two_iff c hc (r + 1)).mp (by omega)
  have va : U c r (edge c r) = 1 := by omega
  have vb : U c (r + 1) (edge c (r + 1)) = 1 := by omega
  rw [e1] at vb
  rw [e2] at hC
  have n1 := U_nonneg c hc0 r ((edge c r : ℤ) + 1)
  have n2 := U_nonneg c hc0 r ((edge c r : ℤ) + 2)
  have z := U_left_zero c hc r ((edge c r : ℤ) - 1) (by omega)
  -- unfold the two steps
  have vb' : (U c r (edge c r) + U c r ((edge c r : ℤ) + 1)) / 2 = 1 := by
    have := U_succ_apply c r ((edge c r + 1 : ℕ) : ℤ)
    rw [vb] at this
    push_cast at this
    have e : (edge c r : ℤ) + 1 - 1 = edge c r := by ring
    rw [e] at this
    exact this.symm
  have hC' : 2 ≤ (1 + (U c r ((edge c r : ℤ) + 1) + U c r ((edge c r : ℤ) + 2)) / 2) / 2 := by
    have t1 : r + 2 = (r + 1) + 1 := rfl
    have := U_succ_apply c (r + 1) ((edge c r + 2 : ℕ) : ℤ)
    rw [← t1] at this
    rw [this] at hC
    push_cast at hC
    have e : (edge c r : ℤ) + 2 - 1 = edge c r + 1 := by ring
    rw [e] at hC
    have vb2 : U c (r + 1) ((edge c r : ℤ) + 1) = 1 := by
      have := vb; push_cast at this; exact this
    rw [vb2] at hC
    have := U_succ_apply c r ((edge c r : ℤ) + 2)
    rw [this] at hC
    have e' : (edge c r : ℤ) + 2 - 1 = edge c r + 1 := by ring
    rw [e'] at hC
    exact hC
  rw [va] at vb'
  rcases (show U c r ((edge c r : ℤ) + 1) = 1 ∨ U c r ((edge c r : ℤ) + 1) = 2 by omega) with v1 | v1
  · -- 1, 1, ≥ 5: contradicts bell shape
    have hD2 : D2 (U c r) (edge c r) < 0 := by
      unfold D2; rw [v1, va, z]; norm_num
    have hk := bell_key (U c r) (U_bell c hc0 r) (U_rightFin c hc0 r) (edge c r) hD2
      ((edge c r : ℤ) + 1) (by omega)
    unfold D1 at hk
    have e : (edge c r : ℤ) + 1 + 1 = edge c r + 2 := by ring
    rw [e, v1, va] at hk
    rw [v1] at hC'
    omega
  · -- 1, 2, ≥ 4: the pattern B_2
    have nb : ¬ IsB (U c r) (edge c r) 2 := no_isB c hc0 r (edge c r) 2 (le_refl _)
    apply nb
    refine ⟨fun j hj => U_left_zero c hc r j hj, ?_, ?_⟩
    · intro i hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · simpa using va
      · simpa using v1
    · rw [v1] at hC'
      push_cast
      omega

/-- Sum of row `r`. -/
def S (c : ℤ) (r : ℕ) : ℤ := ∑ j ∈ Finset.range (r + 1), U c r (j : ℤ)

theorem S_nonneg (c : ℤ) (hc : 0 ≤ c) (r : ℕ) : 0 ≤ S c r :=
  Finset.sum_nonneg (fun j _ => U_nonneg c hc r j)

theorem sum_pairs (c : ℤ) (r : ℕ) :
    ∑ j ∈ Finset.range (r + 2), (U c r ((j : ℤ) - 1) + U c r (j : ℤ)) = 2 * S c r := by
  rw [Finset.sum_add_distrib, Finset.sum_range_succ' (fun j : ℕ => U c r ((j : ℤ) - 1)),
    Finset.sum_range_succ (fun j : ℕ => U c r (j : ℤ)) (r + 1)]
  have z1 : U c r (((0 : ℕ) : ℤ) - 1) = 0 := U_supp c r _ (by simp)
  have z2 : U c r ((r + 1 : ℕ) : ℤ) = 0 := U_supp c r _ (by simp)
  rw [z1, z2]
  have : ∀ j : ℕ, U c r (((j + 1 : ℕ) : ℤ) - 1) = U c r (j : ℤ) := by
    intro j; congr 1; push_cast; ring
  simp only [this]
  unfold S
  ring

theorem S_succ_eq (c : ℤ) (r : ℕ) :
    2 * S c (r + 1) = ∑ j ∈ Finset.range (r + 2), 2 * ((U c r ((j : ℤ) - 1) + U c r (j : ℤ)) / 2) := by
  unfold S
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [U_succ_apply]

theorem S_le (c : ℤ) (r : ℕ) : S c (r + 1) ≤ S c r := by
  have h1 := S_succ_eq c r
  have h2 := sum_pairs c r
  have h3 : ∑ j ∈ Finset.range (r + 2), 2 * ((U c r ((j : ℤ) - 1) + U c r (j : ℤ)) / 2)
      ≤ ∑ j ∈ Finset.range (r + 2), (U c r ((j : ℤ) - 1) + U c r (j : ℤ)) := by
    apply Finset.sum_le_sum
    intro j _
    omega
  omega

theorem S_lt (c : ℤ) (hc : 1 ≤ c) (r : ℕ) (hW : 2 ≤ W c r) (h1 : U c r (edge c r) = 1) :
    S c (r + 1) < S c r := by
  have e1 := S_succ_eq c r
  have e2 := sum_pairs c r
  have h3 : ∑ j ∈ Finset.range (r + 2), 2 * ((U c r ((j : ℤ) - 1) + U c r (j : ℤ)) / 2)
      < ∑ j ∈ Finset.range (r + 2), (U c r ((j : ℤ) - 1) + U c r (j : ℤ)) := by
    apply Finset.sum_lt_sum
    · intro j _
      omega
    · refine ⟨edge c r, ?_, ?_⟩
      · rw [Finset.mem_range]
        unfold W at hW
        omega
      · have z := U_left_zero c hc r ((edge c r : ℤ) - 1) (by omega)
        rw [z, h1]
        norm_num
  omega

theorem reach_one (c : ℤ) (hc : 1 ≤ c) : ∀ e : ℕ, ∀ r : ℕ, 2 ≤ W c r → U c r (edge c r) = e →
    ∃ r', 2 ≤ W c r' ∧ U c r' (edge c r') = 1 ∧ S c r' ≤ S c r := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro r hW he
    have hp := (W_ge_two_iff c hc r).mp hW
    rcases (show e = 1 ∨ 2 ≤ e by omega) with h | h
    · subst h
      exact ⟨r, hW, by simpa using he, le_refl _⟩
    · have h2 : 2 ≤ U c r (edge c r) := by omega
      have ee : edge c (r + 1) = edge c r := by rw [edge_succ, if_pos h2]
      have hW' : 2 ≤ W c (r + 1) := by rw [W_succ, if_pos h2]; omega
      have z := U_left_zero c hc r ((edge c r : ℤ) - 1) (by omega)
      have hv : U c (r + 1) (edge c (r + 1)) = ((e / 2 : ℕ) : ℤ) := by
        rw [ee, U_succ_apply, z, he]
        push_cast
        simp
      obtain ⟨r', a, b, d⟩ := ih (e / 2) (by omega) (r + 1) hW' hv
      exact ⟨r', a, b, le_trans d (S_le c r)⟩

/-- **Termination.** Some row is zero. -/
theorem terminates (c : ℤ) (hc : 1 ≤ c) : ∃ r, W c r ≤ 1 := by
  have key : ∀ s : ℕ, ∀ r : ℕ, S c r ≤ s → ∃ r', W c r' ≤ 1 := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro r hS
      by_cases hW : W c r ≤ 1
      · exact ⟨r, hW⟩
      · have hp := (W_ge_two_iff c hc r).mp (by omega)
        obtain ⟨r', a, b, d⟩ := reach_one c hc (U c r (edge c r)).toNat r (by omega)
          (by rw [Int.toNat_of_nonneg (by omega)])
        have lt := S_lt c hc r' a b
        have nn := S_nonneg c (by omega) (r' + 1)
        exact ih (S c (r' + 1)).toNat (by omega) (r' + 1) (by rw [Int.toNat_of_nonneg nn])
  exact key (S c 0).toNat 0 (by rw [Int.toNat_of_nonneg (S_nonneg c (by omega) 0)])

theorem W_succ_of_le_one (c : ℤ) (hc : 1 ≤ c) (r : ℕ) (h : W c r ≤ 1) : W c (r + 1) = W c r - 1 := by
  have : ¬ 2 ≤ U c r (edge c r) := by
    intro h2
    have := (W_ge_two_iff c hc r).mpr (by omega)
    omega
  rw [W_succ, if_neg this]

theorem W_step (c : ℤ) (r : ℕ) : W c (r + 1) = W c r + 1 ∨ W c (r + 1) = W c r - 1 := by
  rw [W_succ]; split_ifs
  · left; rfl
  · right; rfl

end ChipFire

open ChipFire in
#print axioms no_DDU
open ChipFire in
#print axioms terminates
