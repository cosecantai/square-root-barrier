import SquareRootBarrier.Main
import Mathlib.Data.Nat.Choose.Basic

/-! Strictness, uniqueness of the shifted expansion, and adjacent gap bounds. -/
noncomputable section
namespace SquareRootBarrier

variable {p q : RealRow} {m : ℤ} {d : ℕ} {B : ℝ}

/-- A nontrivial comparison is strict from the first free index through
the support of the upper row. -/
theorem Strong.strict (h : Strong B m d p q) (hB : 0 ≤ B) (hne : p ≠ q)
    {k : ℤ} (hk : m ≤ k) (hq : 0 < q k) : p k < q k := by
  have hm : p m < q m := (h.1.coeff m).lt_of_ne fun he => hne (h.rigid hB he)
  refine (h.1.coeff k).lt_of_ne fun he => ?_
  have hp := h.1.minor m k hk
  rw [he, mul_comm (q k)] at hp
  exact (not_lt.mpr hp) (mul_lt_mul_of_pos_right hm hq)

theorem basis_choose (B : ℝ) (m : ℤ) (j h : ℕ) :
    basis B m j (m + h) = (j.choose h : ℝ) * B^h := by
  induction j generalizing h with
  | zero =>
    cases h with
    | zero => simp [basis_start]
    | succ h =>
      change (if m + (↑(h+1) : ℤ) = m then (1:ℝ) else 0) = _
      rw [if_neg (by omega), Nat.choose_eq_zero_of_lt (by omega)]
      simp
  | succ j ih =>
    cases h with
    | zero => simp [basis_start]
    | succ h =>
      rw [basis_succ]
      unfold factor
      rw [show m + (↑(h+1) : ℤ) - 1 = m + h by omega, ih, ih, Nat.choose_succ_succ,
        Nat.cast_add, pow_succ]
      ring

/-- In the shifted expansion the last nonzero weight is detected by
the leading coefficient. -/
theorem expand_injective (hB : 0 < B) : Function.Injective (expand B m d) := by
  classical
  intro a b hab
  by_contra hne
  let S := Finset.univ.filter fun j => a j ≠ b j
  have hs : S.Nonempty := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let t := S.max' hs
  have ht := Finset.mem_filter.mp (S.max'_mem hs)
  have he := congrFun hab (m + t.val)
  simp only [expand, basis_choose] at he
  have hz := sub_eq_zero.mpr he
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single t] at hz
  · rw [← sub_mul, Nat.choose_self, Nat.cast_one, one_mul] at hz
    exact (mul_ne_zero (sub_ne_zero.mpr ht.2) (pow_ne_zero _ hB.ne')) hz
  · intro j hj hne'
    by_cases e : a j = b j
    · rw [e, sub_self]
    have hl : j < t := lt_of_le_of_ne (S.le_max' j (Finset.mem_filter.mpr ⟨hj,e⟩)) hne'
    rw [Nat.choose_eq_zero_of_lt (show j.val < t.val from hl)]
    simp
  · simp

/-- Bound between consecutive gaps. The factor on the right is zero
at the end of the permitted range. -/
theorem Cone.adjacent (hp : Cone B m d p) (hB : 0 ≤ B) (h : ℕ) :
    (h + 1 : ℝ) * p (m + ↑(h+1 : ℕ)) ≤ ((d-h : ℕ) : ℝ) * B * p (m + h) := by
  induction hp with
  | gen j hj =>
    rw [basis_choose, basis_choose, pow_succ]
    have he : (j.choose (h+1) : ℝ) * (h+1) = (j.choose h : ℝ) * ↑(j-h : ℕ) := by
      exact_mod_cast Nat.choose_succ_right_eq j h
    have hl : ((j-h : ℕ) : ℝ) ≤ ↑(d-h : ℕ) := by exact_mod_cast Nat.sub_le_sub_right hj h
    calc
      _ = (j.choose (h+1) : ℝ) * (h+1) * (B^h * B) := by ring
      _ ≤ (j.choose h : ℝ) * ↑(d-h : ℕ) * (B^h * B) := by
        rw [he]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
          (mul_nonneg (pow_nonneg hB _) hB)
      _ = _ := by ring
  | scale c hc _ ih =>
    dsimp only
    linarith only [mul_le_mul_of_nonneg_left ih hc]
  | plus _ _ hi hj =>
    dsimp only
    linarith only [hi,hj]

/-- Tilting both rows by the same nonnegative weights preserves the order
between probabilities of an upper set. The two sides are cross multiplied. -/
theorem Below.tails (hp : Below p q) (w : ℤ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (lo hi : Finset ℤ) (hcut : ∀ i ∈ lo, ∀ j ∈ hi, i ≤ j) :
    (∑ i ∈ lo, w i * q i) * (∑ j ∈ hi, w j * p j) ≤
      (∑ i ∈ lo, w i * p i) * (∑ j ∈ hi, w j * q j) := by
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi' => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have h := mul_le_mul_of_nonneg_left (hp.minor i j (hcut i hi' j hj))
    (mul_nonneg (hw i) (hw j))
  linarith only [h]

end SquareRootBarrier
