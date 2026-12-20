import SquareRootBarrier.Family
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Data.List.Sort

noncomputable section
namespace SquareRootBarrier
open Polynomial Finset
variable {n m : ℕ} {B : ℝ} {x y : Fin n → ℝ}

def row (l : List ℝ) : RealRow := common l (unitRow 0)

def poly (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X + C (x i))

theorem row_out (l : List ℝ) (i : ℤ) (hi : i < 0 ∨ (l.length:ℤ) < i) :
    row l i = 0 := by
  induction l generalizing i with
  | nil =>
    change (if i = 0 then (1:ℝ) else 0) = 0
    rw [if_neg (by simp at hi; omega)]
  | cons a l ih =>
    change row l i + a * row l (i-1) = 0
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hi
    rw [ih i (by omega), ih (i-1) (by omega)]
    simp

theorem row_append (l r : List ℝ) : row (l ++ r) = common l (row r) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change factor a (row (l++r)) = factor a (common l (row r))
    rw [ih]

theorem row_perm {l r : List ℝ} (h : l.Perm r) : row l = row r := by
  induction h with
  | nil => rfl
  | cons a h ih => exact congrArg (factor a) ih
  | swap a b l =>
    change factor b (factor a (row l)) = factor a (factor b (row l))
    funext i; unfold factor; ring
  | trans _ _ ha hb => exact ha.trans hb

theorem sorted {p : RealRow} (hp : p ∈ products B n) :
    ∃ x : Fin n → ℝ, Monotone x ∧ (∀ i, x i ∈ Set.Icc 0 B) ∧ p = row (List.ofFn x) := by
  obtain ⟨l,len,hx,rfl⟩ := (products_iff n).mp hp
  let s := (l : Multiset ℝ).sort (· ≤ ·)
  have h : s.Perm l := Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)
  have H : List.Pairwise (· ≤ ·) s := Multiset.pairwise_sort _ _
  have size : s.length = n := h.length_eq.trans len
  clear len
  subst n
  refine ⟨s.get, ?_, ?_, ?_⟩
  · intro i j hij
    rcases hij.eq_or_lt with e|e
    · rw [e]
    exact List.pairwise_iff_get.mp H i j e
  · intro i; exact hx _ (h.mem_iff.mp (List.get_mem s i))
  · rw [List.ofFn_get]; exact (row_perm h).symm

theorem coeff_rev (l : List ℝ) (k : ℕ) :
    ((l.map fun a => X + C a).prod : ℝ[X]).coeff k = row l ((l.length:ℤ) - k) := by
  induction l generalizing k with
  | nil =>
    simp [coeff_one, row, common, unitRow]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, add_mul, coeff_add, coeff_C_mul, ih]
    cases k with
    | zero =>
      rw [coeff_X_mul_zero, List.length_cons]
      change _ = row l _ + a * row l _
      rw [row_out l ((↑(l.length+1):ℤ) - ↑(0:ℕ)) (by omega)]
      congr 3; omega
    | succ k =>
      rw [coeff_X_mul, ih, List.length_cons]
      simp only [row, common, factor, Nat.cast_succ]
      congr 2 <;> try omega
      all_goals (congr 1; omega)

theorem coeff_poly (x : Fin n → ℝ) (k : ℕ) :
    (poly x).coeff k = row (List.ofFn x) (n - (k:ℤ)) := by
  simpa [List.map_ofFn, List.prod_ofFn, Function.comp_def, poly] using
    coeff_rev (List.ofFn x) k

theorem esymm_row (x : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) :
    MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) ℝ k) = row (List.ofFn x) k := by
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  have hv := Multiset.prod_X_add_C_coeff' (univ : Finset (Fin n)).val x
    (k:=n-k) (by simp)
  rw [show (univ : Finset (Fin n)).val.card = n by simp, Nat.sub_sub_self hk] at hv
  rw [← hv]
  change (poly x).coeff (n-k) = _
  rw [coeff_poly, show (n:ℤ) - ↑(n-k) = k by omega]

theorem power_eq (hm : m ≤ n)
    (he : ∀ i : ℤ, i < m → row (List.ofFn x) i = row (List.ofFn y) i)
    (j : ℕ) (hj : j < m) : ∑ i, x i ^ j = ∑ i, y i ^ j := by
  have E (k : ℕ) (hk : k < m) : MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) ℝ k) =
      MvPolynomial.aeval y (MvPolynomial.esymm (Fin n) ℝ k) := by
    rw [esymm_row x _ (by omega), esymm_row y _ (by omega), he _ (by omega)]
  suffices H : MvPolynomial.aeval x (MvPolynomial.psum (Fin n) ℝ j) =
      MvPolynomial.aeval y (MvPolynomial.psum (Fin n) ℝ j) by
    simpa [MvPolynomial.psum] using H
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hz : j = 0
    · simp [hz, MvPolynomial.psum]
    rw [MvPolynomial.psum_eq_mul_esymm_sub_sum _ _ j (by omega)]
    simp only [map_sub, map_mul, map_neg, map_pow, map_one, map_natCast, map_sum, E j hj]
    congr 1
    apply sum_congr rfl
    intro a ha
    obtain ⟨had,h1,h2⟩ := mem_filter.mp ha
    have := mem_antidiagonal.mp had
    rw [E a.1 (by omega), ih a.2 (by omega) (by omega)]

end SquareRootBarrier
