import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Alternating coordinates forced by power sums. We work with two sorted lists
and a separating derivative, avoiding any regularity assumption on the roots. -/
namespace SquareRootBarrier
open Polynomial Finset
noncomputable section

variable {n : ℕ} {x y : Fin n → ℝ}

def Run (x y : Fin n → ℝ) (a : Fin n) (m : ℕ) : Prop :=
  ∃ f : Fin m → Fin n, StrictMono f ∧ (∀ i, a ≤ f i) ∧
    ∀ i, if Even i.val then x (f i) < y (f i) else y (f i) < x (f i)

theorem cons_run {a b : Fin n} {m : ℕ} (ha : x a < y a) (hab : a < b)
    (h : Run y x b m) : Run x y a (m+1) := by
  obtain ⟨f,hf,hb,hs⟩ := h
  let g : Fin (m+1) → Fin n := Fin.cons a f
  refine ⟨g,?_,?_,?_⟩
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp
    · rename_i j
      intro _
      simpa [g] using hab.trans_le (hb j)
    · simp
    · rename_i i j
      simpa [g] using (@hf i j)
  · intro i
    cases i using Fin.cases
    · simp [g]
    · rename_i i
      simpa [g] using (hab.trans_le (hb i)).le
  · intro i
    cases i using Fin.cases
    · simpa [g] using ha
    · rename_i i
      simp only [g, Fin.cons_succ, Fin.val_succ, Nat.even_add_one, ite_not]
      exact hs i

def Separates (x y : Fin n → ℝ) (a : Fin n) (P : ℝ[X]) : Prop :=
  (∀ t, t < y a → 0 < P.eval t) ∧
  ∀ i, a ≤ i → ∀ t, (x i < t → t < y i → 0 < P.eval t) ∧
    (y i < t → t < x i → P.eval t < 0)

theorem run_or_separator (hx : Monotone x) (hy : Monotone y)
    (a : Fin n) (ha : x a < y a) (k : ℕ) :
    Run x y a (k+1) ∨ ∃ P : ℝ[X], P.natDegree < k ∧ Separates x y a P := by
  induction k generalizing x y a with
  | zero =>
    left
    refine ⟨fun _ => a, ?_, fun _ => le_rfl, ?_⟩
    · intro i j h; omega
    · intro i; have : i = 0 := by omega
      simpa [this] using ha
  | succ k ih =>
    let s := univ.filter fun i => a ≤ i ∧ y i < x i
    by_cases hn : s.Nonempty
    · let b := s.min' hn
      have hb : a ≤ b ∧ y b < x b := (mem_filter.mp (min'_mem s hn)).2
      have hab : a < b := lt_of_le_of_ne hb.1 (by intro e; rw [e] at ha; exact ha.asymm hb.2)
      have first (i) (hi : a ≤ i) (hib : i < b) : x i ≤ y i := by
        by_contra! h
        exact (not_le_of_gt hib) (min'_le s i (mem_filter.mpr ⟨mem_univ _,hi,h⟩))
      rcases ih hy hx b hb.2 with h|⟨P,hdeg,hpre,hP⟩
      · exact Or.inl (cons_run ha hab h)
      right
      refine ⟨(C (y b) - X) * P, ?_, ?_⟩
      · apply lt_of_le_of_lt (natDegree_mul_le)
        have h : (C (y b) - X).natDegree ≤ 1 :=
          by exact (natDegree_sub_le _ _).trans (by simp)
        omega
      have pos (t : ℝ) (ht : t < y b) : 0 < ((C (y b) - X)*P).eval t := by
        simp only [eval_mul, eval_sub, eval_C, eval_X]
        exact mul_pos (sub_pos.mpr ht) (hpre t (ht.trans hb.2))
      refine ⟨fun t ht => pos t (ht.trans_le (hy hab.le)), ?_⟩
      intro i hi t
      rcases lt_or_ge i b with hib|hib
      · exact ⟨fun _ ht => pos t (ht.trans_le (hy hib.le)),fun h1 h2 =>
          False.elim ((first i hi hib).not_gt (h1.trans h2))⟩
      simp only [eval_mul, eval_sub, eval_C, eval_X]
      constructor
      · intro h1 h2
        have ht := (hb.2.trans_le (hx hib)).trans h1
        exact mul_pos_of_neg_of_neg (sub_neg.mpr ht) ((hP i hib t).2 h1 h2)
      · intro h1 h2
        exact mul_neg_of_neg_of_pos (sub_neg.mpr ((hy hib).trans_lt h1))
          ((hP i hib t).1 h1 h2)
    · right
      refine ⟨1, by simp, fun t _ => by simp, ?_⟩
      intro i hi t
      exact ⟨fun _ _ => by simp, fun h1 h2 => False.elim
        (hn ⟨i,mem_filter.mpr ⟨mem_univ _,hi,h1.trans h2⟩⟩)⟩

def primitive (P : ℝ[X]) (z : ℝ) :=
  ∑ j ∈ range (P.natDegree+1), (P.coeff j / (↑(j+1 : ℕ) : ℝ)) * z^(j+1)

theorem primitive_deriv (P : ℝ[X]) (t : ℝ) :
    HasDerivAt (primitive P) (P.eval t) t := by
  rw [eval_eq_sum_range]
  unfold primitive
  apply HasDerivAt.fun_sum
  intro j _
  have hz : (↑(j+1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h := (hasDerivAt_pow (j+1) t).const_mul (P.coeff j / (↑(j+1 : ℕ) : ℝ))
  rw [Nat.add_sub_cancel, ← mul_assoc, div_mul_cancel₀ _ hz] at h
  exact h

theorem integral_strict (P : ℝ[X]) {a b : ℝ} (hab : a < b)
    (h : ∀ t, a < t → t < b → 0 < P.eval t) :
    primitive P a < primitive P b := by
  have hc : Continuous (primitive P) := continuous_iff_continuousAt.mpr
    (fun t => (primitive_deriv P t).continuousAt)
  have hd : ∀ t ∈ interior (Set.Icc a b), 0 < deriv (primitive P) t := by
    rw [interior_Icc]
    intro t ht
    rw [(primitive_deriv P t).deriv]
    exact h t ht.1 ht.2
  exact strictMonoOn_of_deriv_pos (convex_Icc a b) hc.continuousOn hd
    (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab

theorem oriented_run {k : ℕ} (hx : Monotone x) (hy : Monotone y)
    (a : Fin n) (ha : x a < y a) (hpre : ∀ i, i < a → x i = y i)
    (hm : ∀ j : ℕ, j ≤ k → ∑ i, x i ^ j = ∑ i, y i ^ j) :
    Run x y a (k+1) := by
  rcases run_or_separator hx hy a ha k with r|⟨P,hdeg,_,hp⟩
  · exact r
  have he : ∑ i, primitive P (x i) = ∑ i, primitive P (y i) := by
    unfold primitive
    rw [sum_comm, sum_comm (s:=univ) (t:=range (P.natDegree+1)) (f:=fun i j =>
      P.coeff j / (↑(j+1 : ℕ) : ℝ) * y i ^ (j+1))]
    apply sum_congr rfl
    intro j hj
    rw [← mul_sum, ← mul_sum, hm _ (by have := mem_range.mp hj; omega)]
  exfalso
  apply ne_of_lt _ he
  apply sum_lt_sum
  · intro i _
    rcases lt_or_ge i a with hi | hi
    · rw [hpre i hi]
    rcases lt_trichotomy (x i) (y i) with h | h | h
    · exact (integral_strict P h (fun t => (hp i hi t).1)).le
    · rw [h]
    · have hneg := integral_strict (-P) h (fun t ht1 ht2 => by
        rw [eval_neg]; exact neg_pos.mpr ((hp i hi t).2 ht1 ht2))
      simpa [primitive, neg_div, Finset.sum_neg_distrib] using hneg.le
  · exact ⟨a,mem_univ a,integral_strict P ha (fun t => (hp a le_rfl t).1)⟩

theorem alternating {k : ℕ} (hx : Monotone x) (hy : Monotone y)
    (hne : x ≠ y) (hm : ∀ j : ℕ, j ≤ k → ∑ i, x i ^ j = ∑ i, y i ^ j) :
    (∃ a, Run x y a (k+1)) ∨ (∃ a, Run y x a (k+1)) := by
  let s := univ.filter fun i => x i ≠ y i
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let a := s.min' hs
  have ha := (mem_filter.mp (min'_mem s hs)).2
  have he : ∀ i, i < a → x i = y i := by
    intro i hi; by_contra h
    exact (not_le_of_gt hi) (min'_le s i (mem_filter.mpr ⟨mem_univ _,h⟩))
  rcases lt_or_gt_of_ne ha with h|h
  · exact Or.inl ⟨a,oriented_run hx hy a h he hm⟩
  · exact Or.inr ⟨a,oriented_run hy hx a h (fun i hi => (he i hi).symm)
      (fun j hj => (hm j hj).symm)⟩

end
end SquareRootBarrier
