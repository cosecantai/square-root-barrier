import SquareRootBarrier.Main
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Spectral form of the comparison theorem. The functions in this file
are sorted lists of real numbers, with multiplicity. No graph hypothesis
is needed for the spectral inequality. -/
noncomputable section
namespace SquareRootBarrier

open Finset
variable {n m : ℕ} {x y : Fin n → ℝ} {B : ℝ}

/-- Newton's identity after all lower-order terms cancel. -/
theorem newton_gap (hj : 0 < m) (hn : m ≤ n)
    (he : ∀ k : ℕ, k < m → row (List.ofFn x) k = row (List.ofFn y) k)
    (hp : ∀ k : ℕ, k < m → ∑ i, x i ^ k = ∑ i, y i ^ k) :
    ∑ i, x i ^ m - ∑ i, y i ^ m =
      (-1:ℝ) ^ (m+1) * m * (row (List.ofFn x) m - row (List.ofFn y) m) := by
  have N (z : Fin n → ℝ) :
      ∑ i, z i ^ m = (-1:ℝ) ^ (m+1) * m * row (List.ofFn z) m -
        ∑ a ∈ (antidiagonal m).filter (fun a => a.1 ∈ Set.Ioo 0 m),
        (-1:ℝ)^a.1 * row (List.ofFn z) a.1 * ∑ i, z i ^ a.2 := by
    have hh := congrArg (MvPolynomial.aeval z)
      (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin n) ℝ m hj)
    simp only [map_sub,map_mul,map_neg,map_pow,map_one,map_natCast,map_sum,
      esymm_row z m hn] at hh
    simp only [MvPolynomial.psum,map_sum,map_pow,MvPolynomial.aeval_X] at hh
    rw [hh]
    congr 1
    apply sum_congr rfl
    intro a ha
    have h := (mem_filter.mp ha).2.2
    rw [esymm_row z a.1 (by omega)]
  rw [N x, N y]
  have eq : (∑ a ∈ (antidiagonal m).filter (fun a => a.1 ∈ Set.Ioo 0 m),
        (-1:ℝ)^a.1 * row (List.ofFn x) a.1 * ∑ i, x i ^ a.2) =
      (∑ a ∈ (antidiagonal m).filter (fun a => a.1 ∈ Set.Ioo 0 m),
        (-1:ℝ)^a.1 * row (List.ofFn y) a.1 * ∑ i, y i ^ a.2) := by
    apply sum_congr rfl
    intro a ha
    obtain ⟨had,h1,h2⟩ := mem_filter.mp ha
    have := mem_antidiagonal.mp had
    rw [he _ h2,hp _ (by omega)]
  rw [eq]
  ring

theorem initial_of_powers (hn : m ≤ n+1)
    (hp : ∀ k : ℕ, k < m → ∑ i, x i ^ k = ∑ i, y i ^ k) :
    ∀ i : ℤ, i < m → row (List.ofFn x) i = row (List.ofFn y) i := by
  have H : ∀ k : ℕ, k < m → row (List.ofFn x) k = row (List.ofFn y) k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases h0 : k = 0
      · subst k
        rw [← esymm_row x _ (by omega), ← esymm_row y _ (by omega)]
        simp
      have he := newton_gap (Nat.pos_of_ne_zero h0) (show k ≤ n by omega)
        (x:=x) (y:=y) (fun j hj => ih j hj (by omega)) (fun j hj => hp j (by omega))
      rw [hp k hk,sub_self] at he
      have hz : (-1:ℝ)^(k+1) * k ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num))
        (Nat.cast_ne_zero.mpr h0)
      exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hz)
  intro i hi
  by_cases h0 : i < 0
  · rw [row_out _ _ (Or.inl h0),row_out _ _ (Or.inl h0)]
  simpa [Int.toNat_of_nonneg (le_of_not_gt h0)] using H i.toNat (by omega)

/-- In even order we count interior values. In odd order we count all
positive values, including the upper endpoint. -/
def Sparse (B : ℝ) (m : ℕ) (y : Fin n → ℝ) : Prop :=
  ∃ S : Finset ℝ, S.card < (m+1)/2 ∧
    ∀ i, 0 < y i → (Even m → y i < B) → y i ∈ S

theorem sparse_excludes (hx : Monotone x) (hy : Monotone y)
    (bx : ∀ i, x i ∈ Set.Icc 0 B) (hs : Sparse B m y) : ¬ ∃ a, Run x y a m := by
  rintro ⟨a,f,hf,_,h⟩
  obtain ⟨S,hlen,hS⟩ := hs
  let idx : Fin ((m+1)/2) → Fin m := fun i => ⟨2*i.val, by omega⟩
  have pos (i) : x (f (idx i)) < y (f (idx i)) := by
    have he : Even (idx i).val := ⟨i.val,by simp [idx,two_mul]⟩
    simpa only [if_pos he] using h (idx i)
  have next (i : Fin ((m+1)/2)) (hi : 2*i.val+1 < m) :
      y (f (idx i)) < x (f ⟨2*i.val+1,hi⟩) := by
    let j : Fin m := ⟨2*i.val+1,hi⟩
    have hj : ¬ Even j.val := by
      rw [show j.val = 2*i.val+1 by rfl,Nat.even_add_one]
      exact not_not.mpr ⟨i.val,by omega⟩
    exact (hy (hf (show idx i < j from Nat.lt_succ_self _)).le).trans_lt
      (by simpa only [if_neg hj] using h j)
  have mem (i) : y (f (idx i)) ∈ S := by
    apply hS _ ((bx _).1.trans_lt (pos i))
    rintro ⟨k,hk⟩
    exact (next i (by omega)).trans_le (bx _).2
  have mono : StrictMono (fun i => y (f (idx i))) := by
    intro i j hij
    have hi : 2*i.val+1 < m := by omega
    have hle : (⟨2*i.val+1,hi⟩ : Fin m) ≤ idx j := by
      change 2*i.val+1 ≤ 2*j.val
      omega
    exact ((next i hi).trans_le (hx (hf.monotone hle))).trans (pos j)
  have hc := Fintype.card_le_of_injective
    (fun i => (⟨y (f (idx i)),mem i⟩ : S)) (fun i j h => mono.injective (congrArg Subtype.val h))
  simp only [Fintype.card_fin,Fintype.card_coe] at hc
  omega

theorem spectral_comparison (hB : 0 < B) (hm : m ≤ n) (hm0 : 0 < m)
    (bx : ∀ i, x i ∈ Set.Icc 0 B) (by' : ∀ i, y i ∈ Set.Icc 0 B)
    (hy : Monotone y) (hs : Sparse B m y)
    (hp : ∀ k : ℕ, k < m → ∑ i, x i ^ k = ∑ i, y i ^ k) :
    Strong B m (n-m) (row (List.ofFn y)) (row (List.ofFn x)) := by
  have mem (z : Fin n → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 B) :
      row (List.ofFn z) ∈ products B n := by
    apply (products_iff _).mpr
    exact ⟨List.ofFn z,by simp,by simpa [List.mem_ofFn] using hz,rfl⟩
  obtain ⟨p,ht,hsx⟩ := (bracket hB.le (mem x bx) m).1
  have py := in_fibre (s:=row (List.ofFn x)) (m:=m)
    (show row (List.ofFn x) ∈ fibre B n m (row (List.ofFn x)) from
      ⟨mem x bx, by simp⟩) (mem y by') (initial_of_powers (by omega) hp)
  suffices p = row (List.ofFn y) by rw [← this]; exact hsx
  obtain ⟨u,hu,bu,rfl⟩ := sorted ht.1.1
  by_contra hne
  have he : ∀ i : ℤ, i < m → row (List.ofFn u) i = row (List.ofFn y) i := by
    have h1 := ht.1.2
    have h2 := py.2
    simp only [Set.mem_iInter,Set.mem_setOf_eq] at h1 h2
    exact fun i hi => (h1 i hi).trans (h2 i hi).symm
  have H := alternating (k:=m-1) hu hy (fun h => hne (by rw [h]))
    (fun j hj => power_eq hm he j (by omega))
  rw [Nat.sub_add_cancel hm0] at H
  exact H.elim (sparse_excludes hu hy bu hs) (fun h =>
    (paired_steps hB hm hm0 hy hu by' bu py ht.1 h).2 ht)

end SquareRootBarrier
