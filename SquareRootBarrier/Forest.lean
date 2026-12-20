import SquareRootBarrier.Graph
import Mathlib.Tactic.IntervalCases

/-! The triangle-free case in the characteristic polynomial of the negative
Laplacian. Coefficient n-k is the rooted forest coefficient for k edges. -/
noncomputable section
namespace SquareRootBarrier
open SimpleGraph Matrix Finset Polynomial
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n d r : ℕ}

def benchmark (n d r : ℕ) : List ℝ :=
  List.replicate r 0 ++ List.replicate (n-2*r) (d:ℝ) ++ List.replicate r (2*d:ℝ)

theorem benchmark_rep (hn : 2*r ≤ n) :
    ∃ y : Fin n → ℝ, List.ofFn y = benchmark n d r ∧ Monotone y ∧
      (∀ i, y i ∈ Set.Icc (0:ℝ) (2*d)) ∧ Sparse (2*d) 4 y := by
  have len : (benchmark n d r).length = n := by
    simp only [benchmark,List.length_append,List.length_replicate]; omega
  have h0 : (0:ℝ) ≤ d := by positivity
  have h2 : (d:ℝ) ≤ 2*d := by linarith
  have hp : (benchmark n d r).Pairwise (· ≤ ·) := by
    simp only [benchmark,List.pairwise_append,List.pairwise_replicate,List.mem_append,
      List.mem_replicate]
    grind
  have aux (l : List ℝ) (h : l.length = n) (hs : l.Pairwise (· ≤ ·)) :
      ∃ y : Fin n → ℝ, List.ofFn y = l ∧ Monotone y := by
    subst n
    refine ⟨l.get,List.ofFn_get l,?_⟩
    intro i j hij
    rcases hij.eq_or_lt with e|e
    · rw [e]
    exact List.pairwise_iff_get.mp hs i j e
  obtain ⟨y,hy,hmono⟩ := aux _ len hp
  have mem (i) : y i = 0 ∨ y i = d ∨ y i = 2*d := by
    have h : y i ∈ List.ofFn y := List.mem_ofFn.mpr ⟨i,rfl⟩
    rw [hy] at h
    simp only [benchmark,List.mem_append,List.mem_replicate] at h
    tauto
  refine ⟨y,hy,hmono,?_,{(d:ℝ)},by simp,?_⟩
  · intro i
    rcases mem i with h|h|h <;> rw [h] <;> exact
      ⟨by linarith,by linarith⟩
  · intro i h ht
    have hh := ht (by decide)
    rw [mem_singleton]
    rcases mem i with e|e|e <;> linarith

theorem moments_four (hd : G.IsRegularOfDegree d) (ht : NoTriangles G)
    (hn : Fintype.card V = 2*d*r) (hle : 2*r ≤ Fintype.card V)
    {y : Fin (Fintype.card V) → ℝ} (hy : List.ofFn y = benchmark (Fintype.card V) d r)
    (k : ℕ) (hk : k < 4) :
    ∑ i, spectrumList G d i ^ k = ∑ i, y i ^ k := by
  have hyk : ∑ i, y i ^ k =
      (r:ℝ)*0^k + ((Fintype.card V:ℝ)-2*r)*(d:ℝ)^k + (r:ℝ)*(2*d:ℝ)^k := by
    have E : (List.ofFn (fun i => y i ^ k)) = (List.ofFn y).map (fun a => a^k) := by
      rw [List.map_ofFn]; rfl
    rw [← List.sum_ofFn,E,hy]
    simp [benchmark,List.map_replicate,List.sum_replicate,nsmul_eq_mul,Nat.cast_sub hle, add_assoc]
  have h1 : ∑ i, adjEig G i = 0 := by simpa using adj_trace G 1
  have h2 := trace_two hd
  have h3 := trace_three ht
  have hn' : (Fintype.card V:ℝ) = 2*d*r := by exact_mod_cast hn
  rw [hyk]
  have sub_cube (a b : ℝ) : (a-b)^3 = a^3 - 3*a^2*b + 3*a*b^2 - b^3 := by ring
  interval_cases k <;>
    simp only [spectrumList,pow_zero,pow_one,sub_sq,sub_cube,sum_add_distrib,
      sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      h1,h2,h3,hn'] <;> ring

/-- All coefficients and all two-column minors in the triangle-free case. -/
theorem triangle_free_comparison (hd : G.IsRegularOfDegree d) (ht : NoTriangles G)
    (hd0 : 0 < d) (hn : Fintype.card V = 2*d*r) :
    Strong (2*d:ℝ) 4 (Fintype.card V-4) (row (benchmark (Fintype.card V) d r))
      (row (List.ofFn (spectrumList G d))) := by
  have hle : 2*r ≤ Fintype.card V := by
    rw [hn]; exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨y,hy,hmono,hyb,hs⟩ := benchmark_rep (d:=d) hle
  rw [← hy]
  have hm := moments_four hd ht hn hle hy
  have bx (i) : spectrumList G d i ∈ Set.Icc (0:ℝ) (2*d) := by
    obtain ⟨hl,hr⟩ := abs_le.mp (adj_bound hd i)
    unfold spectrumList
    exact ⟨by linarith,by linarith⟩
  by_cases h : 4 ≤ Fintype.card V
  · exact spectral_comparison (by positivity) h (by decide) bx hyb hmono hs hm
  · have he := initial_of_powers (m:=Fintype.card V+1) (x:=spectrumList G d) (y:=y)
      le_rfl (fun k hk => hm k (by omega))
    have e : row (List.ofFn (spectrumList G d)) = row (List.ofFn y) := by
      funext i
      by_cases hlt : i < (↑(Fintype.card V + 1):ℤ)
      · exact he i hlt
      rw [row_out _ _ (Or.inr (by simp; omega)),row_out _ _ (Or.inr (by simp; omega))]
    rw [e]
    apply Strong.refl
    apply products_nonneg (n:=Fintype.card V) (B:=(2*d:ℝ))
    apply (products_iff _).mpr
    exact ⟨List.ofFn y,by simp,by simpa [List.mem_ofFn] using hyb,rfl⟩

/-- The determinant form of the rooted forest bound in Theorem 1.1. -/
theorem laplacian_lower_bound (hd : G.IsRegularOfDegree d) (ht : NoTriangles G)
    (hd0 : 0 < d) (hn : Fintype.card V = 2*d*r) (k : ℕ) :
    (X^r * (X + C (d:ℝ))^(Fintype.card V-2*r) * (X + C (2*d:ℝ))^r).coeff
      (Fintype.card V - k) ≤ (-G.lapMatrix ℝ).charpoly.coeff (Fintype.card V - k) := by
  have hle : 2*r ≤ Fintype.card V := by
    rw [hn]; exact Nat.mul_le_mul_right _ (by omega)
  have len : (benchmark (Fintype.card V) d r).length = Fintype.card V := by
    simp only [benchmark,List.length_append,List.length_replicate]; omega
  have hc := coeff_rev (benchmark (Fintype.card V) d r) (Fintype.card V-k)
  rw [len] at hc
  simp only [benchmark,List.map_append,List.map_replicate,List.prod_append,List.prod_replicate,
    map_zero,add_zero] at hc
  rw [lap_poly hd,coeff_poly,hc]
  exact (triangle_free_comparison hd ht hd0 hn).1.coeff _

end SquareRootBarrier
