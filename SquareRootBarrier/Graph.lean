import SquareRootBarrier.Spectral
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-! Spectral data of a triangle-free regular graph. -/
noncomputable section
namespace SquareRootBarrier
open SimpleGraph Matrix Finset Polynomial
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
theorem adjHerm : (G.adjMatrix ℝ).IsHermitian := by
  change (G.adjMatrix ℝ)ᴴ = _
  ext i j
  simp [adjMatrix_apply,adj_comm]

def adjEig := (adjHerm G).eigenvalues₀

theorem adj_trace (k : ℕ) :
    ∑ i, (adjEig G i)^k = ((G.adjMatrix ℝ)^k).trace := by
  let h := adjHerm G
  have t : ((G.adjMatrix ℝ)^k).trace = ∑ i, (h.eigenvalues i)^k := by
    conv_lhs => rw [h.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
      trace_mul_cycle]
    simp [diagonal_pow,trace_diagonal]
  rw [t]
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  exact (e.symm.sum_comp (fun i => (adjEig G i)^k)).symm

variable {G} {d : ℕ}

theorem adj_bound (hd : G.IsRegularOfDegree d) (i : Fin (Fintype.card V)) :
    |adjEig G i| ≤ d := by
  let h := adjHerm G
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  have he : h.eigenvalues (e i) = adjEig G i := by
    change h.eigenvalues₀ (e.symm (e i)) = h.eigenvalues₀ i
    rw [e.symm_apply_apply]
  rw [← he]
  have hev : Module.End.HasEigenvalue (Matrix.toLin' (G.adjMatrix ℝ)) (h.eigenvalues (e i)) := by
    exact Module.End.hasEigenvalue_of_hasEigenvector (x:=⇑(h.eigenvectorBasis (e i)))
      ⟨Module.End.mem_eigenspace_iff.mpr (h.mulVec_eigenvectorBasis (e i)),
       (WithLp.ofLp_eq_zero 2).ne.2 (h.eigenvectorBasis.orthonormal.ne_zero _)⟩
  obtain ⟨u,hu⟩ := eigenvalue_mem_ball hev
  rw [Metric.mem_closedBall,show (G.adjMatrix ℝ) u u = 0 by simp,dist_zero_right,Real.norm_eq_abs] at hu
  apply le_trans hu
  have hzero : ‖G.adjMatrix ℝ u u‖ = 0 := by simp
  rw [sum_erase univ (f:=fun j => ‖G.adjMatrix ℝ u j‖) (a:=u) hzero]
  have eq : (∑ j, ‖G.adjMatrix ℝ u j‖) =
      (G.adjMatrix ℝ *ᵥ Function.const V (1:ℝ)) u := by
    simp only [Matrix.mulVec,dotProduct,adjMatrix_apply,Function.const_apply,mul_one]
    apply sum_congr rfl
    intro i _
    split <;> simp
  rw [eq,adjMatrix_mulVec_const_apply_of_regular hd,mul_one]

theorem trace_two (hd : G.IsRegularOfDegree d) :
    ∑ i, adjEig G i ^ 2 = (Fintype.card V : ℝ) * d := by
  rw [adj_trace, sq, trace]
  simp only [diag_apply, adjMatrix_mul_self_apply_self, show ∀ i, G.degree i = d from hd, sum_const, card_univ, nsmul_eq_mul]

def NoTriangles (G : SimpleGraph V) : Prop :=
  ∀ i j k, G.Adj i j → G.Adj j k → ¬ G.Adj k i

theorem trace_three (ht : NoTriangles G) :
    ∑ i, adjEig G i ^ 3 = 0 := by
  rw [adj_trace, pow_succ',sq,trace]
  apply sum_eq_zero
  intro i _
  rw [diag_apply,adjMatrix_mul_apply]
  apply sum_eq_zero
  intro j hj
  rw [adjMatrix_mul_apply]
  apply sum_eq_zero
  intro k hk
  exact if_neg (ht i j k ((G.mem_neighborFinset i j).mp hj) ((G.mem_neighborFinset j k).mp hk))

def spectrumList (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :=
  fun i => (d:ℝ) - adjEig G i

theorem lap_poly (hd : G.IsRegularOfDegree d) :
    (-G.lapMatrix ℝ).charpoly = poly (spectrumList G d) := by
  have E : -G.lapMatrix ℝ = G.adjMatrix ℝ - scalar V (d:ℝ) := by
    rw [lapMatrix,neg_sub]
    congr 1
    unfold degMatrix
    simp only [show ∀ i, G.degree i = d from hd]
    rfl
  rw [E,charpoly_sub_scalar,(adjHerm G).charpoly_eq,Polynomial.prod_comp]
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  unfold poly
  rw [← e.prod_comp]
  apply prod_congr rfl
  intro i _
  have he : (adjHerm G).eigenvalues (e i) = adjEig G i := by
    change (adjHerm G).eigenvalues₀ (e.symm (e i)) = _
    rw [e.symm_apply_apply]; rfl
  simp [he,spectrumList,sub_eq_add_neg,add_assoc]

end SquareRootBarrier
