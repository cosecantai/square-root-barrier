import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Adapted from UpperMatching/Fourier.lean, copyright 2026 Coresource AI, Inc.,
Apache-2.0. Changed imports, namespace and the final coefficient comparison. -/

/-!
# Coefficient extraction on the circle and the Fourier criterion

For a real polynomial `P` and `x > 0`, integrating `e^{-ikt} P(x e^{it})` over `[-π, π]`
returns `2π · [z^k]P · x^k`.  The Fourier criterion compares one coefficient of two
polynomials with positive values at `x` through the integral of the absolute difference of
their normalized values on the circle of radius `x`.
-/

open Polynomial MeasureTheory intervalIntegral

open scoped Real

namespace SquareRootBarrier

/-- `∫_{-π}^{π} e^{int} dt = 0` for a nonzero integer `n`. -/
lemma integral_exp_int_mul_I {n : ℤ} (hn : n ≠ 0) :
    ∫ t in (-π)..π, Complex.exp ((n : ℂ) * Complex.I * (t : ℂ)) = 0 := by
  have hc : (n : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hn) Complex.I_ne_zero
  rw [integral_exp_mul_complex hc]
  have h : Complex.exp ((n : ℂ) * Complex.I * ((π : ℝ) : ℂ))
      = Complex.exp ((n : ℂ) * Complex.I * ((-π : ℝ) : ℂ)) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨n, by push_cast; ring⟩
  rw [h, sub_self, zero_div]

/-- The value of a real polynomial at the point `x e^{it}` of the circle of radius `x`. -/
noncomputable def circleValue (P : ℝ[X]) (x t : ℝ) : ℂ :=
  (P.map (algebraMap ℝ ℂ)).eval ((x : ℂ) * Complex.exp (Complex.I * (t : ℂ)))

lemma continuous_circleValue (P : ℝ[X]) (x : ℝ) : Continuous fun t : ℝ => circleValue P x t := by
  unfold circleValue
  exact (P.map (algebraMap ℝ ℂ)).continuous.comp (by fun_prop)

/-- Coefficient extraction: `∫_{-π}^{π} e^{-ikt} P(x e^{it}) dt = 2π [z^k]P x^k`. -/
theorem integral_circleValue (P : ℝ[X]) (x : ℝ) (k : ℕ) :
    ∫ t in (-π)..π, Complex.exp (-((k : ℂ) * Complex.I * (t : ℂ))) * circleValue P x t
      = 2 * π * ((P.coeff k : ℂ) * (x : ℂ) ^ k) := by
  set N := max P.natDegree k + 1 with hN
  have hdeg : (P.map (algebraMap ℝ ℂ)).natDegree < N :=
    lt_of_le_of_lt (Polynomial.natDegree_map_le) (by omega)
  have hterm : ∀ t : ℝ, Complex.exp (-((k : ℂ) * Complex.I * (t : ℂ))) * circleValue P x t
      = ∑ j ∈ Finset.range N, ((P.coeff j : ℂ) * (x : ℂ) ^ j)
          * Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * (t : ℂ)) := by
    intro t
    rw [circleValue, Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_map, mul_pow, ← Complex.exp_nat_mul]
    have : Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * (t : ℂ))
        = Complex.exp (-((k : ℂ) * Complex.I * (t : ℂ)))
          * Complex.exp ((j : ℂ) * (Complex.I * (t : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [this]
    have hc : (algebraMap ℝ ℂ) (P.coeff j) = ((P.coeff j : ℝ) : ℂ) := rfl
    rw [hc]
    ring
  simp_rw [hterm]
  rw [intervalIntegral.integral_finset_sum]
  · have hint : ∀ j ∈ Finset.range N,
        ∫ t in (-π)..π, ((P.coeff j : ℂ) * (x : ℂ) ^ j)
            * Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * (t : ℂ))
          = if j = k then 2 * π * ((P.coeff k : ℂ) * (x : ℂ) ^ k) else 0 := by
      intro j _
      rw [intervalIntegral.integral_const_mul]
      split_ifs with h
      · subst h
        simp only [sub_self, Int.cast_zero, zero_mul, Complex.exp_zero]
        rw [intervalIntegral.integral_const]
        simp only [sub_neg_eq_add, Complex.real_smul, mul_one]
        push_cast
        ring
      · have hne : ((j : ℤ) - (k : ℤ)) ≠ 0 := by
          intro h0
          exact h (by omega)
        rw [integral_exp_int_mul_I hne, mul_zero]
    rw [Finset.sum_congr rfl hint, Finset.sum_ite_eq' (Finset.range N) k]
    have hkN : k < N := by omega
    simp [hkN]
  · intro j _
    exact (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- The absolute value of a coefficient term is at most the mean of the absolute value on the
circle: `2π |a_k| x^k ≤ ∫ |P(x e^{it})| dt`. -/
lemma two_pi_mul_coeff_le (P : ℝ[X]) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    2 * π * (|P.coeff k| * x ^ k) ≤ ∫ t in (-π)..π, ‖circleValue P x t‖ := by
  have h := integral_circleValue P x k
  have hle : (-π : ℝ) ≤ π := by linarith [Real.pi_pos]
  have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun t : ℝ => Complex.exp (-((k : ℂ) * Complex.I * (t : ℂ))) * circleValue P x t) hle
  rw [h] at hn
  have h1 : ‖(2 * π * ((P.coeff k : ℂ) * (x : ℂ) ^ k) : ℂ)‖ = 2 * π * (|P.coeff k| * x ^ k) := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg Real.pi_pos.le, abs_of_nonneg hx]
    simp
  have h2 : ∀ t : ℝ, ‖Complex.exp (-((k : ℂ) * Complex.I * (t : ℂ))) * circleValue P x t‖
      = ‖circleValue P x t‖ := by
    intro t
    rw [norm_mul]
    have : -((k : ℂ) * Complex.I * (t : ℂ)) = ((-(k : ℝ) * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [h1] at hn
  simp_rw [h2] at hn
  exact hn

noncomputable section

/-- Probability of index k under the tilt at x. -/
def mass (P : ℝ[X]) (x : ℝ) (k : ℕ) := P.coeff k * x^k / P.eval x

def distance (P Q : ℝ[X]) (x : ℝ) :=
  (∫ t in (-π)..π,
    ‖circleValue P x t / ((P.eval x : ℝ) : ℂ) - circleValue Q x t / ((Q.eval x : ℝ) : ℂ)‖) / (2*π)

/-- Fourier inversion in a form that retains an arbitrarily small gap. -/
theorem mass_distance (P Q : ℝ[X]) {x : ℝ} (hx : 0 < x) (k : ℕ) :
    |mass P x k - mass Q x k| ≤ distance P Q x := by
  let R : ℝ[X] := C (P.eval x)⁻¹ * P - C (Q.eval x)⁻¹ * Q
  have hRval : ∀ t : ℝ, circleValue R x t =
      circleValue P x t / ((P.eval x : ℝ) : ℂ) - circleValue Q x t / ((Q.eval x : ℝ) : ℂ) := by
    intro t
    simp only [circleValue, R, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    have hc : ∀ a : ℝ, (algebraMap ℝ ℂ) a = (a : ℂ) := fun _ => rfl
    simp only [hc, Complex.ofReal_inv]
    ring
  have he : mass P x k - mass Q x k = R.coeff k * x^k := by
    simp only [mass,R,coeff_sub,coeff_C_mul]
    ring
  unfold distance
  simp_rw [← hRval]
  rw [he,abs_mul,abs_of_pos (pow_pos hx k),le_div_iff₀ (by positivity : 0 < 2*π),mul_comm]
  exact two_pi_mul_coeff_le R hx.le k

/-- Quantitative small-gap transfer. The analytic inputs are a central
mass lower bound and a circle integral of order D/V. -/
theorem transfer (P Q : ℝ[X]) {x D L t : ℝ} (k : ℕ)
    (hx : 0 < x) (hQ : 0 < Q.eval x)
    (hD : 0 < D) (hg : P.eval x = Real.exp D * Q.eval x)
    (ht : 0 < t) (hsize : L < t)
    (hm : 1 ≤ t * mass P x k)
    (hi : distance P Q x * t^2 ≤ L * D) :
    Q.coeff k < P.coeff k := by
  have ha := (abs_le.mp (mass_distance P Q hx k)).1
  have hb : (mass Q x k - mass P x k) * t^2 ≤ L * D :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith : mass Q x k - mass P x k ≤ distance P Q x)
      (sq_nonneg _)) hi
  have hp : 0 < mass P x k := pos_of_mul_pos_right (by linarith : 0 < t * mass P x k) ht.le
  have hc : mass Q x k - mass P x k < D * mass P x k := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg t)
    calc
      _ ≤ L * D := hb
      _ < t * D := mul_lt_mul_of_pos_right hsize hD
      _ ≤ t * D * (t * mass P x k) := le_mul_of_one_le_right (by positivity) hm
      _ = _ := by ring
  have hm' : mass Q x k < Real.exp D * mass P x k := by
    have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp D) hp.le
    linarith
  unfold mass at hm'
  rw [hg] at hm'
  have := Real.exp_pos D
  field_simp at hm'
  exact hm'

/-- The relative bound is valid for any nonnegative error majorant L
with t² times the mean circle discrepancy at most L·D. -/
theorem transfer_bound (P Q : ℝ[X]) {x D L t : ℝ} (k : ℕ)
    (hx : 0 < x) (hQ : 0 < Q.eval x)
    (hD : 0 < D) (hg : P.eval x = Real.exp D * Q.eval x)
    (ht : 0 < t) (hL : 0 ≤ L)
    (hm : 1 ≤ t * mass P x k)
    (hi : distance P Q x * t^2 ≤ L * D) :
    Q.coeff k / P.coeff k ≤ Real.exp (-D) * (1 + L * D / t) := by
  have ha := (abs_le.mp (mass_distance P Q hx k)).1
  have hb := le_trans (mul_le_mul_of_nonneg_right
    (by linarith : mass Q x k - mass P x k ≤ distance P Q x) (sq_nonneg t)) hi
  have hp : 0 < mass P x k := pos_of_mul_pos_right (by linarith : 0 < t * mass P x k) ht.le
  have hP : 0 < P.eval x := hg.symm ▸ mul_pos (Real.exp_pos _) hQ
  have hc : 0 < P.coeff k := pos_of_mul_pos_left
    ((div_pos_iff_of_pos_right hP).mp hp) (pow_pos hx k).le
  have he : mass Q x k - mass P x k ≤ L * D * mass P x k / t := by
    rw [le_div_iff₀ ht]
    apply le_of_mul_le_mul_right _ ht
    rw [mul_assoc, ← sq]
    exact hb.trans (by
      rw [mul_assoc (L*D),mul_comm (mass _ _ _)]
      exact le_mul_of_one_le_right (mul_nonneg hL hD.le) hm)
  have hn : mass Q x k ≤ (1 + L * D / t) * mass P x k := by
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    linarith
  unfold mass at hn
  rw [hg] at hn
  rw [Real.exp_neg]
  have := Real.exp_pos D
  field_simp at hn ⊢
  linarith only [hn]

/-- Both regimes, with the Fourier estimate needed only for exp D ≤ t. -/
theorem transfer_cases (P Q : ℝ[X]) {x D L t : ℝ} (k : ℕ)
    (hx : 0 < x) (hQ : 0 < Q.eval x)
    (hD : 0 < D) (hg : P.eval x = Real.exp D * Q.eval x)
    (ht : 0 < t) (hsize : L < t)
    (hm : 1 ≤ t * mass P x k) (hmQ : mass Q x k ≤ 1)
    (hi : Real.exp D ≤ t → distance P Q x * t^2 ≤ L * D) :
    Q.coeff k < P.coeff k := by
  rcases le_or_gt (Real.exp D) t with h|h
  · exact transfer P Q k hx hQ hD hg ht hsize hm (hi h)
  have hp : 0 < mass P x k := pos_of_mul_pos_right (by linarith : 0 < t * mass P x k) ht.le
  have hn := hmQ.trans_lt (hm.trans_lt (mul_lt_mul_of_pos_right h hp))
  unfold mass at hn
  rw [hg] at hn
  have := Real.exp_pos D
  field_simp at hn
  exact hn

end
end SquareRootBarrier
