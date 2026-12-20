import SquareRootBarrier.Main

/-! Strict ratio comparison on the support of the upper product.
Division at zero uses Lean's convention, as in Section 2. -/
noncomputable section
namespace SquareRootBarrier

variable {p q s : RealRow} {B : ℝ} {n m : ℕ} {k : ℤ}

/-- A strict minor at the top of the small block propagates through
the entire support when a linear factor is adjoined. -/
private theorem propagate {i : ℤ} {a : ℝ} (h : Below p q) (ha : 0 ≤ a)
    (hqi : 0 < q i)
    (hs : ∀ j, i ≤ j → 0 < q j → p j * q (j-1) < p (j-1) * q j)
    (hk : i ≤ k) (hq : 0 < factor a q k) :
    factor a p k * factor a q (k-1) < factor a p (k-1) * factor a q k := by
  have cross := mul_le_mul_of_nonneg_left (h.minor (k-1-1) k (by omega)) ha
  by_cases he : 0 < q k
  · have h₁ := hs k hk he
    have h₂ := mul_le_mul_of_nonneg_left (h.minor (k-1-1) (k-1) (by omega)) (sq_nonneg a)
    unfold factor
    linarith only [h₁,h₂,cross]
  · have hk' : i ≤ k-1 := by
      have ht : i ≠ k := fun e => he (e ▸ hqi)
      omega
    unfold factor at hq
    have hp : 0 < a * q (k-1) := by linarith
    have ha' := pos_of_mul_pos_left hp (h.upper _)
    have h₁ := h.minor (k-1) k (by omega)
    have h₂ := mul_lt_mul_of_pos_left
      (hs (k-1) hk' (pos_of_mul_pos_right hp ha)) (sq_pos_of_pos ha')
    unfold factor
    linarith only [h₁,h₂,cross]

theorem Step.strict_minor {i : ℤ} {d : ℕ} (h : Step B i d p q)
    (hB : 0 ≤ B) (hk : i ≤ k) (hq : 0 < q k) :
    p k * q (k-1) < p (k-1) * q k := by
  obtain ⟨xs,a,b,hlen,hx,hp,he,ht,hz,hprev,rfl,rfl⟩ := h
  have hxs : ∀ t ∈ xs, 0 ≤ t := by
    intro t h
    obtain ⟨u,hu,_,rfl⟩ := hx t h
    exact mul_nonneg hu hB
  clear hx hlen
  induction xs generalizing k with
  | nil =>
    change 0 < b k at hq
    change a k * b (k-1) < a (k-1) * b k
    rcases hk.eq_or_lt with e|e
    · subst k
      rw [he (i-1) (by omega), mul_comm (b (i-1))]
      exact mul_lt_mul_of_pos_right ht hprev
    · exact (ne_of_gt hq (hz k e).2).elim
  | cons t xs ih =>
    have htail : ∀ u ∈ xs, 0 ≤ u := fun u hu => hxs u (List.mem_cons_of_mem _ hu)
    have hb := compare_top hp he ht.le hz htail
    have hbi : 0 < common xs b i := by
      have hm := (common_start xs he).2
      linarith only [hb.pos i,hm,ht]
    exact propagate hb (hxs _ (List.mem_cons_self ..)) hbi
      (fun j hj hj' => by apply ih <;> assumption) hk hq

def ratio (p : RealRow) (k : ℤ) : ℝ := p k / p (k-1)

theorem ratio_le (hp : p ∈ products B n) (hq : q ∈ products B n)
    (h : Below p q) (hk : 0 < k) : ratio p k ≤ ratio q k := by
  unfold ratio
  by_cases he : 0 < p k
  · rw [div_le_div_iff₀ (products_pred hp hk he) (products_pred hq hk (he.trans_le (h.coeff k)))]
    rw [mul_comm (q k)]
    exact h.minor _ _ (by omega)
  · rw [le_antisymm (le_of_not_gt he) (h.pos _),zero_div]
    exact div_nonneg (h.upper _) (h.upper _)

theorem Step.ratio_lt {d : ℕ} (h : Step B m d p q)
    (hp : p ∈ products B n) (hq : q ∈ products B n)
    (hB : 0 ≤ B) (hm : 0 < m) (hk : (m:ℤ) ≤ k) (hpos : 0 < q k) :
    ratio p k < ratio q k := by
  have hq' := products_pred hq (by omega : 0 < k) hpos
  have hh := h.strict_minor hB hk hpos
  have hp' := pos_of_mul_pos_left ((mul_nonneg (products_nonneg hp _) hq'.le).trans_lt hh) hpos.le
  unfold ratio
  rw [div_lt_div_iff₀ hp' hq', mul_comm (q k)]
  exact hh

/-- Strict lower and upper ratio bounds for the very same endpoints as
in coefficient_comparison. -/
theorem strict_ratios (hB : 0 < B) (hm : m ≤ n) (hm0 : 0 < m)
    (hp : p ∈ fibre B n m s) (hq : q ∈ fibre B n m s) (hne : p ≠ q)
    (hext : (∀ r ∈ fibre B n m s, Strong B m (n-m) p r) ∨
             (∀ r ∈ fibre B n m s, Strong B m (n-m) r q))
    (hk : (m:ℤ) ≤ k) (hpos : 0 < q k) : ratio p k < ratio q k := by
  have hk0 : 0 < k := by omega
  rcases hext with hl|hu
  · have hmin : Minimal (fibre B n m s) B m (n-m) p :=
      ⟨hp,fun r hr e => (not_lt.mpr ((hl r hr).1.coeff _)) e.strict⟩
    have ex : ∃ r ∈ fibre B n m s, Step B m (n-m) r q := by
      by_contra h
      exact hne (unique_minimal hB hm hm0 hmin ⟨hq,fun r hr e => h ⟨r,hr,e⟩⟩)
    obtain ⟨r,hr,e⟩ := ex
    exact (ratio_le hp.1 hr.1 (hl r hr).1 hk0).trans_lt
      (e.ratio_lt hr.1 hq.1 hB.le hm0 hk hpos)
  · by_cases hpk : 0 < p k
    · have hmax : Maximal (fibre B n m s) B m (n-m) q :=
        ⟨hq,fun r hr e => (not_lt.mpr ((hu r hr).1.coeff _)) e.strict⟩
      have ex : ∃ r ∈ fibre B n m s, Step B m (n-m) p r := by
        by_contra h
        exact hne (unique_maximal hB hm hm0 ⟨hp,fun r hr e => h ⟨r,hr,e⟩⟩ hmax)
      obtain ⟨r,hr,e⟩ := ex
      exact (e.ratio_lt hp.1 hr.1 hB.le hm0 hk (hpk.trans_le ((e.compare hB.le).coeff _))).trans_le
        (ratio_le hr.1 hq.1 (hu r hr).1 hk0)
    · unfold ratio
      rw [le_antisymm (le_of_not_gt hpk) (products_nonneg hp.1 _),zero_div]
      exact div_pos hpos (products_pred hq.1 hk0 hpos)

end SquareRootBarrier
