import SquareRootBarrier.Products
import SquareRootBarrier.Variation
import Mathlib.Order.Interval.Finset.Fin

/-! Move selected roots in pairwise disjoint intervals. The product is
monic and a single common shift of its constant coefficient suffices. -/
noncomputable section
namespace SquareRootBarrier
open Finset Polynomial
variable {m : ℕ} {x y : Fin m → ℝ} {B : ℝ}

theorem poly_eval (x : Fin m → ℝ) (t : ℝ) :
    (poly x).eval (-t) = ∏ i, (x i - t) := by
  simp [poly, eval_prod, sub_eq_add_neg, add_comm]

theorem poly_root (x : Fin m → ℝ) (i : Fin m) : (poly x).eval (-x i) = 0 := by
  rw [poly_eval]
  exact prod_eq_zero (mem_univ i) (sub_self _)

theorem degree_poly (x : Fin m → ℝ) : (poly x).natDegree = m := by
  unfold poly
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_add_C _)]
  simp

theorem monic_poly (x : Fin m → ℝ) : (poly x).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _

theorem interpolate {c : ℝ} (h : 0 < m) (hy : StrictMono y)
    (he : ∀ i, (poly x).eval (-y i) = c) :
    poly x = poly y + C c := by
  have H : (poly x - poly y - C c).natDegree < m := by
    have d : (poly x - poly y).natDegree < m := by
      by_cases hz : poly x - poly y = 0
      · simpa [hz] using h
      have e : (poly x).degree = (poly y).degree := by
        rw [degree_eq_natDegree (monic_poly x).ne_zero, degree_eq_natDegree (monic_poly y).ne_zero,
          degree_poly, degree_poly]
      have hd := degree_sub_lt e (monic_poly x).ne_zero
        ((monic_poly x).leadingCoeff.trans (monic_poly y).leadingCoeff.symm)
      simpa [degree_poly] using natDegree_lt_natDegree hz hd
    exact (natDegree_sub_le _ _).trans_lt (max_lt d (by simpa using h))
  have hz := eq_zero_of_natDegree_lt_card_of_eval_eq_zero (poly x - poly y - C c)
    (f:=fun i => -y i) (fun i j hij => hy.injective (neg_injective hij))
    (by intro i; simp [he i,poly_root]) (by simpa using H)
  exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp hz)

def Apart (x y : Fin m → ℝ) : Prop :=
  ∀ i j, i < j → max (x i) (y i) ≤ min (x j) (y j)

def Alternates (x y : Fin m → ℝ) : Prop :=
  ∀ i, if Even i.val then x i < y i else y i < x i

theorem apart_of_alt (hx : Monotone x) (hy : Monotone y) (h : Alternates x y) :
    Apart x y := by
  intro i j hij
  let k : Fin m := ⟨i.val+1,by omega⟩
  have hik : i < k := Nat.lt_succ_self _
  have hkj : k ≤ j := Nat.succ_le_of_lt hij
  have hi := h i
  have hk := h k
  have hpar : Even k.val ↔ ¬ Even i.val := Nat.even_add_one
  by_cases he : Even i.val
  · rw [if_pos he] at hi
    rw [if_neg (by rw [hpar]; exact not_not.mpr he)] at hk
    rw [max_eq_right hi.le]
    exact le_min (((hy hik.le).trans hk.le).trans (hx hkj)) (hy hij.le)
  · rw [if_neg he] at hi
    rw [if_pos (hpar.mpr he)] at hk
    rw [max_eq_left hi.le]
    exact le_min (hx hij.le) (((hx hik.le).trans hk.le).trans (hy hkj))

theorem eval_sign (hxy : Apart x y) (i : Fin m) {t : ℝ}
    (ht : t ∈ Set.Ioo (min (x i) (y i)) (max (x i) (y i))) :
    ∃ w : ℝ, 0 < w ∧ (poly x).eval (-t) = (-1:ℝ)^i.val * (x i-t) * w := by
  let s := (univ : Finset (Fin m)).erase i
  have he : s.filter (fun j => j < i) = Iio i := by
    ext j; simp [s]; exact fun hj => hj.ne
  let D := s.filter fun j => ¬ j < i
  have hl : 0 < ∏ j ∈ Iio i, (t - x j) := by
    apply prod_pos
    intro j hj
    exact sub_pos.mpr ((le_max_left _ _).trans_lt
      ((hxy j i (mem_Iio.mp hj)).trans_lt ht.1))
  have hr : 0 < ∏ j ∈ D, (x j - t) := by
    apply prod_pos
    intro j hj
    obtain ⟨a,b⟩ := mem_filter.mp hj
    have hji := (mem_erase.mp a).1
    exact sub_pos.mpr ((ht.2.trans_le (hxy i j (by omega))).trans_le (min_le_left _ _))
  refine ⟨_,mul_pos hl hr,?_⟩
  rw [poly_eval, ← prod_erase_mul _ _ (mem_univ i)]
  have hfact := prod_filter_mul_prod_filter_not s (fun j => j < i) (fun j => x j - t)
  rw [he] at hfact
  have neg : (∏ j ∈ Iio i, (x j - t)) = (-1:ℝ)^i.val * ∏ j ∈ Iio i, (t - x j) := by
    rw [← Fin.card_Iio i, ← prod_neg]
    simp
  rw [neg] at hfact
  change (∏ j ∈ s, (x j-t)) * (x i-t) = _
  rw [← hfact]
  unfold D
  ring

/-- If a signed product takes a positive value at a point strictly inside
each interval, move its roots to a common level of that sign. -/
theorem move_inside (hm : 0 < m) (hx : ∀ i, x i ∈ Set.Icc 0 B)
    (hy : ∀ i, y i ∈ Set.Icc 0 B) (hxy : Apart x y)
    (s : ℝ) (hs : s ≠ 0)
    (h : ∀ i, ∃ t ∈ Set.Ioo (min (x i) (y i)) (max (x i) (y i)),
      0 < s * (poly x).eval (-t)) :
    ∃ (v : Fin m → ℝ) (c : ℝ), (∀ i, v i ∈ Set.Icc 0 B) ∧
      0 < s * c ∧ poly x = poly v + C c := by
  choose t ht hpos using h
  let F : ℝ → ℝ := fun z => s * (poly x).eval (-z)
  have hc : Continuous F := continuous_const.mul
    ((continuous_iff_continuousAt.mpr (fun t => ((poly x).hasDerivAt t).continuousAt)).comp
      continuous_neg)
  obtain ⟨j,_,hj⟩ := exists_min_image univ (fun i => F (t i))
    ⟨⟨0,hm⟩,mem_univ _⟩
  let c := (poly x).eval (-t j) / 2
  have hp : 0 < s * c := by
    rw [show s * c = s * (poly x).eval (-t j) / 2 by unfold c; ring]
    exact half_pos (hpos j)
  have aux (i : Fin m) : ∃ u ∈ Set.Ioo (min (x i) (y i)) (max (x i) (y i)),
      F u = s*c := by
    have h0 : F (x i) < s*c := by simpa [F,poly_root] using hp
    have h1 : s*c < F (t i) := by
      apply lt_of_lt_of_le _ (hj i (mem_univ _))
      change s*c < s * (poly x).eval (-t j)
      rw [show s * c = s * (poly x).eval (-t j) / 2 by unfold c; ring]
      exact half_lt_self (hpos j)
    rcases le_total (x i) (t i) with hle|hle
    · obtain ⟨u,hu,hu'⟩ := intermediate_value_Ioo hle hc.continuousOn
        (show s*c ∈ Set.Ioo _ _ from ⟨h0,h1⟩)
      exact ⟨u,⟨(min_le_left _ _).trans_lt hu.1,hu.2.trans (ht i).2⟩,hu'⟩
    · obtain ⟨u,hu,hu'⟩ := intermediate_value_Ioo' hle hc.continuousOn
        (show s*c ∈ Set.Ioo _ _ from ⟨h0,h1⟩)
      exact ⟨u,⟨(ht i).1.trans hu.1,hu.2.trans_le (le_max_left _ _)⟩,hu'⟩
  choose v hv he using aux
  have mono : StrictMono v := fun i j hij =>
    ((hv i).2.trans_le (hxy i j hij)).trans (hv j).1
  refine ⟨v,c,fun i => ?_,hp,interpolate hm mono (fun i => mul_left_cancel₀ hs (he i))⟩
  exact ⟨(le_min (hx i).1 (hy i).1).trans (hv i).1.le,
    (hv i).2.le.trans (max_le (hx i).2 (hy i).2)⟩

theorem move_both (hm : 0 < m) (hx : ∀ i, x i ∈ Set.Icc 0 B)
    (hy : ∀ i, y i ∈ Set.Icc 0 B) (hxy : Apart x y) (ha : Alternates x y) :
    (∃ (u : Fin m → ℝ) (c : ℝ), (∀ i, u i ∈ Set.Icc 0 B) ∧
      c < 0 ∧ poly x = poly u + C c) ∧
    (∃ (v : Fin m → ℝ) (c : ℝ), (∀ i, v i ∈ Set.Icc 0 B) ∧
      0 < c ∧ poly y = poly v + C c) := by
  have hyx : Apart y x := by
    intro i j hij
    rw [max_comm, min_comm]
    exact hxy i j hij
  have aux (i : Fin m) : ∃ t ∈ Set.Ioo (min (x i) (y i)) (max (x i) (y i)),
      (poly x).eval (-t) < 0 ∧ 0 < (poly y).eval (-t) := by
    have hi := ha i
    have hh : min (x i) (y i) < max (x i) (y i) := by
      split at hi
      · exact lt_of_le_of_lt (min_le_left _ _) (hi.trans_le (le_max_right _ _))
      · exact lt_of_le_of_lt (min_le_right _ _) (hi.trans_le (le_max_left _ _))
    obtain ⟨t,ht,ht'⟩ := exists_between hh
    obtain ⟨a,ha',he⟩ := eval_sign hxy i (t:=t) ⟨ht,ht'⟩
    obtain ⟨b,hb,hf⟩ := eval_sign hyx i (t:=t) (by rw [min_comm,max_comm]; exact ⟨ht,ht'⟩)
    refine ⟨t,⟨ht,ht'⟩,?_⟩
    rw [he,hf]
    by_cases h : Even i.val
    · rw [if_pos h] at hi
      rw [min_eq_left hi.le] at ht
      rw [max_eq_right hi.le] at ht'
      rw [h.neg_one_pow, one_mul, one_mul]
      exact ⟨mul_neg_of_neg_of_pos (sub_neg.mpr ht) ha', mul_pos (sub_pos.mpr ht') hb⟩
    · rw [if_neg h] at hi
      rw [min_eq_right hi.le] at ht
      rw [max_eq_left hi.le] at ht'
      rw [(Nat.not_even_iff_odd.mp h).neg_one_pow, neg_one_mul,neg_one_mul]
      exact ⟨mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr ht')) ha',
        mul_pos (neg_pos.mpr (sub_neg.mpr ht)) hb⟩
  constructor
  · simpa using move_inside hm hx hy hxy (-1) (by simp) (by
      intro i; obtain ⟨t,ht,hs,_⟩ := aux i
      exact ⟨t,ht,by simpa using hs⟩)
  · simpa using move_inside hm hy hx hyx 1 (by simp) (by
      intro i; obtain ⟨t,ht,_,hs⟩ := aux i
      rw [min_comm,max_comm]; exact ⟨t,ht,by simpa using hs⟩)

end SquareRootBarrier
