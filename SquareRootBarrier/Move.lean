import SquareRootBarrier.Roots

/-! From an alternating subsequence to a strict step in the same fibre. -/
noncomputable section
namespace SquareRootBarrier
open Finset Polynomial
variable {n m : ℕ} {x y : Fin n → ℝ} {B : ℝ} {s p q : RealRow}

theorem remove_indices (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Set.Icc 0 B)
    {f : Fin m → Fin n} (hf : StrictMono f) :
    ∃ l : List ℝ, l.length = n-m ∧ (∀ a ∈ l, a ∈ Set.Icc 0 B) ∧
      row (List.ofFn x) = common l (row (List.ofFn (x ∘ f))) := by
  let e : Fin m ↪ Fin n := ⟨f,hf.injective⟩
  let T := univ.map e
  let U := univ \ T
  have he : U.val + T.val = (univ : Finset (Fin n)).val := by
    have h : U.disjUnion T sdiff_disjoint = univ := by
      rw [disjUnion_eq_union, sdiff_union_of_subset (subset_univ _)]
    exact congrArg Finset.val h
  refine ⟨U.toList.map x, ?_, ?_, ?_⟩
  · simp [U, card_sdiff_of_subset (subset_univ _), T]
  · intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact hx i
  · rw [← row_append]
    apply row_perm
    apply Multiset.coe_eq_coe.mp
    have h (k : ℕ) (z : Fin k → ℝ) :
        (List.ofFn z : Multiset ℝ) = (univ : Finset (Fin k)).val.map z := by
      rw [List.ofFn_eq_map, val_univ_fin, Multiset.map_coe]
    rw [h, ← Multiset.coe_add, h, ← Multiset.map_coe, coe_toList, ← he,
      Multiset.map_add]
    congr 1
    rw [show T.val = _ from Finset.map_val e univ, Multiset.map_map]
    rfl

theorem change_block {u v : Fin m → ℝ} {c : ℝ} (hc : 0 < c)
    (he : poly v = poly u + C c) (hu : ∀ i, u i ∈ Set.Icc 0 B)
    (hv : ∀ i, v i ∈ Set.Icc 0 B) (hm0 : 0 < m)
    {l : List ℝ} (hl : ∀ a ∈ l, a ∈ Set.Icc 0 B) (hB : 0 < B) :
    Step B m l.length (common l (row (List.ofFn u))) (common l (row (List.ofFn v))) := by
  have hu' : row (List.ofFn u) ∈ products B m :=
    (products_iff _).mpr ⟨List.ofFn u, by simp, by simpa [List.mem_ofFn] using hu,rfl⟩
  have hv' : row (List.ofFn v) ∈ products B m :=
    (products_iff _).mpr ⟨List.ofFn v, by simp, by simpa [List.mem_ofFn] using hv,rfl⟩
  have ht : row (List.ofFn u) m < row (List.ofFn v) m := by
    have he' := congrArg (fun P : ℝ[X] => P.coeff 0) he
    dsimp only at he'
    rw [coeff_add,coeff_C_zero,coeff_poly,coeff_poly,Nat.cast_zero,sub_zero] at he'
    exact he'.symm ▸ lt_add_of_pos_right _ hc
  have hprev := products_pred hv' (by omega : (0:ℤ) < m) ((products_nonneg hu' _).trans_lt ht)
  refine ⟨l,row (List.ofFn u),row (List.ofFn v),rfl,?_,products_nonneg hu',?_,ht,?_,hprev,rfl,rfl⟩
  · intro a ha
    obtain ⟨h0,h1⟩ := hl a ha
    exact ⟨a/B,div_nonneg h0 hB.le,(div_le_one hB).mpr h1,(div_mul_cancel₀ _ hB.ne').symm⟩
  · intro i hi
    by_cases hi' : i < 0
    · rw [row_out _ _ (Or.inl hi'),row_out _ _ (Or.inl hi')]
    let k := (↑m - i).toNat
    have hk : k ≠ 0 := by unfold k; omega
    have he' := congrArg (fun P : ℝ[X] => P.coeff k) he
    dsimp only at he'
    rw [coeff_add, coeff_C, if_neg hk, add_zero, coeff_poly, coeff_poly,
      show (m:ℤ) - k = i by unfold k; omega] at he'
    exact he'.symm
  · intro i hi
    exact ⟨row_out _ _ (Or.inr (by simpa using hi)),row_out _ _ (Or.inr (by simpa using hi))⟩

theorem initial_of_step {d : ℕ} (h : Step B m d p q) :
    ∀ i : ℤ, i < m → p i = q i := by
  obtain ⟨xs,_,_,_,_,_,he,_,_,_,rfl,rfl⟩ := h
  exact (common_start xs he).1

theorem in_fibre (hp : p ∈ fibre B n m s) (hq : q ∈ products B n)
    (he : ∀ i : ℤ, i < m → p i = q i) : q ∈ fibre B n m s := by
  have h := hp.2
  simp only [Set.mem_iInter, Set.mem_setOf_eq] at h
  refine ⟨hq,?_⟩
  simp only [Set.mem_iInter, Set.mem_setOf_eq]
  exact fun i hi => (he i hi).symm.trans (h i hi)

theorem add_back {l : List ℝ} (hl : ∀ a ∈ l, a ∈ Set.Icc 0 B)
    (hlen : l.length = n-m) (hm : m ≤ n)
    {v : Fin m → ℝ} (hv : ∀ i, v i ∈ Set.Icc 0 B) :
    common l (row (List.ofFn v)) ∈ products B n := by
  apply (products_iff _).mpr
  refine ⟨l ++ List.ofFn v, by simp [hlen,Nat.sub_add_cancel hm], ?_, (row_append _ _).symm⟩
  intro a ha
  rcases List.mem_append.mp ha with h|h
  · exact hl a h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  exact hv i

theorem paired_steps (hB : 0 < B) (hm : m ≤ n) (hm0 : 0 < m)
    (hx : Monotone x) (hy : Monotone y)
    (bx : ∀ i, x i ∈ Set.Icc 0 B) (by' : ∀ i, y i ∈ Set.Icc 0 B)
    (px : row (List.ofFn x) ∈ fibre B n m s) (py : row (List.ofFn y) ∈ fibre B n m s)
    (hr : ∃ a, Run x y a m) :
    ¬ Maximal (fibre B n m s) B m (n-m) (row (List.ofFn x)) ∧
    ¬ Minimal (fibre B n m s) B m (n-m) (row (List.ofFn y)) := by
  obtain ⟨a,f,hf,_,ha⟩ := hr
  have hu : Alternates (x ∘ f) (y ∘ f) := ha
  have ap := apart_of_alt (hx.comp hf.monotone) (hy.comp hf.monotone) hu
  obtain ⟨⟨u,c,bu,hc,eu⟩,⟨v,b,bv,hb,ev⟩⟩ :=
    move_both hm0 (fun i => bx (f i)) (fun i => by' (f i)) ap hu
  change poly (x ∘ f) = poly u + C c at eu
  change poly (y ∘ f) = poly v + C b at ev
  constructor
  · intro h
    obtain ⟨l,len,hl,el⟩ := remove_indices x bx hf
    have e : poly u = poly (x ∘ f) + C (-c) := by rw [eu,map_neg]; ring
    have z := change_block (neg_pos.mpr hc) e (fun i => bx (f i)) bu hm0 hl hB
    rw [len,← el] at z
    exact h.2 _ (in_fibre px (add_back hl len hm bu) (initial_of_step z)) z
  · intro h
    obtain ⟨l,len,hl,el⟩ := remove_indices y by' hf
    have z := change_block hb ev bv (fun i => by' (f i)) hm0 hl hB
    rw [len,← el] at z
    exact h.2 _ (in_fibre py (add_back hl len hm bv)
      (fun i hi => (initial_of_step z i hi).symm)) z

end SquareRootBarrier
