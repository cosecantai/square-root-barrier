import SquareRootBarrier.Move

/-!
# Sharp coefficient inequalities at fixed initial coefficients

For every nonempty fibre of products of n linear factors in the prescribed
interval, there is one pair of extremal rows. The same rows compare all
coefficients, all two-column minors, and the expansion of each normalized
gap in the basis (1+Bz)^j.
-/
noncomputable section
namespace SquareRootBarrier
variable {n m : ℕ} {B : ℝ} {s p q : RealRow}

theorem distinct_moves (hB : 0 < B) (hm : m ≤ n) (hm0 : 0 < m)
    (hp : p ∈ fibre B n m s) (hq : q ∈ fibre B n m s) (hne : p ≠ q) :
    (¬ Maximal (fibre B n m s) B m (n-m) p ∧ ¬ Minimal (fibre B n m s) B m (n-m) q) ∨
    (¬ Maximal (fibre B n m s) B m (n-m) q ∧ ¬ Minimal (fibre B n m s) B m (n-m) p) := by
  obtain ⟨x,hx,bx,rfl⟩ := sorted hp.1
  obtain ⟨y,hy,by',rfl⟩ := sorted hq.1
  have hxy : x ≠ y := fun h => hne (by rw [h])
  have he : ∀ i : ℤ, i < m → row (List.ofFn x) i = row (List.ofFn y) i := by
    have h1 := hp.2
    have h2 := hq.2
    simp only [Set.mem_iInter, Set.mem_setOf_eq] at h1 h2
    exact fun i hi => (h1 i hi).trans (h2 i hi).symm
  have H := alternating (k:=m-1) hx hy hxy (fun j hj => power_eq hm he j (by omega))
  rw [Nat.sub_add_cancel hm0] at H
  exact H.imp (paired_steps hB hm hm0 hx hy bx by' hp hq)
    (paired_steps hB hm hm0 hy hx by' bx hq hp)

theorem unique_minimal (hB : 0 < B) (hm : m ≤ n) (hm0 : 0 < m)
    (hp : Minimal (fibre B n m s) B m (n-m) p)
    (hq : Minimal (fibre B n m s) B m (n-m) q) : p = q := by
  by_contra h
  exact (distinct_moves hB hm hm0 hp.1 hq.1 h).elim (fun z => z.2 hq) (fun z => z.2 hp)

theorem unique_maximal (hB : 0 < B) (hm : m ≤ n) (hm0 : 0 < m)
    (hp : Maximal (fibre B n m s) B m (n-m) p)
    (hq : Maximal (fibre B n m s) B m (n-m) q) : p = q := by
  by_contra h
  exact (distinct_moves hB hm hm0 hp.1 hq.1 h).elim (fun z => z.1 hp) (fun z => z.1 hq)

/-- The simultaneous coefficient, ratio, and shifted-gap theorem.
The parameter s prescribes all coefficients of orders below m. -/
theorem coefficient_comparison (hB : 0 < B) (hm : m ≤ n) (hm0 : 0 < m)
    (hne : (fibre B n m s).Nonempty) :
    ∃ a ∈ fibre B n m s, ∃ b ∈ fibre B n m s,
      ∀ p ∈ fibre B n m s, Strong B m (n-m) a p ∧ Strong B m (n-m) p b :=
  common_extrema (compact_fibre B n m s) hB.le hne (fun _ h => products_nonneg h.1)
    (fun _ _ => unique_minimal hB hm hm0) (fun _ _ => unique_maximal hB hm hm0)

/-- A form with explicit real weights and no division by a coefficient. -/
theorem Strong.explicit {m : ℤ} {d : ℕ} (h : Strong B m d p q) (hB : 0 ≤ B) :
    (∀ i, p i ≤ q i) ∧
    (∀ i j : ℤ, i ≤ j → p j * q i ≤ p i * q j) ∧
    (∀ i, q i - p i ≤ (q m - p m) * basis B m d i) ∧
    ∃ c : Fin (d+1) → ℝ, (∀ j, 0 ≤ c j) ∧ (∑ j, c j) = q m - p m ∧
      ∀ i, q i - p i = ∑ j, c j * basis B m j.val i := by
  obtain ⟨c,hc,he⟩ := h.2.weights
  refine ⟨h.1.coeff, h.1.minor, fun i => (h.2.envelope hB i).2,
    c,hc, ?_, fun i => (congrFun he i).symm⟩
  exact (expand_mass (B:=B) (m:=m) c).symm.trans (congrFun he m)

/-- Equality at the first free coefficient forces all coefficients to agree. -/
theorem Strong.rigid {m : ℤ} {d : ℕ} (h : Strong B m d p q) (hB : 0 ≤ B)
    (he : p m = q m) : p = q := by
  funext i
  obtain ⟨h₁,h₂⟩ := h.2.envelope hB i
  rw [he,sub_self,zero_mul] at h₂
  exact (sub_eq_zero.mp (le_antisymm h₂ h₁)).symm

end SquareRootBarrier
