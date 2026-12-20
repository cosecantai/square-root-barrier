import SquareRootBarrier.Order

/-! Algebra of coefficient gaps. A cone proof is a finite expansion in
nonnegative multiples of the specified basis, with repeated terms allowed. -/
namespace SquareRootBarrier
open Lean.Grind Std
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def unitRow (m : Int) : Row R := fun i => if i = m then 1 else 0

/-- Coefficients of z^m (1+Bz)^j. -/
def basis (B : R) (m : Int) (j : Nat) : Row R :=
  common (List.replicate j B) (unitRow m)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem basis_succ (B : R) (m : Int) (j : Nat) :
    basis B m (j+1) = factor B (basis B m j) := by
  simp [basis, List.replicate_succ, common]

/-- The finite nonnegative span of z^m (1+Bz)^j, 0 ≤ j ≤ d. -/
inductive Cone (B : R) (m : Int) (d : Nat) : Row R → Prop
  | gen (j : Nat) (hj : j ≤ d) : Cone B m d (basis B m j)
  | scale {p : Row R} (c : R) (hc : 0 ≤ c) (hp : Cone B m d p) :
      Cone B m d (fun i => c * p i)
  | plus {p q : Row R} (hp : Cone B m d p) (hq : Cone B m d q) :
      Cone B m d (fun i => p i + q i)

variable {B : R} {m : Int} {d : Nat} {p q r : Row R}

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem Cone.weaken (h : Cone B m d p) : Cone B m (d+1) p := by
  induction h with
  | gen j hj => exact .gen j (by omega)
  | scale c hc _ ih => exact .scale c hc ih
  | plus _ _ ih ik => exact .plus ih ik

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem Cone.grow (h : Cone B m d p) : Cone B m (d+1) (factor B p) := by
  induction h with
  | gen j hj => rw [← basis_succ]; exact .gen (j+1) (by omega)
  | @scale f c hc _ ih =>
    have e : factor B (fun i => c * f i) = fun i => c * factor B f i := by
      funext i; unfold factor; grind
    rw [e]; exact .scale c hc ih
  | @plus f g _ _ ih ik =>
    have e : factor B (fun i => f i + g i) =
        fun i => factor B f i + factor B g i := by
      funext i; unfold factor; grind
    rw [e]; exact .plus ih ik

/-- A linear factor whose slope lies on the segment from zero to B. -/
def InBox (B a : R) : Prop := ∃ u : R, 0 ≤ u ∧ u ≤ 1 ∧ a = u * B

theorem Cone.mul_linear {a : R} (h : Cone B m d p) (ha : InBox B a) :
    Cone B m (d+1) (factor a p) := by
  obtain ⟨u, hu, hu', rfl⟩ := ha
  have e : factor (u * B) p = fun i => (1-u)*p i + u*factor B p i := by
    funext i; unfold factor; grind
  rw [e]
  exact .plus (.scale _ (by grind) h.weaken) (.scale _ hu h.grow)

theorem Cone.background {xs : List R} (h : Cone B m d p)
    (hx : ∀ a ∈ xs, InBox B a) : Cone B m (d + xs.length) (common xs p) := by
  induction xs with
  | nil => exact h
  | cons a xs ih =>
    exact (ih fun b hb => hx b (List.mem_cons_of_mem _ hb)).mul_linear
      (hx a (List.mem_cons_self ..))

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem common_sub (xs : List R) (p q : Row R) :
    common xs (fun i => q i - p i) = fun i => common xs q i - common xs p i := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [common, ih]
    funext i; unfold factor; grind

theorem basis_nonneg (hB : 0 ≤ B) (j : Nat) (i : Int) :
    0 ≤ basis B m j i := by
  induction j generalizing i with
  | zero =>
    change 0 ≤ (if i = m then (1 : R) else 0)
    have := OrderedRing.zero_lt_one (R := R)
    split <;> grind
  | succ j ih =>
    rw [basis_succ]; unfold factor
    have := OrderedRing.mul_nonneg hB (ih (i-1))
    have := ih i
    grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem basis_start (B : R) (m : Int) (j : Nat) :
    basis B m j m = 1 ∧ ∀ i : Int, i < m → basis B m j i = 0 := by
  induction j with
  | zero =>
    change unitRow m m = (1:R) ∧ ∀ i : Int, i < m → unitRow m i = (0:R)
    unfold unitRow
    grind
  | succ j ih =>
    rw [basis_succ]; unfold factor
    constructor
    · rw [ih.1, ih.2 _ (by omega)]; grind
    · intro i hi
      rw [ih.2 _ hi, ih.2 _ (by omega)]; grind

theorem basis_mono (hB : 0 ≤ B) (j : Nat) (hj : j ≤ d) (i : Int) :
    basis B m j i ≤ basis B m d i := by
  induction d with
  | zero => have : j = 0 := by omega
            subst j; exact Std.le_refl _
  | succ k ih =>
    by_cases e : j = k+1
    · subst j; exact Std.le_refl _
    have := ih (by omega)
    have := OrderedRing.mul_nonneg hB (basis_nonneg (m:=m) hB k (i-1))
    rw [basis_succ]; unfold factor; grind

/-- The first gap controls every gap, using the row of binomial coefficients
of the full background of size d. -/
theorem Cone.envelope (h : Cone B m d p) (hB : 0 ≤ B) (i : Int) :
    0 ≤ p i ∧ p i ≤ p m * basis B m d i := by
  induction h with
  | gen j hj =>
    refine ⟨basis_nonneg hB _ _, ?_⟩
    rw [(basis_start B m j).1]
    have := basis_mono (m:=m) hB j hj i
    grind
  | scale c hc _ ih =>
    refine ⟨OrderedRing.mul_nonneg hc ih.1, ?_⟩
    have := OrderedRing.mul_le_mul_of_nonneg_left ih.2 hc
    grind
  | plus _ _ hx hy =>
    constructor
    · have := OrderedAdd.add_le_add hx.1 hy.1
      grind
    · have := OrderedAdd.add_le_add hx.2 hy.2
      grind

/-- A whole block with its first m coefficients fixed and increasing
top coefficient, against an arbitrary common product. -/
theorem top_gap (hfix : ∀ i, i < m → p i = q i) (htop : p m ≤ q m)
    (htail : ∀ i, m < i → p i = 0 ∧ q i = 0)
    {xs : List R} (hx : ∀ a ∈ xs, InBox B a) :
    Cone B m xs.length (fun i => common xs q i - common xs p i) := by
  have e : (fun i => q i - p i) = fun i => (q m - p m) * basis B m 0 i := by
    funext i
    change q i - p i = (q m - p m) * (if i = m then 1 else 0)
    by_cases he : i = m
    · subst i; simp; grind
    by_cases hl : i < m
    · rw [hfix i hl, if_neg he]; grind
    · obtain ⟨u,v⟩ := htail i (by omega)
      rw [u,v,if_neg he]; grind
  have h : Cone B m 0 (fun i => q i - p i) := by
    rw [e]
    exact .scale _ (by grind) (.gen 0 (by omega))
  have z := h.background hx
  rw [Nat.zero_add, common_sub] at z
  exact z

end SquareRootBarrier
