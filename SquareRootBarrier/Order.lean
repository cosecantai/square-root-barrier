import Std

/-! Coefficient and likelihood-ratio comparison over any linearly ordered
commutative ring. Integer indices allow zero extension on both sides. -/
namespace SquareRootBarrier
open Lean.Grind Std

abbrev Row (R : Type) := Int → R

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- The row for multiplication by `1 + a z`. -/
def factor (a : R) (p : Row R) : Row R := fun i => p i + a * p (i-1)

def common : List R → Row R → Row R
  | [], p => p
  | a::as, p => factor a (common as p)

/-- All two-column minors, with the smaller row first. No divisions. -/
def LR (p q : Row R) : Prop := ∀ i j : Int, i ≤ j → p j * q i ≤ p i * q j

structure Below (p q : Row R) : Prop where
  pos : ∀ i, 0 ≤ p i
  coeff : ∀ i, p i ≤ q i
  minor : LR p q

variable {p q r : Row R}

omit [LT R] [LawfulOrderLT R] [OrderedRing R] in
theorem Below.upper (h : Below p q) (i : Int) : 0 ≤ q i :=
  Std.le_trans (h.pos i) (h.coeff i)

theorem Below.refl (hp : ∀ i, 0 ≤ p i) : Below p p := by
  refine ⟨hp, fun _ => Std.le_refl _, ?_⟩
  intro i j _
  grind

theorem Below.trans (h : Below p q) (g : Below q r) : Below p r := by
  refine ⟨h.pos, fun i => Std.le_trans (h.coeff i) (g.coeff i), ?_⟩
  intro i j hij
  have hj := h.pos j
  have hi := h.pos i
  have hp := h.coeff j
  have hr := g.upper j
  by_cases hq : 0 < q j
  · have A := OrderedRing.mul_le_mul_of_nonneg_right (h.minor i j hij) hr
    have B := OrderedRing.mul_le_mul_of_nonneg_left (g.minor i j hij) hj
    have C : q j * (p j * r i) ≤ q j * (p i * r j) := by grind
    by_cases hlt : p i * r j < p j * r i
    · have := OrderedRing.mul_lt_mul_of_pos_left hlt hq
      grind
    · grind
  · have Z : p j = 0 := by grind
    have := OrderedRing.mul_nonneg hi hr
    rw [Z]
    grind

theorem Below.factor {a : R} (h : Below p q) (ha : 0 ≤ a) :
    Below (SquareRootBarrier.factor a p) (SquareRootBarrier.factor a q) := by
  constructor
  · intro i
    have A := h.pos i
    have B := OrderedRing.mul_nonneg ha (h.pos (i-1))
    unfold SquareRootBarrier.factor
    grind
  · intro i
    exact OrderedAdd.add_le_add (h.coeff i)
      (OrderedRing.mul_le_mul_of_nonneg_left (h.coeff (i-1)) ha)
  · intro i j hij
    by_cases e : i = j
    · subst j; exact Std.le_refl _
    have h₀ := h.minor i j hij
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_left (h.minor (i-1) j (by omega)) ha
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_left (h.minor i (j-1) (by omega)) ha
    have h₃ := OrderedRing.mul_le_mul_of_nonneg_left (h.minor (i-1) (j-1) (by omega))
      (OrderedRing.mul_nonneg ha ha)
    unfold SquareRootBarrier.factor
    grind

theorem Below.common {xs : List R} (h : Below p q) (hx : ∀ a ∈ xs, 0 ≤ a) :
    Below (SquareRootBarrier.common xs p) (SquareRootBarrier.common xs q) := by
  induction xs with
  | nil => exact h
  | cons a xs ih =>
    exact (ih fun b hb => hx b (List.mem_cons_of_mem _ hb)).factor
      (hx a (List.mem_cons_self ..))

/-- Increase only the last coefficient of a degree-at-most-m factor,
then multiply by any product of nonnegative linear factors. -/
theorem compare_top {m : Int} (hpos : ∀ i, 0 ≤ p i)
    (hfix : ∀ i, i < m → p i = q i) (htop : p m ≤ q m)
    (htail : ∀ i, m < i → p i = 0 ∧ q i = 0)
    {xs : List R} (hx : ∀ a ∈ xs, 0 ≤ a) :
    Below (common xs p) (common xs q) := by
  apply Below.common _ hx
  have hcoef : ∀ i, p i ≤ q i := by
    intro i
    by_cases l : i < m
    · rw [hfix i l]; exact Std.le_refl _
    by_cases h : i = m
    · exact h ▸ htop
    obtain ⟨a,b⟩ := htail i (by omega)
    rw [a,b]; exact Std.le_refl _
  refine ⟨hpos, hcoef, ?_⟩
  intro i j hij
  by_cases e : i = j
  · subst j; exact Std.le_refl _
  by_cases h : m < j
  · obtain ⟨a,b⟩ := htail j h
    rw [a,b]; grind
  rw [← hfix i (by omega)]
  have := OrderedRing.mul_le_mul_of_nonneg_left (hcoef j) (hpos i)
  grind

end SquareRootBarrier
