import SquareRootBarrier.Gap

/-! A replacement is specified just by the coefficients of the two small
blocks and the slopes of their common factors. In particular the two small
blocks need not themselves split over the base ring. -/
namespace SquareRootBarrier
open Lean.Grind Std

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {p q r : Row R} {B : R} {m : Int} {d : Nat}

/-- One strict replacement of a block of degree m, with a positive preceding coefficient. -/
def Step (B : R) (m : Int) (d : Nat) (p q : Row R) : Prop :=
  ∃ (xs : List R) (a b : Row R), xs.length = d ∧ (∀ x ∈ xs, InBox B x) ∧
    (∀ i, 0 ≤ a i) ∧ (∀ i, i < m → a i = b i) ∧ a m < b m ∧
    (∀ i, m < i → a i = 0 ∧ b i = 0) ∧ 0 < b (m-1) ∧
    p = common xs a ∧ q = common xs b

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem common_start (xs : List R) (h : ∀ i, i < m → p i = q i) :
    (∀ i, i < m → common xs p i = common xs q i) ∧
    common xs q m - common xs p m = q m - p m := by
  induction xs with
  | nil => exact ⟨h, rfl⟩
  | cons a xs ih =>
    simp only [common, factor]
    constructor
    · intro i hi
      rw [ih.1 _ hi, ih.1 _ (by omega)]
    · rw [ih.1 (m-1) (by omega)]
      have := ih.2
      grind

theorem Step.strict (s : Step B m d p q) : p m < q m := by
  obtain ⟨xs,a,b,_,_,_,he,ht,_,_,rfl,rfl⟩ := s
  have := (common_start xs he).2
  grind

theorem Step.compare (s : Step B m d p q) (hB : 0 ≤ B) : Below p q := by
  obtain ⟨xs,a,b,_,hx,hp,he,ht,hz,_,rfl,rfl⟩ := s
  apply compare_top hp he (Std.le_of_lt ht) hz
  intro t h
  obtain ⟨v,hv,_,rfl⟩ := hx t h
  exact OrderedRing.mul_nonneg hv hB

theorem Step.gap (s : Step B m d p q) :
    Cone B m d (fun i => q i - p i) := by
  obtain ⟨xs,a,b,rfl,hx,_,he,ht,hz,_,rfl,rfl⟩ := s
  exact top_gap he (Std.le_of_lt ht) hz hx

/-- Sequences of changes need not use the same background. -/
inductive Path (B : R) (m : Int) (d : Nat) : Row R → Row R → Prop
  | start {p : Row R} (hp : ∀ i, 0 ≤ p i) : Path B m d p p
  | next {p q r : Row R} (h : Path B m d p q) (s : Step B m d q r) : Path B m d p r

theorem Path.compare (h : Path B m d p q) (hB : 0 ≤ B) : Below p q := by
  induction h with
  | start hp => exact .refl hp
  | next _ s ih => exact ih.trans (s.compare hB)

theorem Path.gap (h : Path B m d p q) : Cone B m d (fun i => q i - p i) := by
  induction h with
  | start hp =>
    have e : (fun i => p i - p i) = fun i => 0 * basis B m 0 i := by
      funext i; grind
    rw [e]
    exact .scale 0 (Std.le_refl _) (.gen 0 (by omega))
  | @next q r _ s ih =>
    have e : (fun i => r i - p i) = fun i => (q i - p i) + (r i - q i) := by
      funext i; grind
    rw [e]
    exact .plus ih s.gap

theorem Path.bounds (h : Path B m d p q) (hB : 0 ≤ B) :
    (∀ i j : Int, i ≤ j → p j * q i ≤ p i * q j) ∧
    (∀ i : Int, 0 ≤ q i - p i ∧ q i - p i ≤ (q m - p m) * basis B m d i) :=
  ⟨(h.compare hB).minor, h.gap.envelope hB⟩

/-- Duality for all linear tests on the row, with no size-specific bound. -/
theorem Cone.test (h : Cone B m d p) (F : Row R → R)
    (plus : ∀ f g : Row R, F (fun i => f i + g i) = F f + F g)
    (scale : ∀ c : R, ∀ f : Row R, F (fun i => c * f i) = c * F f)
    (good : ∀ j ≤ d, 0 ≤ F (basis B m j)) : 0 ≤ F p := by
  induction h with
  | gen j hj => exact good j hj
  | scale c hc _ ih => rw [scale]; exact OrderedRing.mul_nonneg hc ih
  | plus _ _ ha hb =>
    rw [plus]
    have := OrderedAdd.add_le_add ha hb
    grind

end SquareRootBarrier
