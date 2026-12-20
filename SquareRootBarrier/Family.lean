import SquareRootBarrier.Compact

/-! The compact-family form of the coefficient comparison theorem.
Terminal rows are defined solely by single-block tests. -/
noncomputable section
namespace SquareRootBarrier
open Set

def Minimal (K : Set RealRow) (B : ℝ) (m : ℤ) (d : ℕ) (p : RealRow) : Prop :=
  p ∈ K ∧ ∀ q ∈ K, ¬ Step B m d q p

def Maximal (K : Set RealRow) (B : ℝ) (m : ℤ) (d : ℕ) (p : RealRow) : Prop :=
  p ∈ K ∧ ∀ q ∈ K, ¬ Step B m d p q

variable {K : Set RealRow} {p q r : RealRow} {m : ℤ} {d : ℕ} {B : ℝ}

theorem endpoints (hK : IsCompact K) (hB : 0 ≤ B) (hp : p ∈ K)
    (hpos : ∀ i, 0 ≤ p i) (m : ℤ) (d : ℕ) :
    (∃ a, Minimal K B m d a ∧ Strong B m d a p) ∧
    (∃ b, Maximal K B m d b ∧ Strong B m d p b) := by
  constructor
  · have hc : IsCompact (K ∩ {x | Strong B m d x p}) :=
      compact_strong hK continuous_id continuous_const
    obtain ⟨a,ha,hle⟩ := hc.exists_isMinOn ⟨p,hp,Strong.refl hpos⟩
      (continuous_apply m).continuousOn
    refine ⟨a, ⟨ha.1, ?_⟩, ha.2⟩
    intro z hz step
    have hs : Strong B m d z a := ⟨step.compare hB,step.gap⟩
    exact (not_lt_of_ge (hle (show z ∈ K ∩ {x | Strong B m d x p} from
      ⟨hz, hs.trans ha.2⟩))) step.strict
  · have hc : IsCompact (K ∩ {x | Strong B m d p x}) :=
      compact_strong hK continuous_const continuous_id
    obtain ⟨b,hb,hle⟩ := hc.exists_isMaxOn ⟨p,hp,Strong.refl hpos⟩
      (continuous_apply m).continuousOn
    refine ⟨b, ⟨hb.1, ?_⟩, hb.2⟩
    intro z hz step
    have hs : Strong B m d b z := ⟨step.compare hB,step.gap⟩
    exact (not_lt_of_ge (hle (show z ∈ K ∩ {x | Strong B m d p x} from
      ⟨hz, Strong.trans hb.2 hs⟩))) step.strict

/-- With unique terminal rows, the same two lists optimize every comparison. -/
theorem common_extrema (hK : IsCompact K) (hB : 0 ≤ B) (hne : K.Nonempty)
    (hpos : ∀ p ∈ K, ∀ i, 0 ≤ p i)
    (hmin : ∀ a b, Minimal K B m d a → Minimal K B m d b → a = b)
    (hmax : ∀ a b, Maximal K B m d a → Maximal K B m d b → a = b) :
    ∃ a ∈ K, ∃ b ∈ K, ∀ p ∈ K, Strong B m d a p ∧ Strong B m d p b := by
  obtain ⟨u,hu⟩ := hne
  obtain ⟨⟨a,ha,_⟩,⟨b,hb,_⟩⟩ := endpoints hK hB hu (hpos u hu) m d
  refine ⟨a,ha.1,b,hb.1,?_⟩
  intro p hp
  obtain ⟨⟨c,hc,hcp⟩,⟨e,he,hpe⟩⟩ := endpoints hK hB hp (hpos p hp) m d
  rw [hmin a c ha hc,hmax b e hb he]
  exact ⟨hcp,hpe⟩

def products (B : ℝ) : ℕ → Set RealRow
  | 0 => {unitRow 0}
  | n+1 => (fun u : ℝ × RealRow => factor u.1 u.2) ''
      (Icc 0 B ×ˢ products B n)

theorem products_iff (n : ℕ) :
    p ∈ products B n ↔ ∃ xs : List ℝ, xs.length = n ∧
      (∀ a ∈ xs, a ∈ Icc 0 B) ∧ p = common xs (unitRow 0) := by
  induction n generalizing p with
  | zero =>
    simp [products, common]
  | succ n ih =>
    constructor
    · rintro ⟨⟨a,y⟩,⟨ha,hy⟩,rfl⟩
      obtain ⟨xs,len,hx,rfl⟩ := ih.mp hy
      refine ⟨a::xs, by simp [len], ?_, rfl⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ha
      · exact hx z hz
    · rintro ⟨_ | ⟨a,xs⟩, len, hx, rfl⟩
      · simp at len
      · refine ⟨(a,common xs (unitRow 0)),⟨hx a (by simp),ih.mpr ?_⟩,rfl⟩
        exact ⟨xs, by simpa using len, fun x h => hx x (by simp [h]),rfl⟩

theorem products_compact (B : ℝ) (n : ℕ) : IsCompact (products B n) := by
  induction n with
  | zero => exact isCompact_singleton
  | succ n ih =>
    apply (isCompact_Icc.prod ih).image
    apply continuous_pi
    intro i
    exact ((continuous_apply i).comp continuous_snd).add
      (continuous_fst.mul ((continuous_apply (i-1)).comp continuous_snd))

theorem products_nonneg {n : ℕ} (hp : p ∈ products B n) (i : ℤ) : 0 ≤ p i := by
  obtain ⟨xs,_,hx,rfl⟩ := (products_iff n).mp hp
  have hu : ∀ j, 0 ≤ (unitRow 0 : RealRow) j := by
    intro j; unfold unitRow; split <;> simp
  exact ((Below.refl hu).common (xs:=xs) (fun a h => (hx a h).1)).pos i

/-- Positive coefficients of a product have no holes below them. -/
theorem products_pred {n : ℕ} (hp : p ∈ products B n) {k : ℤ} (hk : 0 < k)
    (h : 0 < p k) : 0 < p (k-1) := by
  induction n generalizing p with
  | zero =>
    have he : p = unitRow 0 := hp
    rw [he,unitRow,if_neg (ne_of_gt hk)] at h
    exact (lt_irrefl _ h).elim
  | succ n ih =>
    obtain ⟨⟨a,q⟩,⟨ha,hq⟩,rfl⟩ := hp
    change 0 < q k + a*q (k-1) at h
    change 0 < q (k-1) + a*q (k-1-1)
    refine add_pos_of_pos_of_nonneg ?_ (mul_nonneg ha.1 (products_nonneg hq _))
    by_cases he : 0 < q k
    · exact ih hq he
    · exact pos_of_mul_pos_right (by linarith : 0 < a*q (k-1)) ha.1

/-- The initial-coefficient formulation of the fixed-moment fibre. -/
def fibre (B : ℝ) (n : ℕ) (m : ℤ) (s : RealRow) : Set RealRow :=
  products B n ∩ ⋂ i : ℤ, ⋂ (_ : i < m), {p | p i = s i}

theorem compact_fibre (B : ℝ) (n : ℕ) (m : ℤ) (s : RealRow) :
    IsCompact (fibre B n m s) := by
  exact (products_compact B n).inter_right (isClosed_iInter fun i =>
    isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const)

/-- Every product is bracketed by two terminal products in its own fibre.
The comparison includes all coefficient ratios and both shifted expansions. -/
theorem bracket {n : ℕ} (hB : 0 ≤ B) (hp : p ∈ products B n) (k : ℕ) :
    let K := fibre B n k p
    (∃ a, Minimal K B k (n-k) a ∧ Strong B k (n-k) a p) ∧
    (∃ b, Maximal K B k (n-k) b ∧ Strong B k (n-k) p b) := by
  apply endpoints (compact_fibre B n k p) hB _ (products_nonneg hp)
  exact ⟨hp, by simp⟩

end SquareRootBarrier
