import SquareRootBarrier.Steps
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Globalization on a compact family of rows. No finite descent or
connectedness of the moment fibre is required. -/
noncomputable section
namespace SquareRootBarrier

open Set
abbrev RealRow := Row ℝ
variable {p q r : RealRow} {B : ℝ} {m : ℤ} {d : ℕ}

def expand (B : ℝ) (m : ℤ) (d : ℕ) (w : Fin (d+1) → ℝ) : RealRow :=
  fun i => ∑ j, w j * basis B m j.val i

theorem Cone.weights (h : Cone B m d p) :
    ∃ w : Fin (d+1) → ℝ, (∀ j, 0 ≤ w j) ∧ expand B m d w = p := by
  induction h with
  | gen j hj =>
    let k : Fin (d+1) := ⟨j, Nat.lt_succ_of_le hj⟩
    refine ⟨fun t => if t = k then 1 else 0, ?_, ?_⟩
    · intro t; by_cases e : t = k <;> simp [e]
    · funext i
      simp [expand, ite_mul, k]
  | @scale f c hc _ ih =>
    obtain ⟨w, hw, rfl⟩ := ih
    refine ⟨fun t => c * w t, fun t => mul_nonneg hc (hw t), ?_⟩
    funext i
    simp only [expand, Finset.mul_sum, mul_assoc]
  | @plus f g _ _ hf hg =>
    obtain ⟨w, hw, rfl⟩ := hf
    obtain ⟨v, hv, rfl⟩ := hg
    refine ⟨fun t => w t + v t, fun t => add_nonneg (hw t) (hv t), ?_⟩
    funext i
    simp only [expand, add_mul, Finset.sum_add_distrib]

theorem cone_zero : Cone B m d (fun _ => 0) := by
  simpa using (Cone.scale 0 (le_refl (0:ℝ)) (Cone.gen (B:=B) (m:=m) (d:=d) 0 (Nat.zero_le _)))

theorem cone_expand {w : Fin (d+1) → ℝ} (hw : ∀ j, 0 ≤ w j) :
    Cone B m d (expand B m d w) := by
  have H : ∀ s : Finset (Fin (d+1)), Cone B m d
      (fun i => ∑ j ∈ s, w j * basis B m j.val i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (cone_zero (B:=B) (m:=m) (d:=d))
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact .plus (.scale _ (hw j) (.gen j.val (Nat.le_of_lt_succ j.isLt))) ih
  exact H Finset.univ

theorem expand_mass (w : Fin (d+1) → ℝ) :
    expand B m d w m = ∑ j, w j := by
  simp [expand, fun j => (basis_start B m j).1]

theorem continuous_expand : Continuous (expand B m d) := by
  apply continuous_pi
  intro i
  exact continuous_finset_sum _ fun j _ => (continuous_apply j).mul continuous_const

/-- A bounded slice of the cone is compact because each generator has
coefficient 1 in position m. -/
theorem compactSlice (B : ℝ) (m : ℤ) (d : ℕ) (L : ℝ) :
    IsCompact {z : RealRow | Cone B m d z ∧ z m ≤ L} := by
  let F := expand B m d
  let C := Icc (0 : Fin (d+1) → ℝ) (fun _ => L)
  have eq : {z : RealRow | Cone B m d z ∧ z m ≤ L} =
      F '' C ∩ {z | z m ≤ L} := by
    ext z
    constructor
    · rintro ⟨hz,hL⟩
      obtain ⟨w,hw,rfl⟩ := hz.weights
      refine ⟨⟨w, ⟨hw, ?_⟩, rfl⟩, hL⟩
      intro j
      rw [expand_mass] at hL
      exact le_trans (Finset.single_le_sum (f:=w) (fun i _ => hw i)
        (Finset.mem_univ j)) hL
    · rintro ⟨⟨w,hw,rfl⟩,hL⟩
      exact ⟨cone_expand hw.1, hL⟩
  rw [eq]
  exact (isCompact_Icc.image continuous_expand).inter_right
    (isClosed_le (continuous_apply m) continuous_const)

def Strong (B : ℝ) (m : ℤ) (d : ℕ) (p q : RealRow) : Prop :=
  Below p q ∧ Cone B m d (fun i => q i - p i)

theorem Strong.refl (hp : ∀ i, 0 ≤ p i) : Strong B m d p p :=
  ⟨.refl hp, by simpa using (cone_zero (B:=B) (m:=m) (d:=d))⟩

theorem Strong.trans (h : Strong B m d p q) (g : Strong B m d q r) :
    Strong B m d p r := by
  refine ⟨h.1.trans g.1, ?_⟩
  have e : (fun i => r i - p i) = fun i => (r i - q i) + (q i - p i) := by
    funext i; ring
  rw [e]
  exact .plus g.2 h.2

theorem closed_below {X : Type} [TopologicalSpace X] {f g : X → RealRow}
    (hf : Continuous f) (hg : Continuous g) : IsClosed {x | Below (f x) (g x)} := by
  have eq : {x | Below (f x) (g x)} =
      (⋂ i, {x | 0 ≤ f x i}) ∩ (⋂ i, {x | f x i ≤ g x i}) ∩
      (⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {x | f x j * g x i ≤ f x i * g x j}) := by
    ext x
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun h => ⟨⟨h.pos,h.coeff⟩,h.minor⟩,
      fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  rw [eq]
  have F := continuous_pi_iff.mp hf
  have G := continuous_pi_iff.mp hg
  exact ((isClosed_iInter fun i => isClosed_le continuous_const (F i)).inter
    (isClosed_iInter fun i => isClosed_le (F i) (G i))).inter
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le ((F j).mul (G i)) ((F i).mul (G j)))

theorem compact_strong {K : Set RealRow} (hc : IsCompact K)
    {f g : RealRow → RealRow} (hf : Continuous f) (hg : Continuous g) :
    IsCompact (K ∩ {x | Strong B m d (f x) (g x)}) := by
  have hdiff : Continuous (fun x => g x - f x) := hg.sub hf
  obtain ⟨L,hL⟩ := hc.bddAbove_image ((continuous_apply m).comp hdiff).continuousOn
  have eq : K ∩ {x | Strong B m d (f x) (g x)} =
      (K ∩ {x | Below (f x) (g x)}) ∩
      (fun x => g x - f x) ⁻¹' {z | Cone B m d z ∧ z m ≤ L} := by
    ext x
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩, h.2.2, hL ⟨x,h.1,rfl⟩⟩,
      fun h => ⟨h.1.1,h.1.2,h.2.1⟩⟩
  rw [eq]
  exact (hc.inter_right (closed_below hf hg)).inter_right
    ((compactSlice B m d L).isClosed.preimage hdiff)

end SquareRootBarrier
