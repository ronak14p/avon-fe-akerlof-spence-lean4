import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
Two types, competitive expected-product wages net of low productivity.
Spence (1973), pp. 358–363 motivates the model. The general parameters,
weak indifference convention and quantitative refinement are modeling choices.
-/
namespace Papers.Spence1973
noncomputable section

structure Market where
  D : ℝ
  a : ℝ
  b : ℝ
  p : ℝ
  gap : 0 < D
  low : b < a
  high : 0 < b
  prior : 0 < p
  interior : p < 1

variable (M : Market)

def pool := M.p * M.D
def riley := M.D / M.a

theorem slopes : 0 < M.a := M.high.trans M.low

theorem singleCrossing {x y : ℝ} (h : x < y) :
    M.b*y - M.b*x < M.a*y - M.a*x := by
  linarith [mul_lt_mul_of_pos_right M.low (sub_pos.mpr h)]

theorem poolBounds : 0 < pool M ∧ pool M < M.D := by
  unfold pool
  exact ⟨mul_pos M.prior M.gap, by simpa using mul_lt_mul_of_pos_right M.interior M.gap⟩

/-- Wages encode posteriors bijectively. -/
theorem posterior (w : ℝ) : (0 ≤ w ∧ w ≤ M.D) ↔
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ w = q*M.D := by
  constructor
  · rintro ⟨h, k⟩
    exact ⟨w/M.D, div_nonneg h M.gap.le, (div_le_iff₀ M.gap).2 (by simpa),
      (div_mul_cancel₀ w M.gap.ne').symm⟩
  · rintro ⟨q,h,k,rfl⟩
    exact ⟨mul_nonneg h M.gap.le, by simpa using mul_le_mul_of_nonneg_right k M.gap.le⟩

/-- Bayes wages on path, feasible posteriors everywhere, and global optimality. -/
structure PBE (x y : ℝ) (w : ℝ → ℝ) : Prop where
  left : 0 ≤ x
  right : 0 ≤ y
  feasible : ∀ e, 0 ≤ e → 0 ≤ w e ∧ w e ≤ M.D
  pooled : x = y → w x = pool M
  reveals : x ≠ y → w x = 0 ∧ w y = M.D
  optL : ∀ e, 0 ≤ e → w e - M.a*e ≤ w x - M.a*x
  optH : ∀ e, 0 ≤ e → w e - M.b*e ≤ w y - M.b*y

def Outcome (x y : ℝ) := ∃ w, PBE M x y w

variable {M : Market} {x y : ℝ} {w : ℝ → ℝ}

theorem outside (h : PBE M x y w) :
    0 ≤ w x - M.a*x ∧ 0 ≤ w y - M.b*y := by
  have f := (h.feasible 0 le_rfl).1
  constructor <;> linarith [h.optL 0 le_rfl, h.optH 0 le_rfl]

theorem separating (ne : x ≠ y) : Outcome M x y ↔
    x = 0 ∧ M.D ≤ M.a*y ∧ M.b*y ≤ M.D := by
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨l,r⟩ := h.reveals ne
    obtain ⟨u,v⟩ := outside h
    have z : x = 0 := h.left.eq_or_lt.elim Eq.symm fun hx => by
      linarith [mul_pos (slopes M) hx]
    exact ⟨z, by linarith [h.optL y h.right, congrArg (M.a * ·) z], by linarith⟩
  · rintro ⟨rfl, l, r⟩
    have hy : 0 < y := pos_of_mul_pos_right (M.gap.trans_le l) (slopes M).le
    let v := fun e : ℝ => if e = y then M.D else 0
    have z : v 0 = 0 := if_neg ne
    have t : v y = M.D := if_pos rfl
    refine ⟨v, le_rfl, hy.le, ?_, fun f => (ne f).elim, fun _ => ⟨z,t⟩, ?_, ?_⟩
    · intro e _
      unfold v
      split <;> simp [M.gap.le]
    · intro e he
      rw [z]
      by_cases eq : e = y
      · rw [eq,t]; linarith
      · rw [show v e = 0 from if_neg eq]; linarith [mul_nonneg (slopes M).le he]
    · intro e he
      by_cases eq : e = y
      · rw [eq]
      · rw [t, show v e = 0 from if_neg eq]; linarith [mul_nonneg M.high.le he]

theorem pooling : Outcome M x x ↔ 0 ≤ x ∧ M.a*x ≤ pool M := by
  constructor
  · rintro ⟨w,h⟩
    exact ⟨h.left, by linarith [(outside h).1, h.pooled rfl]⟩
  · rintro ⟨hx,l⟩
    let v := fun e : ℝ => if e = x then pool M else 0
    have z : v x = pool M := if_pos rfl
    refine ⟨v,hx,hx,?_,fun _ => z,fun f => (f rfl).elim,?_,?_⟩
    · intro e _
      unfold v
      split
      · exact ⟨(poolBounds M).1.le,(poolBounds M).2.le⟩
      · exact ⟨le_rfl,M.gap.le⟩
    · intro e he
      by_cases eq : e = x
      · rw [eq]
      · rw [z, show v e = 0 from if_neg eq]; linarith [mul_nonneg (slopes M).le he]
    · intro e he
      by_cases eq : e = x
      · rw [eq]
      · rw [z, show v e = 0 from if_neg eq]
        linarith [mul_nonneg M.high.le he, mul_le_mul_of_nonneg_right M.low.le hx]

theorem rileyFacts (M : Market) :
    0 < riley M ∧ M.a * riley M = M.D ∧ M.b * riley M < M.D := by
  have hp : 0 < riley M := div_pos M.gap (slopes M)
  have eq : M.a * riley M = M.D := mul_div_cancel₀ M.D (slopes M).ne'
  exact ⟨hp,eq,by linarith [mul_lt_mul_of_pos_right M.low hp]⟩

theorem rileyExists (M : Market) : Outcome M 0 (riley M) := by
  obtain ⟨h,e,k⟩ := rileyFacts M
  exact (separating h.ne).2 ⟨rfl,e.ge,k.le⟩

theorem leastSignal (ne : x ≠ y) (h : Outcome M x y) : riley M ≤ y := by
  apply (div_le_iff₀ (slopes M)).2
  rw [mul_comm]
  exact ((separating ne).1 h).2.1

/-- Off path, exclude a type only if even the highest wage is strictly worse.
With one type left, the competitive wage is that type's productivity. -/
def Intuitive (M : Market) (x y : ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ e, 0 ≤ e → e ≠ x → e ≠ y →
    (M.D - M.a*e < w x - M.a*x → M.D - M.b*e ≤ w y - M.b*y) ∧
    (M.D - M.b*e < w y - M.b*y → 0 - M.a*e ≤ w x - M.a*x)

/-- Permissible wage after deleting equilibrium-dominated types.
When neither survives we impose no restriction beyond feasibility. -/
def Reply (M : Market) (u v e z : ℝ) : Prop :=
  0 ≤ z ∧ z ≤ M.D ∧
  (M.D-M.a*e < u → v ≤ M.D-M.b*e → z = M.D) ∧
  (M.D-M.b*e < v → u ≤ M.D-M.a*e → z = 0)

/-- With two types, the reduced test exactly captures the existence of
a competitive reply deterring both types after deletion at every unused signal. -/
theorem replyTest (h : PBE M x y w) :
    Intuitive M x y w ↔ ∀ e, 0 ≤ e → e ≠ x → e ≠ y →
    ∃ z, Reply M (w x-M.a*x) (w y-M.b*y) e z ∧
      z-M.a*e ≤ w x-M.a*x ∧ z-M.b*e ≤ w y-M.b*y := by
  constructor
  · intro ck e he hx hy
    have c := ck e he hx hy
    by_cases low : M.D-M.a*e < w x-M.a*x
    · refine ⟨M.D, ⟨M.gap.le, le_rfl, fun _ _ => rfl, ?_⟩,low.le,c.1 low⟩
      exact fun _ l => (low.not_ge l).elim
    · refine ⟨0, ⟨le_rfl, M.gap.le, fun l => (low l).elim,fun _ _ => rfl⟩, ?_, ?_⟩
      · exact (sub_nonpos.mpr (mul_nonneg (slopes M).le he)).trans (outside h).1
      · exact (sub_nonpos.mpr (mul_nonneg M.high.le he)).trans (outside h).2
  · intro f e he hx hy
    obtain ⟨z,⟨l,_,hi,_⟩,a,b⟩ := f e he hx hy
    constructor
    · intro low
      by_contra! gain
      rw [hi low gain.le] at b
      exact gain.not_ge b
    · intro _
      linarith

def margin (M : Market) (u v : ℝ) :=
  (M.a*(M.D-v) - M.b*(M.D-u))/(M.a+M.b)

def center (M : Market) (u v : ℝ) := (2*M.D-u-v)/(M.a+M.b)

theorem balance (M : Market) (u v : ℝ) :
    u - (M.D-M.a*center M u v) = margin M u v ∧
    M.D-M.b*center M u v-v = margin M u v := by
  have ha := slopes M
  have hb := M.high
  unfold center margin
  constructor <;> field_simp <;> ring

theorem sharpMargin (M : Market) (u v e : ℝ) :
    min (u - (M.D-M.a*e)) (M.D-M.b*e-v) ≤ margin M u v ∧
    (min (u - (M.D-M.a*e)) (M.D-M.b*e-v) = margin M u v ↔ e = center M u v) := by
  obtain ⟨l,r⟩ := balance M u v
  rcases lt_trichotomy e (center M u v) with h|h|h
  · have k := mul_lt_mul_of_pos_left h (slopes M)
    have b : min (u - (M.D-M.a*e)) (M.D-M.b*e-v) < margin M u v :=
      lt_of_le_of_lt (min_le_left _ _) (by linarith)
    exact ⟨b.le, iff_of_false b.ne h.ne⟩
  · simp [h,l,r]
  · have k := mul_lt_mul_of_pos_left h M.high
    have b : min (u - (M.D-M.a*e)) (M.D-M.b*e-v) < margin M u v :=
      lt_of_le_of_lt (min_le_right _ _) (by linarith)
    exact ⟨b.le, iff_of_false b.ne h.ne'⟩

theorem criterion (h : PBE M x y w) :
    Intuitive M x y w ↔ margin M (w x-M.a*x) (w y-M.b*y) ≤ 0 := by
  let u := w x-M.a*x
  let v := w y-M.b*y
  let e := center M u v
  have l : u - (M.D-M.a*e) = margin M u v := (balance M u v).1
  have r : M.D-M.b*e-v = margin M u v := (balance M u v).2
  constructor
  · intro ck
    change margin M u v ≤ 0
    by_contra! pos
    have bad : M.D-M.a*e < u := by linarith
    have gain : v < M.D-M.b*e := by linarith
    have hx : e ≠ x := by
      intro eq
      rw [eq] at bad
      unfold u at bad
      linarith [(h.feasible x h.left).2]
    have hy : e ≠ y := by
      intro eq
      have eqw := (h.reveals (show x ≠ y by exact fun f => hx (eq.trans f.symm))).2
      rw [eq] at gain
      unfold v at gain
      linarith
    have hu : u ≤ M.D := sub_le_self _ (mul_nonneg (slopes M).le h.left)
      |>.trans (h.feasible x h.left).2
    have he : 0 < e := pos_of_mul_pos_right (show 0 < M.a*e by linarith) (slopes M).le
    exact gain.not_ge ((ck e he.le hx hy).1 bad)
  · intro bound t ht _ _
    constructor
    · intro bad
      by_contra! gain
      exact (lt_min (sub_pos.mpr bad) (sub_pos.mpr gain)).not_ge
        ((sharpMargin M u v t).1.trans bound)
    · intro _
      exact (sub_nonpos.mpr (mul_nonneg (slopes M).le ht)).trans (outside h).1

theorem poolMargin (M : Market) (x : ℝ) :
    margin M (pool M-M.a*x) (pool M-M.b*x) =
    (M.a-M.b)*(M.D-pool M)/(M.a+M.b) := by
  unfold margin
  ring

theorem separationMargin (M : Market) (y : ℝ) :
    margin M 0 (M.D-M.b*y) = M.b*(M.a*y-M.D)/(M.a+M.b) := by
  unfold margin
  ring

theorem selection (h : PBE M x y w) :
    Intuitive M x y w ↔ x = 0 ∧ y = riley M := by
  rw [criterion h]
  by_cases eq : x = y
  · subst y
    rw [h.pooled rfl, poolMargin]
    have pos := div_pos (mul_pos (sub_pos.mpr M.low) (sub_pos.mpr (poolBounds M).2))
      (add_pos (slopes M) M.high)
    exact iff_of_false pos.not_ge (fun k => (rileyFacts M).1.ne (k.1.symm.trans k.2))
  · obtain ⟨l,r⟩ := h.reveals eq
    obtain ⟨z,lb,_⟩ := (separating eq).1 (show Outcome M x y from ⟨w,h⟩)
    rw [l,r,z,mul_zero,sub_zero,separationMargin,div_le_iff₀ (add_pos (slopes M) M.high),
      zero_mul, and_iff_right rfl]
    constructor
    · intro k
      have top : M.a*y ≤ M.D := by
        by_contra! f
        exact (mul_pos M.high (sub_pos.mpr f)).not_ge k
      exact mul_left_cancel₀ (slopes M).ne' (top.antisymm lb |>.trans (rileyFacts M).2.1.symm)
    · intro k
      rw [k,(rileyFacts M).2.1,sub_self,mul_zero]

theorem uniqueOutcome (M : Market) (x y : ℝ) :
    (∃ w, PBE M x y w ∧ Intuitive M x y w) ↔ x = 0 ∧ y = riley M := by
  constructor
  · rintro ⟨w,h,c⟩
    exact (selection h).1 c
  · rintro ⟨rfl,rfl⟩
    obtain ⟨w,h⟩ := rileyExists M
    exact ⟨w,h,(selection h).2 ⟨rfl,rfl⟩⟩

def waste (M : Market) (x y : ℝ) := (1-M.p)*(M.a*x)+M.p*(M.b*y)
def welfare (M : Market) (x y : ℝ) := (1-M.p)*(0-M.a*x)+M.p*(M.D-M.b*y)

theorem accounting (M : Market) (x y : ℝ) :
    pool M - welfare M x y = waste M x y := by unfold pool welfare waste; ring

theorem strictLoss (hx : 0 ≤ x) (hy : 0 ≤ y) :
    welfare M x y < pool M ↔ 0 < x ∨ 0 < y := by
  rw [← sub_pos, accounting]
  unfold waste
  constructor
  · intro k
    by_contra! f
    simp [f.1.antisymm hx,f.2.antisymm hy] at k
  · rintro (k|k)
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr M.interior) (mul_pos (slopes M) k))
        (mul_nonneg M.prior.le (mul_nonneg M.high.le hy))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr M.interior.le)
        (mul_nonneg (slopes M).le hx)) (mul_pos M.prior (mul_pos M.high k))

theorem efficientSeparator (ne : x ≠ y) (h : Outcome M x y) :
    welfare M x y ≤ welfare M 0 (riley M) ∧
    (welfare M x y = welfare M 0 (riley M) ↔ y = riley M) ∧
    welfare M x y < pool M := by
  have k := leastSignal ne h
  have z := ((separating ne).1 h).1
  subst x
  have pos := (rileyFacts M).1.trans_le k
  refine ⟨?_,?_,(strictLoss le_rfl pos.le).2 (Or.inr pos)⟩
  · unfold welfare
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_left k M.high.le) _) M.prior.le)
  · unfold welfare
    simp only [add_right_inj,mul_right_inj' M.prior.ne',sub_right_inj,mul_right_inj' M.high.ne']

theorem excessIdentity (M : Market) (y : ℝ) :
    M.a*(waste M 0 y - waste M 0 (riley M)) =
      M.p*(M.a+M.b)*margin M 0 (M.D-M.b*y) := by
  rw [separationMargin, mul_assoc M.p, mul_div_cancel₀ _ (add_pos (slopes M) M.high).ne']
  unfold waste
  linear_combination -M.p*M.b*(rileyFacts M).2.1

/-- A pooling signal equally costly in aggregate as the least-cost separator. -/
def crossing (M : Market) := M.p*(M.b*riley M)/((1-M.p)*M.a+M.p*M.b)

theorem crossingFacts (M : Market) :
    0 < crossing M ∧ M.a * crossing M < pool M ∧ Outcome M (crossing M) (crossing M) := by
  have h := mul_pos (sub_pos.mpr M.interior) (slopes M)
  have den := add_pos h (mul_pos M.prior M.high)
  have pos := div_pos (mul_pos M.prior (mul_pos M.high (rileyFacts M).1)) den
  have lt : M.a * crossing M < pool M := by
    unfold crossing pool
    rw [← mul_div_assoc,div_lt_iff₀ den]
    have s := mul_pos (mul_pos M.prior M.gap)
      (mul_pos (sub_pos.mpr M.interior) (sub_pos.mpr M.low))
    linear_combination s + M.p*M.b*(rileyFacts M).2.1
  exact ⟨pos,lt,pooling.2 ⟨pos.le,lt.le⟩⟩

theorem welfareRank (M : Market) (x : ℝ) :
    welfare M 0 (riley M) ≤ welfare M x x ↔ x ≤ crossing M := by
  have den := add_pos (mul_pos (sub_pos.mpr M.interior) (slopes M)) (mul_pos M.prior M.high)
  unfold welfare crossing
  rw [le_div_iff₀ den]
  constructor <;> intro k <;> linarith

end
end Papers.Spence1973
