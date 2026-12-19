import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
Finite competitive repricing inspired by Akerlof (1970), pp. 489–491.
The first n positive indices are the population. Empty supply is absorbing.
-/
namespace Papers.Akerlof1970
open Finset
noncomputable section

structure Market where
  n : ℕ
  m : ℕ → ℝ
  r : ℕ → ℝ
  v : ℕ → ℝ
  positive : ∀ i, 0 < m i
  reserve : Monotone r
  value : Monotone v

variable (M : Market)

def total (f : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range k, M.m (i+1) * f (i+1)
def mass (k : ℕ) := total M (fun _ => 1) k
def price (k : ℕ) := total M M.v k / mass M k

theorem massPos {k : ℕ} (hk : 0 < k) : 0 < mass M k := by
  exact sum_pos (fun i _ => mul_pos (M.positive (i+1)) one_pos) (nonempty_range_iff.mpr hk.ne')

theorem cash {k : ℕ} (hk : 0 < k) : price M k * mass M k = total M M.v k :=
  div_mul_cancel₀ _ (massPos M hk).ne'

theorem priceCap {k : ℕ} (hk : 0 < k) : price M k ≤ M.v k := by
  apply (div_le_iff₀ (massPos M hk)).2
  unfold mass total
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_one,mul_comm (M.v k)]
  exact mul_le_mul_of_nonneg_left (M.value (mem_range.mp hi)) (M.positive _).le

theorem priceMono {j k : ℕ} (hj : 0 < j) (le : j ≤ k) : price M j ≤ price M k := by
  induction k, le using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    apply ih.trans
    apply (le_div_iff₀ (massPos M (Nat.succ_pos i))).2
    have p := hj.trans_le hi
    have h := mul_le_mul_of_nonneg_left ((priceCap M p).trans (M.value (Nat.le_succ i)))
      (M.positive (i+1)).le
    have z := cash M p
    unfold mass total at z ⊢
    rw [sum_range_succ,sum_range_succ,mul_one,mul_add,z,mul_comm (price M i)]
    exact add_le_add le_rfl h

def Accept (i j : ℕ) := j = 0 ∨ (0 < i ∧ M.r j ≤ price M i)
def viable (i : ℕ) := Accept M i i

open Classical in
def step (i : ℕ) := Nat.findGreatest (Accept M i) M.n
open Classical in
def best := Nat.findGreatest (viable M) M.n

variable {i j k t : ℕ}

theorem stepBound (i : ℕ) : step M i ≤ M.n := by
  classical
  exact Nat.findGreatest_le _

theorem threshold (hj : j ≤ M.n) : j ≤ step M i ↔ Accept M i j := by
  classical
  constructor
  · intro h
    have hh : Accept M i (step M i) :=
      Nat.findGreatest_spec (Nat.zero_le _) (show Accept M i 0 from Or.inl rfl)
    rcases hh with z|⟨p,l⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨p,(M.reserve h).trans l⟩
  · exact Nat.le_findGreatest hj

theorem stepMono : Monotone (step M) := by
  intro i j le
  apply (threshold M (stepBound M i)).2
  rcases (threshold M (stepBound M i)).1 (le_refl (step M i)) with z|⟨p,l⟩
  · exact Or.inl z
  · exact Or.inr ⟨p.trans_le le,l.trans (priceMono M p le)⟩

theorem fixedTest (hi : i ≤ M.n) : step M i = i ↔
    viable M i ∧ (i < M.n → ¬Accept M i (i+1)) := by
  constructor
  · intro eq
    refine ⟨(threshold M hi).1 eq.ge, fun h a => ?_⟩
    have := (threshold M h).2 a
    omega
  · rintro ⟨a,b⟩
    have l := (threshold M (i := i) hi).2 a
    have u := stepBound M i
    by_contra! ne
    exact b (by omega) ((threshold M (by omega : i+1 ≤ M.n)).1 (by omega))

theorem bestSpec : best M ≤ M.n ∧ viable M (best M) ∧
    ∀ i, i ≤ M.n → viable M i → i ≤ best M := by
  classical
  exact ⟨Nat.findGreatest_le _, Nat.findGreatest_spec (Nat.zero_le _)
    (show viable M 0 from Or.inl rfl), fun _ h => Nat.le_findGreatest h⟩

theorem greatestFixed : step M (best M) = best M ∧ ∀ i, step M i = i → i ≤ best M := by
  obtain ⟨b,v,g⟩ := bestSpec M
  have h := (threshold M (i := best M) b).2 v
  have u := stepBound M (best M)
  refine ⟨le_antisymm (g _ u ((threshold M u).1 (stepMono M h))) h, ?_⟩
  intro i eq
  have hi : i ≤ M.n := eq ▸ stepBound M i
  exact g i hi ((fixedTest M hi).1 eq).1

theorem collapse : best M = 0 ↔ ∀ i, 0 < i → i ≤ M.n → price M i < M.r i := by
  obtain ⟨b,v,g⟩ := bestSpec M
  constructor
  · intro eq i p hi
    by_contra! h
    have := g i hi (Or.inr ⟨p,h⟩)
    omega
  · intro h
    rcases v with z|⟨p,l⟩
    · exact z
    · exact ((h _ p b).not_ge l).elim

theorem full (hn : 0 < M.n) : best M = M.n ↔ M.r M.n ≤ price M M.n := by
  obtain ⟨b,v,g⟩ := bestSpec M
  constructor
  · intro eq
    rw [eq] at v
    exact (v.resolve_left hn.ne').2
  · intro h
    exact b.antisymm (g _ le_rfl (Or.inr ⟨hn,h⟩))

theorem partialTrade (hn : 0 < M.n) : 0 < best M ∧ best M < M.n ↔
    (∃ i, 0 < i ∧ i ≤ M.n ∧ M.r i ≤ price M i) ∧ price M M.n < M.r M.n := by
  have h := collapse M
  have f := full M hn
  have b := (bestSpec M).1
  rw [Nat.pos_iff_ne_zero, ne_eq, h, lt_iff_le_and_ne, and_iff_right b, ne_eq, f]
  push Not
  rfl

def orbit : ℕ → ℕ
  | 0 => M.n
  | t+1 => step M (orbit t)

theorem bracket (t : ℕ) : best M ≤ orbit M t ∧ orbit M t ≤ M.n := by
  induction t with
  | zero => exact ⟨(bestSpec M).1, le_rfl⟩
  | succ t ih =>
    exact ⟨(greatestFixed M).1.ge.trans (stepMono M ih.1),stepBound M _⟩

theorem drop (hi : i ≤ M.n) (h : best M < i) : step M i < i := by
  by_contra! l
  exact h.not_ge ((bestSpec M).2.2 _ hi ((threshold M hi).1 l))

theorem stays (eq : orbit M t = best M) (le : t ≤ k) : orbit M k = best M := by
  induction k, le using Nat.le_induction with
  | base => exact eq
  | succ i _ ih => rw [orbit, ih,(greatestFixed M).1]

theorem timeBound (t : ℕ) : orbit M t = best M ∨ orbit M t + t ≤ M.n := by
  induction t with
  | zero => exact Or.inr le_rfl
  | succ t ih =>
    by_cases e : orbit M t = best M
    · exact Or.inl (stays M e (Nat.le_succ _))
    · have p := bracket M t
      have h := drop M p.2 (lt_of_le_of_ne p.1 (Ne.symm e))
      rw [orbit]
      omega

theorem ends : orbit M (M.n - best M) = best M := by
  have := timeBound M (M.n - best M)
  have := (bracket M (M.n - best M)).1
  omega

open Classical in
def depth := Nat.find (show ∃ t, orbit M t = best M from ⟨_,ends M⟩)

theorem deadline : depth M ≤ t ↔ orbit M t = best M := by
  classical
  have h : ∃ i, orbit M i = best M := ⟨_,ends M⟩
  exact ⟨stays M (Nat.find_spec h), Nat.find_min' h⟩

theorem depthBound : depth M ≤ M.n - best M := (deadline M).2 (ends M)

/-- A path of t edges in the strictly descending graph above the last viable prefix. -/
def Path : ℕ → ℕ → Prop
  | 0, j => best M < j ∧ j ≤ M.n
  | t+1, j => best M < j ∧ ∃ i, Path t i ∧ j < i ∧ M.r j ≤ price M i

theorem pathTest (t j : ℕ) : Path M t j ↔ best M < j ∧ j ≤ orbit M t := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [Path,orbit]
    constructor
    · rintro ⟨p,i,hi,lt,le⟩
      obtain ⟨_,u⟩ := (ih i).1 hi
      have b := (bracket M t).2
      exact ⟨p,(threshold M (lt.le.trans (u.trans b))).2
        (Or.inr ⟨by omega,le.trans (priceMono M (by omega) u)⟩)⟩
    · rintro ⟨p,le⟩
      have h := (threshold M (le.trans (stepBound M _))).1 le
      have r := (h.resolve_left (by omega)).2
      have g := (bracket M t).1
      have b := (bracket M t).2
      have l : best M < orbit M t := by
        by_contra! f
        rw [f.antisymm g,(greatestFixed M).1] at le
        omega
      exact ⟨p,orbit M t,(ih _).2 ⟨l,le_rfl⟩,le.trans_lt (drop M b l),r⟩

theorem exactDepth (t : ℕ) : t < depth M ↔ ∃ j, Path M t j := by
  rw [← not_le,deadline]
  have b := (bracket M t).1
  constructor
  · intro ne
    exact ⟨_,(pathTest M t _).2 ⟨lt_of_le_of_ne b (Ne.symm ne),le_rfl⟩⟩
  · rintro ⟨j,p⟩
    obtain ⟨h,l⟩ := (pathTest M t j).1 p
    omega

theorem oneAtATime (h : ∀ i, best M < i → i ≤ M.n → step M i = i-1) :
    depth M = M.n - best M := by
  have s : ∀ t, M.n - t ≤ orbit M t := by
    intro t
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      obtain ⟨g,b⟩ := bracket M t
      rw [orbit]
      rcases g.eq_or_lt with e|p
      · rw [← e,(greatestFixed M).1]; omega
      · rw [h _ p b]; omega
  have last := (deadline M (t := depth M)).1 le_rfl
  have := s (depth M)
  have := depthBound M
  omega

/-- Unit masses with r_i = i and v_i = 2i - 3/2 attain the depth bound. -/
def staircase (n : ℕ) : Market where
  n := n
  m := fun _ => 1
  r := fun i => i
  v := fun i => 2*(i : ℝ)-3/2
  positive := fun _ => one_pos
  reserve := fun _ _ le => Nat.cast_le.mpr le
  value := by
    intro i j le
    linarith [show (i : ℝ) ≤ j from Nat.cast_le.mpr le]

theorem stairPrice (n : ℕ) (hi : 0 < i) : price (staircase n) i = (i : ℝ)-1/2 := by
  have s : ∀ k : ℕ, total (staircase n) (staircase n).v k = ((k : ℝ)-1/2)*k := by
    intro k
    induction k with
    | zero => simp [total]
    | succ k ih =>
      unfold total at *
      rw [sum_range_succ,ih]
      simp only [staircase,Nat.cast_succ]
      ring
  unfold price
  rw [s,div_eq_iff (massPos _ hi).ne']
  simp [mass,total,staircase]

theorem sharpDepth (n : ℕ) : best (staircase n) = 0 ∧ depth (staircase n) = n := by
  have b : best (staircase n) = 0 := by
    apply (collapse _).2
    intro i p _
    rw [stairPrice n p]
    change (i : ℝ)-1/2 < i
    linarith
  refine ⟨b,?_⟩
  have h : ∀ i, best (staircase n) < i → i ≤ (staircase n).n → step (staircase n) i = i-1 := by
    intro i p u
    have l := drop _ u p
    have hp : 0 < i := by omega
    apply le_antisymm (by omega)
    apply (threshold _ (by omega : i-1 ≤ (staircase n).n)).2
    refine Or.inr ⟨hp,?_⟩
    rw [stairPrice n hp]
    change ((i-1 : ℕ) : ℝ) ≤ (i : ℝ)-1/2
    rw [Nat.cast_sub hp,Nat.cast_one]
    linarith
  rw [oneAtATime _ h,b,Nat.sub_zero]
  rfl

def surplus (k : ℕ) := total M M.v k - total M M.r k
def firstBest := total M (fun i => max (M.v i - M.r i) 0) M.n
def loss := firstBest M - surplus M (best M)
def negative := total M (fun i => max (M.r i - M.v i) 0) M.n
def spread (k : ℕ) := M.r k * mass M k - total M M.r k
def buffer (k : ℕ) := total M M.v k - M.r k * mass M k

theorem bufferTest (hi : 0 < i) : viable M i ↔ 0 ≤ buffer M i := by
  simp only [viable,Accept,hi.ne',false_or,hi,true_and,price,
    le_div_iff₀ (massPos M hi),buffer,sub_nonneg]

theorem spreadPos (i : ℕ) : 0 ≤ spread M i := by
  unfold spread mass total
  rw [sub_nonneg,mul_sum]
  apply sum_le_sum
  intro j hj
  rw [mul_one,mul_comm (M.r i)]
  exact mul_le_mul_of_nonneg_left (M.reserve (mem_range.mp hj)) (M.positive _).le

theorem survivorBuffer : 0 ≤ buffer M (best M) := by
  rcases Nat.eq_zero_or_pos (best M) with h|h
  · simp [h,buffer,total,mass]
  · exact (bufferTest M h).1 (bestSpec M).2.1

theorem decomposition : firstBest M = surplus M M.n + negative M := by
  unfold firstBest surplus negative total
  rw [← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  dsimp only
  rcases le_total (M.r (i+1)) (M.v (i+1)) with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring

theorem bounds : 0 ≤ loss M ∧ loss M ≤ firstBest M := by
  unfold loss
  constructor
  · rw [sub_nonneg]
    unfold firstBest surplus total
    rw [← sum_sub_distrib]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (range_mono (bestSpec M).1) (fun i _ _ => mul_nonneg (M.positive _).le (le_max_right _ _)))
    apply sum_le_sum
    intro i _
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (M.positive _).le
  · apply sub_le_self
    have h := survivorBuffer M
    have s := spreadPos M (best M)
    unfold buffer at h
    unfold spread at s
    exact sub_nonneg.mpr ((sub_nonneg.mp s).trans (sub_nonneg.mp h))

theorem lossIdentity :
    loss M + (-buffer M M.n) + buffer M (best M) =
    negative M + spread M M.n - spread M (best M) := by
  unfold loss
  rw [decomposition]
  unfold surplus buffer spread
  ring

theorem strictBound (h : best M < M.n) :
    loss M < negative M + spread M M.n - spread M (best M) := by
  have hn : 0 < M.n := by omega
  have k : buffer M M.n < 0 := by
    by_contra! f
    exact h.not_ge ((bestSpec M).2.2 _ le_rfl ((bufferTest M hn).2 f))
  linarith [lossIdentity M, survivorBuffer M]

theorem collapseLoss (h : best M = 0) : loss M = firstBest M := by
  simp [loss,h,surplus,total]

/-- The strict welfare bound can have arbitrarily small slack at positive trade. -/
def pair (d : ℝ) (hd : d < 2) : Market where
  n := 2
  m := fun _ => 1
  r := fun i => if i ≤ 1 then 1 else 3
  v := fun i => if i ≤ 1 then 1 else 5-d
  positive := fun _ => one_pos
  reserve := by
    intro i j le
    dsimp only
    split <;> split <;> first | omega | norm_num
  value := by
    intro i j le
    dsimp only
    split <;> split <;> first | omega | linarith

theorem sharpLoss {d : ℝ} (p : 0 < d) (h : d < 2) :
    let T := pair d h
    best T = 1 ∧ loss T = 2-d ∧ negative T + spread T T.n - spread T (best T) = 2 := by
  let T := pair d h
  have e : best T = 1 := by
    have l : viable T 1 := by
      apply (bufferTest T one_pos).2
      norm_num [buffer,mass,total,T,pair,sum_range_succ]
    have u : ¬viable T 2 := by
      rw [bufferTest T (by decide : 0 < 2)]
      norm_num [buffer,mass,total,T,pair,sum_range_succ]
      linarith
    obtain ⟨b,v,g⟩ := bestSpec T
    have k := g 1 (by change 1 ≤ 2; decide) l
    change best T ≤ 2 at b
    have ne : best T ≠ 2 := by intro eq; rw [eq] at v; exact u v
    omega
  change best T = 1 ∧ loss T = 2-d ∧ negative T + spread T T.n - spread T (best T) = 2
  unfold loss
  rw [e]
  norm_num [firstBest,surplus,negative,spread,mass,total,T,pair,sum_range_succ,
    max_eq_left (show 0 ≤ 5-d-3 by linarith),max_eq_right (show 3-(5-d) ≤ 0 by linarith)]
  linarith

end
end Papers.Akerlof1970
