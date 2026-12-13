import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

/-!
# Three calibrated users

Sum over the users, using units of 1/21. The gross rows are
(21,21,21), (3,16,20), (3,7,15). Here x is A's constant bid in these
units, so that x = 21 times A's multiplier. The other two variables are
the actual multipliers. No upper bound is imposed on losing bids.
-/
noncomputable section
namespace Pacing

abbrev aw (p q r : ℝ) : Prop := q ≤ p ∧ r ≤ p
abbrev bw (p q r : ℝ) : Prop := p < q ∧ r ≤ q
abbrev cw (p q r : ℝ) : Prop := p < r ∧ q < r

theorem firstTwo {p q r : ℝ} (hc : ¬ cw p q r) : aw p q r ∨ bw p q r := by
  rcases le_or_gt q p with h|h
  · exact Or.inl ⟨h,le_of_not_gt fun hr => hc ⟨hr,h.trans_lt hr⟩⟩
  · exact Or.inr ⟨h,le_of_not_gt fun hr => hc ⟨h.trans hr,hr⟩⟩

def ua (x y z : ℝ) : ℝ :=
  (if aw x (3*y) (3*z) then 21-x else 0) +
  (if aw x (16*y) (7*z) then 21-x else 0) +
  (if aw x (20*y) (15*z) then 21-x else 0)

def ub (x y z : ℝ) : ℝ :=
  (if bw x (3*y) (3*z) then 3-3*y else 0) +
  (if bw x (16*y) (7*z) then 16-16*y else 0) +
  (if bw x (20*y) (15*z) then 20-20*y else 0)

def uc (x y z : ℝ) : ℝ :=
  (if cw x (3*y) (3*z) then 3-3*z else 0) +
  (if cw x (16*y) (7*z) then 7-7*z else 0) +
  (if cw x (20*y) (15*z) then 15-15*z else 0)

structure Fine (x y z : ℝ) : Prop where
  hx : 0 ≤ x
  hy : 0 ≤ y
  hz : 0 ≤ z
  ba : ∀ u : ℝ, 0 ≤ u → ua u y z ≤ ua x y z
  bb : ∀ v : ℝ, 0 ≤ v → ub x v z ≤ ub x y z
  bc : ∀ w : ℝ, 0 ≤ w → uc x y w ≤ uc x y z

theorem fine_exists : Fine 3 (3/4) 1 := by
  refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
  · intro u _
    have h : ua 3 (3/4) 1 = 18 := by norm_num [ua,aw]
    rw [h]
    unfold ua aw
    split_ifs <;> linarith
  · intro v _
    have h : ub 3 (3/4) 1 = 9 := by norm_num [ub,bw]
    rw [h]
    unfold ub bw
    split_ifs <;> linarith
  · intro w _
    have h : uc 3 (3/4) 1 = 0 := by norm_num [uc,cw]
    rw [h]
    unfold uc cw
    split_ifs <;> linarith

/-! In the pooled auction use three times the per-user bid for each
bidder, still in units of 1/21. Then the calibrated gross totals are
the row sums, and all nonnegative total bids are available. -/

def ca (p q r : ℝ) : ℝ := if aw p q r then 63-p else 0
def cb (p q r : ℝ) : ℝ := if bw p q r then 39-q else 0
def cc (p q r : ℝ) : ℝ := if cw p q r then 25-r else 0

structure Pooled (p q r : ℝ) : Prop where
  hp : 0 ≤ p
  hq : 0 ≤ q
  hr : 0 ≤ r
  ba : ∀ u : ℝ, 0 ≤ u → ca u q r ≤ ca p q r
  bb : ∀ v : ℝ, 0 ≤ v → cb p v r ≤ cb p q r
  bc : ∀ w : ℝ, 0 ≤ w → cc p q w ≤ cc p q r

theorem pooled_exists : Pooled 39 39 25 := by
  refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
  · intro u _
    rw [show ca 39 39 25 = 24 by norm_num [ca,aw]]
    unfold ca aw
    split_ifs <;> linarith
  · intro v _
    rw [show cb 39 39 25 = 0 by norm_num [cb,bw]]
    unfold cb bw
    split_ifs <;> linarith
  · intro w _
    rw [show cc 39 39 25 = 0 by norm_num [cc,cw]]
    unfold cc cw
    split_ifs <;> linarith

theorem pooled_winner {p q r : ℝ} (e : Pooled p q r) :
    aw p q r ∧ 39 ≤ p := by
  have ha : aw p q r := by
    by_contra hn
    have hq : q ≤ 39 ∧ r ≤ 39 := by
      by_cases hc : cw p q r
      · have h := e.bc 0 le_rfl
        have h0 : ¬ cw p q 0 := fun h => not_lt_of_ge e.hp h.1
        rw [cc,if_neg h0,cc,if_pos hc] at h
        constructor <;> linarith only [hc.2,h]
      · have hb := (firstTwo hc).resolve_left hn
        have h := e.bb 0 le_rfl
        have h0 : ¬ bw p 0 r := fun h => not_lt_of_ge e.hp h.1
        rw [cb,if_neg h0,cb,if_pos hb] at h
        constructor <;> linarith only [hb.2,h]
    have h := e.ba 39 (by norm_num)
    rw [ca,if_pos hq,ca,if_neg hn] at h
    linarith
  refine ⟨ha,?_⟩
  apply le_of_not_gt
  intro hp
  have h := e.bb ((39+p)/2) (by linarith only [e.hp])
  have hw : bw p ((39+p)/2) r :=
    ⟨by linarith only [hp],by linarith only [ha.2,hp]⟩
  have hl : ¬ bw p q r := fun h => not_lt_of_ge ha.1 h.1
  rw [cb,if_pos hw,cb,if_neg hl] at h
  linarith

end Pacing
