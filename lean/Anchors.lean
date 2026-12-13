import Positions

/-! The middle-priority bidder must meet an exact price anchor. -/
noncomputable section
namespace Pacing

theorem ub_one {x y z : ℝ} (h₁ : 3*y ≤ x) (h₂ : 16*y ≤ x)
    (h₃ : bw x (20*y) (15*z)) : ub x y z = 20-20*y := by
  have hn₁ : ¬ bw x (3*y) (3*z) := fun h => not_lt_of_ge h₁ h.1
  have hn₂ : ¬ bw x (16*y) (7*z) := fun h => not_lt_of_ge h₂ h.1
  simp only [ub,if_neg hn₁,if_neg hn₂,if_pos h₃,zero_add]

theorem ub_two {x y z : ℝ} (h₁ : 3*y ≤ x)
    (h₂ : bw x (16*y) (7*z)) (h₃ : bw x (20*y) (15*z)) : ub x y z = 36-36*y := by
  have hn : ¬ bw x (3*y) (3*z) := fun h => not_lt_of_ge h₁ h.1
  rw [ub,if_neg hn,if_pos h₂,if_pos h₃]
  linarith

theorem Fine.anchor {x y z : ℝ} (e : Fine x y z) : 20*y = 15*z := by
  apply le_antisymm _ e.last.2
  apply le_of_not_gt
  intro ht
  rcases firstTwo e.out.2.1 with h|h
  · obtain ⟨v,hv,hv'⟩ := exists_between (max_lt
      (show x/20 < y by linarith only [e.last.1])
      (show 3*z/4 < y by linarith only [ht]))
    obtain ⟨hx,hz⟩ := max_lt_iff.mp hv
    have h₁ : 3*v ≤ x := by linarith only [e.first.1,hv']
    have h₂ : 16*v ≤ x := by linarith only [h.1,hv']
    have h₃ : bw x (20*v) (15*z) := ⟨by linarith only [hx],by linarith only [hz]⟩
    have hb := e.bb v (by linarith only [hx,e.hx])
    rw [ub_one h₁ h₂ h₃,ub_one e.first.1 h.1 e.last] at hb
    linarith only [hb,hv']
  · obtain ⟨v,hv,hv'⟩ := exists_between (max_lt
      (show x/16 < y by linarith only [h.1])
      (show 3*z/4 < y by linarith only [ht]))
    obtain ⟨hx,hz⟩ := max_lt_iff.mp hv
    have h₁ : 3*v ≤ x := by linarith only [e.first.1,hv']
    have h₂ : bw x (16*v) (7*z) :=
      ⟨by linarith only [hx],by linarith only [hz,e.hz]⟩
    have h₃ : bw x (20*v) (15*z) :=
      ⟨by linarith only [hx,e.hx],by linarith only [hz]⟩
    have hb := e.bb v (by linarith only [hx,e.hx])
    rw [ub_two h₁ h₂ h₃,ub_two e.first.1 h e.last] at hb
    linarith only [hb,hv']

theorem Fine.one_le {x y z : ℝ} (e : Fine x y z) : 1 ≤ z := by
  rcases e.last_floor with h|h <;> linarith only [h,e.last.1,e.anchor]

theorem Fine.b_cap {x y z : ℝ} (e : Fine x y z) : y ≤ 1 := by
  have hb := e.bb 1 (by norm_num)
  have hz : ub x 1 z = 0 := by norm_num [ub]
  rw [hz] at hb
  rcases firstTwo e.out.2.1 with h|h
  · rw [ub_one e.first.1 h.1 e.last] at hb
    linarith only [hb]
  · rw [ub_two e.first.1 h e.last] at hb
    linarith only [hb]

theorem Fine.a_floor {x y z : ℝ} (e : Fine x y z) : 21-3*z ≤ ua x y z := by
  have hl : aw (3*z) (3*y) (3*z) := ⟨by linarith only [e.anchor,e.hz], le_rfl⟩
  exact (ua_first hl (by linarith only [e.anchor,e.b_cap])).trans
    (e.ba (3*z) (by linarith only [e.hz]))

theorem Fine.middle {x y z : ℝ} (e : Fine x y z) : bw x (16*y) (7*z) := by
  apply (firstTwo e.out.2.1).resolve_left
  intro h
  have ha := e.a_floor
  rw [ua,if_pos e.first,if_pos h,if_neg (not_a e.last)] at ha
  have he : x = 12 := by linarith only [ha,h.1,e.anchor,e.one_le]
  have hz : z = 1 := by linarith only [ha,h.1,e.anchor,e.one_le]
  have hb := e.bb (4/5) (by norm_num)
  rw [ub_one e.first.1 h.1 e.last,he,hz] at hb
  have hh : ub 12 (4/5) 1 = 36/5 := by norm_num [ub,bw]
  rw [hh] at hb
  linarith only [hb,hz,e.anchor]

theorem Fine.low_anchor {x y z : ℝ} (e : Fine x y z) : x = 3*z := by
  have h := e.a_floor
  rw [ua,if_pos e.first,if_neg (not_a e.middle),if_neg (not_a e.last)] at h
  linarith only [h,e.first.2]

theorem fine_unique {x y z : ℝ} (e : Fine x y z) : x = 3 ∧ y = 3/4 ∧ z = 1 := by
  let v := 7*z/16
  have hw : bw x (16*v) (7*z) := by
    dsimp [v,bw]
    constructor <;> linarith only [e.low_anchor,e.one_le]
  have h₁ : ¬ bw x (3*v) (3*z) := by
    intro h
    dsimp [v,bw] at h
    linarith only [h.2,e.one_le]
  have h₃ : ¬ bw x (20*v) (15*z) := by
    intro h
    dsimp [v,bw] at h
    linarith only [h.2,e.one_le]
  have hb := e.bb v (by dsimp [v]; linarith only [e.hz])
  rw [ub_two e.first.1 e.middle e.last,ub,if_neg h₁,if_pos hw,if_neg h₃] at hb
  dsimp [v] at hb
  exact ⟨by linarith only [hb,e.one_le,e.anchor,e.low_anchor],
    by linarith only [hb,e.one_le,e.anchor],
    by linarith only [hb,e.one_le,e.anchor]⟩

end Pacing
