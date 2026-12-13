import Last

/-! Every fine equilibrium awards the first block to A and the last to B. -/
noncomputable section
namespace Pacing

theorem not_b {p q r : ℝ} (h : aw p q r) : ¬ bw p q r :=
  fun b => not_lt_of_ge h.1 b.1

theorem not_a {p q r : ℝ} (h : bw p q r) : ¬ aw p q r :=
  fun a => not_lt_of_ge a.1 h.1

theorem ua_first {x y z : ℝ} (h : aw x (3*y) (3*z)) (hx : x ≤ 21) :
    21-x ≤ ua x y z := by
  rw [ua,if_pos h]
  split_ifs <;> linarith only [hx]

theorem ub_last {x y z : ℝ} (h : bw x (20*y) (15*z)) (hy : y ≤ 1) :
    20-20*y ≤ ub x y z := by
  rw [ub,if_pos h]
  split_ifs <;> linarith only [hy]

theorem ua_full {x y z : ℝ} (h₁ : aw x (3*y) (3*z))
    (h₂ : aw x (16*y) (7*z)) (h₃ : aw x (20*y) (15*z)) :
    ua x y z = 63-3*x ∧ ub x y z = 0 := by
  constructor
  · rw [ua,if_pos h₁,if_pos h₂,if_pos h₃]
    linarith
  · simp [ub,not_b h₁,not_b h₂,not_b h₃]

theorem ub_full {x y z : ℝ} (h₁ : bw x (3*y) (3*z))
    (h₂ : bw x (16*y) (7*z)) (h₃ : bw x (20*y) (15*z)) :
    ub x y z = 39-39*y ∧ ua x y z = 0 := by
  constructor
  · rw [ub,if_pos h₁,if_pos h₂,if_pos h₃]
    linarith
  · simp [ua,not_a h₁,not_a h₂,not_a h₃]

theorem Fine.first {x y z : ℝ} (e : Fine x y z) : aw x (3*y) (3*z) := by
  apply (firstTwo e.out.1).resolve_right
  intro h
  have h₂ : bw x (16*y) (7*z) :=
    ⟨by linarith only [h.1,e.hy],by linarith only [h.2,e.hy]⟩
  have h₃ : bw x (20*y) (15*z) :=
    ⟨by linarith only [h.1,e.hy],by linarith only [h.2,e.hy]⟩
  obtain ⟨hB,hA⟩ := ub_full h h₂ h₃
  have hn := e.bb 1 (by norm_num)
  rw [hB] at hn
  have hz : ub x 1 z = 0 := by norm_num [ub]
  rw [hz] at hn
  have ha := e.ba 3 (by norm_num)
  rw [hA] at ha
  have hlow : aw 3 (3*y) (3*z) := ⟨by linarith only [hn],by linarith only [hn,h.2]⟩
  linarith only [ha,ua_first hlow (by norm_num)]

theorem Fine.last {x y z : ℝ} (e : Fine x y z) : bw x (20*y) (15*z) := by
  apply (firstTwo e.out.2.2).resolve_left
  intro h
  have h₂ : aw x (16*y) (7*z) :=
    ⟨by linarith only [h.1,e.hy],by linarith only [h.2,e.hz]⟩
  obtain ⟨hA,hB⟩ := ua_full e.first h₂ h
  have hn := e.ba 21 (by norm_num)
  rw [hA] at hn
  have hz : ua 21 y z = 0 := by norm_num [ua]
  rw [hz] at hn
  have hx : 20 ≤ x := by
    apply le_of_not_gt
    intro hlt
    let v := (20+x)/40
    have hv : v < 1 := by dsimp [v]; linarith only [hlt]
    have hw : bw x (20*v) (15*z) := by
      dsimp [v,bw]
      constructor <;> linarith only [hlt,h.2]
    have hb := e.bb v (by dsimp [v]; linarith only [e.hx])
    linarith only [hb,hB,ub_last hw hv.le,hv]
  have hlow : aw (21/5) (3*y) (3*z) :=
    ⟨by linarith only [hn,h.1],by linarith only [hn,h.2]⟩
  have ha := e.ba (21/5) (by norm_num)
  linarith only [ha,hA,hx,ua_first hlow (by norm_num)]

end Pacing
