import Market

/-! C never wins. The argument uses continuity from the left of the
winner set for the *last* bidder, not a cap on its multiplier. -/
noncomputable section
namespace Pacing

def Out (x y z : ℝ) : Prop :=
  ¬ cw x (3*y) (3*z) ∧ ¬ cw x (16*y) (7*z) ∧ ¬ cw x (20*y) (15*z)

theorem shade_cut (x v : ℝ) {r z : ℝ} (hr : 0 < r) (hz : 0 < z) :
    ∃ t : ℝ, 0 ≤ t ∧ t < z ∧
      ∀ d : ℝ, t ≤ d → d ≤ z → (cw x v (r*d) ↔ cw x v (r*z)) := by
  by_cases h : cw x v (r*z)
  · have hlt : max 0 (max x v) < r*z :=
      max_lt (mul_pos hr hz) (max_lt h.1 h.2)
    obtain ⟨u,hu,hu'⟩ := exists_between hlt
    obtain ⟨hn,hw⟩ := max_lt_iff.mp hu
    refine ⟨u/r,div_nonneg hn.le hr.le,(div_lt_iff₀ hr).mpr ?_,?_⟩
    · exact hu'.trans_eq (mul_comm r z)
    intro d hd _
    have hdu : u ≤ r*d := ((div_le_iff₀ hr).mp hd).trans_eq (mul_comm d r)
    exact iff_of_true ⟨((max_lt_iff.mp hw).1.trans_le hdu),
      (max_lt_iff.mp hw).2.trans_le hdu⟩ h
  refine ⟨0,le_rfl,hz,?_⟩
  intro d _ hd
  have hle := mul_le_mul_of_nonneg_left hd hr.le
  exact iff_of_false (fun hh => h ⟨hh.1.trans_le hle,hh.2.trans_le hle⟩) h

theorem Fine.out {x y z : ℝ} (e : Fine x y z) : Out x y z := by
  by_contra bad
  have hz : 0 < z := by
    apply lt_of_not_ge
    intro hn
    exact bad ⟨fun h => by linarith only [e.hx,hn,h.1],
      fun h => by linarith only [e.hx,hn,h.1],
      fun h => by linarith only [e.hx,hn,h.1]⟩
  obtain ⟨a,ha,ha',h₁⟩ := shade_cut x (3*y) (r:=3) (by norm_num) hz
  obtain ⟨b,_,hb',h₂⟩ := shade_cut x (16*y) (r:=7) (by norm_num) hz
  obtain ⟨c,_,hc',h₃⟩ := shade_cut x (20*y) (r:=15) (by norm_num) hz
  let d := max a (max b c)
  have hd : d < z := max_lt ha' (max_lt hb' hc')
  have ad : a ≤ d := le_max_left _ _
  have bd : b ≤ d := (le_max_left _ _).trans (le_max_right _ _)
  have cd : c ≤ d := (le_max_right _ _).trans (le_max_right _ _)
  have h := e.bc d (ha.trans ad)
  simp only [uc,h₁ d ad hd.le,h₂ d bd hd.le,h₃ d cd hd.le] at h
  split_ifs at h <;> first | linarith only [hd,h] | exact bad ⟨by assumption,
    by assumption,by assumption⟩

theorem out_zero {x y z : ℝ} (h : Out x y z) : uc x y z = 0 := by
  simp only [uc,if_neg h.1,if_neg h.2.1,if_neg h.2.2,zero_add]

theorem Fine.no_cheaper_entry {x y z d : ℝ} (e : Fine x y z)
    (hd : 0 ≤ d) (hlt : d < 1) : Out x y d := by
  have h := e.bc d hd
  rw [out_zero e.out] at h
  unfold uc at h
  split_ifs at h <;> first | linarith only [hlt,h] | exact ⟨by assumption,
    by assumption,by assumption⟩

theorem Fine.last_floor {x y z : ℝ} (e : Fine x y z) : 15 ≤ x ∨ 15 ≤ 20*y := by
  by_cases hx : 15 ≤ x
  · exact Or.inl hx
  apply Or.inr
  apply le_of_not_gt
  intro hy
  obtain ⟨t,ht,ht',hs⟩ := shade_cut x (20*y) (r:=15) (z:=1)
    (by norm_num) (by norm_num)
  exact (e.no_cheaper_entry ht ht').2.2 ((hs t le_rfl ht'.le).mpr
    ⟨by linarith only [hx],by linarith only [hy]⟩)

end Pacing
