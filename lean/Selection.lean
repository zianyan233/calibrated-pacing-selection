import Anchors

/-! Comparison at every exact equilibrium, in units of 1/21 summed
over three users. The values 63,39,25 are the row sums, so the pooled
per-user values are the corresponding means. -/
noncomputable section
namespace Pacing

def price (p q r : ℝ) : ℝ := if aw p q r then p else if bw p q r then q else r

def gross (p q r a b c : ℝ) : ℝ := if aw p q r then a else if bw p q r then b else c

def revenue (x y z : ℝ) : ℝ :=
  price x (3*y) (3*z) + price x (16*y) (7*z) + price x (20*y) (15*z)

def welfare (x y z : ℝ) : ℝ :=
  gross x (3*y) (3*z) 21 3 3 +
  gross x (16*y) (7*z) 21 16 7 +
  gross x (20*y) (15*z) 21 20 15

theorem calibrated_totals :
    (21:ℝ)+21+21 = 63 ∧ (3:ℝ)+16+20 = 39 ∧ (3:ℝ)+7+15 = 25 := by norm_num

theorem pooled_metrics {p q r : ℝ} (e : Pooled p q r) :
    39 ≤ price p q r ∧ gross p q r 63 39 25 = 63 := by
  obtain ⟨h,hp⟩ := pooled_winner e
  rw [price,if_pos h,gross,if_pos h]
  exact ⟨hp,rfl⟩

theorem fine_metrics {x y z : ℝ} (e : Fine x y z) :
    revenue x y z = 30 ∧ welfare x y z = 57 := by
  obtain ⟨rfl,rfl,rfl⟩ := fine_unique e
  norm_num [revenue,welfare,price,gross,aw,bw]

theorem every_selection :
    (∃ p q r, Pooled p q r) ∧ (∃ x y z, Fine x y z) ∧
    ∀ p q r x y z : ℝ, Pooled p q r → Fine x y z →
      revenue x y z < price p q r ∧ welfare x y z < gross p q r 63 39 25 := by
  refine ⟨⟨39,39,25,pooled_exists⟩,⟨3,3/4,1,fine_exists⟩,?_⟩
  intro p q r x y z h g
  obtain ⟨hr,hw⟩ := pooled_metrics h
  obtain ⟨hn,hv⟩ := fine_metrics g
  rw [hn,hv,hw]
  exact ⟨lt_of_lt_of_le (by norm_num) hr,by norm_num⟩

end Pacing
