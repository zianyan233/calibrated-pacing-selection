import Tangent

/-!
# One bidder's finite price envelope

A prefix of mass V at price-to-own-value ratio p gives a deviation
inequality (1-p)V ≤ u. The payment charged to its final block of mass
w is wp. We can aggregate these inequalities over the full prefix chain
without taking derivatives, limits, or real powers.
-/
noncomputable section
namespace Pacing

inductive Envelope (u : ℝ) : ℕ → ℝ → ℝ → Prop where
  | single {w p : ℝ} (hw : 0 < w) (hp : 0 ≤ p) (hdev : (1-p)*w ≤ u) :
      Envelope u 1 w (w*p)
  | step {n : ℕ} {V R w p : ℝ} (prior : Envelope u n V R)
      (hw : 0 ≤ w) (hp : 0 ≤ p) (hdev : (1-p)*(V+w) ≤ u) :
      Envelope u (n+1) (V+w) (R+w*p)

theorem Envelope.stats {u V R : ℝ} {n : ℕ} (h : Envelope u n V R) :
    0 < n ∧ 0 < V ∧ 0 ≤ R := by
  induction h with
  | single hw hp _ => exact ⟨Nat.one_pos,hw,mul_nonneg hw.le hp⟩
  | step _ hw hp _ ih =>
    exact ⟨Nat.succ_pos _,add_pos_of_pos_of_nonneg ih.2.1 hw,
      add_nonneg ih.2.2 (mul_nonneg hw hp)⟩

theorem charge_stop {s V w p u R : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p) (hr : 0 ≤ R)
    (hw : s*V ≤ w) (hdev : (1-p)*V ≤ u) : V-(s*u+(R+w*p)) ≤ V*(1-s) := by
  have h₁ := mul_le_mul_of_nonneg_left hdev hs
  have h₂ := mul_le_mul_of_nonneg_right hw hp
  linarith only [hr,h₁,h₂]

theorem charge_step {s V w p u R d : ℝ} (hd : 0 ≤ d) (he : d*(V+w)=w)
    (hdev : (1-p)*(V+w) ≤ u) :
    V+w-(s*u+(R+w*p)) ≤ V-((s-d)*u+R) := by
  have hc : (1-p)*w ≤ d*u := by
    calc
      _ = d*((1-p)*(V+w)) := by
        rw [mul_left_comm d (1-p) (V+w),he]
      _ ≤ d*u := mul_le_mul_of_nonneg_left hdev hd
  linarith only [hc]

theorem Envelope.bound {u V R : ℝ} {n : ℕ} (h : Envelope u n V R)
    {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) : V-(s*u+R) ≤ V*gap n s := by
  induction h generalizing s with
  | @single w p hw hp hdev =>
    have hw' : s*w ≤ w := mul_le_of_le_one_left hw.le ht
    have h₀ := charge_stop hs hp le_rfl hw' hdev
    rw [zero_add] at h₀
    exact h₀.trans (mul_le_mul_of_nonneg_left (gap_stop Nat.one_pos ht) hw.le)
  | @step n A B w p prior hw hp hdev ih =>
    obtain ⟨hn,hA,hB⟩ := prior.stats
    have htot := add_pos_of_pos_of_nonneg hA hw
    let d := w/(A+w)
    have hd : 0 ≤ d := div_nonneg hw htot.le
    have he : d*(A+w) = w := div_mul_cancel₀ _ htot.ne'
    rcases le_total s d with hstop|hnext
    · have hw' : s*(A+w) ≤ w :=
        (mul_le_mul_of_nonneg_right hstop htot.le).trans_eq he
      exact (charge_stop hs hp hB hw' hdev).trans
        (mul_le_mul_of_nonneg_left (gap_stop (Nat.succ_pos _) ht) htot.le)
    · have hstep := ih (sub_nonneg.mpr hnext) (by linarith only [hd,ht])
      have ha : (A+w)*(1-d) = A := by linarith only [he]
      calc
        _ ≤ A-((s-d)*u+B) := charge_step hd he hdev
        _ ≤ A*gap n (s-d) := hstep
        _ = (A+w)*((1-d)*gap n (s-d)) := by rw [← mul_assoc,ha]
        _ ≤ (A+w)*gap (n+1) s :=
          mul_le_mul_of_nonneg_left (gap_step hn ht hd) htot.le

theorem Envelope.extend {u V R : ℝ} {n : ℕ} (h : Envelope u n V R)
    (hu : 0 ≤ u) (k : ℕ) : Envelope u (n+k) V R := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have h₁ := Envelope.step (w:=0) (p:=1) ih le_rfl zero_le_one (by simpa using hu)
    simpa only [add_zero,zero_mul,Nat.add_succ] using h₁

theorem Envelope.sharp_fraction {u V R : ℝ} {n K : ℕ} (h : Envelope u n V R)
    (hu : 0 ≤ u) (hk : n ≤ K) : (1-gap K 1)*V ≤ u+R := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hk
  have h₁ := (h.extend hu k).bound (s:=1) zero_le_one le_rfl
  linarith only [h₁]

end Pacing
