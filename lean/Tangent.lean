import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The exact finite-cluster constant

A one-variable tangent inequality, proved by algebra alone, replaces
the use of analytic weighted AM-GM. The parameter s is the fraction of
the bidder's utility not already charged to larger price thresholds.
-/
noncomputable section
namespace Pacing

def gap (n : ℕ) (s : ℝ) : ℝ := (((n : ℝ)-s)/n)^n

theorem tangent_power (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((n:ℝ)+1)*x*y^n - (n:ℝ)*y^(n+1) ≤ x^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 0 ≤ ((n:ℝ)+1)*y^n*(x-y)^2 :=
      mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg n) zero_le_one)
        (pow_nonneg hy n)) (sq_nonneg _)
    calc
      _ = x * (((n:ℝ)+1)*x*y^n - (n:ℝ)*y^(n+1)) -
          ((n:ℝ)+1)*y^n*(x-y)^2 := by rw [Nat.cast_succ]; ring
      _ ≤ x*x^(n+1) := (sub_le_self _ hpos).trans (mul_le_mul_of_nonneg_left ih hx)
      _ = _ := by ring

theorem gap_stop {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : s ≤ 1) :
    1-s ≤ gap n s := by
  cases n with
  | zero => exact False.elim ((Nat.lt_irrefl 0) hn)
  | succ n =>
    have h0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    have hp : 0 < (n:ℝ)+1 := by linarith only [h0]
    let x := ((n:ℝ)+1-s)/((n:ℝ)+1)
    have hx : 0 ≤ x := div_nonneg (by linarith only [hs,h0]) hp.le
    have h := tangent_power n hx (show (0:ℝ) ≤ 1 from zero_le_one)
    simp only [one_pow,mul_one] at h
    have he : ((n:ℝ)+1)*x = (n:ℝ)+1-s := mul_div_cancel₀ _ hp.ne'
    unfold gap
    rw [Nat.cast_succ]
    change 1-s ≤ x^(n+1)
    linarith only [h,he]

theorem gap_step {n : ℕ} (hn : 0 < n) {s d : ℝ} (hs : s ≤ 1) (hd : 0 ≤ d) :
    (1-d)*gap n (s-d) ≤ gap (n+1) s := by
  have hnat : 1 ≤ n := hn
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hnat
  have hp : 0 < (n:ℝ) := by linarith only [hn₁]
  have hp₁ : 0 < (n:ℝ)+1 := by linarith only [hn₁]
  let x := ((n:ℝ)+1-s)/((n:ℝ)+1)
  let y := ((n:ℝ)-(s-d))/(n:ℝ)
  have hx : 0 ≤ x := div_nonneg (by linarith only [hs,hn₁]) hp₁.le
  have hy : 0 ≤ y := div_nonneg (by linarith only [hs,hd,hn₁]) hp.le
  have hxe : ((n:ℝ)+1)*x = (n:ℝ)+1-s := mul_div_cancel₀ _ hp₁.ne'
  have hye : (n:ℝ)*y = (n:ℝ)-(s-d) := mul_div_cancel₀ _ hp.ne'
  have h : 1-d = ((n:ℝ)+1)*x - (n:ℝ)*y := by linarith only [hxe,hye]
  unfold gap
  rw [Nat.cast_succ]
  change (1-d)*y^n ≤ x^(n+1)
  calc
    _ = ((n:ℝ)+1)*x*y^n - (n:ℝ)*y^(n+1) := by rw [h]; ring
    _ ≤ x^(n+1) := tangent_power n hx hy

end Pacing
