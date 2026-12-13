import Envelope
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # A finite deviation system implies the price envelope -/
noncomputable section
namespace Pacing
open Finset

theorem closed_threshold {u p V : ℝ} (hu : 0 ≤ u) (hv : 0 < V)
    (h : ∀ d : ℝ, p < d → d < 1 → (1-d)*V ≤ u) : (1-p)*V ≤ u := by
  apply le_of_not_gt
  intro hbad
  have hp : p < 1-u/V := by
    have ht := (div_lt_iff₀ hv).mpr hbad
    linarith only [ht]
  obtain ⟨d,hd,hd'⟩ := exists_between hp
  have hn := div_nonneg hu hv.le
  have h₁ := h d hd (by linarith only [hd',hn])
  have h₂ : u/V < 1-d := by linarith only [hd']
  exact not_le_of_gt ((div_lt_iff₀ hv).mp h₂) h₁

variable {J : Type*}

def Secured (w p : J → ℝ) (u : ℝ) (t : Finset J) : Prop :=
  ∀ S ⊆ t, ∀ d : ℝ, 0 ≤ d → d < 1 → (∀ j ∈ S, p j < d*w j) →
    (1-d)*(∑ j ∈ S, w j) ≤ u

theorem make_envelope (w p : J → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (hp : ∀ j, 0 ≤ p j) (t : Finset J) (ht : t.Nonempty)
    (hw : ∀ j ∈ t, 0 < w j) (h : Secured w p u t) :
    Envelope u t.card (∑ j ∈ t, w j) (∑ j ∈ t, p j) := by
  classical
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    obtain ⟨i,hi,hmax⟩ := t.exists_max_image (fun j => p j/w j) ht
    let r := p i/w i
    have hw' := hw i hi
    have hr : 0 ≤ r := div_nonneg (hp i) hw'.le
    have he : w i*r = p i := mul_div_cancel₀ _ hw'.ne'
    have hdev : (1-r)*(∑ j ∈ t, w j) ≤ u := by
      apply closed_threshold hu (Finset.sum_pos hw ht)
      intro d hd hd'
      apply h t (Finset.Subset.refl t) d (hr.trans hd.le) hd'
      exact fun j hj => (div_lt_iff₀ (hw j hj)).mp ((hmax j hj).trans_lt hd)
    rw [← sum_erase_add t w hi] at hdev ⊢
    rw [← sum_erase_add t p hi,← card_erase_add_one hi]
    by_cases hne : (t.erase i).Nonempty
    · have sub := erase_subset i t
      have hprev := ih (t.erase i) (erase_ssubset hi) hne
        (fun j hj => hw j (sub hj)) (fun S hs => h S (hs.trans sub))
      have hstep := Envelope.step hprev hw'.le hr hdev
      rw [he] at hstep
      exact hstep
    · have h0 := not_nonempty_iff_eq_empty.mp hne
      simp only [h0,card_empty,zero_add,sum_empty] at hdev ⊢
      have hstep := Envelope.single hw' hr hdev
      rw [he] at hstep
      exact hstep

theorem buyer_bound (w p : J → ℝ) (u : ℝ) (hu : 0 ≤ u) (hp : ∀ j, 0 ≤ p j)
    (hw : ∀ j, 0 ≤ w j) (t : Finset J) (h : Secured w p u t)
    {K : ℕ} (hk : t.card ≤ K) :
    (1-gap K 1)*(∑ j ∈ t, w j) ≤ u+∑ j ∈ t, p j := by
  classical
  let s := t.filter (fun j => 0 < w j)
  have sub : s ⊆ t := filter_subset _ _
  have he : (∑ j ∈ s, w j) = ∑ j ∈ t, w j := by
    refine sum_subset sub ?_
    intro j hj hnot
    exact le_antisymm (le_of_not_gt fun hpos => hnot (mem_filter.mpr ⟨hj,hpos⟩)) (hw j)
  rw [← he]
  by_cases hs : s.Nonempty
  · have f := make_envelope w p u hu hp s hs (fun _ hj => (mem_filter.mp hj).2)
      (fun S hS => h S (hS.trans sub))
    apply (f.sharp_fraction hu ((card_le_card sub).trans hk)).trans
    exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => hp j))
  · rw [not_nonempty_iff_eq_empty.mp hs,sum_empty,mul_zero]
    exact add_nonneg hu (sum_nonneg fun j _ => hp j)

end Pacing
