import Thresholds

/-!
# Finite-cluster welfare bound

Values and prices already include cluster masses. A comparator can be any
assignment on the fine blocks. In particular it can copy a coarser
allocation, since taking cluster means preserves its total gross value.
-/
noncomputable section
namespace Pacing
open Finset

variable {I J : Type*} [DecidableEq I] [Fintype I] [Fintype J]

def margin (v : I → J → ℝ) (p : J → ℝ) (winner : J → I) (i : I) : ℝ :=
   ∑ j with winner j = i, (v (winner j) j - p j)

/-- Only these consequences of the actual first-price best responses
are required. In particular a bidder who strictly beats each old price
on a subset must win each of its blocks after the deviation. -/
structure Replies (v : I → J → ℝ) (p : J → ℝ) (winner : J → I)
    (after : I → ℝ → Finset J) : Prop where
  values : ∀ i j, 0 ≤ v i j
  prices : ∀ j, 0 ≤ p j
  strict : ∀ i b, 0 ≤ b → ∀ j, p j < b*v i j → j ∈ after i b
  nash : ∀ i b, 0 ≤ b → (1-b)*(∑ j ∈ after i b, v i j) ≤ margin v p winner i

variable {v : I → J → ℝ} {p : J → ℝ} {winner : J → I}
    {after : I → ℝ → Finset J}

omit [Fintype I] in
theorem Replies.margin_nonneg (h : Replies v p winner after) (i : I) :
    0 ≤ margin v p winner i := by
  simpa only [sub_self,zero_mul] using h.nash i 1 zero_le_one

omit [Fintype I] in
theorem Replies.can_secure (h : Replies v p winner after) (i : I) (t : Finset J) :
    Secured (v i) p (margin v p winner i) t := by
  intro S _ d hd hd' hstrict
  have sub : S ⊆ after i d := fun j hj => h.strict i d hd j (hstrict j hj)
  have le : (∑ j ∈ S, v i j) ≤ ∑ j ∈ after i d, v i j :=
    sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => h.values i j)
  exact (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr hd'.le)).trans (h.nash i d hd)

theorem welfare_floor (h : Replies v p winner after) (owner : J → I) :
    (1-gap (Fintype.card J) 1)*(∑ j, v (owner j) j) ≤ ∑ j, v (winner j) j := by
  have one (i : I) :
      (1-gap (Fintype.card J) 1)*(∑ j with owner j = i, v (owner j) j) ≤
       margin v p winner i + (∑ j with owner j = i, p j) := by
    have hv : (∑ j with owner j = i, v (owner j) j) =
        ∑ j with owner j = i, v i j :=
      sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
    rw [hv]
    exact buyer_bound (v i) p _ (h.margin_nonneg i) h.prices (h.values i) _
      (h.can_secure i _) (card_le_univ _)
  have all := sum_le_sum (s:=univ) (fun i _ => one i)
  rw [← Finset.mul_sum,Finset.sum_fiberwise univ owner (fun j => v (owner j) j),
    sum_add_distrib,Finset.sum_fiberwise univ owner p] at all
  unfold margin at all
  rw [Finset.sum_fiberwise univ winner (fun j => v (winner j) j - p j),
    sum_sub_distrib,sub_add_cancel] at all
  exact all

end Pacing
