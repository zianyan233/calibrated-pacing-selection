import Floor

/-! # Uniform first-price pure equilibria entail the deviation interface -/
noncomputable section
namespace Pacing
open Finset

variable {I J : Type*} [DecidableEq I] [Fintype I] [Fintype J]

def oldPrice (v : I → J → ℝ) (award : (I → ℝ) → J → I) (x : I → ℝ) (j : J) : ℝ :=
  x (award x j) * v (award x j) j

def profit (v : I → J → ℝ) (award : (I → ℝ) → J → I) (x : I → ℝ) (i : I) : ℝ :=
  (1-x i)*(∑ j with award x j = i, v i j)

structure UniformPNE (v : I → J → ℝ) (award : (I → ℝ) → J → I) (x : I → ℝ) : Prop where
  val : ∀ i j, 0 ≤ v i j
  legal : ∀ i, 0 ≤ x i
  highest : ∀ y : I → ℝ, (∀ i, 0 ≤ y i) → ∀ i j, y i * v i j ≤ oldPrice v award y j
  best : ∀ i d, 0 ≤ d → profit v award (Function.update x i d) i ≤ profit v award x i

variable {v : I → J → ℝ} {award : (I → ℝ) → J → I} {x : I → ℝ}

omit [Fintype I] in
theorem profit_eq_margin (v : I → J → ℝ) (award : (I → ℝ) → J → I)
    (x : I → ℝ) (i : I) :
    profit v award x i = margin v (oldPrice v award x) (award x) i := by
  unfold profit margin oldPrice
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [(mem_filter.mp hj).2, sub_mul, one_mul]

omit [Fintype I] in
theorem UniformPNE.replies (h : UniformPNE v award x) :
    Replies v (oldPrice v award x) (award x)
      (fun i b => univ.filter fun j => award (Function.update x i b) j = i) := by
  refine ⟨h.val,fun j => mul_nonneg (h.legal _) (h.val _ j),?_,?_⟩
  · intro i b hb j hj
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    let y := Function.update x i b
    have hy (k : I) : 0 ≤ y k := by
      by_cases e : k = i
      · rw [e]
        simpa only [y,Function.update_self] using hb
      · simpa only [y,Function.update_of_ne e] using h.legal k
    by_contra hne
    have hh := h.highest y hy i j
    have hi : y i = b := Function.update_self _ _ _
    have hk : y (award y j) = x (award y j) := Function.update_of_ne hne _ _
    unfold oldPrice at hh
    rw [hi,hk] at hh
    exact (not_le_of_gt hj) (hh.trans (h.highest x h.legal (award y j) j))
  · intro i b hb
    rw [← profit_eq_margin]
    have h₁ := h.best i b hb
    unfold profit at h₁ ⊢
    rw [Function.update_self] at h₁
    exact h₁

theorem UniformPNE.coarser {K : Type*} [Fintype K] [DecidableEq K]
    (h : UniformPNE v award x) (coarsen : J → K) (coarseOwner : K → I) :
    (1-gap (Fintype.card J) 1) *
        (∑ k, ∑ j with coarsen j = k, v (coarseOwner k) j) ≤
      ∑ j, v (award x j) j := by
  have hc : (∑ k, ∑ j with coarsen j = k, v (coarseOwner k) j) =
      ∑ j, v (coarseOwner (coarsen j)) j := by
    rw [← Finset.sum_fiberwise univ coarsen (fun j => v (coarseOwner (coarsen j)) j)]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j hj => ?_
    rw [(mem_filter.mp hj).2]
  rw [hc]
  exact welfare_floor h.replies (fun j => coarseOwner (coarsen j))

end Pacing
