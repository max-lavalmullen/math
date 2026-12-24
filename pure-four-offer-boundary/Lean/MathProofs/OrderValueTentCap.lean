import MathProofs.OrderValueCapConcavity

namespace OrderValue
open scoped BigOperators
open Finset
noncomputable section

def tent (x l h : ℝ) := 2*(max x l+max x h-2*max x ((l+h)/2))

theorem tent_zero_left (x l h : ℝ) (hx : x≤l) (hlh : l≤h) :
    tent x l h=0 := by
  unfold tent
  rw [max_eq_right hx,max_eq_right (hx.trans hlh),
    max_eq_right (by linarith only [hx,hlh] : x≤(l+h)/2)]
  ring

theorem tent_point_cap (x t l h : ℝ) (hx : 0≤x) (ht : 0≤t) (htl : t≤l)
    (hlh : l≤h) : t*tent x l h≤(h-l)*min x t := by
  rcases le_total x t with ax|ax
  · rw [tent_zero_left x l h (ax.trans htl) hlh,min_eq_left ax,mul_zero]
    exact mul_nonneg (sub_nonneg.mpr hlh) hx
  · rw [min_eq_right ax,mul_comm (h-l)]
    apply mul_le_mul_of_nonneg_left _ ht
    have H := abs_sub_max_tent x l h
    rw [abs_of_nonpos (sub_nonpos.mpr hlh),neg_sub] at H
    exact H

theorem tent_point_excess (x t l h : ℝ) (htl : t≤l) (hlh : l≤h) :
    ((l+h)/2-t)*tent x l h≤(h-l)*(x-min x t) := by
  have U : l≤(l+h)/2 := by linarith only [hlh]
  have V : 0≤(l+h)/2-t := sub_nonneg.mpr (htl.trans U)
  have W : (l+h)/2≤h := by linarith only [hlh]
  by_cases hx : x≤l
  · rw [tent_zero_left x l h hx hlh,mul_zero]
    exact mul_nonneg (sub_nonneg.mpr hlh) (sub_nonneg.mpr (min_le_left x t))
  have xl := le_of_not_ge hx
  rw [min_eq_right (htl.trans xl)]
  rcases le_total x ((l+h)/2) with H|H
  · unfold tent
    rw [max_eq_left xl,max_eq_right (H.trans W),max_eq_right H]
    nlinarith only [mul_nonneg (sub_nonneg.mpr htl) (sub_nonneg.mpr H)]
  · have J := abs_sub_max_tent x l h
    rw [abs_of_nonpos (sub_nonpos.mpr hlh),neg_sub] at J
    calc
      _ ≤ ((l+h)/2-t)*(h-l) := mul_le_mul_of_nonneg_left J V
      _ ≤ _ := by
        rw [mul_comm ((l+h)/2-t)]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right H _) (sub_nonneg.mpr hlh)

def tentMean {n : ℕ} (X : Law n) (l h : ℝ) :=
  2*(stop X l+stop X h-2*stop X ((l+h)/2))

theorem tentMean_eq {n : ℕ} (X : Law n) (l h : ℝ) :
    tentMean X l h=∑ i,X.p i*tent (X.x i) l h := by
  unfold tent tentMean stop
  simp only [mul_left_comm,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,←mul_sum]

theorem tent_cap_and_excess {n : ℕ} (X : Law n) (t l h : ℝ)
    (ht : 0≤t) (htl : t≤l) (hlh : l≤h) :
    t*tentMean X l h≤(h-l)*cap X t ∧
    ((l+h)/2-t)*tentMean X l h≤(h-l)*(mu X-cap X t) := by
  have capI := sum_le_sum (s:=univ) fun (i : Fin n) _ =>
    mul_le_mul_of_nonneg_left (tent_point_cap (X.x i) t l h (X.xp i) ht htl hlh) (X.pp i)
  have excI := sum_le_sum (s:=univ) fun (i : Fin n) _ =>
    mul_le_mul_of_nonneg_left (tent_point_excess (X.x i) t l h htl hlh) (X.pp i)
  simp only [mul_left_comm,mul_sub,sum_sub_distrib,←mul_sum] at capI excI
  rw [tentMean_eq,cap_eq_min,mu]
  exact ⟨capI,by linarith only [excI]⟩

#print axioms tent_cap_and_excess
end
end OrderValue
