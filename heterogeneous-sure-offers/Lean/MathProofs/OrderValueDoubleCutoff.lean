import MathProofs.OrderValueTentCap
namespace OrderValue
open scoped BigOperators
open Finset
noncomputable section

theorem tent_increment_point (x t u l h : ℝ) (htu : t≤u) (hul : u≤l) (hlh : l≤h) :
    (u-t)*tent x l h≤(h-l)*(min x u-min x t) := by
  rcases le_total x u with H|H
  · rw [tent_zero_left x l h (H.trans hul) hlh,mul_zero]
    exact mul_nonneg (sub_nonneg.mpr hlh) (sub_nonneg.mpr (min_le_min le_rfl htu))
  · rw [min_eq_right H,min_eq_right (htu.trans H),mul_comm (h-l)]
    have J := abs_sub_max_tent x l h
    rw [abs_of_nonpos (sub_nonpos.mpr hlh),neg_sub] at J
    exact mul_le_mul_of_nonneg_left J (sub_nonneg.mpr htu)

theorem call_increment_point (x t u m : ℝ) (htu : t≤u) (hum : u≤m) :
    (u-t)*(x-min x u)-(m-u)*(min x u-min x t)≤(u-t)*(max x m-m) := by
  rcases le_total x u with H|H
  · rw [min_eq_left H,max_eq_right (H.trans hum),sub_self,mul_zero,zero_sub]
    have D : 0≤x-min x t := sub_nonneg.mpr (min_le_left _ _)
    have T := mul_nonneg (sub_nonneg.mpr hum) D
    linarith only [T]
  · rw [min_eq_right H,min_eq_right (htu.trans H)]
    have T := mul_le_mul_of_nonneg_left (le_max_left x m) (sub_nonneg.mpr htu)
    nlinarith only [T]

theorem tent_increment {n : ℕ} (X : Law n) (t u l h : ℝ)
    (htu : t≤u) (hul : u≤l) (hlh : l≤h) :
    (u-t)*tentMean X l h≤(h-l)*(cap X u-cap X t) := by
  have H := sum_le_sum (s:=univ) fun (i : Fin n) _ =>
    mul_le_mul_of_nonneg_left (tent_increment_point (X.x i) t u l h htu hul hlh) (X.pp i)
  simp only [mul_left_comm,mul_sub,sum_sub_distrib,←mul_sum] at H
  rw [tentMean_eq,cap_eq_min,cap_eq_min]
  linarith only [H]

theorem call_increment {n : ℕ} (X : Law n) (t u m : ℝ) (htu : t≤u) (hum : u≤m) :
    (u-t)*(mu X-cap X u)-(m-u)*(cap X u-cap X t)≤(u-t)*(stop X m-m) := by
  have H := sum_le_sum (s:=univ) fun (i : Fin n) _ =>
    mul_le_mul_of_nonneg_left (call_increment_point (X.x i) t u m htu hum) (X.pp i)
  simp only [mul_left_comm,mul_sub,sum_sub_distrib,←mul_sum,←sum_mul,X.mass,one_mul] at H
  rw [cap_eq_min,cap_eq_min]
  unfold mu stop
  linarith only [H]

#print axioms tent_increment
#print axioms call_increment
end
end OrderValue
