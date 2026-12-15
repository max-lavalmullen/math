import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace EvenTVBalance
noncomputable section

def branchScore (n k : ℕ) (l : ℝ) : ℝ :=
  let a := 1/(n:ℝ)
  let x := a+l/k
  let y := a-l/(n-k:ℕ)
  1-(1-x)^k*(1-y)^(n-k)+x^k*y^(n-k)


theorem branch6_3_over_1 (l : ℝ) (ha : (0:ℝ)≤l) (hb : l≤(1/2:ℝ)) :
    branchScore 6 3 l ≤ branchScore 6 1 l := by
  let u := (l-(0:ℝ))/(1/2:ℝ)
  have hu : 0≤u := by dsimp [u]; exact div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have hv : 0≤1-u := by dsimp [u]; linarith only [hb]
  have h :
      branchScore 6 1 l - branchScore 6 3 l = l^2*((52/405:ℝ)*u^0*(1-u)^3 + (323/675:ℝ)*u^1*(1-u)^2 + (5974/10125:ℝ)*u^2*(1-u)^1 + (60968/253125:ℝ)*u^3*(1-u)^0) := by
    dsimp [u,branchScore]
    norm_num
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity


theorem branch6_3_over_2 (l : ℝ) (ha : (0:ℝ)≤l) (hb : l≤(1/2:ℝ)) :
    branchScore 6 3 l ≤ branchScore 6 2 l := by
  let u := (l-(0:ℝ))/(1/2:ℝ)
  have hu : 0≤u := by dsimp [u]; exact div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have hv : 0≤1-u := by dsimp [u]; linarith only [hb]
  have h :
      branchScore 6 2 l - branchScore 6 3 l = l^2*((13/648:ℝ)*u^0*(1-u)^3 + (271/3456:ℝ)*u^1*(1-u)^2 + (4021/41472:ℝ)*u^2*(1-u)^1 + (6161/165888:ℝ)*u^3*(1-u)^0) := by
    dsimp [u,branchScore]
    norm_num
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity


theorem branch6_3_over_4 (l : ℝ) (ha : (0:ℝ)≤l) (hb : l≤(1/3:ℝ)) :
    branchScore 6 3 l ≤ branchScore 6 4 l := by
  let u := (l-(0:ℝ))/(1/3:ℝ)
  have hu : 0≤u := by dsimp [u]; exact div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have hv : 0≤1-u := by dsimp [u]; linarith only [hb]
  have h :
      branchScore 6 4 l - branchScore 6 3 l = l^2*((13/648:ℝ)*u^0*(1-u)^3 + (83/1728:ℝ)*u^1*(1-u)^2 + (3361/93312:ℝ)*u^2*(1-u)^1 + (1583/186624:ℝ)*u^3*(1-u)^0) := by
    dsimp [u,branchScore]
    norm_num
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity


theorem branch6_3_over_5 (l : ℝ) (ha : (0:ℝ)≤l) (hb : l≤(1/6:ℝ)) :
    branchScore 6 3 l ≤ branchScore 6 5 l := by
  let u := (l-(0:ℝ))/(1/6:ℝ)
  have hu : 0≤u := by dsimp [u]; exact div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have hv : 0≤1-u := by dsimp [u]; linarith only [hb]
  have h :
      branchScore 6 5 l - branchScore 6 3 l = l^2*((52/405:ℝ)*u^0*(1-u)^3 + (239/675:ℝ)*u^1*(1-u)^2 + (29614/91125:ℝ)*u^2*(1-u)^1 + (226144/2278125:ℝ)*u^3*(1-u)^0) := by
    dsimp [u,branchScore]
    norm_num
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity


theorem branch6_2_over_1 (l : ℝ) (ha : (1/2:ℝ)≤l) (hb : l≤(2/3:ℝ)) :
    branchScore 6 2 l ≤ branchScore 6 1 l := by
  let u := (l-(1/2:ℝ))/(1/6:ℝ)
  have hu : 0≤u := by dsimp [u]; exact div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have hv : 0≤1-u := by dsimp [u]; linarith only [hb]
  have h :
      branchScore 6 1 l - branchScore 6 2 l = l^2*((1303819/6400000:ℝ)*u^0*(1-u)^3 + (4683823/7200000:ℝ)*u^1*(1-u)^2 + (1246841/1800000:ℝ)*u^2*(1-u)^1 + (24597/100000:ℝ)*u^3*(1-u)^0) := by
    dsimp [u,branchScore]
    norm_num
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity


#print axioms branch6_3_over_1

theorem branch8_4_over_1 (l : ℝ) (ha : (0:ℝ)≤l) (hb : l≤(1/2:ℝ)) :
    branchScore 8 4 l ≤ branchScore 8 1 l := by
  let u := (l-(0:ℝ))/(1/2:ℝ)
  have hu : 0≤u := by dsimp [u]; exact div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have hv : 0≤1-u := by dsimp [u]; linarith only [hb]
  have h :
      branchScore 8 1 l - branchScore 8 4 l = l^2*((66177/458752:ℝ)*u^0*(1-u)^5 + (2585123/3211264:ℝ)*u^1*(1-u)^4 + (40321889/22478848:ℝ)*u^2*(1-u)^3 + (313896745/157351936:ℝ)*u^3*(1-u)^2 + (1219581637/1101463552:ℝ)*u^4*(1-u)^1 + (13243366083/53971714048:ℝ)*u^5*(1-u)^0) := by
    dsimp [u,branchScore]
    norm_num
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity


theorem branch8_4_over_2 (l : ℝ) (ha : (0:ℝ)≤l) (hb : l≤(1/2:ℝ)) :
    branchScore 8 4 l ≤ branchScore 8 2 l := by
  let u := (l-(0:ℝ))/(1/2:ℝ)
  have hu : 0≤u := by dsimp [u]; exact div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have hv : 0≤1-u := by dsimp [u]; linarith only [hb]
  have h :
      branchScore 8 2 l - branchScore 8 4 l = l^2*((2451/65536:ℝ)*u^0*(1-u)^5 + (364501/1769472:ℝ)*u^1*(1-u)^4 + (796309/1769472:ℝ)*u^2*(1-u)^3 + (2585569/5308416:ℝ)*u^3*(1-u)^2 + (4154813/15925248:ℝ)*u^4*(1-u)^1 + (2639657/47775744:ℝ)*u^5*(1-u)^0) := by
    dsimp [u,branchScore]
    norm_num
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity


theorem branch8_4_over_3 (l : ℝ) (ha : (0:ℝ)≤l) (hb : l≤(1/2:ℝ)) :
    branchScore 8 4 l ≤ branchScore 8 3 l := by
  let u := (l-(0:ℝ))/(1/2:ℝ)
  have hu : 0≤u := by dsimp [u]; exact div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have hv : 0≤1-u := by dsimp [u]; linarith only [hb]
  have h :
      branchScore 8 3 l - branchScore 8 4 l = l^2*((2451/327680:ℝ)*u^0*(1-u)^5 + (1923353/44236800:ℝ)*u^1*(1-u)^4 + (4378997/44236800:ℝ)*u^2*(1-u)^3 + (611277967/5529600000:ℝ)*u^3*(1-u)^2 + (111737351/1843200000:ℝ)*u^4*(1-u)^1 + (72282979/5529600000:ℝ)*u^5*(1-u)^0) := by
    dsimp [u,branchScore]
    norm_num
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity


theorem branch8_4_over_5 (l : ℝ) (ha : (0:ℝ)≤l) (hb : l≤(3/8:ℝ)) :
    branchScore 8 4 l ≤ branchScore 8 5 l := by
  let u := (l-(0:ℝ))/(3/8:ℝ)
  have hu : 0≤u := by dsimp [u]; exact div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have hv : 0≤1-u := by dsimp [u]; linarith only [hb]
  have h :
      branchScore 8 5 l - branchScore 8 4 l = l^2*((2451/327680:ℝ)*u^0*(1-u)^5 + (484243/14745600:ℝ)*u^1*(1-u)^4 + (13327657/235929600:ℝ)*u^2*(1-u)^3 + (465738181/9830400000:ℝ)*u^3*(1-u)^2 + (9078306089/471859200000:ℝ)*u^4*(1-u)^1 + (1411187849/471859200000:ℝ)*u^5*(1-u)^0) := by
    dsimp [u,branchScore]
    norm_num
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity


theorem branch8_4_over_6 (l : ℝ) (ha : (0:ℝ)≤l) (hb : l≤(1/4:ℝ)) :
    branchScore 8 4 l ≤ branchScore 8 6 l := by
  let u := (l-(0:ℝ))/(1/4:ℝ)
  have hu : 0≤u := by dsimp [u]; exact div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have hv : 0≤1-u := by dsimp [u]; linarith only [hb]
  have h :
      branchScore 8 6 l - branchScore 8 4 l = l^2*((2451/65536:ℝ)*u^0*(1-u)^5 + (314077/1769472:ℝ)*u^1*(1-u)^4 + (2378227/7077888:ℝ)*u^2*(1-u)^3 + (6734491/21233664:ℝ)*u^3*(1-u)^2 + (38037851/254803968:ℝ)*u^4*(1-u)^1 + (21427721/764411904:ℝ)*u^5*(1-u)^0) := by
    dsimp [u,branchScore]
    norm_num
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity


theorem branch8_4_over_7 (l : ℝ) (ha : (0:ℝ)≤l) (hb : l≤(1/8:ℝ)) :
    branchScore 8 4 l ≤ branchScore 8 7 l := by
  let u := (l-(0:ℝ))/(1/8:ℝ)
  have hu : 0≤u := by dsimp [u]; exact div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have hv : 0≤1-u := by dsimp [u]; linarith only [hb]
  have h :
      branchScore 8 7 l - branchScore 8 4 l = l^2*((66177/458752:ℝ)*u^0*(1-u)^5 + (2248963/3211264:ℝ)*u^1*(1-u)^4 + (489072919/359661568:ℝ)*u^2*(1-u)^3 + (3323159075/2517630976:ℝ)*u^3*(1-u)^2 + (180615460187/281974669312:ℝ)*u^4*(1-u)^1 + (1717643980683/13816758796288:ℝ)*u^5*(1-u)^0) := by
    dsimp [u,branchScore]
    norm_num
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity


theorem branch8_3_over_1 (l : ℝ) (ha : (1/2:ℝ)≤l) (hb : l≤(5/8:ℝ)) :
    branchScore 8 3 l ≤ branchScore 8 1 l := by
  let u := (l-(1/2:ℝ))/(1/8:ℝ)
  have hu : 0≤u := by dsimp [u]; exact div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have hv : 0≤1-u := by dsimp [u]; linarith only [hb]
  have h :
      branchScore 8 1 l - branchScore 8 3 l = l^2*((8264694311551/35577057600000:ℝ)*u^0*(1-u)^5 + (84690919946309/71154115200000:ℝ)*u^1*(1-u)^4 + (43390685168569/17788528800000:ℝ)*u^2*(1-u)^3 + (8891914825753/3557705760000:ℝ)*u^3*(1-u)^2 + (113881386809/88942644000:ℝ)*u^4*(1-u)^1 + (9334010999/35577057600:ℝ)*u^5*(1-u)^0) := by
    dsimp [u,branchScore]
    norm_num
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity


theorem branch8_3_over_2 (l : ℝ) (ha : (1/2:ℝ)≤l) (hb : l≤(5/8:ℝ)) :
    branchScore 8 3 l ≤ branchScore 8 2 l := by
  let u := (l-(1/2:ℝ))/(1/8:ℝ)
  have hu : 0≤u := by dsimp [u]; exact div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have hv : 0≤1-u := by dsimp [u]; linarith only [hb]
  have h :
      branchScore 8 2 l - branchScore 8 3 l = l^2*((1574321923/37324800000:ℝ)*u^0*(1-u)^5 + (498170101/2332800000:ℝ)*u^1*(1-u)^4 + (64532726071/149299200000:ℝ)*u^2*(1-u)^3 + (13054132927/29859840000:ℝ)*u^3*(1-u)^2 + (5278104017/23887872000:ℝ)*u^4*(1-u)^1 + (53316889/1194393600:ℝ)*u^5*(1-u)^0) := by
    dsimp [u,branchScore]
    norm_num
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity


theorem branch8_2_over_1 (l : ℝ) (ha : (5/8:ℝ)≤l) (hb : l≤(3/4:ℝ)) :
    branchScore 8 2 l ≤ branchScore 8 1 l := by
  let u := (l-(5/8:ℝ))/(1/8:ℝ)
  have hu : 0≤u := by dsimp [u]; exact div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have hv : 0≤1-u := by dsimp [u]; linarith only [hb]
  have h :
      branchScore 8 1 l - branchScore 8 2 l = l^2*((8566319415305/39345379540992:ℝ)*u^0*(1-u)^5 + (58638938754761/52460506054656:ℝ)*u^1*(1-u)^4 + (10035255187597/4371708837888:ℝ)*u^2*(1-u)^3 + (127217742977/53971714048:ℝ)*u^3*(1-u)^2 + (110224141885/91077267456:ℝ)*u^4*(1-u)^1 + (30183663511/121436356608:ℝ)*u^5*(1-u)^0) := by
    dsimp [u,branchScore]
    norm_num
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity


#print axioms branch8_4_over_1
end
end EvenTVBalance
