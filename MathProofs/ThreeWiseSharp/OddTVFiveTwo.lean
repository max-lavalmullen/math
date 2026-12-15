import MathProofs.ThreeWiseSharp.OddTVExact
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.IntermediateValue

namespace OddTVFive
noncomputable section

def lo2 (l : ℝ) : ℝ := 1/5-l/3
def denom2 (l : ℝ) : ℝ := (1-lo2 l)^3+(lo2 l)^3
def root2 (l : ℝ) : ℝ := (lo2 l)^3/denom2 l
def arg2 (l : ℝ) : ℝ := min l (root2 l)
def w2 (l d : ℝ) : ℝ := 1/5+(l+d)/2
def u2 (l d : ℝ) : ℝ := 1/5+(l-d)/2
def val2 (l d : ℝ) : ℝ := OddTVBranch.levelScore 4 1 (w2 l d) (u2 l d) (lo2 l)
def val1 (l : ℝ) : ℝ := OddTVBranch.candidate 4 0 l (OddTVBranch.right 4 l)

theorem denom2_positive (l : ℝ) (hl : 0≤l) (hL : l≤3/5) :
    0<denom2 l := by
  have hi : 0≤lo2 l := by unfold lo2; linarith
  have hj : 0<1-lo2 l := by unfold lo2; linarith
  exact add_pos_of_pos_of_nonneg (pow_pos hj _) (pow_nonneg hi _)

theorem arg2_in_range (l : ℝ) (hl : 0≤l) (hL : l≤3/5) :
    0≤arg2 l ∧ arg2 l≤l := by
  have h0 : 0≤lo2 l := by unfold lo2; linarith
  exact ⟨le_min hl (div_nonneg (pow_nonneg h0 _) (denom2_positive l hl hL).le),min_le_left _ _⟩

theorem val2_diff (l d e : ℝ) :
    val2 l d-val2 l e=(d-e)*(denom2 l*(d+e)-2*(lo2 l)^3)/4 := by
  unfold val2 w2 u2 denom2 OddTVBranch.levelScore
  norm_num
  ring

theorem exact_two_high (l d : ℝ) (hl : 0≤l) (hL : l≤3/5) (hd : 0≤d) (hD : d≤l) :
    val2 l (arg2 l)≤val2 l d := by
  have hP := denom2_positive l hl hL
  have hR : denom2 l*root2 l=(lo2 l)^3 := by
    unfold root2
    rw [←mul_div_assoc,mul_div_cancel_left₀ _ hP.ne']
  apply sub_nonneg.mp
  rw [val2_diff]
  unfold arg2
  rcases le_total l (root2 l) with A|A
  · rw [min_eq_left A]
    apply div_nonneg _ (by norm_num)
    apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hD)
    have V := mul_le_mul_of_nonneg_left (show d+l≤root2 l+root2 l by linarith) hP.le
    nlinarith only [V,hR]
  · rw [min_eq_right A]
    apply div_nonneg _ (by norm_num)
    have E : denom2 l*(d+root2 l)-2*(lo2 l)^3=denom2 l*(d-root2 l) := by
      nlinarith only [hR]
    rw [E,←mul_assoc,mul_comm (d-root2 l) (denom2 l),mul_assoc,←pow_two]
    positivity

theorem clipped_two_no_better (l : ℝ) (hl : 0≤l) (hL : l≤3/5) :
    val1 l≤val2 l l := by
  have E : val2 l l-val1 l=l^2*(4-5*l)*(55*l+54)/10800 := by
    simp [val1,val2,lo2,w2,u2,OddTVBranch.candidate,OddTVBranch.levelScore,
      OddTVBranch.right,OddTVBranch.high,OddTVBranch.low,OddTVBranch.base]
    ring
  apply sub_nonneg.mp
  rw [E]
  exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith)) (by norm_num)

def p12 (l : ℝ) : ℝ :=
  7796875*l^6+21065625*l^5+33564375*l^4+25197750*l^3+12004200*l^2-408240*l+2916

theorem pair_comparison_identity (l : ℝ) (hl : 0≤l) (hL : l≤3/5) :
    val1 l-val2 l (root2 l)=p12 l/(2430000*(25*l^2+45*l+39)) := by
  have hD : 0<25*l^2+45*l+39 := by positivity
  have dEq : denom2 l=(25*l^2+45*l+39)/75 := by unfold denom2 lo2; ring
  unfold val1 val2 root2
  rw [dEq]
  simp [OddTVBranch.candidate,OddTVBranch.levelScore,OddTVBranch.right,OddTVBranch.high,
    OddTVBranch.low,OddTVBranch.base,w2,u2,lo2,p12]
  have N : 25*l^2+45*l+39≠0 := hD.ne'
  field_simp [N]
  <;> ring

theorem root2_antitone {l l' : ℝ} (hl : 0≤l) (h : l≤l') (hL : l'≤3/5) :
    root2 l'≤root2 l := by
  let x := lo2 l'
  let y := lo2 l
  have hx : 0≤x := by unfold x lo2; linarith
  have hy : 0≤y := by unfold y lo2; linarith
  have hxy : x≤y := by unfold x y lo2; linarith
  have hy1 : y≤1 := by unfold y lo2; linarith
  have D := denom2_positive l hl (h.trans hL)
  have D' := denom2_positive l' (hl.trans h) hL
  unfold root2
  apply (div_le_div_iff₀ D' D).mpr
  change x^3*((1-y)^3+y^3)≤y^3*((1-x)^3+x^3)
  have E₁ := pow_le_pow_left₀ hx hxy 3
  have E₂ := pow_le_pow_left₀ (sub_nonneg.mpr hy1) (sub_le_sub_left hxy 1) 3
  have W := mul_le_mul E₁ E₂ (pow_nonneg (sub_nonneg.mpr hy1) _) (pow_nonneg hy _)
  nlinarith only [W]

theorem first_clip (l : ℝ) (hl : 0≤l) (hL : l≤7/500) : arg2 l=l := by
  refine min_eq_left (hL.trans ((show (7/500:ℝ)≤root2 (7/500) by
    norm_num [root2,lo2,denom2]).trans ?_))
  exact root2_antitone hl hL (by norm_num)

theorem after_clip (l : ℝ) (hl : 1/50≤l) (hL : l≤3/5) : arg2 l=root2 l := by
  refine min_eq_right ((root2_antitone (l:=1/50) (by norm_num) hl hL).trans ?_)
  exact (show root2 (1/50)≤(1/50:ℝ) by norm_num [root2,lo2,denom2]).trans hl

theorem p12_neg_mid (l : ℝ) (hl : 7/500≤l) (hL : l≤1/50) : p12 l<0 := by
  let t := (l-(7/500:ℝ))/(3/500:ℝ)
  have ht : 0≤t := by unfold t; exact div_nonneg (sub_nonneg.mpr hl) (by norm_num)
  have ht' : 0≤1-t := by unfold t; linarith
  have H : -p12 l=(376093376664449/1000000000000:ℝ)*(1-t)^6+
    6*(5412837820489/12500000000:ℝ)*t*(1-t)^5+
    15*(4585145312411/10000000000:ℝ)*t^2*(1-t)^4+
    20*(226131503749/500000000:ℝ)*t^3*(1-t)^3+
    15*(41397653909/100000000:ℝ)*t^4*(1-t)^2+
    6*(858390383/2500000:ℝ)*t^5*(1-t)+(240099791/1000000:ℝ)*t^6 := by
      unfold p12 t
      ring
  rw [←neg_pos,H]
  by_cases T : t=0
  · simp [T]
  · have ht0 := lt_of_le_of_ne ht (Ne.symm T)
    positivity

theorem p12_strict_right : StrictMonoOn p12 (Set.Ici (1/50:ℝ)) := by
  intro l hl L hL h
  let x := l-(1/50:ℝ)
  let y := L-(1/50:ℝ)
  have hx : 0≤x := sub_nonneg.mpr hl
  have hxy : x<y := sub_lt_sub_right h _
  have E (t : ℝ) :
    p12 (1/50+t)=7796875*t^6+22001250*t^5+(142870875/4)*t^4+27968410*t^3+
      (1087865877/80)*t^2+(516281811/5000)*t-240099791/1000000 := by unfold p12; ring
  have hl' : l=1/50+x := by unfold x; ring
  have hL' : L=1/50+y := by unfold y; ring
  rw [hl',hL',E,E]
  have A₂ := pow_le_pow_left₀ hx hxy.le 2
  have A₃ := pow_le_pow_left₀ hx hxy.le 3
  have A₄ := pow_le_pow_left₀ hx hxy.le 4
  have A₅ := pow_le_pow_left₀ hx hxy.le 5
  have A₆ := pow_le_pow_left₀ hx hxy.le 6
  linarith only [A₂,A₃,A₄,A₅,A₆,hxy]

theorem one_two_phase :
    ∃ c∈Set.Ioo (21/1000:ℝ) (22/1000),
      p12 c=0 ∧
      (∀ l : ℝ, 0≤l → l≤c → val1 l≤val2 l (arg2 l)) ∧
      (∀ l : ℝ, c≤l → l≤3/5 → val2 l (arg2 l)≤val1 l) := by
  have hC : Continuous p12 := by unfold p12; fun_prop
  have hL : p12 (21/1000:ℝ)<0 := by norm_num [p12]
  have hR : 0<p12 (22/1000:ℝ) := by norm_num [p12]
  obtain ⟨c,hc,h0⟩ := intermediate_value_Icc (show (21/1000:ℝ)≤22/1000 by norm_num)
    hC.continuousOn (show 0∈Set.Icc (p12 (21/1000)) (p12 (22/1000)) from ⟨hL.le,hR.le⟩)
  have hcl : (21/1000:ℝ)<c := lt_of_le_of_ne hc.1 (by
    intro E; rw [←E] at h0; linarith)
  have hcr : c<(22/1000:ℝ) := lt_of_le_of_ne hc.2 (by
    intro E; rw [E] at h0; linarith)
  have h_c : c∈Set.Ici (1/50:ℝ) := by change (1/50:ℝ)≤c; linarith
  refine ⟨c,⟨hcl,hcr⟩,h0,?_,?_⟩
  · intro l hln Hlc
    have Hmax : l≤3/5 := by linarith
    by_cases H : l≤7/500
    · rw [first_clip l hln H]
      exact clipped_two_no_better l hln Hmax
    by_cases H' : l≤root2 l
    · unfold arg2
      rw [min_eq_left H']
      exact clipped_two_no_better l hln Hmax
    have P : p12 l≤0 := by
      by_cases S : l≤1/50
      · exact (p12_neg_mid l (le_of_not_ge H) S).le
      · exact (p12_strict_right.monotoneOn (le_of_not_ge S) h_c Hlc).trans_eq h0
    unfold arg2
    rw [min_eq_right (le_of_not_ge H')]
    apply sub_nonpos.mp
    rw [pair_comparison_identity l hln Hmax]
    exact div_nonpos_of_nonpos_of_nonneg P (by positivity)
  · intro l Hlc Hmax
    have Hl0 : 0≤l := by linarith
    have Hleft : (1/50:ℝ)≤l := by linarith
    rw [after_clip l Hleft Hmax]
    apply sub_nonneg.mp
    rw [pair_comparison_identity l Hl0 Hmax]
    exact div_nonneg (h0.ge.trans (p12_strict_right.monotoneOn h_c Hleft Hlc)) (by positivity)

#print axioms exact_two_high
#print axioms clipped_two_no_better
#print axioms pair_comparison_identity
#print axioms one_two_phase
end
end OddTVFive
