import MathProofs.OrderValueHeterogeneousSure.Recurrence
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
variable {α:Type*}[DecidableEq α] {F G:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

theorem max_le_shift {a b d δ:ℝ}(h:b≤d+δ)(dp:0≤δ):max a b≤max a d+δ:=by
  calc
    _≤max (a+δ) (d+δ):=max_le_max (by linarith) h
    _=_:=max_add_add_right _ _ _

/-- All four exact stopping recurrences are nonexpansive in a uniform
perturbation of the stop-loss values at the deterministic thresholds. -/
theorem recurrences_le_shift (M:Recurrences F c B U)(Q:Recurrences G c B U)
    (δ:ℝ)(dp:0≤δ)(hB:F B≤G B+δ)
    (ht:∀ S⊆U,F (top c S)≤G (top c S)+δ)
    (S:Finset α)(hs:S⊆U):
    M.H S≤Q.H S+δ ∧ M.R S≤Q.R S+δ ∧
      M.HB S≤Q.HB S+δ ∧ M.RB S≤Q.RB S+δ:=by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have child(i:α)(hi:i∈S):=
      ih (S.erase i) (erase_ssubset hi) ((erase_subset i S).trans hs)
    have hsum:(∑ i∈S,max (c i:ℝ) (M.H (S.erase i)))≤
        (∑ i∈S,max (c i:ℝ) (Q.H (S.erase i)))+(S.card:ℝ)*δ:=by
      calc
        _≤∑ i∈S,(max (c i:ℝ) (Q.H (S.erase i))+δ):=sum_le_sum (fun i hi=>max_le_shift (child i hi).1 dp)
        _=_:=by simp [sum_add_distrib,nsmul_eq_mul]
    have rsum:(∑ i∈S,M.R (S.erase i))≤(∑ i∈S,Q.R (S.erase i))+(S.card:ℝ)*δ:=by
      calc
        _≤∑ i∈S,(Q.R (S.erase i)+δ):=sum_le_sum (fun i hi=>(child i hi).2.1)
        _=_:=by simp [sum_add_distrib,nsmul_eq_mul]
    have hbSum:(∑ i∈S,max (c i:ℝ) (M.HB (S.erase i)))≤
        (∑ i∈S,max (c i:ℝ) (Q.HB (S.erase i)))+(S.card:ℝ)*δ:=by
      calc
        _≤∑ i∈S,(max (c i:ℝ) (Q.HB (S.erase i))+δ):=sum_le_sum (fun i hi=>max_le_shift (child i hi).2.2.1 dp)
        _=_:=by simp [sum_add_distrib,nsmul_eq_mul]
    have rbSum:(∑ i∈S,M.RB (S.erase i))≤(∑ i∈S,Q.RB (S.erase i))+(S.card:ℝ)*δ:=by
      calc
        _≤∑ i∈S,(Q.RB (S.erase i)+δ):=sum_le_sum (fun i hi=>(child i hi).2.2.2)
        _=_:=by simp [sum_add_distrib,nsmul_eq_mul]
    have s1:0<(S.card:ℝ)+1:=by positivity
    have s2:0<(S.card:ℝ)+2:=by positivity
    have HH:M.H S≤Q.H S+δ:=by
      apply (mul_le_mul_left s1).mp
      nlinarith only [M.h_rec S hs,Q.h_rec S hs,hsum,ht S hs]
    have RR:M.R S≤Q.R S+δ:=by
      apply (mul_le_mul_left s1).mp
      have K:=max_le_shift (a:=B) (ht S hs) dp
      nlinarith only [M.r_rec S hs,Q.r_rec S hs,rsum,K]
    have HB:M.HB S≤Q.HB S+δ:=by
      apply (mul_le_mul_left s2).mp
      have K:=max_le_shift (a:=B) HH dp
      nlinarith only [M.hb_rec S hs,Q.hb_rec S hs,hbSum,hB,K]
    have RB:M.RB S≤Q.RB S+δ:=by
      apply (mul_le_mul_left s2).mp
      nlinarith only [M.rb_rec S hs,Q.rb_rec S hs,rbSum,hB,RR]
    exact ⟨HH,RR,HB,RB⟩

#print axioms recurrences_le_shift
end
end StrongAverage
end HeterogeneousSure
end OrderValue
