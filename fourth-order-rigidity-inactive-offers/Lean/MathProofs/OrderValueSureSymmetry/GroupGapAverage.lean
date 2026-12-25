import MathProofs.OrderValueSureSymmetry.GroupAverageBounds
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
variable {α:Type*}[DecidableEq α]

def groupGap (q s:ℝ)(r:ℕ)(p:α→Prop)[DecidablePred p](T:Finset α):ℝ:=
  min (((r:ℝ)+1)*q*s*(groupCount p T:ℝ)/((groupCount p T:ℝ)+1))
      (q-s*(groupCount p T:ℝ)/(r:ℝ))

theorem miss_avg_nonneg (U:Finset α)(p:α→Prop)[DecidablePred p](r:ℕ):
    0≤subsetAvg U r (groupMiss p):=by
  unfold subsetAvg
  apply div_nonneg
  · apply sum_nonneg
    intro T ht
    unfold groupMiss
    split <;> norm_num
  · positivity

theorem groupGap_avg_lower (U:Finset α)(p:α→Prop)[DecidablePred p](q s:ℝ)(q0:0≤q)(s0:0≤s)
    (r:ℕ)(hr:r≤U.card)(rp:0<r):
    q*min 1 (s*r)-
      (if s*(r:ℝ)≤2 then q*s*((U.card:ℝ)+1)/((groupCount p U:ℝ)+1) else 0)-
      q*subsetAvg U r (groupMiss p)-s*(groupCount p U:ℝ)/(U.card:ℝ)≤
      subsetAvg U r (groupGap q s r p):=by
  have rpR:0<(r:ℝ):=by exact_mod_cast rp
  have mean:=group_count_mean U p r hr rp
  have meanE:subsetAvg U r (fun T=>s*(groupCount p T:ℝ)/(r:ℝ))=s*(groupCount p U:ℝ)/(U.card:ℝ):=by
    calc
      _=subsetAvg U r (fun T=>s*((groupCount p T:ℝ)/(r:ℝ))):=by apply subsetAvg_congr;intros;ring
      _=_:=by rw [subsetAvg_mul,mean];ring
  by_cases small:s*(r:ℝ)≤2
  · rw [if_pos small]
    have L:=subsetAvg_mono U r (fun T=>q*min 1 (s*r)-q*s*((r:ℝ)+1)/((groupCount p T:ℝ)+1)-
        s*(groupCount p T:ℝ)/(r:ℝ)) (groupGap q s r p)
      (fun T _=>group_min_small q s r (groupCount p T) q0 s0 rpR (Nat.cast_nonneg _))
    rw [subsetAvg_sub,subsetAvg_sub,subsetAvg_const U r hr,meanE] at L
    have I:=inverse_count_average_le U p r hr
    have E:subsetAvg U r (fun T=>q*s*((r:ℝ)+1)/((groupCount p T:ℝ)+1))≤
        q*s*((U.card:ℝ)+1)/((groupCount p U:ℝ)+1):=by
      calc
        _=q*s*((r:ℝ)+1)*subsetAvg U r (fun T=>1/((groupCount p T:ℝ)+1)):=by
          rw [←subsetAvg_mul]
          apply subsetAvg_congr
          intros;ring
        _≤q*s*((r:ℝ)+1)*(((U.card:ℝ)+1)/(((groupCount p U:ℝ)+1)*((r:ℝ)+1))):=
          mul_le_mul_of_nonneg_left I (by positivity)
        _=_:=by field_simp;ring
    linarith only [L,E,mul_nonneg q0 (miss_avg_nonneg U p r)]
  · rw [if_neg small,min_eq_left (by linarith : (1:ℝ)≤s*r)]
    have L:=subsetAvg_mono U r (fun T=>q*(1-groupMiss p T)-s*(groupCount p T:ℝ)/(r:ℝ))
      (groupGap q s r p) (by
        intro T hT
        have E:=group_min_large q s r (groupCount p T) q0 s0 rpR (by linarith)
        have eq:(1-groupMiss p T)=if groupCount p T=0 then (0:ℝ) else 1:=by unfold groupMiss;split <;> norm_num
        change q*(1-groupMiss p T)-s*(groupCount p T:ℝ)/(r:ℝ)≤groupGap q s r p T
        rw [eq]
        exact E)
    rw [subsetAvg_sub,subsetAvg_mul,subsetAvg_sub,subsetAvg_const U r hr,meanE] at L
    linarith only [L]

#print axioms groupGap_avg_lower
end
end HeterogeneousSure
end OrderValue
