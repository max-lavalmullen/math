import MathProofs.OrderValueTailSpreadJet
namespace OrderValue
open Filter Set Topology MeasureTheory
noncomputable section

def rareRateStage (s da:ℝ)(p:ℝ→ℝ)(e t:ℝ):ℝ:=
  if p e=0 then jointStageA s da e t else
  p e*max ((jLo s+e*da)/p e) t+(1-p e)*t

def rateMixA (s da:ℝ)(p U:ℝ→ℝ)(lam:ℝ):ℝ→ℝ→ℝ:=
  mixStage (rareRateStage s da p) U lam

theorem rightJet_rareRate {f p:ℝ→ℝ}{v d kap:ℝ}(s da:ℝ)(a0:0<jLo s)
    (hp:RightJet p 0 kap)(pp:∀ᶠ e in 𝓝[>] (0:ℝ),0<p e)(hf:RightJet f v d):
    RightJet (fun e=>rareRateStage s da p e (f e)) (jLo s+v) (da+d-kap*v):=by
  have P:=rightJet_mul hp hf
  have J:=rightJet_sub (rightJet_jointA s da hf) P
  have J':RightJet (fun e=>jointStageA s da e (f e)-p e*f e) (jLo s+v) (da+d-kap*v):=by
    convert J using 1 <;> ring
  have A:=rightJet_affine (jLo s) da
  have K:∀ᶠ e in 𝓝[>] (0:ℝ),p e*f e<jLo s+e*da:=
    P.1.eventually_lt A.1 (by simpa using a0)
  have Eq:∀ᶠ e in 𝓝[>] (0:ℝ),
    jointStageA s da e (f e)-p e*f e=rareRateStage s da p e (f e):=by
    filter_upwards [K,pp] with e h pe
    have H:f e≤(jLo s+e*da)/p e:=(le_div_iff₀ pe).mpr (by nlinarith only [h])
    rw [rareRateStage,if_neg (ne_of_gt pe),max_eq_left H,jointStageA]
    field_simp [ne_of_gt pe] <;> ring
  refine ⟨J'.1.congr' Eq,J'.2.congr' ?_⟩
  filter_upwards [Eq] with e h
  change ((jointStageA s da e (f e)-p e*f e)-(jLo s+v))/e=(rareRateStage s da p e (f e)-(jLo s+v))/e
  rw [h]

theorem rareRate_eventual_probability {p:ℝ→ℝ}{kap:ℝ}
    (hp:RightJet p 0 kap)(pp:∀ᶠ e in 𝓝[>] (0:ℝ),0<p e):
    (∀ᶠ e in 𝓝[>] (0:ℝ),0<p e ∧ p e<1) ∧ 0≤kap:=by
  constructor
  · filter_upwards [pp,hp.1.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with e h h'
    exact ⟨h,h'⟩
  · apply ge_of_tendsto hp.2
    filter_upwards [pp,self_mem_nhdsWithin] with e h he
    have ep:0<e:=he
    simpa using div_nonneg h.le ep.le

theorem rareRate_stage_actual (s da:ℝ)(p:ℝ→ℝ)(e t:ℝ)(pp:0<p e)(ht:0≤t):
    rareRateStage s da p e t=p e*max ((jLo s+e*da)/p e) t+(1-p e)*max 0 t:=by
  rw [rareRateStage,if_neg (ne_of_gt pp),max_eq_right ht]

theorem rareRate_square (s da e t:ℝ):
    rareRateStage s da (fun e=>e^2) e t=jointStageARare s da e t:=by
  unfold rareRateStage jointStageARare
  by_cases h:e=0 <;> simp [h]

#print axioms rightJet_rareRate
#print axioms rareRate_eventual_probability
#print axioms rareRate_stage_actual
#print axioms rareRate_square
end
end OrderValue
