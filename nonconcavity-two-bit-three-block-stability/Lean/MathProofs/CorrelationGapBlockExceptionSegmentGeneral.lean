import MathProofs.CorrelationGapBlockExceptionSegment
namespace MathProofs.CorrelationGapBlockGridReduction.Small12
open Finset hiding expect
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 1500000
theorem single_bound_general (S:CertSystem)(r:Fin 5→ℝ)(D:ℝ)(Hc:∀i:Fin 243,exDot (certVector (S.certs i)) r≤max (exDot (certVector (S.certs i)) (exceptionWeights (1/81))) (exDot (certVector (S.certs i)) (exceptionWeights (2/153)))+D)(σ:Fin 5→Bool):
    segmentHeight r exA σ ≤
       max (segmentSlope exB σ*(1/81)) (segmentSlope exB σ*(2/153))+
       (D):=by
  obtain ⟨u,rfl⟩:=mask_surj σ
  let d:=S.certs (S.singleIndex u)
  have H:=Hc (S.singleIndex u)
  rw [cert_single_eq d u (S.certs_meta _) (S.single_ok u),dot_affine,dot_affine] at H
  rw [height_eq,slope_eq]
  rw [max_add_add_left] at H
  linarith only [H]

theorem pair_bound_general (S:CertSystem)(r:Fin 5→ℝ)(D:ℝ)(Hc:∀i:Fin 243,exDot (certVector (S.certs i)) r≤max (exDot (certVector (S.certs i)) (exceptionWeights (1/81))) (exDot (certVector (S.certs i)) (exceptionWeights (2/153)))+D)(σ τ:Fin 5→Bool)
    (Hσ:0<segmentSlope exB σ)(Hτ:segmentSlope exB τ<0):
    (-segmentSlope exB τ)*(segmentHeight r exA σ -
      (D))+
    segmentSlope exB σ*(segmentHeight r exA τ -
      (D))≤0:=by
  obtain ⟨u,rfl⟩:=mask_surj σ
  obtain ⟨v,rfl⟩:=mask_surj τ
  let d:=S.certs (S.pairIndex u v)
  have Hu:0 < intSlope u:=by
    have E:0<(intSlope u:ℝ):=by rw [intSlope_eq]; exact Hσ
    exact_mod_cast E
  have Hv:intSlope v < 0:=by
    have E:(intSlope v:ℝ)<0:=by rw [intSlope_eq]; exact Hτ
    exact_mod_cast E
  have H:=Hc (S.pairIndex u v)
  rw [cert_pair_eq d u v (S.certs_meta _) Hσ Hτ (S.pair_ok u v Hu Hv),dot_affine,dot_affine] at H
  let s:=segmentSlope exB (mask u)
  let t:=segmentSlope exB (mask v)
  have HP:0<s-t:=sub_pos.mpr (lt_trans Hτ Hσ)
  have F (r':Fin 5→ℝ):exDot (fun i=>(-t*segmentSign (mask u i)+s*segmentSign (mask v i) )/(s-t)) r'=
      (-t*exDot (fun i=>segmentSign (mask u i)) r'+s*exDot (fun i=>segmentSign (mask v i)) r')/(s-t):=by
    unfold exDot
    rw [mul_sum,mul_sum,←sum_add_distrib]
    simp_rw [div_mul_eq_mul_div]
    rw [←sum_div]
    congr 1
    apply sum_congr rfl
    intro i _
    ring
  let f:Fin 5→ℝ:=fun i=>(-t*segmentSign (mask u i)+s*segmentSign (mask v i))/(s-t)
  have H':exDot f r≤
      max (exDot f exA+exDot f exB*(1/81)) (exDot f exA+exDot f exB*(2/153))+
      (D):=H
  dsimp only [f] at H'
  simp only [F] at H'
  have Z:((-t*exDot (fun i=>segmentSign (mask u i)) exB+s*exDot (fun i=>segmentSign (mask v i)) exB)/(s-t))=0:=by
    change (-t*s+s*t)/(s-t)=0
    rw [show -t*s+s*t=0 by ring,zero_div]
  simp only [Z,zero_mul,add_zero,max_self] at H'
  have R:=(div_le_iff₀ HP).mp H'
  rw [add_mul,div_mul_cancel₀ _ HP.ne'] at R
  rw [height_eq,height_eq]
  change -t*(exDot (fun i=>segmentSign (mask u i)) r-
      exDot (fun i=>segmentSign (mask u i)) exA-
      (D))+
    s*(exDot (fun i=>segmentSign (mask v i)) r-
      exDot (fun i=>segmentSign (mask v i)) exA-
      (D))≤0
  nlinarith only [R]

theorem segment_bound_general (S:CertSystem)(r:Fin 5→ℝ)(D:ℝ)
    (Hc:∀i:Fin 243,exDot (certVector (S.certs i)) r≤
      max (exDot (certVector (S.certs i)) (exceptionWeights (1/81)))
        (exDot (certVector (S.certs i)) (exceptionWeights (2/153)))+D):
    ∃t:ℝ,1/81≤t∧t≤2/153∧(∑i,|r i-exceptionWeights t i|)≤D:=by
  have A:∀σ:Fin 5→Bool,segmentSlope exB σ=0→segmentHeight r exA σ≤D:=by
    intro σ h
    have H:=single_bound_general S r D Hc σ
    rw [h,zero_mul,zero_mul,max_self,zero_add] at H
    exact H
  have B:∀σ:Fin 5→Bool,0<segmentSlope exB σ→segmentHeight r exA σ-D≤segmentSlope exB σ*(2/153):=by
    intro σ h
    have H:=single_bound_general S r D Hc σ
    rw [max_eq_right (mul_le_mul_of_nonneg_left (by norm_num) h.le)] at H
    linarith only [H]
  have C:∀σ:Fin 5→Bool,segmentSlope exB σ<0→segmentHeight r exA σ-D≤segmentSlope exB σ*(1/81):=by
    intro σ h
    have H:=single_bound_general S r D Hc σ
    rw [max_eq_left (mul_le_mul_of_nonpos_left (by norm_num) h.le)] at H
    linarith only [H]
  obtain ⟨t,ht,ht',T⟩:=segment_abs_bound (1/81) (2/153) D r exA exB (by norm_num) A B C (pair_bound_general S r D Hc)
  simp_rw [←exWeights_affine] at T
  exact ⟨t,ht,ht',T⟩
#print axioms segment_bound_general
end
end MathProofs.CorrelationGapBlockGridReduction.Small12
