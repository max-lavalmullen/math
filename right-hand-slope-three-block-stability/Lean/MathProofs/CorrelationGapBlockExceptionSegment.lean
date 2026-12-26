import MathProofs.CorrelationGapBlockExceptionDual
namespace MathProofs.CorrelationGapBlockGridReduction.Small12
open Finset hiding expect
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 1500000

def exA : Fin 5→ℝ:=![16/9,-4/3,29/9,-8/3,0]
def exB : Fin 5→ℝ:=![-136,108,-189,216,1]
theorem exWeights_affine (t:ℝ)(i:Fin 5):exceptionWeights t i=exA i+exB i*t:=by
  fin_cases i <;> norm_num [exceptionWeights,exA,exB] <;> ring
def exDot (f r:Fin 5→ℝ):ℝ:=∑i,f i*r i
def certVector (d:IntCert)(i:Fin 5):ℝ:=2*(d.f i:ℝ)/(d.scale:ℝ)
theorem meta_pos (d:IntCert)(Hm:checkMeta d=true):0<(d.scale:ℝ):=by
  exact_mod_cast (of_decide_eq_true Hm).1
theorem meta_half (d:IntCert)(Hm:checkMeta d=true):
    ((d.scale/2:ℤ):ℝ)=(d.scale:ℝ)/2:=by
  have E:d.scale % 2=0:=(of_decide_eq_true Hm).2.1
  have H:=Int.ediv_add_emod d.scale 2
  rw [E,add_zero] at H
  rw [mul_comm] at H
  have H':((d.scale/2:ℤ):ℝ)*2=(d.scale:ℝ):=by exact_mod_cast H
  linarith
theorem cert_top (d:IntCert)(Hm:checkMeta d=true):
    2*(d.top:ℝ)/(d.scale:ℝ)=
      max (exDot (certVector d) (exceptionWeights (1/81)))
        (exDot (certVector d) (exceptionWeights (2/153))) := by
  have Hp:=meta_pos d Hm
  have H:= (of_decide_eq_true Hm).2.2.2.2
  have H':(d.top:ℝ)*1377=max
       (136*(d.f 0:ℝ)+1224*(d.f 2:ℝ)+17*(d.f 4:ℝ))
       (108*(d.f 1:ℝ)+1035*(d.f 2:ℝ)+216*(d.f 3:ℝ)+18*(d.f 4:ℝ)):=by
    exact_mod_cast H
  have E (t:ℝ):exDot (certVector d) (exceptionWeights t)
      = 2/(d.scale:ℝ)*exDot (fun i=>(d.f i:ℝ)) (exceptionWeights t):=by
    unfold exDot certVector
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [E,E,←mul_max_of_nonneg _ _ (by positivity : 0≤2/(d.scale:ℝ))]
  have L:exDot (fun i=>(d.f i:ℝ)) (exceptionWeights (1/81))=
       (136*(d.f 0:ℝ)+1224*(d.f 2:ℝ)+17*(d.f 4:ℝ))/1377:=by
    norm_num [exDot,exceptionWeights,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,show (Fin.succ (2:Fin 4):Fin 5)=3 from rfl,show (Fin.succ (Fin.succ (2:Fin 3)):Fin 5)=4 from rfl] <;> ring
  have U:exDot (fun i=>(d.f i:ℝ)) (exceptionWeights (2/153))=
       (108*(d.f 1:ℝ)+1035*(d.f 2:ℝ)+216*(d.f 3:ℝ)+18*(d.f 4:ℝ))/1377:=by
    norm_num [exDot,exceptionWeights,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,show (Fin.succ (2:Fin 4):Fin 5)=3 from rfl,show (Fin.succ (Fin.succ (2:Fin 3)):Fin 5)=4 from rfl] <;> ring
  rw [L,U,max_div_div_right (by norm_num:0≤(1377:ℝ)),←H']
  field_simp
theorem cert_dot_bound (d:IntCert)(Hg:checkGrid d=true)(Hm:checkMeta d=true)
    (q:Law (Ground 3 12))(hq:IsPI q (fun _=>1/3)):
    exDot (certVector d) (fun i=>gridProb q (exGrid i)) ≤
      max (exDot (certVector d) (exceptionWeights (1/81)))
          (exDot (certVector d) (exceptionWeights (2/153)))+
          (2*(29744/7)*(threeOpt 12-expect q coverage)-exOff (gridProb q)):=by
  have E:=exScore_gap d Hg Hm q hq
  rw [score_decomp,meta_half d Hm] at E
  have Hp:=meta_pos d Hm
  have H:=mul_le_mul_of_nonneg_left E (show 0≤2/(d.scale:ℝ) by positivity)
  have D:exDot (certVector d) (fun i=>gridProb q (exGrid i))=
      2/(d.scale:ℝ)*∑i,gridProb q (exGrid i)*(d.f i:ℝ):=by
    unfold exDot certVector
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have A:2/(d.scale:ℝ)*((d.scale:ℝ)/2*exOff (gridProb q)+
        ∑i,gridProb q (exGrid i)*(d.f i:ℝ))=
        exOff (gridProb q)+2/(d.scale:ℝ)*(∑i,gridProb q (exGrid i)*(d.f i:ℝ)):=by
    field_simp [Hp.ne'] <;> ring
  have B:2/(d.scale:ℝ)*((d.top:ℝ)+(d.scale:ℝ)*(29744/7)*(threeOpt 12-expect q coverage))=
       2*(d.top:ℝ)/(d.scale:ℝ)+2*(29744/7)*(threeOpt 12-expect q coverage):=by
    field_simp [Hp.ne'] <;> ring
  rw [A,B] at H
  rw [D,←cert_top d Hm]
  linarith only [H]
theorem dot_affine (f:Fin 5→ℝ)(t:ℝ):
    exDot f (exceptionWeights t)=exDot f exA+exDot f exB*t:=by
  unfold exDot
  simp_rw [exWeights_affine,mul_add,sum_add_distrib,←mul_assoc,←sum_mul]
theorem cert_single_eq (d:IntCert)(u:Fin 32)(Hm:checkMeta d=true)
    (H:checkSingle d u=true):
    certVector d=(fun i=>segmentSign (mask u i)):=by
  funext i
  have E:2*(d.f i:ℝ)=(d.scale:ℝ)*(intSign u i:ℝ):=by
    exact_mod_cast checkSingle_sound d u H i
  unfold certVector
  rw [E,mul_div_cancel_left₀ _ (meta_pos d Hm).ne']
  unfold intSign segmentSign
  split_ifs <;> norm_num
theorem intSlope_eq (u:Fin 32):
    (intSlope u:ℝ)=segmentSlope exB (mask u):=by
  have H (i:Fin 5):(intSign u i:ℝ)=segmentSign (mask u i):=by
    unfold intSign segmentSign;split_ifs <;> norm_num
  unfold intSlope segmentSlope
  push_cast
  simp only [H]
  norm_num [exB,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,show (Fin.succ (2:Fin 4):Fin 5)=3 from rfl,show (Fin.succ (Fin.succ (2:Fin 3)):Fin 5)=4 from rfl] <;> ring
theorem cert_pair_eq (d:IntCert)(u v:Fin 32)(Hm:checkMeta d=true)
    (hu:0<segmentSlope exB (mask u))(hv:segmentSlope exB (mask v)<0)
    (H:checkPair d u v=true):
    certVector d=(fun i=>((-segmentSlope exB (mask v))*segmentSign (mask u i)+
      segmentSlope exB (mask u)*segmentSign (mask v i))/
        (segmentSlope exB (mask u)-segmentSlope exB (mask v))):=by
  funext i
  have E:2*(d.f i:ℝ)*((intSlope u:ℝ)-(intSlope v:ℝ))=
      (d.scale:ℝ)*(-(intSlope v:ℝ)*(intSign u i:ℝ)+(intSlope u:ℝ)*(intSign v i:ℝ)):=by
    exact_mod_cast checkPair_sound d u v H i
  have F (w:Fin 32):(intSign w i:ℝ)=segmentSign (mask w i):=by
    unfold intSign segmentSign;split_ifs <;> norm_num
  rw [intSlope_eq,intSlope_eq,F,F] at E
  unfold certVector
  field_simp [(meta_pos d Hm).ne',ne_of_gt (sub_pos.mpr (lt_trans hv hu))]
  nlinarith only [E]
theorem height_eq (r:Fin 5→ℝ)(σ:Fin 5→Bool):
    segmentHeight r exA σ=exDot (fun i=>segmentSign (σ i)) r-
      exDot (fun i=>segmentSign (σ i)) exA:=by
  simp [segmentHeight,exDot,mul_sub,sum_sub_distrib]
theorem slope_eq (σ:Fin 5→Bool):
    segmentSlope exB σ=exDot (fun i=>segmentSign (σ i)) exB:=rfl

structure CertSystem where
  certs : Fin 243→IntCert
  certs_grid : ∀ i,checkGrid (certs i)=true
  certs_meta : ∀ i,checkMeta (certs i)=true
  singleIndex : Fin 32→Fin 243
  pairIndex : Fin 32→Fin 32→Fin 243
  single_ok : ∀u,checkSingle (certs (singleIndex u)) u=true
  pair_ok : ∀u v,0 < intSlope u→intSlope v < 0→checkPair (certs (pairIndex u v)) u v=true

theorem single_bound (S:CertSystem)(q:Law (Ground 3 12))(hq:IsPI q (fun _=>1/3))(σ:Fin 5→Bool):
    segmentHeight (fun i=>gridProb q (exGrid i)) exA σ ≤
       max (segmentSlope exB σ*(1/81)) (segmentSlope exB σ*(2/153))+
       (2*(29744/7)*(threeOpt 12-expect q coverage)-exOff (gridProb q)):=by
  obtain ⟨u,rfl⟩:=mask_surj σ
  let d:=S.certs (S.singleIndex u)
  have H:=cert_dot_bound d (S.certs_grid _) (S.certs_meta _) q hq
  rw [cert_single_eq d u (S.certs_meta _) (S.single_ok u),dot_affine,dot_affine] at H
  rw [height_eq,slope_eq]
  rw [max_add_add_left] at H
  linarith only [H]

theorem pair_bound (S:CertSystem)(q:Law (Ground 3 12))(hq:IsPI q (fun _=>1/3))(σ τ:Fin 5→Bool)
    (Hσ:0<segmentSlope exB σ)(Hτ:segmentSlope exB τ<0):
    (-segmentSlope exB τ)*(segmentHeight (fun i=>gridProb q (exGrid i)) exA σ -
      (2*(29744/7)*(threeOpt 12-expect q coverage)-exOff (gridProb q)))+
    segmentSlope exB σ*(segmentHeight (fun i=>gridProb q (exGrid i)) exA τ -
      (2*(29744/7)*(threeOpt 12-expect q coverage)-exOff (gridProb q)))≤0:=by
  obtain ⟨u,rfl⟩:=mask_surj σ
  obtain ⟨v,rfl⟩:=mask_surj τ
  let d:=S.certs (S.pairIndex u v)
  have Hu:0 < intSlope u:=by
    have E:0<(intSlope u:ℝ):=by rw [intSlope_eq]; exact Hσ
    exact_mod_cast E
  have Hv:intSlope v < 0:=by
    have E:(intSlope v:ℝ)<0:=by rw [intSlope_eq]; exact Hτ
    exact_mod_cast E
  have H:=cert_dot_bound d (S.certs_grid _) (S.certs_meta _) q hq
  rw [cert_pair_eq d u v (S.certs_meta _) Hσ Hτ (S.pair_ok u v Hu Hv),dot_affine,dot_affine] at H
  let s:=segmentSlope exB (mask u)
  let t:=segmentSlope exB (mask v)
  have HP:0<s-t:=sub_pos.mpr (lt_trans Hτ Hσ)
  have F (r:Fin 5→ℝ):exDot (fun i=>(-t*segmentSign (mask u i)+s*segmentSign (mask v i))/(s-t)) r=
      (-t*exDot (fun i=>segmentSign (mask u i)) r+s*exDot (fun i=>segmentSign (mask v i)) r)/(s-t):=by
    unfold exDot
    rw [mul_sum,mul_sum,←sum_add_distrib]
    simp_rw [div_mul_eq_mul_div]
    rw [←sum_div]
    congr 1
    apply sum_congr rfl
    intro i _
    ring
  let f:Fin 5→ℝ:=fun i=>(-t*segmentSign (mask u i)+s*segmentSign (mask v i))/(s-t)
  have H':exDot f (fun i=>gridProb q (exGrid i))≤
      max (exDot f exA+exDot f exB*(1/81)) (exDot f exA+exDot f exB*(2/153))+
      (2*(29744/7)*(threeOpt 12-expect q coverage)-exOff (gridProb q)):=H
  dsimp only [f] at H'
  simp only [F] at H'
  have Z:((-t*exDot (fun i=>segmentSign (mask u i)) exB+s*exDot (fun i=>segmentSign (mask v i)) exB)/(s-t))=0:=by
    change (-t*s+s*t)/(s-t)=0
    rw [show -t*s+s*t=0 by ring,zero_div]
  simp only [Z,zero_mul,add_zero,max_self] at H'
  have R:=(div_le_iff₀ HP).mp H'
  rw [add_mul,div_mul_cancel₀ _ HP.ne'] at R
  rw [height_eq,height_eq]
  change -t*(exDot (fun i=>segmentSign (mask u i)) (fun i=>gridProb q (exGrid i))-
      exDot (fun i=>segmentSign (mask u i)) exA-
      (2*(29744/7)*(threeOpt 12-expect q coverage)-exOff (gridProb q)))+
    s*(exDot (fun i=>segmentSign (mask v i)) (fun i=>gridProb q (exGrid i))-
      exDot (fun i=>segmentSign (mask v i)) exA-
      (2*(29744/7)*(threeOpt 12-expect q coverage)-exOff (gridProb q)))≤0
  nlinarith only [R]

theorem exceptional_upper_generic (S:CertSystem)(q:Law (Ground 3 12))(hq:IsPI q (fun _=>1/3)):
    ∃q':Law (Ground 3 12),IsPI q' (fun _=>1/3)∧expect q' coverage=threeOpt 12∧
      tvDistance (gridProb q) (gridProb q')≤(29744/7)*(threeOpt 12-expect q coverage):=by
  let D:=2*(29744/7)*(threeOpt 12-expect q coverage)-exOff (gridProb q)
  let r:=fun i=>gridProb q (exGrid i)
  have A:∀σ:Fin 5→Bool,segmentSlope exB σ=0→segmentHeight r exA σ≤D:=by
    intro σ h
    have H:=single_bound S q hq σ
    rw [h,zero_mul,zero_mul,max_self,zero_add] at H
    exact H
  have B:∀σ:Fin 5→Bool,0<segmentSlope exB σ→segmentHeight r exA σ-D≤segmentSlope exB σ*(2/153):=by
    intro σ h
    have H:=single_bound S q hq σ
    rw [max_eq_right (mul_le_mul_of_nonneg_left (by norm_num) h.le)] at H
    dsimp [r,D]
    linarith only [H]
  have C:∀σ:Fin 5→Bool,segmentSlope exB σ<0→segmentHeight r exA σ-D≤segmentSlope exB σ*(1/81):=by
    intro σ h
    have H:=single_bound S q hq σ
    rw [max_eq_left (mul_le_mul_of_nonpos_left (by norm_num) h.le)] at H
    dsimp [r,D]
    linarith only [H]
  obtain ⟨t,ht,ht',T⟩:=segment_abs_bound (1/81) (2/153) D r exA exB (by norm_num) A B C (pair_bound S q hq)
  obtain ⟨q',h',E,F⟩:=every_exception_mass_attained t ht ht'
  refine ⟨q',h',E,?_⟩
  rw [exLaw_eq q' t F]
  have V:=ex_tv (gridProb q) (gridProb_nonneg q hq) t
  simp_rw [←exWeights_affine] at T
  dsimp [r,D] at T
  linarith only [V,T]
#print axioms exceptional_upper_generic
end
end MathProofs.CorrelationGapBlockGridReduction.Small12
