import MathProofs.CorrelationGapBlockEndpointNextPropertyFinite002
import MathProofs.CorrelationGapBlockEndpointSigned
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite002
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def fullTypes:Fin 10→Triple:=![(0, 0, 0),(0, 0, 1),(0, 0, 2),(0, 1, 1),(0, 1, 2),(0, 2, 2),(1, 1, 1),(1, 1, 2),(1, 2, 2),(2, 2, 2)]
def fullGrid (i:Fin 10):SortedGrid 2:=tripleToGrid (fullTypes i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
theorem fullGrid_surj (x:SortedGrid 2):∃i:Fin 10,x=fullGrid i:=by
  have B:=toTriple_le x
  have S:=toTriple_sorted x
  generalize E:toTriple x=t at B S
  rcases t with ⟨i,j,k⟩
  rcases B with ⟨hi,hj,hk⟩
  rcases S with ⟨hij,hjk⟩
  interval_cases i <;> interval_cases j <;> interval_cases k <;> norm_num at hij hjk
  all_goals first
    | exact ⟨0,toTriple_injective 2 (by rw [E];rfl)⟩
    | exact ⟨1,toTriple_injective 2 (by rw [E];rfl)⟩
    | exact ⟨2,toTriple_injective 2 (by rw [E];rfl)⟩
    | exact ⟨3,toTriple_injective 2 (by rw [E];rfl)⟩
    | exact ⟨4,toTriple_injective 2 (by rw [E];rfl)⟩
    | exact ⟨5,toTriple_injective 2 (by rw [E];rfl)⟩
    | exact ⟨6,toTriple_injective 2 (by rw [E];rfl)⟩
    | exact ⟨7,toTriple_injective 2 (by rw [E];rfl)⟩
    | exact ⟨8,toTriple_injective 2 (by rw [E];rfl)⟩
    | exact ⟨9,toTriple_injective 2 (by rw [E];rfl)⟩
def fullFeatures:Fin 10→Fin 4→ℤ:=![![1,0,0,0],![1,1,1,0],![1,2,4,0],![1,2,2,1],![1,3,5,2],![1,4,8,4],![1,3,3,3],![1,4,6,5],![1,5,9,8],![1,6,12,12]]
def fullNums:Fin 10→Fin 4→ℤ:=![![-18,72,-24,6],![0,36,0,0],![36,0,0,0],![6,12,20,-2],![30,-12,16,2],![42,-24,8,10],![0,0,36,0],![12,-12,28,8],![12,-12,16,20],![0,0,0,36]]
def fullCosts:Fin 10→ℤ:=![6,0,0,1,8,22,0,5,8,0]
def fullPFeature (i:Fin 10):Fin 4→ZP:=fun j=>const (fullFeatures i j)
theorem full_feature_eval (i:Fin 10)(j:Fin 4):gridFeature (fullGrid i) j=(fullFeatures i j:ℝ):=by
  fin_cases i <;> fin_cases j <;> norm_num [fullGrid,fullTypes,fullFeatures,gridFeature,toTriple_tripleToGrid,tripleS,tripleD,tripleC,
    Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem full_cost_eval (i:Fin 10):gridResidual coeff (fullGrid i)=(fullCosts i:ℝ):=by
  fin_cases i <;> norm_num [fullGrid,fullTypes,fullCosts,gridResidual,coeff,integerCoeff,Coeff.R,poly,toTriple_tripleToGrid]
theorem full_coord_eval (i:Fin 10)(j:Fin 4):gridCoordinate c (fullGrid i) j=(fullNums i j:ℝ)/36:=by
  have H:=gridNumerator_eq c det_pos.ne' (fullGrid i) j
  have E:(fun k=>evaluate (fullPFeature i k) 0)=gridFeature (fullGrid i):=by
    funext k
    rw [full_feature_eval,fullPFeature,eval_const]
  have F:gridNumerator c (fullGrid i) j=fullNums i j:=by
    rw [gridNumerator,←matrix_eq,←E,←eval_pCramer,evaluate_zero]
    fin_cases i <;> fin_cases j <;> exact_mod_cast (show eval0 (pCramer AP (fullPFeature _) _) = fullNums _ _ from by decide)
  rw [F,det_eq] at H
  linarith
def fullRewardI:Fin 16→Fin 10→ℤ:=![![0,0,0,0,0,0,0,0,0,0],![-540,0,0,180,900,1260,0,360,360,0],![2160,0,0,360,-360,-720,0,-360,-360,0],![1620,0,0,540,540,540,0,0,0,0],![-720,0,0,600,480,240,0,840,480,0],![-1260,0,0,780,1380,1500,0,1200,840,0],![1440,0,0,960,120,-480,0,480,120,0],![900,0,0,1140,1020,780,0,840,480,0],![180,0,0,-60,60,300,0,240,600,0],![-360,0,0,120,960,1560,0,600,960,0],![2340,0,0,300,-300,-420,0,-120,240,0],![1800,0,0,480,600,840,0,240,600,0],![-540,0,0,540,540,540,0,1080,1080,0],![-1080,0,0,720,1440,1800,0,1440,1440,0],![1620,0,0,900,180,-180,0,720,720,0],![1080,0,0,1080,1080,1080,0,1080,1080,0]]
def fullLoI:Fin 5→ℤ:=![0,576,1440,2880,4320]
def fullHiI:Fin 5→ℤ:=![576,1440,2880,4320,5760]
def fullSlopeI:Fin 5→ℤ:=![1140,315,75,90,0]
def fullInterceptI:Fin 5→ℤ:=![0,440,760,720,1080]
def fullDualSlopeI:Fin 5→Fin 16→ℤ:=![![0,180,360,540,600,780,960,1140,75,120,390,480,540,720,900,1080],![0,180,360,540,600,105,360,315,75,120,390,480,540,120,375,330],![0,180,360,315,0,105,0,75,75,120,0,330,90,120,75,90],![0,180,0,75,0,105,0,75,75,120,0,90,90,120,75,90],![0,180,0,75,0,105,0,0,75,120,0,90,90,120,75,0]]
def fullDualI:Fin 5→Fin 16→Fin 4→ℤ:=![![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![-810,1215,-405,-135],![-720,1080,-360,-120],![-990,1485,-495,-165],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![-720,1080,-360,-120],![-630,945,-315,-105],![-900,1350,-450,-150]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![-270,405,-135,-45],![-720,1080,-360,-120],![-810,1215,-405,-135],![1440,0,-360,240],![450,765,-495,75],![0,0,0,0],![0,0,0,0],![2340,-1350,90,480],![-180,270,-90,-30],![-540,810,-270,-90],![-720,1080,-360,-120],![1170,45,-315,195],![540,630,-450,90]],![![0,0,0,0],![0,0,0,0],![2160,-1080,0,360],![1170,-315,-135,195],![-720,1080,-360,-120],![-810,1215,-405,-135],![1440,0,-360,240],![450,765,-495,75],![0,0,0,0],![0,0,0,0],![2340,-1350,90,480],![1260,-450,-90,210],![-540,810,-270,-90],![-720,1080,-360,-120],![1170,45,-315,195],![540,630,-450,90]],![![0,0,0,0],![0,0,0,0],![2160,-1080,0,360],![1170,-315,-135,195],![-720,1080,-360,-120],![-810,1215,-405,-135],![1440,0,-360,240],![900,270,-90,-120],![0,0,0,0],![0,0,0,0],![2340,-1350,90,480],![1260,-450,-90,210],![-540,810,-270,-90],![-720,1080,-360,-120],![1170,45,-315,195],![1080,0,0,0]]]
def fullPAI:Fin 5→Fin 10→ℤ:=![![0,480,240,0,0,0,320,0,0,40],![0,288,144,576,0,0,0,0,0,72],![120,0,180,720,0,0,0,0,0,60],![160,0,90,640,140,0,0,0,20,30],![200,0,0,560,280,0,0,0,40,0]]
def fullPBI:Fin 5→Fin 10→ℤ:=![![0,288,144,576,0,0,0,0,0,72],![120,0,180,720,0,0,0,0,0,60],![160,0,80,640,160,0,0,0,0,40],![200,0,0,560,280,0,0,0,40,0],![180,0,0,720,0,180,0,0,0,0]]
def fullWitnessMask:Fin 5→Fin 16:=![7,7,7,15,15]
def fullMomentI:Fin 4→ℤ:=![1080,2160,2880,1440]
def fullReward (u:Fin 16)(i:Fin 10):ℚ:=(fullRewardI u i:ℚ)/1080
def fullLo (s:Fin 5):ℚ:=(fullLoI s:ℚ)/1080
def fullHi (s:Fin 5):ℚ:=(fullHiI s:ℚ)/1080
def fullSlope (s:Fin 5):ℚ:=(fullSlopeI s:ℚ)/1080
def fullIntercept (s:Fin 5):ℚ:=(fullInterceptI s:ℚ)/1080
def fullDualSlope (s:Fin 5)(u:Fin 16):ℚ:=(fullDualSlopeI s u:ℚ)/1080
def fullDual (s:Fin 5)(u:Fin 16)(j:Fin 4):ℚ:=(fullDualI s u j:ℚ)/1080
def fullPA (s:Fin 5)(i:Fin 10):ℚ:=(fullPAI s i:ℚ)/1080
def fullPB (s:Fin 5)(i:Fin 10):ℚ:=(fullPBI s i:ℚ)/1080
def fullMoment (j:Fin 4):ℚ:=(fullMomentI j:ℚ)/1080

theorem full_dual_int:∀seg:Fin 5,∀u:Fin 16,∀i:Fin 10,
    fullRewardI u i≤fullDualSlopeI seg u*fullCosts i+∑j,fullDualI seg u j*fullFeatures i j:=by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  decide
theorem full_endpoint_int:∀seg:Fin 5,∀u:Fin 16,
    fullDualSlopeI seg u*fullLoI seg+∑j,fullDualI seg u j*fullMomentI j≤fullSlopeI seg*fullLoI seg+1080*fullInterceptI seg ∧
    fullDualSlopeI seg u*fullHiI seg+∑j,fullDualI seg u j*fullMomentI j≤fullSlopeI seg*fullHiI seg+1080*fullInterceptI seg:=by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  decide
theorem full_witness_int:∀seg:Fin 5,
    (∀i,0≤fullPAI seg i∧0≤fullPBI seg i)∧
    (∀j, ∑i,fullPAI seg i*fullFeatures i j=fullMomentI j ∧
         ∑i,fullPBI seg i*fullFeatures i j=fullMomentI j)∧
    (∑i,fullPAI seg i*fullCosts i)=fullLoI seg ∧
    (∑i,fullPBI seg i*fullCosts i)=fullHiI seg ∧
    (∑i,fullPAI seg i*fullRewardI (fullWitnessMask seg) i)=fullSlopeI seg*fullLoI seg+1080*fullInterceptI seg ∧
    (∑i,fullPBI seg i*fullRewardI (fullWitnessMask seg) i)=fullSlopeI seg*fullHiI seg+1080*fullInterceptI seg:=by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  decide
theorem full_scale_sum {n:ℕ}(a b:Fin n→ℤ):
    ∑i,(a i:ℚ)/1080*(b i:ℚ)=((∑i,a i*b i:ℤ):ℚ)/1080:=by
  push_cast
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  ring
theorem full_scale_sum2 {n:ℕ}(a b:Fin n→ℤ):
    ∑i,(a i:ℚ)/1080*((b i:ℚ)/1080)=((∑i,a i*b i:ℤ):ℚ)/(1080*1080):=by
  push_cast
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  ring
theorem full_dual_checked (seg:Fin 5)(u:Fin 16)(i:Fin 10):
    fullReward u i≤fullDualSlope seg u*(fullCosts i:ℚ)+∑j,fullDual seg u j*(fullFeatures i j:ℚ):=by
  have E:(fullRewardI u i:ℚ)≤(fullDualSlopeI seg u:ℚ)*(fullCosts i:ℚ)+((∑j,fullDualI seg u j*fullFeatures i j:ℤ):ℚ):=by
    exact_mod_cast full_dual_int seg u i
  unfold fullReward fullDualSlope fullDual
  rw [full_scale_sum]
  linarith only [E]
theorem full_endpoint_checked (seg:Fin 5)(u:Fin 16):
    fullDualSlope seg u*fullLo seg+∑j,fullDual seg u j*fullMoment j≤fullSlope seg*fullLo seg+fullIntercept seg ∧
    fullDualSlope seg u*fullHi seg+∑j,fullDual seg u j*fullMoment j≤fullSlope seg*fullHi seg+fullIntercept seg:=by
  have A:(fullDualSlopeI seg u:ℚ)*(fullLoI seg:ℚ)+((∑j,fullDualI seg u j*fullMomentI j:ℤ):ℚ)≤
    (fullSlopeI seg:ℚ)*(fullLoI seg:ℚ)+1080*(fullInterceptI seg:ℚ):=by exact_mod_cast (full_endpoint_int seg u).1
  have B:(fullDualSlopeI seg u:ℚ)*(fullHiI seg:ℚ)+((∑j,fullDualI seg u j*fullMomentI j:ℤ):ℚ)≤
    (fullSlopeI seg:ℚ)*(fullHiI seg:ℚ)+1080*(fullInterceptI seg:ℚ):=by exact_mod_cast (full_endpoint_int seg u).2
  unfold fullDualSlope fullLo fullHi fullDual fullMoment fullSlope fullIntercept
  rw [full_scale_sum2]
  constructor <;> nlinarith only [A,B]
theorem full_witness_checked (seg:Fin 5):
    (∀i,0≤fullPA seg i∧0≤fullPB seg i)∧
    (∀j, ∑i,fullPA seg i*(fullFeatures i j:ℚ)=fullMoment j ∧
         ∑i,fullPB seg i*(fullFeatures i j:ℚ)=fullMoment j)∧
    (∑i,fullPA seg i*(fullCosts i:ℚ))=fullLo seg ∧
    (∑i,fullPB seg i*(fullCosts i:ℚ))=fullHi seg ∧
    (∑i,fullPA seg i*fullReward (fullWitnessMask seg) i)=fullSlope seg*fullLo seg+fullIntercept seg ∧
    (∑i,fullPB seg i*fullReward (fullWitnessMask seg) i)=fullSlope seg*fullHi seg+fullIntercept seg:=by
  obtain ⟨A,B,C,D,E,F⟩:=full_witness_int seg
  unfold fullPA fullPB fullMoment fullLo fullHi fullSlope fullIntercept fullReward
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i
    exact ⟨div_nonneg (by exact_mod_cast (A i).1) (by norm_num),div_nonneg (by exact_mod_cast (A i).2) (by norm_num)⟩
  · intro j
    rw [full_scale_sum,full_scale_sum,(B j).1,(B j).2]
    exact ⟨rfl,rfl⟩
  · rw [full_scale_sum,C]
  · rw [full_scale_sum,D]
  · rw [full_scale_sum2,E]
    push_cast
    ring
  · rw [full_scale_sum2,F]
    push_cast
    ring
def fullContact (i:Fin 10):Bool:=decide (i.val=1∨i.val=2∨i.val=6∨i.val=9)
theorem full_contact_iff (i:Fin 10):fullContact i=true↔∃j,fullGrid i=c j:=by
  constructor
  · intro H
    fin_cases i <;> norm_num [fullContact] at H
    · exact ⟨1,toTriple_injective 2 (by rw [c_triple];rfl)⟩
    · exact ⟨0,toTriple_injective 2 (by rw [c_triple];rfl)⟩
    · exact ⟨2,toTriple_injective 2 (by rw [c_triple];rfl)⟩
    · exact ⟨3,toTriple_injective 2 (by rw [c_triple];rfl)⟩
  · rintro ⟨j,E⟩
    have H:=congrArg toTriple E
    rw [c_triple] at H
    change fullTypes i=rootsAt j at H
    fin_cases i <;> fin_cases j <;> norm_num [fullContact,fullTypes,rootsAt] at *
def fullSign:Fin 16→Fin 4→Bool:=![![false,false,false,false],![true,false,false,false],![false,true,false,false],![true,true,false,false],![false,false,true,false],![true,false,true,false],![false,true,true,false],![true,true,true,false],![false,false,false,true],![true,false,false,true],![false,true,false,true],![true,true,false,true],![false,false,true,true],![true,false,true,true],![false,true,true,true],![true,true,true,true]]
theorem full_sign_eq (u:Fin 16):maskSign u=fullSign u:=by
  funext i;fin_cases u <;> fin_cases i <;> decide
def fullSignI (u:Fin 16)(j:Fin 4):ℤ:=if maskSign u j then 1 else -1
theorem full_reward_int (u:Fin 16)(i:Fin 10):
    72*fullRewardI u i=if fullContact i then 0 else
        1080*(36+∑j,fullSignI u j*fullNums i j):=by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  fin_cases u <;> fin_cases i <;> decide
theorem full_reward_formula (u:Fin 16)(i:Fin 10):fullReward u i=
    if fullContact i then 0 else
      (1+∑j,(if maskSign u j then (1:ℚ) else -1)*(fullNums i j:ℚ)/36)/2:=by
  have H:=full_reward_int u i
  unfold fullReward
  by_cases C:fullContact i=true
  · rw [if_pos C] at H ⊢
    have H':fullRewardI u i=0:=by linarith
    simp [H']
  · rw [if_neg C] at H ⊢
    have E:(72:ℚ)*(fullRewardI u i:ℚ)=1080*(36+((∑j,fullSignI u j*fullNums i j:ℤ):ℚ)):=by exact_mod_cast H
    push_cast at E
    have S:∑j,(if maskSign u j then (1:ℚ) else -1)*(fullNums i j:ℚ)/36=
       (∑j,(fullSignI u j:ℚ)*(fullNums i j:ℚ))/36:=by
      rw [sum_div]
      apply sum_congr rfl
      intro j _
      unfold fullSignI
      cases maskSign u j <;> norm_num
    rw [S]
    linarith only [E]
theorem full_reward_eval (u:Fin 16)(i:Fin 10):
    signedReward c (gridCoordinate c) (fun j=>signReal (maskSign u j)) (fullGrid i)=(fullReward u i:ℝ):=by
  rw [signedReward,full_reward_formula]
  by_cases H:fullContact i=true
  · rw [if_pos ((full_contact_iff i).mp H),if_pos H]
    norm_num
  · rw [if_neg (fun E=>H ((full_contact_iff i).mpr E)),if_neg H]
    push_cast
    simp_rw [full_coord_eval]
    congr 2
    apply sum_congr rfl
    intro j _
    unfold signReal
    cases maskSign u j <;> norm_num <;> ring

theorem full_point_dual (seg:Fin 5)(u:Fin 16)(x:SortedGrid 2):
    signedReward c (gridCoordinate c) (fun j=>signReal (maskSign u j)) x≤
    (fullDualSlope seg u:ℝ)*gridResidual coeff x+∑j,(fullDual seg u j:ℝ)*gridFeature x j:=by
  obtain ⟨i,rfl⟩:=fullGrid_surj x
  rw [full_reward_eval,full_cost_eval]
  simp_rw [full_feature_eval]
  exact_mod_cast full_dual_checked seg u i

theorem full_upper (seg:Fin 5)(q:Law (Ground 3 2))(hq:IsPI q (fun _=>1/3))
    (G:ℝ)(hG:coeff.e*(2:ℝ)^3*(threeOpt 2-expect q coverage)=G)
    (lo:(fullLo seg:ℝ)≤G)(hi:G≤(fullHi seg:ℝ)):
    tvDistance (gridProb q) (basisMass c w)≤(fullSlope seg:ℝ)*G+fullIntercept seg:=by
  let p:=gridProb q
  have P:∀x,0≤p x:=gridProb_nonneg q hq
  have A:∀i,gridCoordinate c (c i)=basisCoord i:=gridCoordinate_basis c det_pos.ne'
  have M:∀i,w i=∑x,p x*gridCoordinate c x i:=
    (grid_coordinate_moment_relation c det_pos.ne' p w
      (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)).mp
      (gridProb_has_moments (by decide:0<2) q hq)
  obtain ⟨σ,ss,Eq⟩:=(signed_reward_representation c c_inj (gridCoordinate c) p w P A M).2
  classical
  let τ:Fin 4→Bool:=fun i=>decide (σ i=1)
  have S:σ=(fun i=>signReal (τ i)):=by
    funext i
    rcases ss i with h|h <;> simp [τ,signReal,h]
  rw [S] at Eq
  obtain ⟨u,eu⟩:=maskSign_surj τ
  rw [←eu] at Eq
  change tvDistance p (basisMass c w)=∑x,p x*signedReward c (gridCoordinate c) (fun j=>signReal (maskSign u j)) x at Eq
  have Q:=sum_le_sum (fun x (_:x∈(Finset.univ:Finset (SortedGrid 2)))=>
    mul_le_mul_of_nonneg_left (full_point_dual seg u x) (P x))
  rw [←Eq] at Q
  have R:∑x,p x*gridResidual coeff x=G:=by
    have H:=gridCost_gap (by decide:0<2) coeff epos q hq
    rw [←optimum] at H
    have E:∀x:SortedGrid 2,gridResidual coeff x=coeff.e*(2:ℝ)^3*gridCost coeff x:=by
      intro x
      unfold gridResidual gridCost coeff integerCoeff
      norm_num
      <;> ring
    simp_rw [E,show ∀x,p x*(coeff.e*(2:ℝ)^3*gridCost coeff x)=
        (coeff.e*(2:ℝ)^3)*(p x*gridCost coeff x) by intros;ring,←mul_sum]
    rw [H,hG]
  have F:∀j,∑x,p x*gridFeature x j=(fullMoment j:ℝ):=by
    intro j
    have H:=gridProb_has_moments (by decide:0<2) q hq j
    fin_cases j <;> norm_num [fullMoment,fullMomentI,momentVector] at H ⊢ <;> exact H
  have V:∑x,p x*((fullDualSlope seg u:ℝ)*gridResidual coeff x+
      ∑j,(fullDual seg u j:ℝ)*gridFeature x j)=
      (fullDualSlope seg u:ℝ)*G+∑j,(fullDual seg u j:ℝ)*(fullMoment j:ℝ):=by
    simp_rw [mul_add,mul_sum]
    rw [sum_add_distrib,sum_comm (s:=Finset.univ) (t:=Finset.univ)]
    -- factor the two sums separately
    have E₁:∑x,p x*((fullDualSlope seg u:ℝ)*gridResidual coeff x)=(fullDualSlope seg u:ℝ)*G:=by
      rw [←R,mul_sum]
      apply sum_congr rfl
      intro x _
      ring
    have E₂:∑j,∑x,p x*((fullDual seg u j:ℝ)*gridFeature x j)=
      ∑j,(fullDual seg u j:ℝ)*(fullMoment j:ℝ):=by
      apply sum_congr rfl
      intro j _
      rw [←F j,mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    rw [E₁,E₂]
  rw [V] at Q
  have Lo: (fullDualSlope seg u:ℝ)*(fullLo seg:ℝ)+∑j,(fullDual seg u j:ℝ)*(fullMoment j:ℝ)≤
    (fullSlope seg:ℝ)*(fullLo seg:ℝ)+fullIntercept seg:=by exact_mod_cast (full_endpoint_checked seg u).1
  have Hi: (fullDualSlope seg u:ℝ)*(fullHi seg:ℝ)+∑j,(fullDual seg u j:ℝ)*(fullMoment j:ℝ)≤
    (fullSlope seg:ℝ)*(fullHi seg:ℝ)+fullIntercept seg:=by exact_mod_cast (full_endpoint_checked seg u).2
  by_cases E:(fullDualSlope seg u:ℝ)≤fullSlope seg
  · have H:=mul_nonneg (sub_nonneg.mpr E) (sub_nonneg.mpr lo)
    nlinarith only [Q,Lo,H]
  · have H:=mul_nonneg (sub_nonneg.mpr (le_of_not_ge E)) (sub_nonneg.mpr hi)
    nlinarith only [Q,Hi,H]

def profileWeights (seg:Fin 5)(t:ℝ)(i:Fin 10):ℝ:=(1-t)*(fullPA seg i:ℝ)+t*(fullPB seg i:ℝ)
def profileMass (seg:Fin 5)(t:ℝ)(x:SortedGrid 2):ℝ:=∑i,profileWeights seg t i*pointMass (fullGrid i) x
theorem profile_weighted_sum (seg:Fin 5)(t:ℝ)(f:SortedGrid 2→ℝ):
    ∑x,profileMass seg t x*f x=∑i,profileWeights seg t i*f (fullGrid i):=by
  unfold profileMass
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [mul_assoc,←mul_sum,pointMass_sum_mul]
theorem profile_sum (seg:Fin 5)(t:ℝ)(f:Fin 10→ℝ):
    ∑i,profileWeights seg t i*f i=(1-t)*(∑i,(fullPA seg i:ℝ)*f i)+t*(∑i,(fullPB seg i:ℝ)*f i):=by
  unfold profileWeights
  simp_rw [add_mul,mul_assoc]
  rw [sum_add_distrib,←mul_sum,←mul_sum]
theorem profile_moments (seg:Fin 5)(t:ℝ):GridMoments (profileMass seg t):=by
  intro j
  rw [profile_weighted_sum]
  simp_rw [full_feature_eval]
  rw [profile_sum]
  have A:∑i,(fullPA seg i:ℝ)*(fullFeatures i j:ℝ)=(fullMoment j:ℝ):=by exact_mod_cast ((full_witness_checked seg).2.1 j).1
  have B:∑i,(fullPB seg i:ℝ)*(fullFeatures i j:ℝ)=(fullMoment j:ℝ):=by exact_mod_cast ((full_witness_checked seg).2.1 j).2
  rw [A,B]
  fin_cases j <;> norm_num [fullMoment,fullMomentI,momentVector] <;> ring
theorem profile_realize (seg:Fin 5)(t:ℝ)(h:0≤t)(h':t≤1):
    ∃q:Law (Ground 3 2),IsPI q (fun _=>1/3)∧gridProb q=profileMass seg t:=by
  have H:∀i,0≤profileWeights seg t i:=by
    intro i
    have A:0≤(fullPA seg i:ℝ):=by exact_mod_cast ((full_witness_checked seg).1 i).1
    have B:0≤(fullPB seg i:ℝ):=by exact_mod_cast ((full_witness_checked seg).1 i).2
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr h') A) (mul_nonneg h B)
  have N:∀x,0≤profileMass seg t x:=by
    intro x;unfold profileMass
    exact sum_nonneg (fun i _=>mul_nonneg (H i) (by unfold pointMass;split_ifs <;> norm_num))
  exact gridMoments_realize (by decide:1<2) _ N (profile_moments seg t)
theorem profile_gap (seg:Fin 5)(t:ℝ)(q:Law (Ground 3 2))(hq:IsPI q (fun _=>1/3))(E:gridProb q=profileMass seg t):
    coeff.e*(2:ℝ)^3*(threeOpt 2-expect q coverage)=(1-t)*fullLo seg+t*fullHi seg:=by
  have H:=gridCost_gap (by decide:0<2) coeff epos q hq
  rw [←optimum,E] at H
  have F:∀x:SortedGrid 2,gridResidual coeff x=coeff.e*(2:ℝ)^3*gridCost coeff x:=by
    intro x
    unfold gridResidual gridCost coeff integerCoeff
    norm_num
    <;> ring
  have J:∑x,profileMass seg t x*gridResidual coeff x=coeff.e*(2:ℝ)^3*(threeOpt 2-expect q coverage):=by
    simp_rw [F,show ∀x,profileMass seg t x*(coeff.e*(2:ℝ)^3*gridCost coeff x)=
        (coeff.e*(2:ℝ)^3)*(profileMass seg t x*gridCost coeff x) by intros;ring,←mul_sum]
    rw [H]
  rw [profile_weighted_sum] at J
  simp_rw [full_cost_eval] at J
  rw [profile_sum] at J
  have A:∑i,(fullPA seg i:ℝ)*(fullCosts i:ℝ)=(fullLo seg:ℝ):=by exact_mod_cast (full_witness_checked seg).2.2.1
  have B:∑i,(fullPB seg i:ℝ)*(fullCosts i:ℝ)=(fullHi seg:ℝ):=by exact_mod_cast (full_witness_checked seg).2.2.2.1
  rw [A,B] at J
  exact J.symm
theorem profile_score (seg:Fin 5)(t:ℝ):
    ∑x,profileMass seg t x*signedReward c (gridCoordinate c) (fun i=>signReal (maskSign (fullWitnessMask seg) i)) x=
    (fullSlope seg:ℝ)*((1-t)*fullLo seg+t*fullHi seg)+fullIntercept seg:=by
  rw [profile_weighted_sum]
  simp_rw [full_reward_eval]
  rw [profile_sum]
  have A:∑i,(fullPA seg i:ℝ)*(fullReward (fullWitnessMask seg) i:ℝ)=
    (fullSlope seg:ℝ)*fullLo seg+fullIntercept seg:=by exact_mod_cast (full_witness_checked seg).2.2.2.2.1
  have B:∑i,(fullPB seg i:ℝ)*(fullReward (fullWitnessMask seg) i:ℝ)=
    (fullSlope seg:ℝ)*fullHi seg+fullIntercept seg:=by exact_mod_cast (full_witness_checked seg).2.2.2.2.2
  rw [A,B]
  ring
theorem full_profile_exact (seg:Fin 5)(G:ℝ)(lo:(fullLo seg:ℝ)≤G)(hi:G≤(fullHi seg:ℝ)):
    ExactDistanceAtGap 2 (G/(coeff.e*(2:ℝ)^3)) ((fullSlope seg:ℝ)*G+fullIntercept seg):=by
  have den:0<((fullHi seg:ℝ)-(fullLo seg:ℝ)):=by fin_cases seg <;> norm_num [fullHi,fullLo,fullHiI,fullLoI]
  let t:ℝ:=(G-fullLo seg)/(fullHi seg-fullLo seg)
  have ht:0≤t:=div_nonneg (sub_nonneg.mpr lo) den.le
  have ht':t≤1:=by unfold t;apply (div_le_iff₀ den).mpr;linarith
  obtain ⟨q,hq,E⟩:=profile_realize seg t ht ht'
  have gap:=profile_gap seg t q hq E
  have g:(1-t)*(fullLo seg:ℝ)+t*(fullHi seg:ℝ)=G:=by
    unfold t
    field_simp [den.ne'] <;> ring
  rw [g] at gap
  have scale:0<coeff.e*(2:ℝ)^3:=by norm_num [coeff,integerCoeff]
  have gap':threeOpt 2-expect q coverage=G/(coeff.e*(2:ℝ)^3):=by
    apply (eq_div_iff scale.ne').mpr
    linarith only [gap]
  have M:∀i,w i=∑x,gridProb q x*gridCoordinate c x i:=
    (grid_coordinate_moment_relation c det_pos.ne' (gridProb q) w
      (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)).mp
      (gridProb_has_moments (by decide:0<2) q hq)
  have S:∀j,signReal (maskSign (fullWitnessMask seg) j)=1∨signReal (maskSign (fullWitnessMask seg) j)= -1:=by
    intro j;cases maskSign (fullWitnessMask seg) j <;> simp [signReal]
  have H:=(signed_reward_representation c c_inj (gridCoordinate c) (gridProb q) w
    (gridProb_nonneg q hq) (gridCoordinate_basis c det_pos.ne') M).1 _ S
  rw [E,profile_score,g,←E] at H
  have U:∀v:Law (Ground 3 2),IsPI v (fun _=>1/3)→threeOpt 2-expect v coverage=G/(coeff.e*(2:ℝ)^3)→
      tvDistance (gridProb v) (basisMass c w)≤(fullSlope seg:ℝ)*G+fullIntercept seg:=by
    intro v hv eq
    exact full_upper seg v hv G (by rw [eq];field_simp [scale.ne']) lo hi
  apply exact_at_gap_from_fixed (basisMass c w) sharpK _ _ sharp_stability.1
  · apply basis_attained_optimal (by decide) coeff epos optimum c w
    · intro i;fin_cases i <;> norm_num [w,weights]
    · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
    · exact panelGrid_zero counts mass.count_le zero
  · exact U
  · exact ⟨q,hq,gap',le_antisymm (U q hq gap') H⟩

/-- The five-segment envelope is exact for every feasible scaled gap. -/
theorem full_profile_all (G:ℝ)(hG:0≤G)(hG':G≤16/3):
    (G≤8/15→ExactDistanceAtGap 2 (G/72) (19/18*G))∧
    (8/15≤G→G≤4/3→ExactDistanceAtGap 2 (G/72) (7/24*G+11/27))∧
    (4/3≤G→G≤8/3→ExactDistanceAtGap 2 (G/72) (5/72*G+19/27))∧
    (8/3≤G→G≤4→ExactDistanceAtGap 2 (G/72) (G/12+2/3))∧
    (4≤G→ExactDistanceAtGap 2 (G/72) 1):=by
  constructor
  · intro h
    have H:=full_profile_exact 0 G (by norm_num [fullLo,fullLoI,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail];exact hG) (by norm_num [fullHi,fullHiI,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail];exact h)
    norm_num [coeff,integerCoeff,fullSlope,fullIntercept,fullSlopeI,fullInterceptI,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] at H
    exact H
  constructor
  · intro h h'
    have H:=full_profile_exact 1 G (by norm_num [fullLo,fullLoI,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail];exact h) (by norm_num [fullHi,fullHiI,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail];exact h')
    norm_num [coeff,integerCoeff,fullSlope,fullIntercept,fullSlopeI,fullInterceptI,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] at H
    exact H
  constructor
  · intro h h'
    have H:=full_profile_exact 2 G (by norm_num [fullLo,fullLoI,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail];exact h) (by norm_num [fullHi,fullHiI,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail];exact h')
    norm_num [coeff,integerCoeff,fullSlope,fullIntercept,fullSlopeI,fullInterceptI,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] at H
    exact H
  constructor
  · intro h h'
    have A:(fullLo 3:ℝ)=8/3:=by norm_num [fullLo,show fullLoI 3=2880 by decide]
    have B:(fullHi 3:ℝ)=4:=by norm_num [fullHi,show fullHiI 3=4320 by decide]
    have C:(fullSlope 3:ℝ)=1/12:=by norm_num [fullSlope,show fullSlopeI 3=90 by decide]
    have D:(fullIntercept 3:ℝ)=2/3:=by norm_num [fullIntercept,show fullInterceptI 3=720 by decide]
    have H:=full_profile_exact 3 G (by rw [A];exact h) (by rw [B];exact h')
    rw [C,D] at H
    norm_num [coeff,integerCoeff] at H
    convert H using 1 <;> ring
  · intro h
    have A:(fullLo 4:ℝ)=4:=by norm_num [fullLo,show fullLoI 4=4320 by decide]
    have B:(fullHi 4:ℝ)=16/3:=by norm_num [fullHi,show fullHiI 4=5760 by decide]
    have C:(fullSlope 4:ℝ)=0:=by norm_num [fullSlope,show fullSlopeI 4=0 by decide]
    have D:(fullIntercept 4:ℝ)=1:=by norm_num [fullIntercept,show fullInterceptI 4=1080 by decide]
    have H:=full_profile_exact 4 G (by rw [A];exact h) (by rw [B];exact hG')
    rw [C,D] at H
    norm_num [coeff,integerCoeff] at H
    exact H

theorem full_feasible_gap (q:Law (Ground 3 2))(hq:IsPI q (fun _=>1/3)):
    0≤72*(threeOpt 2-expect q coverage)∧72*(threeOpt 2-expect q coverage)≤16/3:=by
  have H:=gridCost_gap (by decide:0<2) coeff epos q hq
  rw [←optimum] at H
  have E:∀x:SortedGrid 2,gridResidual coeff x=72*gridCost coeff x:=by
    intro x;unfold gridResidual gridCost coeff integerCoeff
    norm_num <;> ring
  have R:∑x,gridProb q x*gridResidual coeff x=72*(threeOpt 2-expect q coverage):=by
    simp_rw [E,show ∀x,gridProb q x*(72*gridCost coeff x)=72*(gridProb q x*gridCost coeff x) by intros;ring,←mul_sum]
    rw [H]
  rw [←R]
  constructor
  · apply sum_nonneg
    intro x _
    obtain ⟨i,rfl⟩:=fullGrid_surj x
    rw [full_cost_eval]
    exact mul_nonneg (gridProb_nonneg q hq _) (by fin_cases i <;> norm_num [fullCosts])
  · have P:∀x:SortedGrid 2,gridResidual coeff x≤6-9*tripleS (toTriple x)+3*tripleD (toTriple x)+7*tripleC (toTriple x):=by
      intro x
      obtain ⟨i,rfl⟩:=fullGrid_surj x
      rw [full_cost_eval]
      fin_cases i <;> norm_num [fullGrid,fullTypes,fullCosts,toTriple_tripleToGrid,tripleS,tripleD,tripleC]
    have Q:=sum_le_sum (fun x (_:x∈(Finset.univ:Finset (SortedGrid 2)))=>
      mul_le_mul_of_nonneg_left (P x) (gridProb_nonneg q hq x))
    have M:=gridProb_moments (by decide:0<2) q hq
    have F:∑x,gridProb q x*(6-9*tripleS (toTriple x)+3*tripleD (toTriple x)+7*tripleC (toTriple x))=
        6-9*(2:ℝ)+3*(8/3)+7*(4/3):=by
      simp_rw [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
      simp_rw [←mul_assoc,mul_comm (gridProb q _)]
      simp_rw [mul_assoc,←mul_sum]
      rw [M.1,M.2.1,M.2.2.1,M.2.2.2]
      norm_num
    rw [F] at Q
    norm_num at Q ⊢
    exact Q

theorem profile_nonconcave_midpoint:
    ExactDistanceAtGap 2 (1/36) (91/108)∧
    ExactDistanceAtGap 2 (1/27) (8/9)∧
    ExactDistanceAtGap 2 (5/108) (17/18)∧
    (1/27:ℝ)=(1/36+5/108)/2∧(8/9:ℝ)<(91/108+17/18)/2:=by
  have A:=(full_profile_all 2 (by norm_num) (by norm_num)).2.2.1 (by norm_num) (by norm_num)
  have B:=(full_profile_all (8/3) (by norm_num) (by norm_num)).2.2.1 (by norm_num) (by norm_num)
  have C:=(full_profile_all (10/3) (by norm_num) (by norm_num)).2.2.2.1 (by norm_num) (by norm_num)
  norm_num at A B C ⊢
  exact ⟨A,B,C⟩

#print axioms full_profile_all
#print axioms full_feasible_gap
#print axioms profile_nonconcave_midpoint
#print axioms full_profile_exact
#print axioms full_upper
#print axioms fullGrid_surj
#print axioms full_coord_eval
#print axioms full_dual_checked
#print axioms full_endpoint_checked
#print axioms full_witness_checked
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite002
