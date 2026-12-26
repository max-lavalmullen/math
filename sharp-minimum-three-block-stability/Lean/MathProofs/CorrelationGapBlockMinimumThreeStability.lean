import MathProofs.CorrelationGapBlockMinimumThreeCertAll
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev pt:=FiniteMinimum3.point
abbrev weight:=FiniteMinimum3.weight

theorem data_bound (p:SortedGrid 3 → ℝ)(pn:∀x,0≤ p x)(mom:GridMoments p)(i:Fin 151):
    (∑x,p x*rewardR pt (fun j=>(maskData i j:ℝ)) x)≤
      9*((∑x,p x*gridProd x)-1/3)+(endData i:ℝ):=by
  have B:=affine_moment_bound p pn mom (rewardR pt (fun j=>(maskData i j:ℝ))) 9 (fun j=>(dualData i j:ℝ))
    (rationalCert_bound pt FiniteMinimum3.point_inj roots (by intro j;simp [pt,FiniteMinimum3.point,roots,toTriple_tripleToGrid])
      (maskData i) 9 (dualData i) (certAll i))
  have D:((∑j,dualData i j*(![1,3,5,3]:Fin 4 → ℚ) j:ℚ):ℝ)≤(endData i:ℝ)-3:=by exact_mod_cast data_moment i
  have J:(∑j,(dualData i j:ℝ)*momentVector 3 j)=((∑j,dualData i j*(![1,3,5,3]:Fin 4 → ℚ) j:ℚ):ℝ):=by
    push_cast
    apply sum_congr rfl
    intro j _
    fin_cases j <;> norm_num [momentVector]
  rw [J] at B
  linarith only [B,D]

def A (p:SortedGrid 3 → ℝ)(i:Fin 32):ℝ:=
  (∑x,p x*rewardR pt (fun j=>(signMask i j:ℝ)) x)-(start i:ℝ)
def B (i:Fin 32):ℝ:=(slope i:ℝ)
def C (p:SortedGrid 3 → ℝ):ℝ:=9*((∑x,p x*gridProd x)-1/3)

theorem endpoint_bound (p:SortedGrid 3 → ℝ)(pn:∀x,0≤ p x)(mom:GridMoments p)(i:Fin 32):
    A p i≤ C p+max 0 (B i/6):=by
  have H:=data_bound p pn mom (endpointIndex i)
  rw [endpoint_mask,endpoint_value] at H
  have E:((max (start i) (start i+slope i/6):ℚ):ℝ)=max (start i:ℝ) ((start i:ℝ)+(slope i:ℝ)/6):=by
    by_cases Q:0≤slope i
    · rw [max_eq_right (by linarith: start i≤ start i+slope i/6),max_eq_right (by exact_mod_cast (show start i≤ start i+slope i/6 by linarith))]
      push_cast;ring
    · have R:slope i≤0:=le_of_not_ge Q
      rw [max_eq_left (by linarith: start i+slope i/6≤ start i),max_eq_left (by exact_mod_cast (show start i+slope i/6≤ start i by linarith))]
  rw [E] at H
  unfold A B C
  by_cases Q:0≤(slope i:ℝ)
  · rw [max_eq_right (by linarith:0≤(slope i:ℝ)/6)]
    rw [max_eq_right (by linarith: (start i:ℝ)≤(start i:ℝ)+(slope i:ℝ)/6)] at H
    linarith
  · have R:(slope i:ℝ)≤0:=le_of_not_ge Q
    rw [max_eq_left (by linarith:(slope i:ℝ)/6≤0)]
    rw [max_eq_left (by linarith:(start i:ℝ)+(slope i:ℝ)/6≤(start i:ℝ))] at H
    linarith

theorem pair_bound (p:SortedGrid 3 → ℝ)(pn:∀x,0≤ p x)(mom:GridMoments p)(i j:Fin 32)
    (P:0 < B i)(N:B j < 0):
    (-B j)*A p i+B i*A p j≤(-B j+B i)*C p:=by
  have Pi:0 < slope i:=by change (0:ℝ)<(slope i:ℝ) at P;exact_mod_cast P
  have Nj:slope j < 0:=by change (slope j:ℝ)<0 at N;exact_mod_cast N
  let den:=B i-B j
  have dp:0 < den:=by dsimp [den];linarith
  let a:=(-B j)/den
  let b:=B i/den
  have ab:a+b=1:=by dsimp [a,b,den];field_simp [show B i-B j≠ 0 by dsimp [den] at dp;linarith] <;> ring
  have H:=data_bound p pn mom (pairIndex i j)
  rw [pair_mask i j Pi Nj,pair_value i j Pi Nj] at H
  have E:(fun k:Fin 5=>(((-slope j*signMask i k+slope i*signMask j k)/(slope i-slope j):ℚ):ℝ))=
      (fun k:Fin 5=>a*(signMask i k:ℝ)+b*(signMask j k:ℝ)):=by
    funext k
    push_cast
    dsimp [a,b,den,B]
    ring
  have F:(((-slope j*start i+slope i*start j)/(slope i-slope j):ℚ):ℝ)=a*(start i:ℝ)+b*(start j:ℝ):=by
    push_cast
    dsimp [a,b,den,B]
    ring
  rw [E,F] at H
  simp_rw [rewardR_mix pt _ _ a b ab,mul_add,sum_add_distrib] at H
  have M:(∑x,p x*(a*rewardR pt (fun k=>(signMask i k:ℝ)) x))=a*(∑x,p x*rewardR pt (fun k=>(signMask i k:ℝ)) x):=by
    rw [mul_sum];apply sum_congr rfl;intro x _;ring
  have Q:(∑x,p x*(b*rewardR pt (fun k=>(signMask j k:ℝ)) x))=b*(∑x,p x*rewardR pt (fun k=>(signMask j k:ℝ)) x):=by
    rw [mul_sum];apply sum_congr rfl;intro x _;ring
  rw [M,Q] at H
  have U:a*A p i+b*A p j≤ C p:=by unfold A C;linarith only [H]
  have V:=mul_le_mul_of_nonneg_right U dp.le
  have da:a*den=-B j:=by dsimp [a];field_simp [dp.ne']
  have db:b*den=B i:=by dsimp [b];field_simp [dp.ne']
  rw [show (a*A p i+b*A p j)*den=(a*den)*A p i+(b*den)*A p j by ring,da,db] at V
  dsimp [den] at V
  linarith only [V]

-- Every signed contact mask occurs among the 32 binary choices.
theorem mask_exists (s:Fin 5 → Bool):
    ∃i:Fin 32,∀j,(signMask i j:ℝ)=signReal (s j):=by
  cases S0:s 0 <;> cases S1:s 1 <;> cases S2:s 2 <;> cases S3:s 3 <;> cases S4:s 4
  · refine ⟨0,?_⟩
    intro j
    fin_cases j
    · change (signMask 0 0:ℝ)=signReal (s 0)
      rw [S0]
      have Q:signMask 0 0=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 0 1:ℝ)=signReal (s 1)
      rw [S1]
      have Q:signMask 0 1=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 0 2:ℝ)=signReal (s 2)
      rw [S2]
      have Q:signMask 0 2=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 0 3:ℝ)=signReal (s 3)
      rw [S3]
      have Q:signMask 0 3=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 0 4:ℝ)=signReal (s 4)
      rw [S4]
      have Q:signMask 0 4=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
  · refine ⟨1,?_⟩
    intro j
    fin_cases j
    · change (signMask 1 0:ℝ)=signReal (s 0)
      rw [S0]
      have Q:signMask 1 0=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 1 1:ℝ)=signReal (s 1)
      rw [S1]
      have Q:signMask 1 1=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 1 2:ℝ)=signReal (s 2)
      rw [S2]
      have Q:signMask 1 2=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 1 3:ℝ)=signReal (s 3)
      rw [S3]
      have Q:signMask 1 3=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 1 4:ℝ)=signReal (s 4)
      rw [S4]
      have Q:signMask 1 4=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
  · refine ⟨2,?_⟩
    intro j
    fin_cases j
    · change (signMask 2 0:ℝ)=signReal (s 0)
      rw [S0]
      have Q:signMask 2 0=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 2 1:ℝ)=signReal (s 1)
      rw [S1]
      have Q:signMask 2 1=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 2 2:ℝ)=signReal (s 2)
      rw [S2]
      have Q:signMask 2 2=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 2 3:ℝ)=signReal (s 3)
      rw [S3]
      have Q:signMask 2 3=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 2 4:ℝ)=signReal (s 4)
      rw [S4]
      have Q:signMask 2 4=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
  · refine ⟨3,?_⟩
    intro j
    fin_cases j
    · change (signMask 3 0:ℝ)=signReal (s 0)
      rw [S0]
      have Q:signMask 3 0=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 3 1:ℝ)=signReal (s 1)
      rw [S1]
      have Q:signMask 3 1=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 3 2:ℝ)=signReal (s 2)
      rw [S2]
      have Q:signMask 3 2=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 3 3:ℝ)=signReal (s 3)
      rw [S3]
      have Q:signMask 3 3=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 3 4:ℝ)=signReal (s 4)
      rw [S4]
      have Q:signMask 3 4=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
  · refine ⟨4,?_⟩
    intro j
    fin_cases j
    · change (signMask 4 0:ℝ)=signReal (s 0)
      rw [S0]
      have Q:signMask 4 0=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 4 1:ℝ)=signReal (s 1)
      rw [S1]
      have Q:signMask 4 1=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 4 2:ℝ)=signReal (s 2)
      rw [S2]
      have Q:signMask 4 2=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 4 3:ℝ)=signReal (s 3)
      rw [S3]
      have Q:signMask 4 3=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 4 4:ℝ)=signReal (s 4)
      rw [S4]
      have Q:signMask 4 4=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
  · refine ⟨5,?_⟩
    intro j
    fin_cases j
    · change (signMask 5 0:ℝ)=signReal (s 0)
      rw [S0]
      have Q:signMask 5 0=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 5 1:ℝ)=signReal (s 1)
      rw [S1]
      have Q:signMask 5 1=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 5 2:ℝ)=signReal (s 2)
      rw [S2]
      have Q:signMask 5 2=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 5 3:ℝ)=signReal (s 3)
      rw [S3]
      have Q:signMask 5 3=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 5 4:ℝ)=signReal (s 4)
      rw [S4]
      have Q:signMask 5 4=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
  · refine ⟨6,?_⟩
    intro j
    fin_cases j
    · change (signMask 6 0:ℝ)=signReal (s 0)
      rw [S0]
      have Q:signMask 6 0=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 6 1:ℝ)=signReal (s 1)
      rw [S1]
      have Q:signMask 6 1=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 6 2:ℝ)=signReal (s 2)
      rw [S2]
      have Q:signMask 6 2=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 6 3:ℝ)=signReal (s 3)
      rw [S3]
      have Q:signMask 6 3=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 6 4:ℝ)=signReal (s 4)
      rw [S4]
      have Q:signMask 6 4=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
  · refine ⟨7,?_⟩
    intro j
    fin_cases j
    · change (signMask 7 0:ℝ)=signReal (s 0)
      rw [S0]
      have Q:signMask 7 0=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 7 1:ℝ)=signReal (s 1)
      rw [S1]
      have Q:signMask 7 1=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 7 2:ℝ)=signReal (s 2)
      rw [S2]
      have Q:signMask 7 2=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 7 3:ℝ)=signReal (s 3)
      rw [S3]
      have Q:signMask 7 3=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 7 4:ℝ)=signReal (s 4)
      rw [S4]
      have Q:signMask 7 4=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
  · refine ⟨8,?_⟩
    intro j
    fin_cases j
    · change (signMask 8 0:ℝ)=signReal (s 0)
      rw [S0]
      have Q:signMask 8 0=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 8 1:ℝ)=signReal (s 1)
      rw [S1]
      have Q:signMask 8 1=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 8 2:ℝ)=signReal (s 2)
      rw [S2]
      have Q:signMask 8 2=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 8 3:ℝ)=signReal (s 3)
      rw [S3]
      have Q:signMask 8 3=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 8 4:ℝ)=signReal (s 4)
      rw [S4]
      have Q:signMask 8 4=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
  · refine ⟨9,?_⟩
    intro j
    fin_cases j
    · change (signMask 9 0:ℝ)=signReal (s 0)
      rw [S0]
      have Q:signMask 9 0=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 9 1:ℝ)=signReal (s 1)
      rw [S1]
      have Q:signMask 9 1=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 9 2:ℝ)=signReal (s 2)
      rw [S2]
      have Q:signMask 9 2=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 9 3:ℝ)=signReal (s 3)
      rw [S3]
      have Q:signMask 9 3=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 9 4:ℝ)=signReal (s 4)
      rw [S4]
      have Q:signMask 9 4=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
  · refine ⟨10,?_⟩
    intro j
    fin_cases j
    · change (signMask 10 0:ℝ)=signReal (s 0)
      rw [S0]
      have Q:signMask 10 0=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 10 1:ℝ)=signReal (s 1)
      rw [S1]
      have Q:signMask 10 1=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 10 2:ℝ)=signReal (s 2)
      rw [S2]
      have Q:signMask 10 2=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 10 3:ℝ)=signReal (s 3)
      rw [S3]
      have Q:signMask 10 3=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 10 4:ℝ)=signReal (s 4)
      rw [S4]
      have Q:signMask 10 4=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
  · refine ⟨11,?_⟩
    intro j
    fin_cases j
    · change (signMask 11 0:ℝ)=signReal (s 0)
      rw [S0]
      have Q:signMask 11 0=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 11 1:ℝ)=signReal (s 1)
      rw [S1]
      have Q:signMask 11 1=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 11 2:ℝ)=signReal (s 2)
      rw [S2]
      have Q:signMask 11 2=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 11 3:ℝ)=signReal (s 3)
      rw [S3]
      have Q:signMask 11 3=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 11 4:ℝ)=signReal (s 4)
      rw [S4]
      have Q:signMask 11 4=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
  · refine ⟨12,?_⟩
    intro j
    fin_cases j
    · change (signMask 12 0:ℝ)=signReal (s 0)
      rw [S0]
      have Q:signMask 12 0=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 12 1:ℝ)=signReal (s 1)
      rw [S1]
      have Q:signMask 12 1=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 12 2:ℝ)=signReal (s 2)
      rw [S2]
      have Q:signMask 12 2=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 12 3:ℝ)=signReal (s 3)
      rw [S3]
      have Q:signMask 12 3=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 12 4:ℝ)=signReal (s 4)
      rw [S4]
      have Q:signMask 12 4=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
  · refine ⟨13,?_⟩
    intro j
    fin_cases j
    · change (signMask 13 0:ℝ)=signReal (s 0)
      rw [S0]
      have Q:signMask 13 0=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 13 1:ℝ)=signReal (s 1)
      rw [S1]
      have Q:signMask 13 1=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 13 2:ℝ)=signReal (s 2)
      rw [S2]
      have Q:signMask 13 2=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 13 3:ℝ)=signReal (s 3)
      rw [S3]
      have Q:signMask 13 3=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 13 4:ℝ)=signReal (s 4)
      rw [S4]
      have Q:signMask 13 4=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
  · refine ⟨14,?_⟩
    intro j
    fin_cases j
    · change (signMask 14 0:ℝ)=signReal (s 0)
      rw [S0]
      have Q:signMask 14 0=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 14 1:ℝ)=signReal (s 1)
      rw [S1]
      have Q:signMask 14 1=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 14 2:ℝ)=signReal (s 2)
      rw [S2]
      have Q:signMask 14 2=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 14 3:ℝ)=signReal (s 3)
      rw [S3]
      have Q:signMask 14 3=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 14 4:ℝ)=signReal (s 4)
      rw [S4]
      have Q:signMask 14 4=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
  · refine ⟨15,?_⟩
    intro j
    fin_cases j
    · change (signMask 15 0:ℝ)=signReal (s 0)
      rw [S0]
      have Q:signMask 15 0=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 15 1:ℝ)=signReal (s 1)
      rw [S1]
      have Q:signMask 15 1=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 15 2:ℝ)=signReal (s 2)
      rw [S2]
      have Q:signMask 15 2=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 15 3:ℝ)=signReal (s 3)
      rw [S3]
      have Q:signMask 15 3=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 15 4:ℝ)=signReal (s 4)
      rw [S4]
      have Q:signMask 15 4=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
  · refine ⟨16,?_⟩
    intro j
    fin_cases j
    · change (signMask 16 0:ℝ)=signReal (s 0)
      rw [S0]
      have Q:signMask 16 0=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 16 1:ℝ)=signReal (s 1)
      rw [S1]
      have Q:signMask 16 1=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 16 2:ℝ)=signReal (s 2)
      rw [S2]
      have Q:signMask 16 2=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 16 3:ℝ)=signReal (s 3)
      rw [S3]
      have Q:signMask 16 3=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 16 4:ℝ)=signReal (s 4)
      rw [S4]
      have Q:signMask 16 4=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
  · refine ⟨17,?_⟩
    intro j
    fin_cases j
    · change (signMask 17 0:ℝ)=signReal (s 0)
      rw [S0]
      have Q:signMask 17 0=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 17 1:ℝ)=signReal (s 1)
      rw [S1]
      have Q:signMask 17 1=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 17 2:ℝ)=signReal (s 2)
      rw [S2]
      have Q:signMask 17 2=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 17 3:ℝ)=signReal (s 3)
      rw [S3]
      have Q:signMask 17 3=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 17 4:ℝ)=signReal (s 4)
      rw [S4]
      have Q:signMask 17 4=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
  · refine ⟨18,?_⟩
    intro j
    fin_cases j
    · change (signMask 18 0:ℝ)=signReal (s 0)
      rw [S0]
      have Q:signMask 18 0=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 18 1:ℝ)=signReal (s 1)
      rw [S1]
      have Q:signMask 18 1=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 18 2:ℝ)=signReal (s 2)
      rw [S2]
      have Q:signMask 18 2=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 18 3:ℝ)=signReal (s 3)
      rw [S3]
      have Q:signMask 18 3=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 18 4:ℝ)=signReal (s 4)
      rw [S4]
      have Q:signMask 18 4=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
  · refine ⟨19,?_⟩
    intro j
    fin_cases j
    · change (signMask 19 0:ℝ)=signReal (s 0)
      rw [S0]
      have Q:signMask 19 0=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 19 1:ℝ)=signReal (s 1)
      rw [S1]
      have Q:signMask 19 1=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 19 2:ℝ)=signReal (s 2)
      rw [S2]
      have Q:signMask 19 2=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 19 3:ℝ)=signReal (s 3)
      rw [S3]
      have Q:signMask 19 3=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 19 4:ℝ)=signReal (s 4)
      rw [S4]
      have Q:signMask 19 4=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
  · refine ⟨20,?_⟩
    intro j
    fin_cases j
    · change (signMask 20 0:ℝ)=signReal (s 0)
      rw [S0]
      have Q:signMask 20 0=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 20 1:ℝ)=signReal (s 1)
      rw [S1]
      have Q:signMask 20 1=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 20 2:ℝ)=signReal (s 2)
      rw [S2]
      have Q:signMask 20 2=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 20 3:ℝ)=signReal (s 3)
      rw [S3]
      have Q:signMask 20 3=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 20 4:ℝ)=signReal (s 4)
      rw [S4]
      have Q:signMask 20 4=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
  · refine ⟨21,?_⟩
    intro j
    fin_cases j
    · change (signMask 21 0:ℝ)=signReal (s 0)
      rw [S0]
      have Q:signMask 21 0=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 21 1:ℝ)=signReal (s 1)
      rw [S1]
      have Q:signMask 21 1=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 21 2:ℝ)=signReal (s 2)
      rw [S2]
      have Q:signMask 21 2=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 21 3:ℝ)=signReal (s 3)
      rw [S3]
      have Q:signMask 21 3=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 21 4:ℝ)=signReal (s 4)
      rw [S4]
      have Q:signMask 21 4=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
  · refine ⟨22,?_⟩
    intro j
    fin_cases j
    · change (signMask 22 0:ℝ)=signReal (s 0)
      rw [S0]
      have Q:signMask 22 0=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 22 1:ℝ)=signReal (s 1)
      rw [S1]
      have Q:signMask 22 1=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 22 2:ℝ)=signReal (s 2)
      rw [S2]
      have Q:signMask 22 2=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 22 3:ℝ)=signReal (s 3)
      rw [S3]
      have Q:signMask 22 3=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 22 4:ℝ)=signReal (s 4)
      rw [S4]
      have Q:signMask 22 4=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
  · refine ⟨23,?_⟩
    intro j
    fin_cases j
    · change (signMask 23 0:ℝ)=signReal (s 0)
      rw [S0]
      have Q:signMask 23 0=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 23 1:ℝ)=signReal (s 1)
      rw [S1]
      have Q:signMask 23 1=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 23 2:ℝ)=signReal (s 2)
      rw [S2]
      have Q:signMask 23 2=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 23 3:ℝ)=signReal (s 3)
      rw [S3]
      have Q:signMask 23 3=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 23 4:ℝ)=signReal (s 4)
      rw [S4]
      have Q:signMask 23 4=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
  · refine ⟨24,?_⟩
    intro j
    fin_cases j
    · change (signMask 24 0:ℝ)=signReal (s 0)
      rw [S0]
      have Q:signMask 24 0=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 24 1:ℝ)=signReal (s 1)
      rw [S1]
      have Q:signMask 24 1=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 24 2:ℝ)=signReal (s 2)
      rw [S2]
      have Q:signMask 24 2=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 24 3:ℝ)=signReal (s 3)
      rw [S3]
      have Q:signMask 24 3=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 24 4:ℝ)=signReal (s 4)
      rw [S4]
      have Q:signMask 24 4=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
  · refine ⟨25,?_⟩
    intro j
    fin_cases j
    · change (signMask 25 0:ℝ)=signReal (s 0)
      rw [S0]
      have Q:signMask 25 0=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 25 1:ℝ)=signReal (s 1)
      rw [S1]
      have Q:signMask 25 1=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 25 2:ℝ)=signReal (s 2)
      rw [S2]
      have Q:signMask 25 2=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 25 3:ℝ)=signReal (s 3)
      rw [S3]
      have Q:signMask 25 3=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 25 4:ℝ)=signReal (s 4)
      rw [S4]
      have Q:signMask 25 4=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
  · refine ⟨26,?_⟩
    intro j
    fin_cases j
    · change (signMask 26 0:ℝ)=signReal (s 0)
      rw [S0]
      have Q:signMask 26 0=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 26 1:ℝ)=signReal (s 1)
      rw [S1]
      have Q:signMask 26 1=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 26 2:ℝ)=signReal (s 2)
      rw [S2]
      have Q:signMask 26 2=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 26 3:ℝ)=signReal (s 3)
      rw [S3]
      have Q:signMask 26 3=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 26 4:ℝ)=signReal (s 4)
      rw [S4]
      have Q:signMask 26 4=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
  · refine ⟨27,?_⟩
    intro j
    fin_cases j
    · change (signMask 27 0:ℝ)=signReal (s 0)
      rw [S0]
      have Q:signMask 27 0=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 27 1:ℝ)=signReal (s 1)
      rw [S1]
      have Q:signMask 27 1=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 27 2:ℝ)=signReal (s 2)
      rw [S2]
      have Q:signMask 27 2=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 27 3:ℝ)=signReal (s 3)
      rw [S3]
      have Q:signMask 27 3=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 27 4:ℝ)=signReal (s 4)
      rw [S4]
      have Q:signMask 27 4=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
  · refine ⟨28,?_⟩
    intro j
    fin_cases j
    · change (signMask 28 0:ℝ)=signReal (s 0)
      rw [S0]
      have Q:signMask 28 0=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 28 1:ℝ)=signReal (s 1)
      rw [S1]
      have Q:signMask 28 1=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 28 2:ℝ)=signReal (s 2)
      rw [S2]
      have Q:signMask 28 2=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 28 3:ℝ)=signReal (s 3)
      rw [S3]
      have Q:signMask 28 3=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 28 4:ℝ)=signReal (s 4)
      rw [S4]
      have Q:signMask 28 4=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
  · refine ⟨29,?_⟩
    intro j
    fin_cases j
    · change (signMask 29 0:ℝ)=signReal (s 0)
      rw [S0]
      have Q:signMask 29 0=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 29 1:ℝ)=signReal (s 1)
      rw [S1]
      have Q:signMask 29 1=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 29 2:ℝ)=signReal (s 2)
      rw [S2]
      have Q:signMask 29 2=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 29 3:ℝ)=signReal (s 3)
      rw [S3]
      have Q:signMask 29 3=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 29 4:ℝ)=signReal (s 4)
      rw [S4]
      have Q:signMask 29 4=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
  · refine ⟨30,?_⟩
    intro j
    fin_cases j
    · change (signMask 30 0:ℝ)=signReal (s 0)
      rw [S0]
      have Q:signMask 30 0=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 30 1:ℝ)=signReal (s 1)
      rw [S1]
      have Q:signMask 30 1=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 30 2:ℝ)=signReal (s 2)
      rw [S2]
      have Q:signMask 30 2=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 30 3:ℝ)=signReal (s 3)
      rw [S3]
      have Q:signMask 30 3=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 30 4:ℝ)=signReal (s 4)
      rw [S4]
      have Q:signMask 30 4=(-1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
  · refine ⟨31,?_⟩
    intro j
    fin_cases j
    · change (signMask 31 0:ℝ)=signReal (s 0)
      rw [S0]
      have Q:signMask 31 0=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 31 1:ℝ)=signReal (s 1)
      rw [S1]
      have Q:signMask 31 1=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 31 2:ℝ)=signReal (s 2)
      rw [S2]
      have Q:signMask 31 2=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 31 3:ℝ)=signReal (s 3)
      rw [S3]
      have Q:signMask 31 3=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]
    · change (signMask 31 4:ℝ)=signReal (s 4)
      rw [S4]
      have Q:signMask 31 4=(1:ℚ):=by decide +kernel
      rw [Q]
      norm_num [signReal]

theorem weight_affine (t:ℝ)(i:Fin 5):weight t i=(baseQ i:ℝ)+t*(slopeQ i:ℝ):=by
  fin_cases i <;> norm_num [weight,FiniteMinimum3.weight,baseQ,slopeQ] <;> ring

theorem signed_sum_weight (t:ℝ)(i:Fin 32):
    ∑j,weight t j*(signMask i j:ℝ)=(start i:ℝ)+t*B i:=by
  unfold start B slope
  push_cast
  simp_rw [weight_affine,add_mul,sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro j _
    ring
  · rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring

theorem segment_bound (p:SortedGrid 3 → ℝ)(pn:∀x,0≤ p x)(mom:GridMoments p):
    ∃t:ℝ,0≤ t∧t≤ 1/6∧tvDistance p (massN pt (weight t))≤ C p/2:=by
  obtain ⟨t,t0,t1,T⟩:=finite_segment_inequalities (A p) B (C p) (1/6)
    (by norm_num)
    (by intro i h;have H:=endpoint_bound p pn mom i;rw [max_eq_right (by linarith:0≤B i/6)] at H;linarith)
    (by intro i h;have H:=endpoint_bound p pn mom i;rw [max_eq_left (by linarith:B i/6≤0)] at H;linarith)
    (pair_bound p pn mom)
  refine ⟨t,t0,t1,?_⟩
  obtain ⟨s,S⟩:=(signReward_tv pt FiniteMinimum3.point_inj p pn (weight t)).2
  obtain ⟨i,I⟩:=mask_exists s
  have F:(fun j=>(signMask i j:ℝ))=(fun j=>signReal (s j)):=funext I
  have E:=T i
  unfold A at E
  have H:=signed_sum_weight t i
  have W:(∑j,weight t j*signReal (s j))=(start i:ℝ)+t*B i:=by
    simp_rw [I] at H
    exact H
  rw [F] at E
  simp_rw [rewardR_sign] at E
  rw [W] at S
  linarith only [S,E]

theorem actual_upper (q:Law (Ground 3 3))(hq:IsPI q (fun _=>1/3)):
    ∃r:Law (Ground 3 3),IsPI r (fun _=>1/3)∧expect r coverage=sharpMinValue 3∧
      tvDistance (gridProb q) (gridProb r)≤(243/2)*(expect q coverage-sharpMinValue 3):=by
  obtain ⟨t,t0,t1,H⟩:=segment_bound (gridProb q) (gridProb_nonneg q hq) (gridProb_has_moments (by decide) q hq)
  obtain ⟨r,hr,R,E⟩:=FiniteMinimum3.all_laws_realized t t0 t1
  refine ⟨r,hr,R,?_⟩
  rw [E]
  unfold C at H
  rw [gridProd_gap (by decide) q hq] at H
  norm_num [sharpMinValue,Minimum3.z,exactGridValue,Minimum4.z,Minimum5.z] at H ⊢
  linarith only [H]


def witnessRoots:Fin 4 → Triple:=![(0,0,0),(0,1,2),(0,3,3),(1,1,1)]
def witnessPoint (i:Fin 4):SortedGrid 3:=tripleToGrid (witnessRoots i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
def witnessWeight:Fin 4 → ℝ:=![1/9,1/3,1/9,4/9]
def witnessSign:Fin 5 → Bool:=![true,false,false,true,true]

theorem witness_moments:GridMoments (massN witnessPoint witnessWeight):=by
  intro j
  rw [massN_weighted_sum]
  fin_cases j <;> norm_num [witnessPoint,witnessRoots,witnessWeight,gridFeature,momentVector,
    toTriple_tripleToGrid,tripleS,tripleD,tripleC,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

theorem witness_prod:(∑x,massN witnessPoint witnessWeight x*gridProd x)=4/9:=by
  rw [massN_weighted_sum]
  norm_num [witnessPoint,witnessRoots,witnessWeight,gridProd,toTriple_tripleToGrid,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

theorem witness_sign (i:Fin 4):signReward pt witnessSign (witnessPoint i)=1:=by
  fin_cases i
  · change signReward pt witnessSign (witnessPoint 0)=1
    rw [show witnessPoint 0=pt 0 by rfl,signReward_eval pt FiniteMinimum3.point_inj]
    norm_num [witnessSign,signReal] <;> decide
  · apply signReward_out
    intro i E
    have H:=congrArg toTriple E
    fin_cases i <;> norm_num [witnessPoint,witnessRoots,pt,FiniteMinimum3.point,FiniteMinimum3.roots,toTriple_tripleToGrid] at H
  · change signReward pt witnessSign (witnessPoint 2)=1
    rw [show witnessPoint 2=pt 3 by rfl,signReward_eval pt FiniteMinimum3.point_inj]
    norm_num [witnessSign,signReal] <;> decide
  · change signReward pt witnessSign (witnessPoint 3)=1
    rw [show witnessPoint 3=pt 4 by rfl,signReward_eval pt FiniteMinimum3.point_inj]
    norm_num [witnessSign,signReal] <;> decide

theorem actual_sharp:
    ∃q:Law (Ground 3 3),IsPI q (fun _=>1/3)∧expect q coverage-sharpMinValue 3=1/243∧
      (∀r:Law (Ground 3 3),IsPI r (fun _=>1/3) → expect r coverage=sharpMinValue 3 →
          1/2≤ tvDistance (gridProb q) (gridProb r))∧
      (∃r:Law (Ground 3 3),IsPI r (fun _=>1/3)∧expect r coverage=sharpMinValue 3∧tvDistance (gridProb q) (gridProb r)=1/2):=by
  have N:∀i,0≤ witnessWeight i:=by intro i;fin_cases i <;> norm_num [witnessWeight]
  obtain ⟨q,hq,E⟩:=gridMoments_realize (by decide:1 < 3) (massN witnessPoint witnessWeight)
    (massN_nonneg witnessPoint witnessWeight N) witness_moments
  have P:=gridProd_gap (by decide:0 < 3) q hq
  rw [E,witness_prod] at P
  have G:expect q coverage-sharpMinValue 3=1/243:=by norm_num [sharpMinValue] at P ⊢;linarith
  have Lower (r:Law (Ground 3 3))(hr:IsPI r (fun _=>1/3))(R:expect r coverage=sharpMinValue 3):
      1/2≤ tvDistance (gridProb q) (gridProb r):=by
    obtain ⟨t,t0,t1,T⟩:=(FiniteMinimum3.rigidity r hr).mp R
    have H:=(signReward_tv pt FiniteMinimum3.point_inj (gridProb q) (gridProb_nonneg q hq) (weight t)).1 witnessSign
    rw [E,massN_weighted_sum] at H
    simp_rw [witness_sign,mul_one] at H
    have E1:∑i,witnessWeight i=1:=by norm_num [witnessWeight,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
    have E2:∑i,weight t i*signReal (witnessSign i)=0:=by
      norm_num [weight,FiniteMinimum3.weight,witnessSign,signReal,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> ring
    rw [E1,E2,←T] at H
    rw [E]
    linarith only [H]
  refine ⟨q,hq,G,Lower,?_⟩
  obtain ⟨r,hr,R,U⟩:=actual_upper q hq
  have V:=Lower r hr R
  rw [G] at U
  refine ⟨r,hr,R,?_⟩
  linarith only [U,V]

#print axioms actual_sharp
#print axioms segment_bound
#print axioms actual_upper
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV
