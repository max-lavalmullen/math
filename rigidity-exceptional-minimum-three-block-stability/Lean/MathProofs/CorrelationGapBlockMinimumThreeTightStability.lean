import MathProofs.CorrelationGapBlockMinimumThreeTightAll
import MathProofs.CorrelationGapBlockMinimumThreeStability
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def outsideSlack (p:SortedGrid 3 → ℝ):ℝ:=∑x,p x*(slackQ (toTriple x):ℝ)
theorem outsideSlack_nonneg (p:SortedGrid 3 → ℝ)(pn:∀x,0≤p x):0≤outsideSlack p:=by
  apply sum_nonneg
  intro x _
  apply mul_nonneg (pn x)
  unfold slackQ
  split_ifs <;> norm_num

def tightC (p:SortedGrid 3 → ℝ):ℝ:=C p-outsideSlack p

theorem tight_pointwise (i:Fin 151)(x:SortedGrid 3):
    rewardR pt (fun j=>(maskData i j:ℝ)) x+(slackQ (toTriple x):ℝ)≤
      9*gridProd x+∑j,(dualData i j:ℝ)*gridFeature x j:=by
  have S:=toTriple_sorted x
  have B:=toTriple_le x
  let a:Fin 4:=⟨(toTriple x).1,by omega⟩
  let b:Fin 4:=⟨(toTriple x).2.1,by omega⟩
  let c:Fin 4:=⟨(toTriple x).2.2,by omega⟩
  have H:=tightAll i a b c S.1 S.2
  have E:(a.val,b.val,c.val)=toTriple x:=by simp [a,b,c]
  have H':((rewardQ roots (maskData i) (a.val,b.val,c.val)+slackQ (a.val,b.val,c.val):ℚ):ℝ)≤
      ((9*(a.val:ℚ)*b.val*c.val+∑j,dualData i j*featureQ (a.val,b.val,c.val) j:ℚ):ℝ):=by exact_mod_cast H
  rw [E] at H'
  push_cast at H'
  rw [rewardQ_cast pt FiniteMinimum3.point_inj roots (by intro j;simp [pt,FiniteMinimum3.point,roots,toTriple_tripleToGrid])] at H'
  simp_rw [featureQ_cast] at H'
  unfold gridProd
  dsimp [a,b,c] at H'
  linarith only [H']

theorem tight_data_bound (p:SortedGrid 3 → ℝ)(pn:∀x,0≤ p x)(mom:GridMoments p)(i:Fin 151):
    (∑x,p x*rewardR pt (fun j=>(maskData i j:ℝ)) x)≤
      tightC p+(endData i:ℝ):=by
  have B:=affine_moment_bound p pn mom (fun x=>rewardR pt (fun j=>(maskData i j:ℝ)) x+(slackQ (toTriple x):ℝ)) 9 (fun j=>(dualData i j:ℝ)) (tight_pointwise i)
  simp_rw [mul_add,sum_add_distrib] at B
  have D:((∑j,dualData i j*(![1,3,5,3]:Fin 4 → ℚ) j:ℚ):ℝ)≤(endData i:ℝ)-3:=by exact_mod_cast data_moment i
  have J:(∑j,(dualData i j:ℝ)*momentVector 3 j)=((∑j,dualData i j*(![1,3,5,3]:Fin 4 → ℚ) j:ℚ):ℝ):=by
    push_cast
    apply sum_congr rfl
    intro j _
    fin_cases j <;> norm_num [momentVector]
  rw [J] at B
  unfold tightC C outsideSlack
  linarith only [B,D]
theorem tight_endpoint_bound (p:SortedGrid 3 → ℝ)(pn:∀x,0≤ p x)(mom:GridMoments p)(i:Fin 32):
    A p i≤ tightC p+max 0 (B i/6):=by
  have H:=tight_data_bound p pn mom (endpointIndex i)
  rw [endpoint_mask,endpoint_value] at H
  have E:((max (start i) (start i+slope i/6):ℚ):ℝ)=max (start i:ℝ) ((start i:ℝ)+(slope i:ℝ)/6):=by
    by_cases Q:0≤slope i
    · rw [max_eq_right (by linarith: start i≤ start i+slope i/6),max_eq_right (by exact_mod_cast (show start i≤ start i+slope i/6 by linarith))]
      push_cast;ring
    · have R:slope i≤0:=le_of_not_ge Q
      rw [max_eq_left (by linarith: start i+slope i/6≤ start i),max_eq_left (by exact_mod_cast (show start i+slope i/6≤ start i by linarith))]
  rw [E] at H
  unfold A B
  by_cases Q:0≤(slope i:ℝ)
  · rw [max_eq_right (by linarith:0≤(slope i:ℝ)/6)]
    rw [max_eq_right (by linarith: (start i:ℝ)≤(start i:ℝ)+(slope i:ℝ)/6)] at H
    linarith
  · have R:(slope i:ℝ)≤0:=le_of_not_ge Q
    rw [max_eq_left (by linarith:(slope i:ℝ)/6≤0)]
    rw [max_eq_left (by linarith:(start i:ℝ)+(slope i:ℝ)/6≤(start i:ℝ))] at H
    linarith

theorem tight_pair_bound (p:SortedGrid 3 → ℝ)(pn:∀x,0≤ p x)(mom:GridMoments p)(i j:Fin 32)
    (P:0 < B i)(N:B j < 0):
    (-B j)*A p i+B i*A p j≤(-B j+B i)*tightC p:=by
  have Pi:0 < slope i:=by change (0:ℝ)<(slope i:ℝ) at P;exact_mod_cast P
  have Nj:slope j < 0:=by change (slope j:ℝ)<0 at N;exact_mod_cast N
  let den:=B i-B j
  have dp:0 < den:=by dsimp [den];linarith
  let a:=(-B j)/den
  let b:=B i/den
  have ab:a+b=1:=by dsimp [a,b,den];field_simp [show B i-B j≠ 0 by dsimp [den] at dp;linarith] <;> ring
  have H:=tight_data_bound p pn mom (pairIndex i j)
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
  have U:a*A p i+b*A p j≤ tightC p:=by unfold A;linarith only [H]
  have V:=mul_le_mul_of_nonneg_right U dp.le
  have da:a*den=-B j:=by dsimp [a];field_simp [dp.ne']
  have db:b*den=B i:=by dsimp [b];field_simp [dp.ne']
  rw [show (a*A p i+b*A p j)*den=(a*den)*A p i+(b*den)*A p j by ring,da,db] at V
  dsimp [den] at V
  linarith only [V]

theorem tight_segment_bound (p:SortedGrid 3 → ℝ)(pn:∀x,0≤ p x)(mom:GridMoments p):
    ∃t:ℝ,0≤ t∧t≤ 1/6∧tvDistance p (massN pt (weight t))≤ tightC p/2:=by
  obtain ⟨t,t0,t1,T⟩:=finite_segment_inequalities (A p) B (tightC p) (1/6)
    (by norm_num)
    (by intro i h;have H:=tight_endpoint_bound p pn mom i;rw [max_eq_right (by linarith:0≤B i/6)] at H;linarith)
    (by intro i h;have H:=tight_endpoint_bound p pn mom i;rw [max_eq_left (by linarith:B i/6≤0)] at H;linarith)
    (tight_pair_bound p pn mom)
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

theorem tight_actual_upper (q:Law (Ground 3 3))(hq:IsPI q (fun _=>1/3)):
    ∃r:Law (Ground 3 3),IsPI r (fun _=>1/3)∧expect r coverage=sharpMinValue 3∧
      tvDistance (gridProb q) (gridProb r)≤(243/2)*(expect q coverage-sharpMinValue 3)-outsideSlack (gridProb q)/2:=by
  obtain ⟨t,t0,t1,H⟩:=tight_segment_bound (gridProb q) (gridProb_nonneg q hq) (gridProb_has_moments (by decide) q hq)
  obtain ⟨r,hr,R,E⟩:=FiniteMinimum3.all_laws_realized t t0 t1
  refine ⟨r,hr,R,?_⟩
  rw [E]
  unfold tightC C at H
  rw [gridProd_gap (by decide) q hq] at H
  norm_num [sharpMinValue,Minimum3.z,exactGridValue,Minimum4.z,Minimum5.z] at H ⊢
  linarith only [H]

#print axioms tight_actual_upper
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV
