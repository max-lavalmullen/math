import MathProofs.CorrelationGapBlockMinimumThreeStability
import MathProofs.CorrelationGapBlockMinimumNextFiniteCore
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def A (p:SortedGrid 3 → ℝ)(i:Fin 32):ℝ:=
  (∑x,p x*rewardR pt (fun j=>(signMask i j:ℝ)) x)-(start i:ℝ)
def B (i:Fin 32):ℝ:=(slope i:ℝ)


theorem endpoint_bound (p:SortedGrid 3 → ℝ)(pn:∀x,0≤ p x)(mom:GridMoments p)(i:Fin 32)(C:ℝ)(cert:∀i:Fin 151,(∑x,p x*rewardR pt (fun j=>(maskData i j:ℝ)) x)≤C+(endData i:ℝ)):
    A p i≤ C+max 0 (B i/6):=by
  have H:=cert (endpointIndex i)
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

theorem pair_bound (p:SortedGrid 3 → ℝ)(pn:∀x,0≤ p x)(mom:GridMoments p)(i j:Fin 32)
    (P:0 < B i)(N:B j < 0)(C:ℝ)(cert:∀i:Fin 151,(∑x,p x*rewardR pt (fun j=>(maskData i j:ℝ)) x)≤C+(endData i:ℝ)):
    (-B j)*A p i+B i*A p j≤(-B j+B i)*C:=by
  have Pi:0 < slope i:=by change (0:ℝ)<(slope i:ℝ) at P;exact_mod_cast P
  have Nj:slope j < 0:=by change (slope j:ℝ)<0 at N;exact_mod_cast N
  let den:=B i-B j
  have dp:0 < den:=by dsimp [den];linarith
  let a:=(-B j)/den
  let b:=B i/den
  have ab:a+b=1:=by dsimp [a,b,den];field_simp [show B i-B j≠ 0 by dsimp [den] at dp;linarith] <;> ring
  have H:=cert (pairIndex i j)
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
  have U:a*A p i+b*A p j≤ C:=by unfold A;linarith only [H]
  have V:=mul_le_mul_of_nonneg_right U dp.le
  have da:a*den=-B j:=by dsimp [a];field_simp [dp.ne']
  have db:b*den=B i:=by dsimp [b];field_simp [dp.ne']
  rw [show (a*A p i+b*A p j)*den=(a*den)*A p i+(b*den)*A p j by ring,da,db] at V
  dsimp [den] at V
  linarith only [V]



theorem segment_bound (p:SortedGrid 3 → ℝ)(pn:∀x,0≤ p x)(mom:GridMoments p)(C:ℝ)(cert:∀i:Fin 151,(∑x,p x*rewardR pt (fun j=>(maskData i j:ℝ)) x)≤C+(endData i:ℝ)):
    ∃t:ℝ,0≤ t∧t≤ 1/6∧tvDistance p (massN pt (weight t))≤ C/2:=by
  obtain ⟨t,t0,t1,T⟩:=finite_segment_inequalities (A p) B (C) (1/6)
    (by norm_num)
    (by intro i h;have H:=endpoint_bound p pn mom i C cert;rw [max_eq_right (by linarith:0≤B i/6)] at H;linarith)
    (by intro i h;have H:=endpoint_bound p pn mom i C cert;rw [max_eq_left (by linarith:B i/6≤0)] at H;linarith)
    (fun i j P N=>pair_bound p pn mom i j P N C cert)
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



#print axioms segment_bound
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global
