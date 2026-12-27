import MathProofs.CorrelationGapBlockMinimumUniqueFiniteBound
import MathProofs.CorrelationGapBlockMinimumIntCertificate
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 600000

/-- Affine endpoint certificates at raw product moments x0 and x1 give
an exact interpolated upper bound for every sign mask in the interval. -/
theorem affine_interval_le (a b x0 x1 y0 y1 x:ℝ)(h:x0<x1)
    (h0:a*x0+b≤y0)(h1:a*x1+b≤y1)(l:x0≤x)(r:x≤x1):
    a*x+b≤y0+(y1-y0)*((x-x0)/(x1-x0)):=by
  let t:=(x-x0)/(x1-x0)
  have dp:0<x1-x0:=sub_pos.mpr h
  have t0:0≤t:=div_nonneg (sub_nonneg.mpr l) dp.le
  have t1:t≤1:=(div_le_one dp).mpr (by linarith)
  have E:t*(x1-x0)=x-x0:=div_mul_cancel₀ _ dp.ne'
  have H0:=mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr t1)
  have H1:=mul_le_mul_of_nonneg_left h1 t0
  change a*x+b≤y0+(y1-y0)*t
  nlinarith only [H0,H1,congrArg (fun z:ℝ=>a*z) E]

theorem finite_next_upper {L n:ℕ}
    (c:Fin n→SortedGrid L)(inj:Function.Injective c)(roots:Fin n→Triple)(rootEq:∀i,toTriple (c i)=roots i)
    (wQ:Fin n→ℚ)(x0 x1 y0 y1:ℚ)(h:x0<x1)
    (certs:∀s:Fin n→Bool,∃k:ℚ,∃a:Fin 4→ℚ,
        rationalCert L roots (signQ s) k a∧
        k*x0+∑i,a i*momentQ L i-∑i,wQ i*signQ s i≤2*y0∧
        k*x1+∑i,a i*momentQ L i-∑i,wQ i*signQ s i≤2*y1)
    (p:SortedGrid L→ℝ)(pn:∀x,0≤p x)(mom:GridMoments p)
    (lo:(x0:ℝ)≤∑x,p x*gridProd x)(hi:(∑x,p x*gridProd x)≤(x1:ℝ)):
    tvDistance p (massN c (fun i=>(wQ i:ℝ)))≤(y0:ℝ)+((y1:ℝ)-(y0:ℝ))*
      (((∑x,p x*gridProd x)-(x0:ℝ))/((x1:ℝ)-(x0:ℝ))) :=by
  obtain ⟨s,S⟩:=(signReward_tv c inj p pn (fun i=>(wQ i:ℝ))).2
  obtain ⟨k,a,B,B0,B1⟩:=certs s
  have E:=affine_moment_bound p pn mom (rewardR c (fun i=>(signQ s i:ℝ))) (k:ℝ) (fun i=>(a i:ℝ))
    (rationalCert_bound c inj roots rootEq (signQ s) k a B)
  simp_rw [signQ_cast,rewardR_sign] at E
  have H0:((k*x0+∑i,a i*momentQ L i-∑i,wQ i*signQ s i:ℚ):ℝ)≤2*(y0:ℝ):=by exact_mod_cast B0
  have H1:((k*x1+∑i,a i*momentQ L i-∑i,wQ i*signQ s i:ℚ):ℝ)≤2*(y1:ℝ):=by exact_mod_cast B1
  push_cast at H0 H1
  simp_rw [momentQ_cast,signQ_cast] at H0 H1
  have Q:=affine_interval_le (k:ℝ) ((∑i,(a i:ℝ)*momentVector L i)-∑i,(wQ i:ℝ)*signReal (s i))
    (x0:ℝ) (x1:ℝ) (2*(y0:ℝ)) (2*(y1:ℝ)) (∑x,p x*gridProd x) (by exact_mod_cast h)
    (by linarith only [H0]) (by linarith only [H1]) lo hi
  linarith only [S,E,Q]

theorem next_mix_sum {L:ℕ}(p q:SortedGrid L→ℝ)(t:ℝ)(f:SortedGrid L→ℝ):
    (∑x,((1-t)*p x+t*q x)*f x)=(1-t)*(∑x,p x*f x)+t*(∑x,q x*f x):=by
  simp_rw [add_mul,sum_add_distrib,mul_assoc,←mul_sum]

theorem next_mix_realized {L n:ℕ}(hL:1<L)
    (c:Fin n→SortedGrid L)(inj:Function.Injective c)(w:Fin n→ℝ)
    (p q:SortedGrid L→ℝ)(pn:∀x,0≤p x)(qn:∀x,0≤q x)(pm:GridMoments p)(qm:GridMoments q)
    (x0 x1 y0 y1:ℝ)(hx:x0<x1)(P:∑x,p x*gridProd x=x0)(Q:∑x,q x*gridProd x=x1)
    (s:Fin n→Bool)(S0:(∑x,p x*signReward c s x)-∑i,w i*signReal (s i)=2*y0)
    (S1:(∑x,q x*signReward c s x)-∑i,w i*signReal (s i)=2*y1)
    (upper:∀r:SortedGrid L→ℝ,(∀x,0≤r x)→GridMoments r→
      x0≤(∑x,r x*gridProd x)→(∑x,r x*gridProd x)≤x1→
      tvDistance r (massN c w)≤y0+(y1-y0)*(((∑x,r x*gridProd x)-x0)/(x1-x0))):
    ∀t:ℝ,0≤t→t≤1→∃r:Law (Ground 3 L),IsPI r (fun _=>1/3)∧
      (∑x,gridProb r x*gridProd x)=(1-t)*x0+t*x1∧
      tvDistance (gridProb r) (massN c w)=(1-t)*y0+t*y1:=by
  intro t t0 t1
  let r:SortedGrid L→ℝ:=fun x=>(1-t)*p x+t*q x
  have rn:∀x,0≤r x:=fun x=>add_nonneg (mul_nonneg (sub_nonneg.mpr t1) (pn x)) (mul_nonneg t0 (qn x))
  have rm:GridMoments r:=by
    intro j
    unfold r
    rw [next_mix_sum,pm j,qm j]
    ring
  have C:(∑x,r x*gridProd x)=(1-t)*x0+t*x1:=by unfold r;rw [next_mix_sum,P,Q]
  have lo:x0≤∑x,r x*gridProd x:=by rw [C];nlinarith only [mul_nonneg t0 (sub_nonneg.mpr hx.le)]
  have hi:(∑x,r x*gridProd x)≤x1:=by rw [C];nlinarith only [mul_nonneg (sub_nonneg.mpr t1) (sub_nonneg.mpr hx.le)]
  have U:=upper r rn rm lo hi
  rw [C,show ((1-t)*x0+t*x1-x0)/(x1-x0)=t by field_simp [sub_ne_zero.mpr hx.ne'];ring] at U
  have V:2*((1-t)*y0+t*y1)≤2*tvDistance r (massN c w):=by
    have H:=(signReward_tv c inj r rn w).1 s
    unfold r at H
    rw [next_mix_sum] at H
    nlinarith only [H, congrArg (fun z:ℝ=>(1-t)*z) S0,congrArg (fun z:ℝ=>t*z) S1]
  obtain ⟨R,Rp,Re⟩:=gridMoments_realize hL r rn rm
  refine ⟨R,Rp,by rw [Re];exact C,?_⟩
  rw [Re]
  linarith only [U,V]

#print axioms affine_interval_le
#print axioms finite_next_upper
#print axioms next_mix_realized
end
end MathProofs.CorrelationGapBlockGridReduction
