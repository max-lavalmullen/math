import MathProofs.CorrelationGapBlockMinimumThreeGlobalCore
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0

/-- The same pure sign attaining both segment endpoints stays tight under
interpolation, provided its signed value on the minimizing family is constant. -/
theorem mix_family_realized
    (p q:SortedGrid 3→ℝ)(pn:∀x,0≤p x)(qn:∀x,0≤q x)(pm:GridMoments p)(qm:GridMoments q)
    (x0 x1 a b:ℝ)(hx:x0<x1)(P:∑x,p x*gridProd x=x0)(Q:∑x,q x*gridProd x=x1)
    (sig:Fin 5→Bool)(W:ℝ)(Wc:∀s:ℝ,0≤s→s≤1/6→(∑i,weight s i*signReal (sig i))≤W)
    (S0:(∑x,p x*signReward pt sig x)=W+2*(a*(x0-1/3)+b))
    (S1:(∑x,q x*signReward pt sig x)=W+2*(a*(x1-1/3)+b))
    (upper:∀r:SortedGrid 3→ℝ,(∀x,0≤r x)→GridMoments r→
      x0≤(∑x,r x*gridProd x)→(∑x,r x*gridProd x)≤x1→
      ∃s:ℝ,0≤s∧s≤1/6∧tvDistance r (massN pt (weight s))≤a*((∑x,r x*gridProd x)-1/3)+b):
    ∀t:ℝ,0≤t→t≤1→∃r:Law (Ground 3 3),IsPI r (fun _=>1/3)∧
      (∑x,gridProb r x*gridProd x)=(1-t)*x0+t*x1∧
      (∀s:ℝ,0≤s→s≤1/6→a*((1-t)*x0+t*x1-1/3)+b≤tvDistance (gridProb r) (massN pt (weight s)))∧
      ∃s:ℝ,0≤s∧s≤1/6∧tvDistance (gridProb r) (massN pt (weight s))=a*((1-t)*x0+t*x1-1/3)+b:=by
  intro t t0 t1
  let r:=fun x:SortedGrid 3=>(1-t)*p x+t*q x
  have rn:∀x,0≤r x:=fun x=>add_nonneg (mul_nonneg (sub_nonneg.mpr t1) (pn x)) (mul_nonneg t0 (qn x))
  have rm:GridMoments r:=by
    intro j
    unfold r
    rw [next_mix_sum,pm j,qm j]
    ring
  have C:(∑x,r x*gridProd x)=(1-t)*x0+t*x1:=by unfold r;rw [next_mix_sum,P,Q]
  have lo:x0≤∑x,r x*gridProd x:=by rw [C];nlinarith only [mul_nonneg t0 (sub_nonneg.mpr hx.le)]
  have hi:(∑x,r x*gridProd x)≤x1:=by rw [C];nlinarith only [mul_nonneg (sub_nonneg.mpr t1) (sub_nonneg.mpr hx.le)]
  obtain ⟨R,Rp,Re⟩:=gridMoments_realize (by decide:1 < 3) r rn rm
  have lower (s:ℝ)(s0:0≤s)(s1:s≤1/6):a*((1-t)*x0+t*x1-1/3)+b≤tvDistance (gridProb R) (massN pt (weight s)):=by
    have H:=(signReward_tv pt FiniteMinimum3.point_inj r rn (weight s)).1 sig
    have Wb:=Wc s s0 s1
    unfold r at H
    rw [next_mix_sum,S0,S1] at H
    rw [Re]
    linarith only [H,Wb]
  obtain ⟨s,s0,s1,U⟩:=upper r rn rm lo hi
  rw [C] at U
  refine ⟨R,Rp,by rw [Re];exact C,lower,s,s0,s1,?_⟩
  exact le_antisymm (by rwa [Re]) (lower s s0 s1)

/-- The normalized raw product moment is at most 13/7 for three bits. -/
theorem max_product (p:SortedGrid 3→ℝ)(pn:∀x,0≤p x)(mom:GridMoments p):
    (∑x,p x*gridProd x)≤13/7:=by
  have cert:∀x:SortedGrid 3,gridProd x≤∑i,(![18/7,-15/7,3/7,25/21]:Fin 4→ℝ) i*gridFeature x i:=by
    intro x
    have S:=toTriple_sorted x
    have B:=toTriple_le x
    let i:Fin 4:=⟨(toTriple x).1,by omega⟩
    let j:Fin 4:=⟨(toTriple x).2.1,by omega⟩
    let k:Fin 4:=⟨(toTriple x).2.2,by omega⟩
    have D:∀i j k:Fin 4,21*(i.val:ℤ)*j.val*k.val≤54-45*((i.val:ℤ)+j.val+k.val)+9*((i.val:ℤ)^2+(j.val:ℤ)^2+(k.val:ℤ)^2)+25*((i.val:ℤ)*j.val+(i.val:ℤ)*k.val+(j.val:ℤ)*k.val):=by decide +kernel
    have H:=D i j k
    have Hr:(21:ℝ)*(i.val:ℝ)*j.val*k.val≤54-45*((i.val:ℝ)+j.val+k.val)+9*((i.val:ℝ)^2+(j.val:ℝ)^2+(k.val:ℝ)^2)+25*((i.val:ℝ)*j.val+(i.val:ℝ)*k.val+(j.val:ℝ)*k.val):=by exact_mod_cast H
    dsimp [i,j,k] at Hr
    unfold gridProd gridFeature
    norm_num [Fin.sum_univ_succ,Fin.sum_univ_zero,tripleS,tripleD,tripleC,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]
    linarith only [Hr]
  have H:=affine_moment_bound p pn mom gridProd 0 (![18/7,-15/7,3/7,25/21]) (by intro x;simpa using cert x)
  norm_num [momentVector,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail] at H
  exact H

#print axioms mix_family_realized
#print axioms max_product
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global
