import MathProofs.OrderValueCenteredShift
import MathProofs.OrderValueMovingKnotDirection
namespace OrderValue
open Filter Topology Finset
noncomputable section

def movingStageADeriv {n:ℕ}(D:FDirection n)(v d:ℝ):ℝ:=
  dDa D + clusterJet (dRegW D 0) (dRegX D 0) 0 v d
  - dLam D 0*max 0 v + dOff D 0 v

def movingStageBDeriv {n:ℕ}(D:FDirection n)(a v d:ℝ):ℝ:=
  (1-movingQ a)*clusterJet (dRegW D 1) (dRegX D 1) a v d+
  movingQ a*clusterJet (dRegW D 2) (dRegX D 2) (movingHi a) v d+
  dDq D*(max (movingHi a) v-max a v)-dLam D 1*movingB a v+
  dOff D 1 v+dZB D

def movingStageCDeriv {n:ℕ}(D:FDirection n)(v d:ℝ):ℝ:=
  clusterJet (dRegW D 3) (dRegX D 3) 1 v d-dLam D 2*max 1 v+dOff D 2 v+dZC D

theorem movingQ_tendsto {a:ℕ→ℝ}{a0:ℝ}(ha:Tendsto a atTop (𝓝 a0))(h:a0<2):
    Tendsto (fun k=>movingQ (a k)) atTop (𝓝 (movingQ a0)):=by
  unfold movingQ
  have H:Tendsto (fun k=>1-3*a k/2) atTop (𝓝 (1-3*a0/2)):=tendsto_const_nhds.sub ((ha.const_mul 3).div_const 2)
  have J:Tendsto (fun k=>1-a k/2) atTop (𝓝 (1-a0/2)):=tendsto_const_nhds.sub (ha.div_const 2)
  exact H.div J (by linarith)

theorem movingHi_tendsto {a:ℕ→ℝ}{a0:ℝ}(ha:Tendsto a atTop (𝓝 a0)):
    Tendsto (fun k=>movingHi (a k)) atTop (𝓝 (movingHi a0)):=by
  unfold movingHi
  exact tendsto_const_nhds.add (ha.div_const 2)

theorem moving_shift_jet {n:ℕ}(D:ℕ→FDirection n)(d0:FDirection n)(K:ℝ)
    (e a b f:ℕ→ℝ)(x v d:ℝ)(i:Fin 4)
    (h:∀ᶠ k in atTop,DirectionValid (D k) K)(hd:DirectionValid d0 K)
    (hv:∀ j,Tendsto (fun k=>D k j) atTop (𝓝 (d0 j)))
    (ha:Tendsto a atTop (𝓝 x))(J:CenteredJet e b f v d)
    (ep:∀ᶠ k in atTop,0<e k)(et:Tendsto e atTop (𝓝 0))
    (tie:v=x→∀ᶠ k in atTop,a k=b k):
    CenteredJet e (fun k=>max (a k) (b k))
      (fun k=>dShift (D k) i (a k) (e k) (f k)) (max x v)
      (clusterJet (dRegW d0 i) (dRegX d0 i) x v d):=
  centered_shifted_finite (fun k=>dRegW (D k) i) (fun k=>dRegX (D k) i)
    (dRegW d0 i) (dRegX d0 i) e a b f x v d
    (fun j=>hv _) (fun j=>hv _) (h.mono fun _ h=>h.regW_mass i) (hd.regW_mass i) ha J ep et tie

theorem moving_off_jet {n:ℕ}(D:ℕ→FDirection n)(d0:FDirection n)
    (e b f:ℕ→ℝ)(v d:ℝ)(i:Fin 3)
    (hv:∀ j,Tendsto (fun k=>D k j) atTop (𝓝 (d0 j)))
    (J:CenteredJet e b f v d)(ep:∀ᶠ k in atTop,0<e k)(et:Tendsto e atTop (𝓝 0)):
    CenteredJet e (fun _=>0) (fun k=>e k*dOff (D k) i (f k)) 0 (dOff d0 i v):=by
  have L:=finite_off_tendsto (fun k=>dOffW (D k) i) (fun k=>dOffX (D k) i)
    (dOffW d0 i) (dOffX d0 i) f v (fun j=>hv _) (fun j=>hv _) (J.actual ep et)
  simpa only [zero_add] using CenteredJet.affine (b:=fun _=>0) tendsto_const_nhds L ep

theorem moving_rate_jet {n:ℕ}(D:ℕ→FDirection n)(d0:FDirection n)(e:ℕ→ℝ)(i:Fin 3)
    (hv:∀ j,Tendsto (fun k=>D k j) atTop (𝓝 (d0 j)))
    (ep:∀ᶠ k in atTop,0<e k):
    CenteredJet e (fun _=>1) (fun k=>1-e k*dLam (D k) i) 1 (-dLam d0 i):=by
  have L:Tendsto (fun k=>dLam (D k) i) atTop (𝓝 (dLam d0 i)):=tendsto_finset_sum _ (fun j _=>hv _)
  have H:=CenteredJet.affine (b:=fun _=>(0:ℝ)) tendsto_const_nhds L ep
  simpa only [zero_add,sub_zero,zero_sub] using (centeredJet_const e 1).sub H

theorem moving_stageA_jet {n:ℕ}(D:ℕ→FDirection n)(d0:FDirection n)(K:ℝ)
    (e a b f:ℕ→ℝ)(a0 v d:ℝ)
    (h:∀ᶠ k in atTop,DirectionValid (D k) K)(hd:DirectionValid d0 K)
    (hv:∀ j,Tendsto (fun k=>D k j) atTop (𝓝 (d0 j)))
    (ha:Tendsto a atTop (𝓝 a0))(J:CenteredJet e b f v d)
    (ep:∀ᶠ k in atTop,0<e k)(et:Tendsto e atTop (𝓝 0))
    (tie:v=0→∀ᶠ k in atTop,0=b k):
    CenteredJet e (fun k=>movingA (a k) (b k))
      (fun k=>movingCompactA (a k) (D k) (e k) (f k)) (movingA a0 v)
      (movingStageADeriv d0 v d):=by
  have S:=moving_shift_jet D d0 K e (fun _=>0) b f 0 v d 0 h hd hv tendsto_const_nhds J ep et tie
  have M:CenteredJet e a (fun k=>a k+e k*dDa (D k)) a0 (dDa d0):=CenteredJet.affine ha (hv _) ep
  have T:=(moving_rate_jet D d0 e 0 hv ep).mul S ep et
  have A:=(M.add T).add (moving_off_jet D d0 e b f v d 0 hv J ep et)
  unfold movingA movingStageADeriv movingCompactA
  convert A using 1 <;> (try funext k) <;> ring

theorem moving_stageB_jet {n:ℕ}(D:ℕ→FDirection n)(d0:FDirection n)(K:ℝ)
    (e a b f:ℕ→ℝ)(a0 v d:ℝ)
    (h:∀ᶠ k in atTop,DirectionValid (D k) K)(hd:DirectionValid d0 K)
    (hv:∀ j,Tendsto (fun k=>D k j) atTop (𝓝 (d0 j)))
    (ha:Tendsto a atTop (𝓝 a0))(ha0:a0<2)(J:CenteredJet e b f v d)
    (ep:∀ᶠ k in atTop,0<e k)(et:Tendsto e atTop (𝓝 0))
    (tieL:v=a0→∀ᶠ k in atTop,a k=b k)
    (tieH:v=movingHi a0→∀ᶠ k in atTop,movingHi (a k)=b k):
    CenteredJet e (fun k=>movingB (a k) (b k))
      (fun k=>movingCompactB (a k) (D k) (e k) (f k)) (movingB a0 v)
      (movingStageBDeriv d0 a0 v d):=by
  have L:=moving_shift_jet D d0 K e a b f a0 v d 1 h hd hv ha J ep et tieL
  have H:=moving_shift_jet D d0 K e (fun k=>movingHi (a k)) b f (movingHi a0) v d 2 h hd hv (movingHi_tendsto ha) J ep et tieH
  have Q:CenteredJet e (fun k=>movingQ (a k)) (fun k=>movingQ (a k)+e k*dDq (D k)) (movingQ a0) (dDq d0):=
    CenteredJet.affine (movingQ_tendsto ha ha0) (hv _) ep
  have Mix:=(((centeredJet_const e 1).sub Q).mul L ep et).add (Q.mul H ep et)
  have R:=(moving_rate_jet D d0 e 1 hv ep).mul Mix ep et
  have Z:CenteredJet e (fun _=>0) (fun k=>e k*dZB (D k)) 0 (dZB d0):=by
    simpa only [zero_add] using CenteredJet.affine (b:=fun _=>0) tendsto_const_nhds (hv (.inr 2)) ep
  have M:=(R.add (moving_off_jet D d0 e b f v d 1 hv J ep et)).add Z
  unfold movingStageBDeriv movingCompactB movingB
  convert M using 1 <;> (try funext k) <;> ring

theorem moving_stageC_jet {n:ℕ}(D:ℕ→FDirection n)(d0:FDirection n)(K:ℝ)
    (e b f:ℕ→ℝ)(v d:ℝ)
    (h:∀ᶠ k in atTop,DirectionValid (D k) K)(hd:DirectionValid d0 K)
    (hv:∀ j,Tendsto (fun k=>D k j) atTop (𝓝 (d0 j)))
    (J:CenteredJet e b f v d)(ep:∀ᶠ k in atTop,0<e k)(et:Tendsto e atTop (𝓝 0))
    (tie:v=1→∀ᶠ k in atTop,1=b k):
    CenteredJet e (fun k=>baseC (b k))
      (fun k=>compactC (D k) (e k) (f k)) (baseC v) (movingStageCDeriv d0 v d):=by
  have S:=moving_shift_jet D d0 K e (fun _=>1) b f 1 v d 3 h hd hv tendsto_const_nhds J ep et tie
  have R:=(moving_rate_jet D d0 e 2 hv ep).mul S ep et
  have Z:CenteredJet e (fun _=>0) (fun k=>e k*dZC (D k)) 0 (dZC d0):=by
    simpa only [zero_add] using CenteredJet.affine (b:=fun _=>0) tendsto_const_nhds (hv (.inr 3)) ep
  have M:=(R.add (moving_off_jet D d0 e b f v d 2 hv J ep et)).add Z
  unfold baseC compactC movingStageCDeriv
  convert M using 1 <;> (try funext k) <;> ring

theorem centered_fourth_positive (g:ℕ→ℝ→ℝ)(e b f:ℕ→ℝ)(v d G:ℝ)
    (J:CenteredJet e b f v d)(vp:0<v)(ep:∀ᶠ k in atTop,0<e k)(et:Tendsto e atTop (𝓝 0))
    (gp:∀ᶠ k in atTop,FourthProfile (g k))(gt:Tendsto (fun k=>g k v) atTop (𝓝 G)):
    CenteredJet e (fun k=>baseD (b k)) (fun k=>jointStageD (g k) (e k) (f k)) (baseD v) (d+G):=by
  have fv:=J.actual ep et
  have clos:∀ᶠ k in atTop,|g k (f k)-g k v|≤|f k-v|/(v/2):=by
    filter_upwards [gp,fv.eventually_const_lt (show v/2<v by linarith)] with k hg hf
    exact fourth_profile_lipschitz_positive (g k) hg (by linarith) hf.le (by linarith)
  have zero:Tendsto (fun k=>g k (f k)-g k v) atTop (𝓝 0):=by
    apply squeeze_zero_norm' (f:=fun k=>g k (f k)-g k v) (a:=fun k=>|f k-v|/(v/2))
    · exact clos.mono fun k h=>by simpa only [Real.norm_eq_abs] using h
    · simpa using ((fv.sub (tendsto_const_nhds (x:=v))).abs.div_const (v/2))
  have L:Tendsto (fun k=>g k (f k)) atTop (𝓝 G):=by
    have H:=zero.add gt
    simpa only [sub_add_cancel,zero_add] using H
  have A:CenteredJet e (fun _=>0) (fun k=>e k*g k (f k)) 0 G:=by
    simpa only [zero_add] using CenteredJet.affine (b:=fun _=>0) tendsto_const_nhds L ep
  have M:=J.add A
  refine ⟨?_,?_⟩
  · have H:=J.base.congr' ((J.base.eventually_const_lt vp).mono fun k hh=>by
      change b k=max 0 (b k);rw [max_eq_right hh.le])
    simpa [baseD,max_eq_right vp.le] using H
  · refine M.delta.congr' ?_
    filter_upwards [J.base.eventually_const_lt vp] with k hb
    simp [jointStageD,baseD,max_eq_right hb.le]

theorem centered_fourth_terminal (g:ℕ→ℝ→ℝ)(e:ℕ→ℝ)
    (ep:∀ᶠ k in atTop,0<e k)(gp:∀ᶠ k in atTop,FourthProfile (g k)):
    CenteredJet e (fun _=>baseD 0) (fun k=>jointStageD (g k) (e k) 0) 0 1:=by
  refine ⟨by simp [baseD],?_⟩
  have H:CenteredJet e (fun _=>(0:ℝ)) (fun k=>0+e k*1) 0 1:=CenteredJet.affine tendsto_const_nhds tendsto_const_nhds ep
  exact (H.congr (by simp [baseD]) (by filter_upwards [gp] with k hg;simp [jointStageD,hg.2.1])).delta

#print axioms moving_stageA_jet
#print axioms moving_stageB_jet
#print axioms moving_stageC_jet
#print axioms centered_fourth_positive
#print axioms centered_fourth_terminal
end
end OrderValue
