import MathProofs.OrderValueUniformActual
import Mathlib.Analysis.Convex.Function
namespace OrderValue
open Finset Filter Set Topology
noncomputable section

def signedProfile {n:ℕ}(w x:Fin n→ℝ)(t:ℝ):ℝ:=∑ i,w i*max (x i) t

def signedMean {n:ℕ}(w x:Fin n→ℝ):ℝ:=∑ i,w i*x i

theorem signedProfile_lip {n:ℕ}(w x:Fin n→ℝ)(wp:∀ i,0≤w i)(wm:∑ i,w i=1):
    StageLip (signedProfile w x):=by
  intro t u
  unfold signedProfile
  rw [←sum_sub_distrib]
  calc
    |∑ i,(w i*max (x i) t-w i*max (x i) u)|≤∑ i,|w i*max (x i) t-w i*max (x i) u|:=abs_sum_le_sum_abs _ _
    _≤∑ i,w i*|t-u|:=by
      apply sum_le_sum
      intro i _
      rw [←mul_sub,abs_mul,abs_of_nonneg (wp i)]
      apply mul_le_mul_of_nonneg_left _ (wp i)
      simpa only [max_comm (x i)] using abs_max_sub_max_le_abs t u (x i)
    _=|t-u|:=by rw [←sum_mul,wm,one_mul]

theorem signedProfile_cont {n:ℕ}(w x:Fin n→ℝ):Continuous (signedProfile w x):=by
  unfold signedProfile
  exact continuous_finset_sum _ (fun i _=>continuous_const.mul (continuous_const.max continuous_id))

theorem signedProfile_lower {n:ℕ}(w x:Fin n→ℝ)(wp:∀ i,0≤w i)(wm:∑ i,w i=1)(t:ℝ):
    signedMean w x≤signedProfile w x t ∧ t≤signedProfile w x t:=by
  constructor
  · exact sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (le_max_left _ _) (wp i))
  · calc
      t=∑ i,w i*t:=by rw [←sum_mul,wm,one_mul]
      _≤_:=sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (le_max_right _ _) (wp i))

theorem signedProfile_tails {n:ℕ}(w x:Fin n→ℝ)(wm:∑ i,w i=1):
    Tendsto (signedProfile w x) atBot (𝓝 (signedMean w x)) ∧
    Tendsto (fun t=>signedProfile w x t-t) atTop (𝓝 0):=by
  let M:=∑ i,|x i|
  have B:∀ i,|x i|≤M:=fun i=>single_le_sum (fun j _=>abs_nonneg (x j)) (mem_univ i)
  constructor
  · apply (tendsto_const_nhds : Tendsto (fun _ : ℝ=>signedMean w x) atBot _).congr'
    filter_upwards [eventually_le_atBot (-M)] with t ht
    unfold signedMean signedProfile
    apply sum_congr rfl
    intro i _
    rw [max_eq_left (show t≤x i by linarith only [ht,B i,neg_le_abs (x i)])]
  · apply (tendsto_const_nhds : Tendsto (fun _ : ℝ=>(0:ℝ)) atTop _).congr'
    filter_upwards [eventually_ge_atTop M] with t ht
    have Q:signedProfile w x t=t:=by
      unfold signedProfile
      calc
        _=∑ i,w i*t:=by
          apply sum_congr rfl
          intro i _
          rw [max_eq_right (show x i≤t by linarith only [B i,ht,le_abs_self (x i)])]
        _=t:=by rw [←sum_mul,wm,one_mul]
    rw [Q,sub_self]

theorem signedProfile_zero_one {n:ℕ}(w x:Fin n→ℝ)(wp:∀ i,0≤w i)(wm:∑ i,w i=1)(xp:∀ i,0≤x i):
    0≤signedProfile w x 0 ∧ signedProfile w x 0≤signedProfile w x 1 ∧
      1≤signedProfile w x 1 ∧ signedProfile w x 1≤signedProfile w x 0+1:=by
  refine ⟨(signedProfile_lower w x wp wm 0).2,?_,(signedProfile_lower w x wp wm 1).2,?_⟩
  · exact sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (max_le_max_left _ (by norm_num)) (wp i))
  · have H:=signedProfile_lip w x wp wm 1 0
    simp only [sub_zero,abs_one] at H
    linarith only [(abs_le.mp H).2]

def finiteExcess {n:ℕ}(w x:Fin n→ℝ)(z t:ℝ):ℝ:=z+∑ i,w i*max (x i-t) 0

theorem finiteExcess_properties {n:ℕ}(w x:Fin n→ℝ)(z:ℝ)(wp:∀ i,0≤w i)(zp:0≤z):
    Continuous (finiteExcess w x z) ∧ Antitone (finiteExcess w x z) ∧
    ConvexOn ℝ (univ:Set ℝ) (finiteExcess w x z) ∧
    (∀ t,0≤finiteExcess w x z t) ∧
    (∀ a b:ℝ,a≤b→finiteExcess w x z a-finiteExcess w x z b≤(∑ i,w i)*(b-a)):=by
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold finiteExcess
    exact continuous_const.add (continuous_finset_sum _ (fun i _=>continuous_const.mul ((continuous_const.sub continuous_id).max continuous_const)))
  · intro a b hab
    unfold finiteExcess
    exact add_le_add_left (sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (max_le_max_right _ (sub_le_sub_left hab _)) (wp i))) _
  · refine ⟨convex_univ,?_⟩
    intro a ha b hb u v hu hv huv
    simp only [smul_eq_mul]
    unfold finiteExcess
    have H:∀ i,max (x i-(u*a+v*b)) 0≤u*max (x i-a) 0+v*max (x i-b) 0:=by
      intro i
      apply max_le
      · nlinarith only [mul_le_mul_of_nonneg_left (le_max_left (x i-a) 0) hu,
          mul_le_mul_of_nonneg_left (le_max_left (x i-b) 0) hv, congrArg (fun q:ℝ=>q*x i) huv]
      · exact add_nonneg (mul_nonneg hu (le_max_right _ _)) (mul_nonneg hv (le_max_right _ _))
    have J:=sum_le_sum (fun i (_:i∈(univ:Finset (Fin n)))=>mul_le_mul_of_nonneg_left (H i) (wp i))
    have E:(∑ i,w i*(u*max (x i-a) 0+v*max (x i-b) 0))=u*(∑ i,w i*max (x i-a) 0)+v*(∑ i,w i*max (x i-b) 0):=by
      rw [mul_sum,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    rw [E] at J
    nlinarith only [J,congrArg (fun q:ℝ=>q*z) huv]
  · intro t
    exact add_nonneg zp (sum_nonneg (fun i _=>mul_nonneg (wp i) (le_max_right _ _)))
  · intro a b hab
    unfold finiteExcess
    have E:z+(∑ i,w i*max (x i-a) 0)-(z+∑ i,w i*max (x i-b) 0)=
        ∑ i,w i*(max (x i-a) 0-max (x i-b) 0):=by
      rw [show z+(∑ i,w i*max (x i-a) 0)-(z+∑ i,w i*max (x i-b) 0)=(∑ i,w i*max (x i-a) 0)-(∑ i,w i*max (x i-b) 0) by ring,←sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      ring
    rw [E,sum_mul]
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (wp i)
    have H:= (le_abs_self (max (x i-a) 0-max (x i-b) 0)).trans (abs_max_sub_max_le_abs (x i-a) (x i-b) 0)
    rwa [show x i-a-(x i-b)=b-a by ring,abs_of_nonneg (sub_nonneg.mpr hab)] at H

#print axioms signedProfile_lip
#print axioms signedProfile_cont
#print axioms signedProfile_lower
#print axioms signedProfile_tails
#print axioms signedProfile_zero_one
#print axioms finiteExcess_properties
end
end OrderValue
