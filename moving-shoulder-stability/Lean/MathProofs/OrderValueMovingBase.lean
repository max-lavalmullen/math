import MathProofs.OrderValueBaseGuards
namespace OrderValue
open Set
noncomputable section
set_option maxHeartbeats 8000000

def movingQ (a:ℝ):ℝ:=(1-3*a/2)/(1-a/2)
def movingHi (a:ℝ):ℝ:=1+a/2
def movingA (a t:ℝ):ℝ:=a+max 0 t
def movingB (a t:ℝ):ℝ:=(1-movingQ a)*max a t+movingQ a*max (movingHi a) t

theorem moving_weight_bounds (a:ℝ)(al:53/100≤a)(au:a≤56/100): (1:ℝ)/5<movingQ a ∧ movingQ a<3/10:=by
  have p:0<1-a/2:=by linarith
  unfold movingQ
  constructor
  · apply (lt_div_iff₀ p).mpr;linarith
  · apply (div_lt_iff₀ p).mpr;linarith

theorem moving_middle_mean (a:ℝ)(au:a≤56/100):
    (1-movingQ a)*a+movingQ a*movingHi a=1-a/2:=by
  have p:1-a/2≠0:=by linarith
  calc
    _ = a+movingQ a*(movingHi a-a) := by ring
    _ = a+(1-3*a/2) := by
      rw [show movingHi a-a=1-a/2 by unfold movingHi;ring]
      unfold movingQ
      rw [div_mul_cancel₀ _ p]
    _ = _ := by ring

/-- All base cutoffs have explicit polynomial expressions and uniform
separation throughout the moving one-parameter shoulder. -/
theorem moving_panel_table (a:ℝ)(al:53/100≤a)(au:a≤56/100):
    (∀ i:Fin 19, let t:=fourPanel (movingB a) baseC baseD i;t=0 ∨ (1:ℝ)/5≤|t-0|) ∧
    (∀ i:Fin 19, let t:=fourPanel (movingA a) baseC baseD i;t=a ∨ (1:ℝ)/5≤|t-a|) ∧
    (∀ i:Fin 19, let t:=fourPanel (movingA a) baseC baseD i;t=movingHi a ∨ (1:ℝ)/5≤|t-movingHi a|) ∧
    (∀ i:Fin 19, let t:=fourPanel (movingA a) (movingB a) baseD i;t=1 ∨ (1:ℝ)/5≤|t-1|) ∧
    h4F (movingA a) (movingB a) baseC baseD = (9*a^2-2*a-24)/(12*a-24) ∧
    r4F (movingA a) (movingB a) baseC baseD = (13*a^2-6*a-24)/(12*a-24):=by
  obtain ⟨ql,qu⟩:=moving_weight_bounds a al au
  have aq0: (53:ℝ)/500≤a*movingQ a:=by nlinarith only [mul_le_mul (show (53:ℝ)/100≤a from al) ql.le (by norm_num:0≤(1:ℝ)/5) (show 0≤a by linarith)]
  have aq1:a*movingQ a≤(168:ℝ)/1000:=by nlinarith only [mul_le_mul au qu.le (show 0≤movingQ a by linarith) (by norm_num:0≤(56:ℝ)/100)]
  have mean:=moving_middle_mean a au
  have qe:movingQ a*(2-a)=2-3*a:=by unfold movingQ;rw [show 2-a=2*(1-a/2) by ring,mul_comm 2 (1-a/2),←mul_assoc,div_mul_cancel₀ _ (by linarith)] <;> ring

  have J1: (0:ℝ)=(0:ℝ):=by norm_num
  have J0:movingB a ((0:ℝ))=((1:ℝ)+((-1:ℝ)/2)*(a)):=by
    rw [J1]
    unfold movingB
    rw [max_eq_left (show (0:ℝ)≤a by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    rw [max_eq_left (show (0:ℝ)≤movingHi a by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    rw [mean] <;> ring
  have J2:baseC ((0:ℝ))=((1:ℝ)):=by
    rw [J1]
    unfold baseC;rw [max_eq_left (show (0:ℝ)≤(1:ℝ) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J3:baseD ((0:ℝ))=(0:ℝ):=by
    rw [J1]
    unfold baseD;rw [max_eq_right (show (0:ℝ)≤(0:ℝ) by nlinarith only [al,au,ql,qu,aq0,aq1])]
  have J4:movingB a (baseC ((0:ℝ)))=((1:ℝ)+((1:ℝ)/2)*(a)*(movingQ a)):=by
    rw [J2]
    unfold movingB
    rw [max_eq_right (show a≤((1:ℝ)) by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    rw [max_eq_left (show ((1:ℝ))≤movingHi a by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    try unfold movingHi
    ring
  have J5:movingB a (baseD ((0:ℝ)))=((1:ℝ)+((-1:ℝ)/2)*(a)):=by
    rw [J3]
    unfold movingB
    rw [max_eq_left (show (0:ℝ)≤a by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    rw [max_eq_left (show (0:ℝ)≤movingHi a by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    rw [mean] <;> ring
  have J6:baseC (movingB a ((0:ℝ)))=((1:ℝ)):=by
    rw [J0]
    unfold baseC;rw [max_eq_left (show ((1:ℝ)+((-1:ℝ)/2)*(a))≤(1:ℝ) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J7:baseC (baseD ((0:ℝ)))=((1:ℝ)):=by
    rw [J3]
    unfold baseC;rw [max_eq_left (show (0:ℝ)≤(1:ℝ) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J8:baseD (movingB a ((0:ℝ)))=((1:ℝ)+((-1:ℝ)/2)*(a)):=by
    rw [J0]
    unfold baseD;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)+((-1:ℝ)/2)*(a)) by nlinarith only [al,au,ql,qu,aq0,aq1])]
  have J9:baseD (baseC ((0:ℝ)))=((1:ℝ)):=by
    rw [J2]
    unfold baseD;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)) by nlinarith only [al,au,ql,qu,aq0,aq1])]
  have J10:((movingB a (baseC ((0:ℝ))))+(baseC (movingB a ((0:ℝ)))))/2=((1:ℝ)+((1:ℝ)/4)*(a)*(movingQ a)):=by
    rw [J4,J6]
    ring
  have J11:((movingB a (baseD ((0:ℝ))))+(baseD (movingB a ((0:ℝ)))))/2=((1:ℝ)+((-1:ℝ)/2)*(a)):=by
    rw [J5,J8]
    ring
  have J12:((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2=((1:ℝ)):=by
    rw [J7,J9]
    ring
  have J13:movingB a (baseC (baseD ((0:ℝ))))=((1:ℝ)+((1:ℝ)/2)*(a)*(movingQ a)):=by
    rw [J7]
    unfold movingB
    rw [max_eq_right (show a≤((1:ℝ)) by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    rw [max_eq_left (show ((1:ℝ))≤movingHi a by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    try unfold movingHi
    ring
  have J14:movingB a (baseD (baseC ((0:ℝ))))=((1:ℝ)+((1:ℝ)/2)*(a)*(movingQ a)):=by
    rw [J9]
    unfold movingB
    rw [max_eq_right (show a≤((1:ℝ)) by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    rw [max_eq_left (show ((1:ℝ))≤movingHi a by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    try unfold movingHi
    ring
  have J15:baseC (movingB a (baseD ((0:ℝ))))=((1:ℝ)):=by
    rw [J5]
    unfold baseC;rw [max_eq_left (show ((1:ℝ)+((-1:ℝ)/2)*(a))≤(1:ℝ) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J16:baseC (baseD (movingB a ((0:ℝ))))=((1:ℝ)):=by
    rw [J8]
    unfold baseC;rw [max_eq_left (show ((1:ℝ)+((-1:ℝ)/2)*(a))≤(1:ℝ) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J17:baseD (movingB a (baseC ((0:ℝ))))=((1:ℝ)+((1:ℝ)/2)*(a)*(movingQ a)):=by
    rw [J4]
    unfold baseD;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)+((1:ℝ)/2)*(a)*(movingQ a)) by nlinarith only [al,au,ql,qu,aq0,aq1])]
  have J18:baseD (baseC (movingB a ((0:ℝ))))=((1:ℝ)):=by
    rw [J6]
    unfold baseD;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)) by nlinarith only [al,au,ql,qu,aq0,aq1])]
  have J20:movingB a (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2)=((1:ℝ)+((1:ℝ)/2)*(a)*(movingQ a)):=by
    rw [J12]
    unfold movingB
    rw [max_eq_right (show a≤((1:ℝ)) by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    rw [max_eq_left (show ((1:ℝ))≤movingHi a by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    try unfold movingHi
    ring
  have J22:((baseD (movingB a ((0:ℝ))))+(movingB a (baseD ((0:ℝ)))))/2=((1:ℝ)+((-1:ℝ)/2)*(a)):=by
    rw [J8,J5]
    ring
  have J21:baseC (((baseD (movingB a ((0:ℝ))))+(movingB a (baseD ((0:ℝ)))))/2)=((1:ℝ)):=by
    rw [J22]
    unfold baseC;rw [max_eq_left (show ((1:ℝ)+((-1:ℝ)/2)*(a))≤(1:ℝ) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J23:baseD (((movingB a (baseC ((0:ℝ))))+(baseC (movingB a ((0:ℝ)))))/2)=((1:ℝ)+((1:ℝ)/4)*(a)*(movingQ a)):=by
    rw [J10]
    unfold baseD;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)+((1:ℝ)/4)*(a)*(movingQ a)) by nlinarith only [al,au,ql,qu,aq0,aq1])]
  have J19:((movingB a (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (movingB a ((0:ℝ))))+(movingB a (baseD ((0:ℝ)))))/2))+(baseD (((movingB a (baseC ((0:ℝ))))+(baseC (movingB a ((0:ℝ)))))/2)))/3=((1:ℝ)+((1:ℝ)/4)*(a)*(movingQ a)):=by
    rw [J20,J21,J23]
    ring
  have J24:movingA a ((0:ℝ))=((1:ℝ)*(a)):=by
    rw [J1]
    unfold movingA;rw [max_eq_right (show (0:ℝ)≤(0:ℝ) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J25:movingA a (baseC ((0:ℝ)))=((1:ℝ)+(1:ℝ)*(a)):=by
    rw [J2]
    unfold movingA;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J26:movingA a (baseD ((0:ℝ)))=((1:ℝ)*(a)):=by
    rw [J3]
    unfold movingA;rw [max_eq_right (show (0:ℝ)≤(0:ℝ) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J27:baseC (movingA a ((0:ℝ)))=((1:ℝ)):=by
    rw [J24]
    unfold baseC;rw [max_eq_left (show ((1:ℝ)*(a))≤(1:ℝ) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J28:baseD (movingA a ((0:ℝ)))=((1:ℝ)*(a)):=by
    rw [J24]
    unfold baseD;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)*(a)) by nlinarith only [al,au,ql,qu,aq0,aq1])]
  have J29:((movingA a (baseC ((0:ℝ))))+(baseC (movingA a ((0:ℝ)))))/2=((1:ℝ)+((1:ℝ)/2)*(a)):=by
    rw [J25,J27]
    ring
  have J30:((movingA a (baseD ((0:ℝ))))+(baseD (movingA a ((0:ℝ)))))/2=((1:ℝ)*(a)):=by
    rw [J26,J28]
    ring
  have J31:movingA a (baseC (baseD ((0:ℝ))))=((1:ℝ)+(1:ℝ)*(a)):=by
    rw [J7]
    unfold movingA;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J32:movingA a (baseD (baseC ((0:ℝ))))=((1:ℝ)+(1:ℝ)*(a)):=by
    rw [J9]
    unfold movingA;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J33:baseC (movingA a (baseD ((0:ℝ))))=((1:ℝ)):=by
    rw [J26]
    unfold baseC;rw [max_eq_left (show ((1:ℝ)*(a))≤(1:ℝ) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J34:baseC (baseD (movingA a ((0:ℝ))))=((1:ℝ)):=by
    rw [J28]
    unfold baseC;rw [max_eq_left (show ((1:ℝ)*(a))≤(1:ℝ) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J35:baseD (movingA a (baseC ((0:ℝ))))=((1:ℝ)+(1:ℝ)*(a)):=by
    rw [J25]
    unfold baseD;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)+(1:ℝ)*(a)) by nlinarith only [al,au,ql,qu,aq0,aq1])]
  have J36:baseD (baseC (movingA a ((0:ℝ))))=((1:ℝ)):=by
    rw [J27]
    unfold baseD;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)) by nlinarith only [al,au,ql,qu,aq0,aq1])]
  have J38:movingA a (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2)=((1:ℝ)+(1:ℝ)*(a)):=by
    rw [J12]
    unfold movingA;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J40:((baseD (movingA a ((0:ℝ))))+(movingA a (baseD ((0:ℝ)))))/2=((1:ℝ)*(a)):=by
    rw [J28,J26]
    ring
  have J39:baseC (((baseD (movingA a ((0:ℝ))))+(movingA a (baseD ((0:ℝ)))))/2)=((1:ℝ)):=by
    rw [J40]
    unfold baseC;rw [max_eq_left (show ((1:ℝ)*(a))≤(1:ℝ) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J41:baseD (((movingA a (baseC ((0:ℝ))))+(baseC (movingA a ((0:ℝ)))))/2)=((1:ℝ)+((1:ℝ)/2)*(a)):=by
    rw [J29]
    unfold baseD;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)+((1:ℝ)/2)*(a)) by nlinarith only [al,au,ql,qu,aq0,aq1])]
  have J37:((movingA a (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (movingA a ((0:ℝ))))+(movingA a (baseD ((0:ℝ)))))/2))+(baseD (((movingA a (baseC ((0:ℝ))))+(baseC (movingA a ((0:ℝ)))))/2)))/3=((1:ℝ)+((1:ℝ)/2)*(a)):=by
    rw [J38,J39,J41]
    ring
  have J42:movingA a (movingB a ((0:ℝ)))=((1:ℝ)+((1:ℝ)/2)*(a)):=by
    rw [J0]
    unfold movingA;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)+((-1:ℝ)/2)*(a)) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J43:movingB a (movingA a ((0:ℝ)))=((1:ℝ)+((-1:ℝ)/2)*(a)):=by
    rw [J24]
    unfold movingB
    rw [max_eq_left (show ((1:ℝ)*(a))≤a by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    rw [max_eq_left (show ((1:ℝ)*(a))≤movingHi a by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    rw [mean] <;> ring
  have J44:((movingA a (movingB a ((0:ℝ))))+(movingB a (movingA a ((0:ℝ)))))/2=((1:ℝ)):=by
    rw [J42,J43]
    ring
  have J45:movingA a (movingB a (baseD ((0:ℝ))))=((1:ℝ)+((1:ℝ)/2)*(a)):=by
    rw [J5]
    unfold movingA;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)+((-1:ℝ)/2)*(a)) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J46:movingA a (baseD (movingB a ((0:ℝ))))=((1:ℝ)+((1:ℝ)/2)*(a)):=by
    rw [J8]
    unfold movingA;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)+((-1:ℝ)/2)*(a)) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J47:movingB a (movingA a (baseD ((0:ℝ))))=((1:ℝ)+((-1:ℝ)/2)*(a)):=by
    rw [J26]
    unfold movingB
    rw [max_eq_left (show ((1:ℝ)*(a))≤a by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    rw [max_eq_left (show ((1:ℝ)*(a))≤movingHi a by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    rw [mean] <;> ring
  have J48:movingB a (baseD (movingA a ((0:ℝ))))=((1:ℝ)+((-1:ℝ)/2)*(a)):=by
    rw [J28]
    unfold movingB
    rw [max_eq_left (show ((1:ℝ)*(a))≤a by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    rw [max_eq_left (show ((1:ℝ)*(a))≤movingHi a by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    rw [mean] <;> ring
  have J49:baseD (movingA a (movingB a ((0:ℝ))))=((1:ℝ)+((1:ℝ)/2)*(a)):=by
    rw [J42]
    unfold baseD;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)+((1:ℝ)/2)*(a)) by nlinarith only [al,au,ql,qu,aq0,aq1])]
  have J50:baseD (movingB a (movingA a ((0:ℝ))))=((1:ℝ)+((-1:ℝ)/2)*(a)):=by
    rw [J43]
    unfold baseD;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)+((-1:ℝ)/2)*(a)) by nlinarith only [al,au,ql,qu,aq0,aq1])]
  have J52:movingA a (((movingB a (baseD ((0:ℝ))))+(baseD (movingB a ((0:ℝ)))))/2)=((1:ℝ)+((1:ℝ)/2)*(a)):=by
    rw [J11]
    unfold movingA;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)+((-1:ℝ)/2)*(a)) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J53:movingB a (((baseD (movingA a ((0:ℝ))))+(movingA a (baseD ((0:ℝ)))))/2)=((1:ℝ)+((-1:ℝ)/2)*(a)):=by
    rw [J40]
    unfold movingB
    rw [max_eq_left (show ((1:ℝ)*(a))≤a by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    rw [max_eq_left (show ((1:ℝ)*(a))≤movingHi a by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    rw [mean] <;> ring
  have J54:baseD (((movingA a (movingB a ((0:ℝ))))+(movingB a (movingA a ((0:ℝ)))))/2)=((1:ℝ)):=by
    rw [J44]
    unfold baseD;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)) by nlinarith only [al,au,ql,qu,aq0,aq1])]
  have J51:((movingA a (((movingB a (baseD ((0:ℝ))))+(baseD (movingB a ((0:ℝ)))))/2))+(movingB a (((baseD (movingA a ((0:ℝ))))+(movingA a (baseD ((0:ℝ)))))/2))+(baseD (((movingA a (movingB a ((0:ℝ))))+(movingB a (movingA a ((0:ℝ)))))/2)))/3=((1:ℝ)):=by
    rw [J52,J53,J54]
    ring
  have J55:movingA a (movingB a (baseC ((0:ℝ))))=((1:ℝ)+(1:ℝ)*(a)+((1:ℝ)/2)*(a)*(movingQ a)):=by
    rw [J4]
    unfold movingA;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)+((1:ℝ)/2)*(a)*(movingQ a)) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J56:movingA a (baseC (movingB a ((0:ℝ))))=((1:ℝ)+(1:ℝ)*(a)):=by
    rw [J6]
    unfold movingA;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J57:movingB a (movingA a (baseC ((0:ℝ))))=((1:ℝ)+(1:ℝ)*(a)):=by
    rw [J25]
    unfold movingB
    rw [max_eq_right (show a≤((1:ℝ)+(1:ℝ)*(a)) by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    rw [max_eq_right (show movingHi a≤((1:ℝ)+(1:ℝ)*(a)) by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    try unfold movingHi
    ring
  have J58:movingB a (baseC (movingA a ((0:ℝ))))=((1:ℝ)+((1:ℝ)/2)*(a)*(movingQ a)):=by
    rw [J27]
    unfold movingB
    rw [max_eq_right (show a≤((1:ℝ)) by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    rw [max_eq_left (show ((1:ℝ))≤movingHi a by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    try unfold movingHi
    ring
  have J59:baseC (movingA a (movingB a ((0:ℝ))))=((1:ℝ)+((1:ℝ)/2)*(a)):=by
    rw [J42]
    unfold baseC;rw [max_eq_right (show (1:ℝ)≤((1:ℝ)+((1:ℝ)/2)*(a)) by nlinarith only [al,au,ql,qu,aq0,aq1])]
  have J60:baseC (movingB a (movingA a ((0:ℝ))))=((1:ℝ)):=by
    rw [J43]
    unfold baseC;rw [max_eq_left (show ((1:ℝ)+((-1:ℝ)/2)*(a))≤(1:ℝ) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J62:movingA a (((movingB a (baseC ((0:ℝ))))+(baseC (movingB a ((0:ℝ)))))/2)=((1:ℝ)+(1:ℝ)*(a)+((1:ℝ)/4)*(a)*(movingQ a)):=by
    rw [J10]
    unfold movingA;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)+((1:ℝ)/4)*(a)*(movingQ a)) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J64:((baseC (movingA a ((0:ℝ))))+(movingA a (baseC ((0:ℝ)))))/2=((1:ℝ)+((1:ℝ)/2)*(a)):=by
    rw [J27,J25]
    ring
  have J63:movingB a (((baseC (movingA a ((0:ℝ))))+(movingA a (baseC ((0:ℝ)))))/2)=((1:ℝ)+((1:ℝ)/2)*(a)):=by
    rw [J64]
    unfold movingB
    rw [max_eq_right (show a≤((1:ℝ)+((1:ℝ)/2)*(a)) by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    rw [max_eq_left (show ((1:ℝ)+((1:ℝ)/2)*(a))≤movingHi a by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    try unfold movingHi
    ring
  have J65:baseC (((movingA a (movingB a ((0:ℝ))))+(movingB a (movingA a ((0:ℝ)))))/2)=((1:ℝ)):=by
    rw [J44]
    unfold baseC;rw [max_eq_left (show ((1:ℝ))≤(1:ℝ) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J61:((movingA a (((movingB a (baseC ((0:ℝ))))+(baseC (movingB a ((0:ℝ)))))/2))+(movingB a (((baseC (movingA a ((0:ℝ))))+(movingA a (baseC ((0:ℝ)))))/2))+(baseC (((movingA a (movingB a ((0:ℝ))))+(movingB a (movingA a ((0:ℝ)))))/2)))/3=((1:ℝ)+((1:ℝ)/2)*(a)+((1:ℝ)/12)*(a)*(movingQ a)):=by
    rw [J62,J63,J65]
    ring
  have J67:movingA a (((movingB a (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (movingB a ((0:ℝ))))+(movingB a (baseD ((0:ℝ)))))/2))+(baseD (((movingB a (baseC ((0:ℝ))))+(baseC (movingB a ((0:ℝ)))))/2)))/3)=((1:ℝ)+(1:ℝ)*(a)+((1:ℝ)/4)*(a)*(movingQ a)):=by
    rw [J19]
    unfold movingA;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)+((1:ℝ)/4)*(a)*(movingQ a)) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J68:movingB a (((movingA a (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (movingA a ((0:ℝ))))+(movingA a (baseD ((0:ℝ)))))/2))+(baseD (((movingA a (baseC ((0:ℝ))))+(baseC (movingA a ((0:ℝ)))))/2)))/3)=((1:ℝ)+((1:ℝ)/2)*(a)):=by
    rw [J37]
    unfold movingB
    rw [max_eq_right (show a≤((1:ℝ)+((1:ℝ)/2)*(a)) by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    rw [max_eq_left (show ((1:ℝ)+((1:ℝ)/2)*(a))≤movingHi a by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    try unfold movingHi
    ring
  have J69:baseC (((movingA a (((movingB a (baseD ((0:ℝ))))+(baseD (movingB a ((0:ℝ)))))/2))+(movingB a (((baseD (movingA a ((0:ℝ))))+(movingA a (baseD ((0:ℝ)))))/2))+(baseD (((movingA a (movingB a ((0:ℝ))))+(movingB a (movingA a ((0:ℝ)))))/2)))/3)=((1:ℝ)):=by
    rw [J51]
    unfold baseC;rw [max_eq_left (show ((1:ℝ))≤(1:ℝ) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J70:baseD (((movingA a (((movingB a (baseC ((0:ℝ))))+(baseC (movingB a ((0:ℝ)))))/2))+(movingB a (((baseC (movingA a ((0:ℝ))))+(movingA a (baseC ((0:ℝ)))))/2))+(baseC (((movingA a (movingB a ((0:ℝ))))+(movingB a (movingA a ((0:ℝ)))))/2)))/3)=((1:ℝ)+((1:ℝ)/2)*(a)+((1:ℝ)/12)*(a)*(movingQ a)):=by
    rw [J61]
    unfold baseD;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)+((1:ℝ)/2)*(a)+((1:ℝ)/12)*(a)*(movingQ a)) by nlinarith only [al,au,ql,qu,aq0,aq1])]
  have J66:((movingA a (((movingB a (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (movingB a ((0:ℝ))))+(movingB a (baseD ((0:ℝ)))))/2))+(baseD (((movingB a (baseC ((0:ℝ))))+(baseC (movingB a ((0:ℝ)))))/2)))/3))+(movingB a (((movingA a (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (movingA a ((0:ℝ))))+(movingA a (baseD ((0:ℝ)))))/2))+(baseD (((movingA a (baseC ((0:ℝ))))+(baseC (movingA a ((0:ℝ)))))/2)))/3))+(baseC (((movingA a (((movingB a (baseD ((0:ℝ))))+(baseD (movingB a ((0:ℝ)))))/2))+(movingB a (((baseD (movingA a ((0:ℝ))))+(movingA a (baseD ((0:ℝ)))))/2))+(baseD (((movingA a (movingB a ((0:ℝ))))+(movingB a (movingA a ((0:ℝ)))))/2)))/3))+(baseD (((movingA a (((movingB a (baseC ((0:ℝ))))+(baseC (movingB a ((0:ℝ)))))/2))+(movingB a (((baseC (movingA a ((0:ℝ))))+(movingA a (baseC ((0:ℝ)))))/2))+(baseC (((movingA a (movingB a ((0:ℝ))))+(movingB a (movingA a ((0:ℝ)))))/2)))/3)))/4=((1:ℝ)+((1:ℝ)/2)*(a)+((1:ℝ)/12)*(a)*(movingQ a)):=by
    rw [J67,J68,J69,J70]
    ring
  have J72:movingA a (movingB a (baseC (baseD ((0:ℝ)))))=((1:ℝ)+(1:ℝ)*(a)+((1:ℝ)/2)*(a)*(movingQ a)):=by
    rw [J13]
    unfold movingA;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)+((1:ℝ)/2)*(a)*(movingQ a)) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J73:movingA a (movingB a (baseD (baseC ((0:ℝ)))))=((1:ℝ)+(1:ℝ)*(a)+((1:ℝ)/2)*(a)*(movingQ a)):=by
    rw [J14]
    unfold movingA;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)+((1:ℝ)/2)*(a)*(movingQ a)) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J74:movingA a (baseC (movingB a (baseD ((0:ℝ)))))=((1:ℝ)+(1:ℝ)*(a)):=by
    rw [J15]
    unfold movingA;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J75:movingA a (baseC (baseD (movingB a ((0:ℝ)))))=((1:ℝ)+(1:ℝ)*(a)):=by
    rw [J16]
    unfold movingA;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J76:movingA a (baseD (movingB a (baseC ((0:ℝ)))))=((1:ℝ)+(1:ℝ)*(a)+((1:ℝ)/2)*(a)*(movingQ a)):=by
    rw [J17]
    unfold movingA;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)+((1:ℝ)/2)*(a)*(movingQ a)) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J77:movingA a (baseD (baseC (movingB a ((0:ℝ)))))=((1:ℝ)+(1:ℝ)*(a)):=by
    rw [J18]
    unfold movingA;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J78:movingB a (movingA a (baseC (baseD ((0:ℝ)))))=((1:ℝ)+(1:ℝ)*(a)):=by
    rw [J31]
    unfold movingB
    rw [max_eq_right (show a≤((1:ℝ)+(1:ℝ)*(a)) by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    rw [max_eq_right (show movingHi a≤((1:ℝ)+(1:ℝ)*(a)) by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    try unfold movingHi
    ring
  have J79:movingB a (movingA a (baseD (baseC ((0:ℝ)))))=((1:ℝ)+(1:ℝ)*(a)):=by
    rw [J32]
    unfold movingB
    rw [max_eq_right (show a≤((1:ℝ)+(1:ℝ)*(a)) by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    rw [max_eq_right (show movingHi a≤((1:ℝ)+(1:ℝ)*(a)) by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    try unfold movingHi
    ring
  have J80:movingB a (baseC (movingA a (baseD ((0:ℝ)))))=((1:ℝ)+((1:ℝ)/2)*(a)*(movingQ a)):=by
    rw [J33]
    unfold movingB
    rw [max_eq_right (show a≤((1:ℝ)) by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    rw [max_eq_left (show ((1:ℝ))≤movingHi a by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    try unfold movingHi
    ring
  have J81:movingB a (baseC (baseD (movingA a ((0:ℝ)))))=((1:ℝ)+((1:ℝ)/2)*(a)*(movingQ a)):=by
    rw [J34]
    unfold movingB
    rw [max_eq_right (show a≤((1:ℝ)) by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    rw [max_eq_left (show ((1:ℝ))≤movingHi a by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    try unfold movingHi
    ring
  have J82:movingB a (baseD (movingA a (baseC ((0:ℝ)))))=((1:ℝ)+(1:ℝ)*(a)):=by
    rw [J35]
    unfold movingB
    rw [max_eq_right (show a≤((1:ℝ)+(1:ℝ)*(a)) by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    rw [max_eq_right (show movingHi a≤((1:ℝ)+(1:ℝ)*(a)) by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    try unfold movingHi
    ring
  have J83:movingB a (baseD (baseC (movingA a ((0:ℝ)))))=((1:ℝ)+((1:ℝ)/2)*(a)*(movingQ a)):=by
    rw [J36]
    unfold movingB
    rw [max_eq_right (show a≤((1:ℝ)) by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    rw [max_eq_left (show ((1:ℝ))≤movingHi a by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])]
    try unfold movingHi
    ring
  have J84:baseC (movingA a (movingB a (baseD ((0:ℝ)))))=((1:ℝ)+((1:ℝ)/2)*(a)):=by
    rw [J45]
    unfold baseC;rw [max_eq_right (show (1:ℝ)≤((1:ℝ)+((1:ℝ)/2)*(a)) by nlinarith only [al,au,ql,qu,aq0,aq1])]
  have J85:baseC (movingA a (baseD (movingB a ((0:ℝ)))))=((1:ℝ)+((1:ℝ)/2)*(a)):=by
    rw [J46]
    unfold baseC;rw [max_eq_right (show (1:ℝ)≤((1:ℝ)+((1:ℝ)/2)*(a)) by nlinarith only [al,au,ql,qu,aq0,aq1])]
  have J86:baseC (movingB a (movingA a (baseD ((0:ℝ)))))=((1:ℝ)):=by
    rw [J47]
    unfold baseC;rw [max_eq_left (show ((1:ℝ)+((-1:ℝ)/2)*(a))≤(1:ℝ) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J87:baseC (movingB a (baseD (movingA a ((0:ℝ)))))=((1:ℝ)):=by
    rw [J48]
    unfold baseC;rw [max_eq_left (show ((1:ℝ)+((-1:ℝ)/2)*(a))≤(1:ℝ) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J88:baseC (baseD (movingA a (movingB a ((0:ℝ)))))=((1:ℝ)+((1:ℝ)/2)*(a)):=by
    rw [J49]
    unfold baseC;rw [max_eq_right (show (1:ℝ)≤((1:ℝ)+((1:ℝ)/2)*(a)) by nlinarith only [al,au,ql,qu,aq0,aq1])]
  have J89:baseC (baseD (movingB a (movingA a ((0:ℝ)))))=((1:ℝ)):=by
    rw [J50]
    unfold baseC;rw [max_eq_left (show ((1:ℝ)+((-1:ℝ)/2)*(a))≤(1:ℝ) by nlinarith only [al,au,ql,qu,aq0,aq1])] <;> ring
  have J90:baseD (movingA a (movingB a (baseC ((0:ℝ)))))=((1:ℝ)+(1:ℝ)*(a)+((1:ℝ)/2)*(a)*(movingQ a)):=by
    rw [J55]
    unfold baseD;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)+(1:ℝ)*(a)+((1:ℝ)/2)*(a)*(movingQ a)) by nlinarith only [al,au,ql,qu,aq0,aq1])]
  have J91:baseD (movingA a (baseC (movingB a ((0:ℝ)))))=((1:ℝ)+(1:ℝ)*(a)):=by
    rw [J56]
    unfold baseD;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)+(1:ℝ)*(a)) by nlinarith only [al,au,ql,qu,aq0,aq1])]
  have J92:baseD (movingB a (movingA a (baseC ((0:ℝ)))))=((1:ℝ)+(1:ℝ)*(a)):=by
    rw [J57]
    unfold baseD;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)+(1:ℝ)*(a)) by nlinarith only [al,au,ql,qu,aq0,aq1])]
  have J93:baseD (movingB a (baseC (movingA a ((0:ℝ)))))=((1:ℝ)+((1:ℝ)/2)*(a)*(movingQ a)):=by
    rw [J58]
    unfold baseD;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)+((1:ℝ)/2)*(a)*(movingQ a)) by nlinarith only [al,au,ql,qu,aq0,aq1])]
  have J94:baseD (baseC (movingA a (movingB a ((0:ℝ)))))=((1:ℝ)+((1:ℝ)/2)*(a)):=by
    rw [J59]
    unfold baseD;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)+((1:ℝ)/2)*(a)) by nlinarith only [al,au,ql,qu,aq0,aq1])]
  have J95:baseD (baseC (movingB a (movingA a ((0:ℝ)))))=((1:ℝ)):=by
    rw [J60]
    unfold baseD;rw [max_eq_right (show (0:ℝ)≤((1:ℝ)) by nlinarith only [al,au,ql,qu,aq0,aq1])]
  have J71:((movingA a (movingB a (baseC (baseD ((0:ℝ))))))+(movingA a (movingB a (baseD (baseC ((0:ℝ))))))+(movingA a (baseC (movingB a (baseD ((0:ℝ))))))+(movingA a (baseC (baseD (movingB a ((0:ℝ))))))+(movingA a (baseD (movingB a (baseC ((0:ℝ))))))+(movingA a (baseD (baseC (movingB a ((0:ℝ))))))+(movingB a (movingA a (baseC (baseD ((0:ℝ))))))+(movingB a (movingA a (baseD (baseC ((0:ℝ))))))+(movingB a (baseC (movingA a (baseD ((0:ℝ))))))+(movingB a (baseC (baseD (movingA a ((0:ℝ))))))+(movingB a (baseD (movingA a (baseC ((0:ℝ))))))+(movingB a (baseD (baseC (movingA a ((0:ℝ))))))+(baseC (movingA a (movingB a (baseD ((0:ℝ))))))+(baseC (movingA a (baseD (movingB a ((0:ℝ))))))+(baseC (movingB a (movingA a (baseD ((0:ℝ))))))+(baseC (movingB a (baseD (movingA a ((0:ℝ))))))+(baseC (baseD (movingA a (movingB a ((0:ℝ))))))+(baseC (baseD (movingB a (movingA a ((0:ℝ))))))+(baseD (movingA a (movingB a (baseC ((0:ℝ))))))+(baseD (movingA a (baseC (movingB a ((0:ℝ))))))+(baseD (movingB a (movingA a (baseC ((0:ℝ))))))+(baseD (movingB a (baseC (movingA a ((0:ℝ))))))+(baseD (baseC (movingA a (movingB a ((0:ℝ))))))+(baseD (baseC (movingB a (movingA a ((0:ℝ)))))))/24=((1:ℝ)+((7:ℝ)/12)*(a)+((1:ℝ)/6)*(a)*(movingQ a)):=by
    rw [J72,J73,J74,J75,J76,J77,J78,J79,J80,J81,J82,J83,J84,J85,J86,J87,J88,J89,J90,J91,J92,J93,J94,J95]
    ring
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro j; fin_cases j
    · change movingB a ((0:ℝ))=(0:ℝ) ∨ (1:ℝ)/5≤|movingB a ((0:ℝ))-(0:ℝ)|
      rw [J0]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change baseC ((0:ℝ))=(0:ℝ) ∨ (1:ℝ)/5≤|baseC ((0:ℝ))-(0:ℝ)|
      rw [J2]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change baseD ((0:ℝ))=(0:ℝ) ∨ (1:ℝ)/5≤|baseD ((0:ℝ))-(0:ℝ)|
      rw [J3]
      left; (try unfold movingHi); ring
    · change movingB a (baseC ((0:ℝ)))=(0:ℝ) ∨ (1:ℝ)/5≤|movingB a (baseC ((0:ℝ)))-(0:ℝ)|
      rw [J4]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change movingB a (baseD ((0:ℝ)))=(0:ℝ) ∨ (1:ℝ)/5≤|movingB a (baseD ((0:ℝ)))-(0:ℝ)|
      rw [J5]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change baseC (movingB a ((0:ℝ)))=(0:ℝ) ∨ (1:ℝ)/5≤|baseC (movingB a ((0:ℝ)))-(0:ℝ)|
      rw [J6]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change baseC (baseD ((0:ℝ)))=(0:ℝ) ∨ (1:ℝ)/5≤|baseC (baseD ((0:ℝ)))-(0:ℝ)|
      rw [J7]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change baseD (movingB a ((0:ℝ)))=(0:ℝ) ∨ (1:ℝ)/5≤|baseD (movingB a ((0:ℝ)))-(0:ℝ)|
      rw [J8]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change baseD (baseC ((0:ℝ)))=(0:ℝ) ∨ (1:ℝ)/5≤|baseD (baseC ((0:ℝ)))-(0:ℝ)|
      rw [J9]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change ((movingB a (baseC ((0:ℝ))))+(baseC (movingB a ((0:ℝ)))))/2=(0:ℝ) ∨ (1:ℝ)/5≤|((movingB a (baseC ((0:ℝ))))+(baseC (movingB a ((0:ℝ)))))/2-(0:ℝ)|
      rw [J10]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change ((movingB a (baseD ((0:ℝ))))+(baseD (movingB a ((0:ℝ)))))/2=(0:ℝ) ∨ (1:ℝ)/5≤|((movingB a (baseD ((0:ℝ))))+(baseD (movingB a ((0:ℝ)))))/2-(0:ℝ)|
      rw [J11]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change ((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2=(0:ℝ) ∨ (1:ℝ)/5≤|((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2-(0:ℝ)|
      rw [J12]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change movingB a (baseC (baseD ((0:ℝ))))=(0:ℝ) ∨ (1:ℝ)/5≤|movingB a (baseC (baseD ((0:ℝ))))-(0:ℝ)|
      rw [J13]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change movingB a (baseD (baseC ((0:ℝ))))=(0:ℝ) ∨ (1:ℝ)/5≤|movingB a (baseD (baseC ((0:ℝ))))-(0:ℝ)|
      rw [J14]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change baseC (movingB a (baseD ((0:ℝ))))=(0:ℝ) ∨ (1:ℝ)/5≤|baseC (movingB a (baseD ((0:ℝ))))-(0:ℝ)|
      rw [J15]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change baseC (baseD (movingB a ((0:ℝ))))=(0:ℝ) ∨ (1:ℝ)/5≤|baseC (baseD (movingB a ((0:ℝ))))-(0:ℝ)|
      rw [J16]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change baseD (movingB a (baseC ((0:ℝ))))=(0:ℝ) ∨ (1:ℝ)/5≤|baseD (movingB a (baseC ((0:ℝ))))-(0:ℝ)|
      rw [J17]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change baseD (baseC (movingB a ((0:ℝ))))=(0:ℝ) ∨ (1:ℝ)/5≤|baseD (baseC (movingB a ((0:ℝ))))-(0:ℝ)|
      rw [J18]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change ((movingB a (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (movingB a ((0:ℝ))))+(movingB a (baseD ((0:ℝ)))))/2))+(baseD (((movingB a (baseC ((0:ℝ))))+(baseC (movingB a ((0:ℝ)))))/2)))/3=(0:ℝ) ∨ (1:ℝ)/5≤|((movingB a (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (movingB a ((0:ℝ))))+(movingB a (baseD ((0:ℝ)))))/2))+(baseD (((movingB a (baseC ((0:ℝ))))+(baseC (movingB a ((0:ℝ)))))/2)))/3-(0:ℝ)|
      rw [J19]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
  · intro j; fin_cases j
    · change movingA a ((0:ℝ))=a ∨ (1:ℝ)/5≤|movingA a ((0:ℝ))-a|
      rw [J24]
      left; (try unfold movingHi); ring
    · change baseC ((0:ℝ))=a ∨ (1:ℝ)/5≤|baseC ((0:ℝ))-a|
      rw [J2]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change baseD ((0:ℝ))=a ∨ (1:ℝ)/5≤|baseD ((0:ℝ))-a|
      rw [J3]
      right;rw [abs_of_nonpos (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change movingA a (baseC ((0:ℝ)))=a ∨ (1:ℝ)/5≤|movingA a (baseC ((0:ℝ)))-a|
      rw [J25]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change movingA a (baseD ((0:ℝ)))=a ∨ (1:ℝ)/5≤|movingA a (baseD ((0:ℝ)))-a|
      rw [J26]
      left; (try unfold movingHi); ring
    · change baseC (movingA a ((0:ℝ)))=a ∨ (1:ℝ)/5≤|baseC (movingA a ((0:ℝ)))-a|
      rw [J27]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change baseC (baseD ((0:ℝ)))=a ∨ (1:ℝ)/5≤|baseC (baseD ((0:ℝ)))-a|
      rw [J7]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change baseD (movingA a ((0:ℝ)))=a ∨ (1:ℝ)/5≤|baseD (movingA a ((0:ℝ)))-a|
      rw [J28]
      left; (try unfold movingHi); ring
    · change baseD (baseC ((0:ℝ)))=a ∨ (1:ℝ)/5≤|baseD (baseC ((0:ℝ)))-a|
      rw [J9]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change ((movingA a (baseC ((0:ℝ))))+(baseC (movingA a ((0:ℝ)))))/2=a ∨ (1:ℝ)/5≤|((movingA a (baseC ((0:ℝ))))+(baseC (movingA a ((0:ℝ)))))/2-a|
      rw [J29]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change ((movingA a (baseD ((0:ℝ))))+(baseD (movingA a ((0:ℝ)))))/2=a ∨ (1:ℝ)/5≤|((movingA a (baseD ((0:ℝ))))+(baseD (movingA a ((0:ℝ)))))/2-a|
      rw [J30]
      left; (try unfold movingHi); ring
    · change ((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2=a ∨ (1:ℝ)/5≤|((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2-a|
      rw [J12]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change movingA a (baseC (baseD ((0:ℝ))))=a ∨ (1:ℝ)/5≤|movingA a (baseC (baseD ((0:ℝ))))-a|
      rw [J31]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change movingA a (baseD (baseC ((0:ℝ))))=a ∨ (1:ℝ)/5≤|movingA a (baseD (baseC ((0:ℝ))))-a|
      rw [J32]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change baseC (movingA a (baseD ((0:ℝ))))=a ∨ (1:ℝ)/5≤|baseC (movingA a (baseD ((0:ℝ))))-a|
      rw [J33]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change baseC (baseD (movingA a ((0:ℝ))))=a ∨ (1:ℝ)/5≤|baseC (baseD (movingA a ((0:ℝ))))-a|
      rw [J34]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change baseD (movingA a (baseC ((0:ℝ))))=a ∨ (1:ℝ)/5≤|baseD (movingA a (baseC ((0:ℝ))))-a|
      rw [J35]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change baseD (baseC (movingA a ((0:ℝ))))=a ∨ (1:ℝ)/5≤|baseD (baseC (movingA a ((0:ℝ))))-a|
      rw [J36]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change ((movingA a (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (movingA a ((0:ℝ))))+(movingA a (baseD ((0:ℝ)))))/2))+(baseD (((movingA a (baseC ((0:ℝ))))+(baseC (movingA a ((0:ℝ)))))/2)))/3=a ∨ (1:ℝ)/5≤|((movingA a (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (movingA a ((0:ℝ))))+(movingA a (baseD ((0:ℝ)))))/2))+(baseD (((movingA a (baseC ((0:ℝ))))+(baseC (movingA a ((0:ℝ)))))/2)))/3-a|
      rw [J37]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
  · intro j; fin_cases j
    · change movingA a ((0:ℝ))=movingHi a ∨ (1:ℝ)/5≤|movingA a ((0:ℝ))-movingHi a|
      rw [J24]
      right;rw [abs_of_nonpos (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change baseC ((0:ℝ))=movingHi a ∨ (1:ℝ)/5≤|baseC ((0:ℝ))-movingHi a|
      rw [J2]
      right;rw [abs_of_nonpos (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change baseD ((0:ℝ))=movingHi a ∨ (1:ℝ)/5≤|baseD ((0:ℝ))-movingHi a|
      rw [J3]
      right;rw [abs_of_nonpos (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change movingA a (baseC ((0:ℝ)))=movingHi a ∨ (1:ℝ)/5≤|movingA a (baseC ((0:ℝ)))-movingHi a|
      rw [J25]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change movingA a (baseD ((0:ℝ)))=movingHi a ∨ (1:ℝ)/5≤|movingA a (baseD ((0:ℝ)))-movingHi a|
      rw [J26]
      right;rw [abs_of_nonpos (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change baseC (movingA a ((0:ℝ)))=movingHi a ∨ (1:ℝ)/5≤|baseC (movingA a ((0:ℝ)))-movingHi a|
      rw [J27]
      right;rw [abs_of_nonpos (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change baseC (baseD ((0:ℝ)))=movingHi a ∨ (1:ℝ)/5≤|baseC (baseD ((0:ℝ)))-movingHi a|
      rw [J7]
      right;rw [abs_of_nonpos (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change baseD (movingA a ((0:ℝ)))=movingHi a ∨ (1:ℝ)/5≤|baseD (movingA a ((0:ℝ)))-movingHi a|
      rw [J28]
      right;rw [abs_of_nonpos (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change baseD (baseC ((0:ℝ)))=movingHi a ∨ (1:ℝ)/5≤|baseD (baseC ((0:ℝ)))-movingHi a|
      rw [J9]
      right;rw [abs_of_nonpos (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change ((movingA a (baseC ((0:ℝ))))+(baseC (movingA a ((0:ℝ)))))/2=movingHi a ∨ (1:ℝ)/5≤|((movingA a (baseC ((0:ℝ))))+(baseC (movingA a ((0:ℝ)))))/2-movingHi a|
      rw [J29]
      left; (try unfold movingHi); ring
    · change ((movingA a (baseD ((0:ℝ))))+(baseD (movingA a ((0:ℝ)))))/2=movingHi a ∨ (1:ℝ)/5≤|((movingA a (baseD ((0:ℝ))))+(baseD (movingA a ((0:ℝ)))))/2-movingHi a|
      rw [J30]
      right;rw [abs_of_nonpos (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change ((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2=movingHi a ∨ (1:ℝ)/5≤|((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2-movingHi a|
      rw [J12]
      right;rw [abs_of_nonpos (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change movingA a (baseC (baseD ((0:ℝ))))=movingHi a ∨ (1:ℝ)/5≤|movingA a (baseC (baseD ((0:ℝ))))-movingHi a|
      rw [J31]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change movingA a (baseD (baseC ((0:ℝ))))=movingHi a ∨ (1:ℝ)/5≤|movingA a (baseD (baseC ((0:ℝ))))-movingHi a|
      rw [J32]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change baseC (movingA a (baseD ((0:ℝ))))=movingHi a ∨ (1:ℝ)/5≤|baseC (movingA a (baseD ((0:ℝ))))-movingHi a|
      rw [J33]
      right;rw [abs_of_nonpos (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change baseC (baseD (movingA a ((0:ℝ))))=movingHi a ∨ (1:ℝ)/5≤|baseC (baseD (movingA a ((0:ℝ))))-movingHi a|
      rw [J34]
      right;rw [abs_of_nonpos (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change baseD (movingA a (baseC ((0:ℝ))))=movingHi a ∨ (1:ℝ)/5≤|baseD (movingA a (baseC ((0:ℝ))))-movingHi a|
      rw [J35]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change baseD (baseC (movingA a ((0:ℝ))))=movingHi a ∨ (1:ℝ)/5≤|baseD (baseC (movingA a ((0:ℝ))))-movingHi a|
      rw [J36]
      right;rw [abs_of_nonpos (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change ((movingA a (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (movingA a ((0:ℝ))))+(movingA a (baseD ((0:ℝ)))))/2))+(baseD (((movingA a (baseC ((0:ℝ))))+(baseC (movingA a ((0:ℝ)))))/2)))/3=movingHi a ∨ (1:ℝ)/5≤|((movingA a (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (movingA a ((0:ℝ))))+(movingA a (baseD ((0:ℝ)))))/2))+(baseD (((movingA a (baseC ((0:ℝ))))+(baseC (movingA a ((0:ℝ)))))/2)))/3-movingHi a|
      rw [J37]
      left; (try unfold movingHi); ring
  · intro j; fin_cases j
    · change movingA a ((0:ℝ))=(1:ℝ) ∨ (1:ℝ)/5≤|movingA a ((0:ℝ))-(1:ℝ)|
      rw [J24]
      right;rw [abs_of_nonpos (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change movingB a ((0:ℝ))=(1:ℝ) ∨ (1:ℝ)/5≤|movingB a ((0:ℝ))-(1:ℝ)|
      rw [J0]
      right;rw [abs_of_nonpos (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change baseD ((0:ℝ))=(1:ℝ) ∨ (1:ℝ)/5≤|baseD ((0:ℝ))-(1:ℝ)|
      rw [J3]
      right;rw [abs_of_nonpos (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change movingA a (movingB a ((0:ℝ)))=(1:ℝ) ∨ (1:ℝ)/5≤|movingA a (movingB a ((0:ℝ)))-(1:ℝ)|
      rw [J42]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change movingA a (baseD ((0:ℝ)))=(1:ℝ) ∨ (1:ℝ)/5≤|movingA a (baseD ((0:ℝ)))-(1:ℝ)|
      rw [J26]
      right;rw [abs_of_nonpos (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change movingB a (movingA a ((0:ℝ)))=(1:ℝ) ∨ (1:ℝ)/5≤|movingB a (movingA a ((0:ℝ)))-(1:ℝ)|
      rw [J43]
      right;rw [abs_of_nonpos (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change movingB a (baseD ((0:ℝ)))=(1:ℝ) ∨ (1:ℝ)/5≤|movingB a (baseD ((0:ℝ)))-(1:ℝ)|
      rw [J5]
      right;rw [abs_of_nonpos (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change baseD (movingA a ((0:ℝ)))=(1:ℝ) ∨ (1:ℝ)/5≤|baseD (movingA a ((0:ℝ)))-(1:ℝ)|
      rw [J28]
      right;rw [abs_of_nonpos (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change baseD (movingB a ((0:ℝ)))=(1:ℝ) ∨ (1:ℝ)/5≤|baseD (movingB a ((0:ℝ)))-(1:ℝ)|
      rw [J8]
      right;rw [abs_of_nonpos (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change ((movingA a (movingB a ((0:ℝ))))+(movingB a (movingA a ((0:ℝ)))))/2=(1:ℝ) ∨ (1:ℝ)/5≤|((movingA a (movingB a ((0:ℝ))))+(movingB a (movingA a ((0:ℝ)))))/2-(1:ℝ)|
      rw [J44]
      left; (try unfold movingHi); ring
    · change ((movingA a (baseD ((0:ℝ))))+(baseD (movingA a ((0:ℝ)))))/2=(1:ℝ) ∨ (1:ℝ)/5≤|((movingA a (baseD ((0:ℝ))))+(baseD (movingA a ((0:ℝ)))))/2-(1:ℝ)|
      rw [J30]
      right;rw [abs_of_nonpos (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change ((movingB a (baseD ((0:ℝ))))+(baseD (movingB a ((0:ℝ)))))/2=(1:ℝ) ∨ (1:ℝ)/5≤|((movingB a (baseD ((0:ℝ))))+(baseD (movingB a ((0:ℝ)))))/2-(1:ℝ)|
      rw [J11]
      right;rw [abs_of_nonpos (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change movingA a (movingB a (baseD ((0:ℝ))))=(1:ℝ) ∨ (1:ℝ)/5≤|movingA a (movingB a (baseD ((0:ℝ))))-(1:ℝ)|
      rw [J45]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change movingA a (baseD (movingB a ((0:ℝ))))=(1:ℝ) ∨ (1:ℝ)/5≤|movingA a (baseD (movingB a ((0:ℝ))))-(1:ℝ)|
      rw [J46]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change movingB a (movingA a (baseD ((0:ℝ))))=(1:ℝ) ∨ (1:ℝ)/5≤|movingB a (movingA a (baseD ((0:ℝ))))-(1:ℝ)|
      rw [J47]
      right;rw [abs_of_nonpos (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change movingB a (baseD (movingA a ((0:ℝ))))=(1:ℝ) ∨ (1:ℝ)/5≤|movingB a (baseD (movingA a ((0:ℝ))))-(1:ℝ)|
      rw [J48]
      right;rw [abs_of_nonpos (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change baseD (movingA a (movingB a ((0:ℝ))))=(1:ℝ) ∨ (1:ℝ)/5≤|baseD (movingA a (movingB a ((0:ℝ))))-(1:ℝ)|
      rw [J49]
      right;rw [abs_of_nonneg (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change baseD (movingB a (movingA a ((0:ℝ))))=(1:ℝ) ∨ (1:ℝ)/5≤|baseD (movingB a (movingA a ((0:ℝ))))-(1:ℝ)|
      rw [J50]
      right;rw [abs_of_nonpos (by (try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1])];(try unfold movingHi); nlinarith only [al,au,ql,qu,aq0,aq1]
    · change ((movingA a (((movingB a (baseD ((0:ℝ))))+(baseD (movingB a ((0:ℝ)))))/2))+(movingB a (((baseD (movingA a ((0:ℝ))))+(movingA a (baseD ((0:ℝ)))))/2))+(baseD (((movingA a (movingB a ((0:ℝ))))+(movingB a (movingA a ((0:ℝ)))))/2)))/3=(1:ℝ) ∨ (1:ℝ)/5≤|((movingA a (((movingB a (baseD ((0:ℝ))))+(baseD (movingB a ((0:ℝ)))))/2))+(movingB a (((baseD (movingA a ((0:ℝ))))+(movingA a (baseD ((0:ℝ)))))/2))+(baseD (((movingA a (movingB a ((0:ℝ))))+(movingB a (movingA a ((0:ℝ)))))/2)))/3-(1:ℝ)|
      rw [J51]
      left; (try unfold movingHi); ring
  · change ((movingA a (((movingB a (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (movingB a ((0:ℝ))))+(movingB a (baseD ((0:ℝ)))))/2))+(baseD (((movingB a (baseC ((0:ℝ))))+(baseC (movingB a ((0:ℝ)))))/2)))/3))+(movingB a (((movingA a (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (movingA a ((0:ℝ))))+(movingA a (baseD ((0:ℝ)))))/2))+(baseD (((movingA a (baseC ((0:ℝ))))+(baseC (movingA a ((0:ℝ)))))/2)))/3))+(baseC (((movingA a (((movingB a (baseD ((0:ℝ))))+(baseD (movingB a ((0:ℝ)))))/2))+(movingB a (((baseD (movingA a ((0:ℝ))))+(movingA a (baseD ((0:ℝ)))))/2))+(baseD (((movingA a (movingB a ((0:ℝ))))+(movingB a (movingA a ((0:ℝ)))))/2)))/3))+(baseD (((movingA a (((movingB a (baseC ((0:ℝ))))+(baseC (movingB a ((0:ℝ)))))/2))+(movingB a (((baseC (movingA a ((0:ℝ))))+(movingA a (baseC ((0:ℝ)))))/2))+(baseC (((movingA a (movingB a ((0:ℝ))))+(movingB a (movingA a ((0:ℝ)))))/2)))/3)))/4=_;rw [J66];apply (eq_div_iff (show 12*a-24≠0 by linarith)).mpr;nlinarith only [qe,congrArg (fun z:ℝ=>a*z) qe]
  · change ((movingA a (movingB a (baseC (baseD ((0:ℝ))))))+(movingA a (movingB a (baseD (baseC ((0:ℝ))))))+(movingA a (baseC (movingB a (baseD ((0:ℝ))))))+(movingA a (baseC (baseD (movingB a ((0:ℝ))))))+(movingA a (baseD (movingB a (baseC ((0:ℝ))))))+(movingA a (baseD (baseC (movingB a ((0:ℝ))))))+(movingB a (movingA a (baseC (baseD ((0:ℝ))))))+(movingB a (movingA a (baseD (baseC ((0:ℝ))))))+(movingB a (baseC (movingA a (baseD ((0:ℝ))))))+(movingB a (baseC (baseD (movingA a ((0:ℝ))))))+(movingB a (baseD (movingA a (baseC ((0:ℝ))))))+(movingB a (baseD (baseC (movingA a ((0:ℝ))))))+(baseC (movingA a (movingB a (baseD ((0:ℝ))))))+(baseC (movingA a (baseD (movingB a ((0:ℝ))))))+(baseC (movingB a (movingA a (baseD ((0:ℝ))))))+(baseC (movingB a (baseD (movingA a ((0:ℝ))))))+(baseC (baseD (movingA a (movingB a ((0:ℝ))))))+(baseC (baseD (movingB a (movingA a ((0:ℝ))))))+(baseD (movingA a (movingB a (baseC ((0:ℝ))))))+(baseD (movingA a (baseC (movingB a ((0:ℝ))))))+(baseD (movingB a (movingA a (baseC ((0:ℝ))))))+(baseD (movingB a (baseC (movingA a ((0:ℝ))))))+(baseD (baseC (movingA a (movingB a ((0:ℝ))))))+(baseD (baseC (movingB a (movingA a ((0:ℝ)))))))/24=_;rw [J71];apply (eq_div_iff (show 12*a-24≠0 by linarith)).mpr;nlinarith only [qe,congrArg (fun z:ℝ=>a*z) qe]
#print axioms moving_panel_table
end
end OrderValue
