import Mathlib
namespace MathProofs.TwoSureAffineEnvelope
open Finset
noncomputable section
set_option maxHeartbeats 0

def pos (t:ℝ):ℝ:=max t 0
theorem pos_nonneg (t:ℝ):0≤pos t:=le_max_right _ _
theorem pos_sub_neg (t:ℝ):pos t-pos (-t)=t:=by
  unfold pos
  by_cases T:0≤t
  · rw [max_eq_left T,max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith),max_eq_left (by linarith)]
    ring

variable {ι:Type*} [Fintype ι]
def avg (w:ι→ℝ)(f:ι→ℝ):ℝ:=∑i,w i*f i
theorem avg_const (w:ι→ℝ)(W:∑i,w i=1)(c:ℝ):
    avg w (fun _=>c)=c:=by unfold avg;rw [←sum_mul,W,one_mul]
theorem avg_add (w f g:ι→ℝ):
    avg w (fun i=>f i+g i)=avg w f+avg w g:=by
  unfold avg
  simp only [mul_add,sum_add_distrib]
theorem avg_sub (w f g:ι→ℝ):
    avg w (fun i=>f i-g i)=avg w f-avg w g:=by
  unfold avg
  simp only [mul_sub,sum_sub_distrib]
theorem avg_scale (w f:ι→ℝ)(c:ℝ):
    avg w (fun i=>c*f i)=c*avg w f:=by
  unfold avg
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring
theorem avg_mono (w f g:ι→ℝ)(w0:∀i,0≤w i)(K:∀i,f i≤g i):
    avg w f≤avg w g:=by
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (K i) (w0 i)

def tail (w z:ι→ℝ)(t:ℝ):ℝ:=avg w (fun i=>pos (t-z i))
def stage (r q:ℝ)(z:ι→ℝ)(i:ι):ℝ:=r+pos (q-z i)
def gap (w z:ι→ℝ)(r u v:ℝ):ℝ:=
  avg w (fun i=>max v (stage r u z i))-max v (avg w (stage r u z))

/-- The actual mirror symmetry forces the stop-loss identity, not merely
equality of the mean. -/
theorem tail_mirror (w z:ι→ℝ)(r:ℝ)(W:∑i,w i=1)
    (M:avg w z=r/2)(e:ι≃ι)(Ne:∀i,w (e i)=w i)(Ze:∀i,z (e i)=r-z i)(t:ℝ):
    tail w z (r-t)=r/2-t+tail w z t:=by
  have E:tail w z (r-t)=avg w (fun i=>pos (z i-t)):=by
    unfold tail avg
    rw [←e.sum_comp (fun i=>w i*pos (r-t-z i))]
    apply sum_congr rfl
    intro i _
    rw [Ne,Ze,show r-t-(r-z i)=z i-t by ring]
  have F:avg w (fun i=>pos (z i-t))-tail w z t=avg w (fun i=>z i-t):=by
    unfold tail
    rw [←avg_sub]
    apply congrArg (avg w)
    funext i
    rw [show t-z i=-(z i-t) by ring,pos_sub_neg]
  rw [avg_sub,avg_const w W,M] at F
  linarith

theorem tail_chord (w z:ι→ℝ)(r t:ℝ)(rp:0<r)(t0:0≤t)(tr:t≤r)
    (W:∑i,w i=1)(w0:∀i,0≤w i)(Z0:∀i,0≤z i)(Zr:∀i,z i≤r)(M:avg w z=r/2):
    tail w z t≤t/2:=by
  have P (i:ι):pos (t-z i)≤t-(t/r)*z i:=by
    apply max_le
    · have X:=mul_nonneg (Z0 i) (show 0≤1-t/r by
        have A: t/r≤1:=(div_le_iff₀ rp).2 (by simpa using tr)
        linarith)
      nlinarith only [X]
    · have X:=mul_nonneg (div_nonneg t0 rp.le) (sub_nonneg.mpr (Zr i))
      have E:(t/r)*r=t:=by field_simp [ne_of_gt rp]
      nlinarith only [X,E]
  have B:=avg_mono w _ _ w0 P
  rw [avg_sub,avg_const w W,avg_scale,M] at B
  unfold tail
  calc
    _ ≤ t-t/r*(r/2):=B
    _=t/2:=by field_simp [ne_of_gt rp];ring

theorem stage_avg (w z:ι→ℝ)(r u:ℝ)(W:∑i,w i=1):
    avg w (stage r u z)=r+tail w z u:=by
  unfold stage tail
  rw [avg_add,avg_const w W]

theorem gap_zero_high (w z:ι→ℝ)(r u v:ℝ)(W:∑i,w i=1)(w0:∀i,0≤w i)(vr:v≤r):
    gap w z r u v=0:=by
  have A (i:ι):v≤stage r u z i:=by
    unfold stage
    linarith [pos_nonneg (u-z i)]
  have B:=avg_mono w (fun _=>v) (stage r u z) w0 A
  rw [avg_const w W] at B
  unfold gap
  simp_rw [max_eq_right (A _)]
  rw [max_eq_right B,sub_self]

theorem gap_zero_low (w z:ι→ℝ)(r u v:ℝ)(W:∑i,w i=1)(w0:∀i,0≤w i)
    (Z0:∀i,0≤z i)(u0:0≤u)(ruv:r+u≤v):
    gap w z r u v=0:=by
  have A (i:ι):stage r u z i≤v:=by
    have K:pos (u-z i)≤u:=max_le (by linarith [Z0 i]) u0
    unfold stage
    linarith
  have B:=avg_mono w (stage r u z) (fun _=>v) w0 A
  rw [avg_const w W] at B
  unfold gap
  simp_rw [max_eq_left (A _)]
  rw [avg_const w W,max_eq_left B,sub_self]

theorem outer_identity (r u v z:ℝ)(rv:r≤v):
    max v (r+pos (u-z))=v+pos (r-(v-u)-z):=by
  unfold pos
  by_cases A:0≤u-z
  · rw [max_eq_left A]
    by_cases B:v≤r+u-z
    · rw [max_eq_right (show v≤r+(u-z) by linarith),
          max_eq_left (show 0≤r-(v-u)-z by linarith)]
      ring
    · rw [max_eq_left (show r+(u-z)≤v by linarith),
          max_eq_right (show r-(v-u)-z≤0 by linarith)]
      ring
  · rw [max_eq_right (show u-z≤0 by linarith),add_zero,max_eq_left rv,
        max_eq_right (show r-(v-u)-z≤0 by linarith)]
    ring

theorem gap_min (w z:ι→ℝ)(r u v:ℝ)(W:∑i,w i=1)
    (M:avg w z=r/2)(e:ι≃ι)(Ne:∀i,w (e i)=w i)(Ze:∀i,z (e i)=r-z i)
    (rv:r≤v):
    gap w z r u v=min (tail w z (r-(v-u))) (tail w z (v-u)-tail w z (r-u)):=by
  unfold gap
  have E:avg w (fun i=>max v (stage r u z i))=v+tail w z (r-(v-u)):=by
    unfold stage tail
    simp_rw [outer_identity _ _ _ _ rv]
    rw [avg_add,avg_const w W]
  rw [E,stage_avg w z r u W]
  have D:=tail_mirror w z r W M e Ne Ze (v-u)
  have U:=tail_mirror w z r W M e Ne Ze u
  by_cases A:v≤r+tail w z u
  · rw [max_eq_right A,min_eq_right (by linarith only [A,D,U])]
    linarith only [D,U]
  · have B:r+tail w z u≤v:=le_of_not_ge A
    rw [max_eq_left B,min_eq_left (by linarith only [B,D,U])]
    ring

theorem gap_cap (w z:ι→ℝ)(r u v:ℝ)(W:∑i,w i=1)(w0:∀i,0≤w i)(rv:r≤v):
    gap w z r u v≤v-r:=by
  have E (i:ι):max v (stage r u z i)≤stage r u z i+(v-r):=by
    apply max_le
    · unfold stage;linarith [pos_nonneg (u-z i)]
    · linarith
  have K:=avg_mono w _ _ w0 E
  rw [avg_add,avg_const w W] at K
  unfold gap
  linarith only [K,le_max_right v (avg w (stage r u z))]

def tent (r d v:ℝ):ℝ:=max 0 (min d (min (r-d) (2*(v-r))))

/-- Conditional finite-law Jensen-gap bound with no concealed independence
assumption. The positive factor two on the descending arm is necessary. -/
theorem conditional_tent (w z:ι→ℝ)(r u v:ℝ)(r0:0≤r)(u0:0≤u)(uv:u≤v)
    (W:∑i,w i=1)(w0:∀i,0≤w i)(Z0:∀i,0≤z i)(Zr:∀i,z i≤r)
    (M:avg w z=r/2)(e:ι≃ι)(Ne:∀i,w (e i)=w i)(Ze:∀i,z (e i)=r-z i):
    2*gap w z r u v≤tent r (v-u) v:=by
  unfold tent
  by_cases A:v≤r
  · rw [gap_zero_high w z r u v W w0 A,mul_zero]
    exact le_max_left _ _
  · by_cases B:r+u≤v
    · rw [gap_zero_low w z r u v W w0 Z0 u0 B,mul_zero]
      exact le_max_left _ _
    · have rp:0<r:=by linarith
      have d0:0≤v-u:=by linarith
      have dr:v-u≤r:=by linarith
      have rv:r≤v:=le_of_not_ge A
      have X:=tail_chord w z r (v-u) rp d0 dr W w0 Z0 Zr M
      have Y:=tail_chord w z r (r-(v-u)) rp (by linarith) (by linarith) W w0 Z0 Zr M
      have P:0≤tail w z (r-u):=by
        unfold tail avg
        exact sum_nonneg (fun i _=>mul_nonneg (w0 i) (pos_nonneg _))
      have K:=gap_min w z r u v W M e Ne Ze rv
      have C:=gap_cap w z r u v W w0 rv
      have L1:=min_le_left (tail w z (r-(v-u))) (tail w z (v-u)-tail w z (r-u))
      have L2:=min_le_right (tail w z (r-(v-u))) (tail w z (v-u)-tail w z (r-u))
      apply le_trans _ (le_max_right _ _)
      apply le_min (by linarith only [K,L2,X,P])
      exact le_min (by linarith only [K,L1,Y]) (by linarith only [C])

theorem pos_increment (z a b:ℝ)(ab:a≤b):
    0≤pos (b-z)-pos (a-z) ∧ pos (b-z)-pos (a-z)≤b-a:=by
  unfold pos
  by_cases A:z≤a
  · rw [max_eq_left (show 0≤a-z by linarith),max_eq_left (show 0≤b-z by linarith)]
    constructor <;> linarith
  · rw [max_eq_right (show a-z≤0 by linarith)]
    by_cases B:z≤b
    · rw [max_eq_left (show 0≤b-z by linarith)]
      constructor <;> linarith
    · rw [max_eq_right (show b-z≤0 by linarith)]
      constructor <;> linarith

theorem tail_increment (w z:ι→ℝ)(a b:ℝ)(ab:a≤b)(W:∑i,w i=1)(w0:∀i,0≤w i):
    tail w z b-tail w z a≤b-a:=by
  have E:=avg_mono w (fun i=>pos (b-z i)-pos (a-z i)) (fun _=>b-a) w0
    (fun i=>(pos_increment (z i) a b ab).2)
  rw [avg_sub,avg_const w W] at E
  exact E

theorem paired_increment (r z a b:ℝ)(ab:a≤b)(br:b≤r/2):
    (pos (b-z)-pos (a-z))+(pos (b-(r-z))-pos (a-(r-z)))≤b-a:=by
  by_cases Z:z≤r/2
  · have K:=pos_increment z a b ab
    unfold pos at *
    rw [max_eq_right (show b-(r-z)≤0 by linarith),
      max_eq_right (show a-(r-z)≤0 by linarith)]
    linarith only [K.2]
  · have K:=pos_increment (r-z) a b ab
    unfold pos at *
    rw [max_eq_right (show b-z≤0 by linarith),max_eq_right (show a-z≤0 by linarith)]
    linarith only [K.2]

theorem tail_half_increment (w z:ι→ℝ)(r a b:ℝ)(ab:a≤b)(br:b≤r/2)
    (W:∑i,w i=1)(w0:∀i,0≤w i)(e:ι≃ι)(Ne:∀i,w (e i)=w i)(Ze:∀i,z (e i)=r-z i):
    2*(tail w z b-tail w z a)≤b-a:=by
  have Eq (t:ℝ):avg w (fun i=>pos (t-(r-z i)))=tail w z t:=by
    unfold tail avg
    rw [←e.sum_comp (fun i=>w i*pos (t-z i))]
    apply sum_congr rfl
    intro i _
    rw [Ne,Ze]
  have K:=avg_mono w _ _ w0 (fun i=>paired_increment r (z i) a b ab br)
  rw [avg_add,avg_sub,avg_sub,Eq b,Eq a,avg_const w W] at K
  unfold tail at K ⊢
  linarith only [K]

theorem tail_symmetric_increment (w z:ι→ℝ)(r a b:ℝ)(ab:a≤b)
    (W:∑i,w i=1)(w0:∀i,0≤w i)(e:ι≃ι)(Ne:∀i,w (e i)=w i)(Ze:∀i,z (e i)=r-z i):
    2*(tail w z b-tail w z a)≤b-a+pos (b-r/2):=by
  by_cases B:b≤r/2
  · have K:=tail_half_increment w z r a b ab B W w0 e Ne Ze
    unfold pos
    rw [max_eq_right (by linarith)]
    linarith
  · have B0:0≤b-r/2:=by linarith
    unfold pos
    rw [max_eq_left B0]
    by_cases A:r/2≤a
    · have K:=tail_increment w z a b ab W w0
      linarith
    · have K:=tail_half_increment w z r a (r/2) (by linarith) le_rfl W w0 e Ne Ze
      have P:=tail_increment w z (r/2) b (by linarith) W w0
      linarith only [K,P]

def strongTent (r d v:ℝ):ℝ:=max 0 (min d (min (r-d) (min (2*(v-r)) (v-r+pos (d-r/2)))))

theorem conditional_strong_tent (w z:ι→ℝ)(r u v:ℝ)(r0:0≤r)(u0:0≤u)(uv:u≤v)
    (W:∑i,w i=1)(w0:∀i,0≤w i)(Z0:∀i,0≤z i)(Zr:∀i,z i≤r)
    (M:avg w z=r/2)(e:ι≃ι)(Ne:∀i,w (e i)=w i)(Ze:∀i,z (e i)=r-z i):
    2*gap w z r u v≤strongTent r (v-u) v:=by
  unfold strongTent
  by_cases A:v≤r
  · rw [gap_zero_high w z r u v W w0 A,mul_zero]
    exact le_max_left _ _
  · by_cases B:r+u≤v
    · rw [gap_zero_low w z r u v W w0 Z0 u0 B,mul_zero]
      exact le_max_left _ _
    · have rp:0<r:=by linarith
      have d0:0≤v-u:=by linarith
      have dr:v-u≤r:=by linarith
      have rv:r≤v:=le_of_not_ge A
      have X:=tail_chord w z r (v-u) rp d0 dr W w0 Z0 Zr M
      have Y:=tail_chord w z r (r-(v-u)) rp (by linarith) (by linarith) W w0 Z0 Zr M
      have P:0≤tail w z (r-u):=by
        unfold tail avg
        exact sum_nonneg (fun i _=>mul_nonneg (w0 i) (pos_nonneg _))
      have K:=gap_min w z r u v W M e Ne Ze rv
      have C:=gap_cap w z r u v W w0 rv
      have L1:=min_le_left (tail w z (r-(v-u))) (tail w z (v-u)-tail w z (r-u))
      have L2:=min_le_right (tail w z (r-(v-u))) (tail w z (v-u)-tail w z (r-u))
      have I:=tail_symmetric_increment w z r (r-u) (v-u) (by linarith) W w0 e Ne Ze
      apply le_trans _ (le_max_right _ _)
      apply le_min (by linarith only [K,L2,X,P])
      apply le_min (by linarith only [K,L1,Y])
      exact le_min (by linarith only [C]) (by linarith only [K,L2,I])

#print axioms tail_symmetric_increment
#print axioms conditional_strong_tent
#print axioms tail_mirror
#print axioms gap_min
#print axioms conditional_tent
end
end MathProofs.TwoSureAffineEnvelope
