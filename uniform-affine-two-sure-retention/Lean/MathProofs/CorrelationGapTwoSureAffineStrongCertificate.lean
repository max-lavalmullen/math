import MathProofs.CorrelationGapTwoSureAffineBernoulliCore
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0

/-- One-sided perturbation bound for the strong tent. It is the only
discretization error in the dyadic rectangle certificate. -/
theorem strong_lipschitz (r d v D V ed ev E:ℝ)
    (ed0:0≤ed)(ev0:0≤ev)(dhi:d≤D+ed)(dlo:D≤d+ed)(vhi:v≤V+ev)
    (E1:ed≤E)(E2:2*ev≤E)(E3:ed+ev≤E):
    strongTent r d v≤strongTent r D V+E:=by
  have E0:0≤E:=ed0.trans E1
  have P:pos (d-r/2)≤pos (D-r/2)+ed:=by
    unfold pos
    apply max_le
    · linarith [le_max_left (D-r/2) (0:ℝ)]
    · linarith [le_max_right (D-r/2) (0:ℝ)]
  have A:d≤D+E:=by linarith
  have B:r-d≤r-D+E:=by linarith
  have C:2*(v-r)≤2*(V-r)+E:=by linarith
  have K:v-r+pos (d-r/2)≤V-r+pos (D-r/2)+E:=by linarith
  have L:min d (min (r-d) (min (2*(v-r)) (v-r+pos (d-r/2))))≤
      min (D+E) (min (r-D+E) (min (2*(V-r)+E) (V-r+pos (D-r/2)+E))) :=
    min_le_min A (min_le_min B (min_le_min C K))
  simp only [min_add_add_right] at L
  unfold strongTent
  apply max_le
  · linarith [le_max_left (0:ℝ) (min D (min (r-D) (min (2*(V-r)) (V-r+pos (D-r/2)))))]
  · exact L.trans (add_le_add_right (le_max_right _ _) E)

abbrev Line := ℝ×ℝ
def line (f:Line)(r:ℝ):ℝ:=f.1*r+f.2
def blend (t:ℝ)(f g:Line):Line:=(t*f.1+(1-t)*g.1,t*f.2+(1-t)*g.2)

theorem line_blend (t:ℝ)(f g:Line)(r:ℝ):
    line (blend t f g) r=t*line f r+(1-t)*line g r:=by unfold line blend;ring

theorem line_between (f g:Line)(a b r:ℝ)(ar:a≤r)(rb:r≤b)
    (A:line f a≤line g a)(B:line f b≤line g b):line f r≤line g r:=by
  by_cases E:a=b
  · have R:r=a:=by linarith
    rwa [R]
  · have ab:0<b-a:=sub_pos.mpr (lt_of_le_of_ne (ar.trans rb) E)
    let t:ℝ:=(r-a)/(b-a)
    have T0:0≤t:=div_nonneg (sub_nonneg.mpr ar) ab.le
    have T1:t≤1:=(div_le_iff₀ ab).2 (by linarith)
    have T:t*(b-a)=r-a:=by dsimp [t];field_simp [ne_of_gt ab]
    have R:r=(1-t)*a+t*b:=by linarith only [T]
    have X:=mul_le_mul_of_nonneg_left A (sub_nonneg.mpr T1)
    have Y:=mul_le_mul_of_nonneg_left B T0
    rw [R]
    unfold line at X Y ⊢
    linarith only [X,Y]

/-- Coordinatewise upper relaxation of the strong conditional gap on a box. -/
def boxTent (r l h v:ℝ):ℝ:=max 0 (min h (min (r-l) (min (2*(v-r)) (v-r+pos (h-r/2)))))

theorem boxTent_dom (r d v l h w:ℝ)(L:l≤d)(H:d≤h)(V:v≤w):
    strongTent r d v≤boxTent r l h w:=by
  have P:pos (d-r/2)≤pos (h-r/2):=max_le_max (by linarith) le_rfl
  unfold strongTent boxTent
  exact max_le_max le_rfl (min_le_min H (min_le_min (by linarith)
    (min_le_min (by linarith) (by linarith))))

/-- At each of the two branches in r, the strong tent is the positive part
of the minimum of four explicit affine forms. -/
def parts (low:Bool)(l h v:ℝ)(i:Fin 4):Line:=
  (![ (0,h),(1,-l),(-2,2*v),if low then (-3/2,v+h) else (-1,v)] : Fin 4 → Line) i

def branchMin (low:Bool)(l h v r:ℝ):ℝ:=
  min (line (parts low l h v 0) r)
    (min (line (parts low l h v 1) r)
      (min (line (parts low l h v 2) r) (line (parts low l h v 3) r)))

theorem branch_le (low:Bool)(l h v r:ℝ)(i:Fin 4):
    branchMin low l h v r≤line (parts low l h v i) r:=by
  fin_cases i
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

theorem branch_low (l h v r:ℝ)(R:r≤2*h):boxTent r l h v=max 0 (branchMin true l h v r):=by
  unfold boxTent pos
  change max 0 (min h (min (r-l) (min (2*(v-r)) (v-r+max (h-r/2) 0))))=
    max 0 (min (0*r+h) (min (1*r+(-l)) (min ((-2)*r+2*v) ((-3/2)*r+(v+h)))))
  rw [max_eq_left (show 0≤h-r/2 by linarith)]
  ring_nf

theorem branch_high (l h v r:ℝ)(R:2*h≤r):boxTent r l h v=max 0 (branchMin false l h v r):=by
  unfold boxTent pos
  change max 0 (min h (min (r-l) (min (2*(v-r)) (v-r+max (h-r/2) 0))))=
    max 0 (min (0*r+h) (min (1*r+(-l)) (min ((-2)*r+2*v) ((-1)*r+v))))
  rw [max_eq_right (show h-r/2≤0 by linarith),add_zero]
  ring_nf

/-- A two-term combination certifies an affine upper support on any branch.
Only the endpoint inequalities and nonnegative combination weights need
kernel arithmetic. This permits small portable rational data certificates. -/
theorem branch_line_certificate (low:Bool)(l h v a b r:ℝ)(g:Line)(i j:Fin 4)(t:ℝ)
    (ar:a≤r)(rb:r≤b)(t0:0≤t)(t1:t≤1)
    (A:line (blend t (parts low l h v i) (parts low l h v j)) a≤line g a)
    (B:line (blend t (parts low l h v i) (parts low l h v j)) b≤line g b)
    (C:0≤line g a)(D:0≤line g b):
    max 0 (branchMin low l h v r)≤line g r:=by
  apply max_le
  · have A0:line ((0,0):Line) a≤line g a:=by simpa [line] using C
    have B0:line ((0,0):Line) b≤line g b:=by simpa [line] using D
    simpa [line] using line_between ((0,0):Line) g a b r ar rb A0 B0
  · have I:=branch_le low l h v r i
    have J:=branch_le low l h v r j
    have P:=mul_le_mul_of_nonneg_left I t0
    have Q:=mul_le_mul_of_nonneg_left J (sub_nonneg.mpr t1)
    have E:=line_between _ g a b r ar rb A B
    rw [line_blend] at E
    linarith only [P,Q,E]

/-- The arithmetic final step for the improved envelope, conditional on
the actual integrated gap bound. -/
theorem improved_ratio (H R v G:ℝ)(v0:0≤v)(H0:1/2+v≤H)
    (D:R-H≤G/4)(B:G<(173/1000:ℝ)*(1/2+v))(RP:0<R):
    (4000/4173:ℝ)<H/R:=by
  apply (lt_div_iff₀ RP).2
  linarith only [D,B,H0]

theorem beats_three_offer_root :
    (267+4*Real.sqrt 102)/321<(4000/4173:ℝ):=by
  have E:0<((4000/4173:ℝ)*321-267)/4:=by norm_num
  have K:(Real.sqrt (102:ℝ))^2=102:=Real.sq_sqrt (by norm_num)
  have S:0≤Real.sqrt (102:ℝ):=Real.sqrt_nonneg _
  have B:102<(((4000/4173:ℝ)*321-267)/4)^2:=by norm_num
  have X:Real.sqrt (102:ℝ)<((4000/4173:ℝ)*321-267)/4:=by
    by_contra C
    have I:=mul_nonneg (sub_nonneg.mpr (le_of_not_gt C)) (show 0≤Real.sqrt (102:ℝ)+((4000/4173:ℝ)*321-267)/4 by linarith)
    nlinarith only [I,K,B]
  linarith only [X]

#print axioms improved_ratio
#print axioms beats_three_offer_root
#print axioms strong_lipschitz
#print axioms line_between
#print axioms branch_line_certificate
end
end MathProofs.TwoSureAffineEnvelope
