import MathProofs.OrderValueCompactKnotTangent
namespace OrderValue
open Finset
noncomputable section

/-- A triangular bump of height r is a second difference of hinges. -/
theorem tent_hinge_identity (c r x:ℝ)(rp:0≤r):
    max x (c-r)-2*max x c+max x (c+r)=max (r-|x-c|) 0:=by
  rcases le_or_gt x c with h|h
  · have hc : max x c=c:=max_eq_right h
    have hu : max x (c+r)=c+r:=max_eq_right (by linarith)
    rw [hc,hu,abs_of_nonpos (sub_nonpos.mpr h)]
    rcases le_or_gt x (c-r) with l|l
    · have hl:max x (c-r)=c-r:=max_eq_right l
      rw [hl,max_eq_right (show r - -(x-c) ≤ 0 by linarith)]
      ring
    · have hl:max x (c-r)=x:=max_eq_left l.le
      rw [hl,max_eq_left (show 0 ≤ r - -(x-c) by linarith)]
      ring
  · have hc:max x c=x:=max_eq_left h.le
    have hl:max x (c-r)=x:=max_eq_left (by linarith)
    rw [hc,hl,abs_of_nonneg (sub_nonneg.mpr h.le)]
    rcases le_or_gt x (c+r) with l|l
    · have hu:max x (c+r)=c+r:=max_eq_right l
      rw [hu,max_eq_left (show 0 ≤ r-(x-c) by linarith)]
      ring
    · have hu:max x (c+r)=x:=max_eq_left l.le
      rw [hu,max_eq_right (show r-(x-c)≤0 by linarith)]
      ring

def clusterTent (c r x:ℝ):ℝ:=max (r-|x-c|) 0

def clusterStage {n:ℕ}(w x:Fin n→ℝ)(z t:ℝ):ℝ:=z+∑ i,w i*max (x i) t

theorem tent_stage_identity {n:ℕ}(w x:Fin n→ℝ)(z c r:ℝ)(rp:0≤r):
    clusterStage w x z (c-r)-2*clusterStage w x z c+clusterStage w x z (c+r)=
      ∑ i,w i*clusterTent c r (x i):=by
  unfold clusterStage
  -- direct algebra after distributing each weighted hinge
  calc
    _=(∑ i,w i*max (x i) (c-r))-2*(∑ i,w i*max (x i) c)+(∑ i,w i*max (x i) (c+r)):=by ring
    _=∑ i,w i*(max (x i) (c-r)-2*max (x i) c+max (x i) (c+r)):=by
      rw [mul_sum,←sum_sub_distrib,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    _=_:=by apply sum_congr rfl;intro i _;rw [tent_hinge_identity _ _ _ rp];rfl

theorem clusterTent_near (c r x d:ℝ)(rp:0<r)(dp:0≤d)(h:|x-c| ≤ d):
    |clusterTent c r x-r| ≤ d:=by
  unfold clusterTent
  have H:max (r-|x-c|) 0≤r:=max_le (by linarith [abs_nonneg (x-c)]) rp.le
  rw [abs_of_nonpos (sub_nonpos.mpr H)]
  linarith only [h,le_max_left (r-|x-c|) 0]

theorem clusterTent_far (c r x:ℝ)(h:r≤ |x-c|):clusterTent c r x=0:=by
  unfold clusterTent
  exact max_eq_right (sub_nonpos.mpr h)

/-- The labelled cluster mass is recovered to O(d) by a tent, when
labelled knots are either within d of the center or outside its tent. -/
theorem tent_approximates_mass {n:ℕ}(w x:Fin n→ℝ)(label:Fin n→Bool)
    (c r d:ℝ)(rp:0<r)(dp:0≤d)(wp:∀ i,0≤w i)(wm:∑ i,w i=1)
    (near:∀ i,label i = true →  |x i-c| ≤ d)(far:∀ i,label i = false → r ≤  |x i-c|):
    |(∑ i,w i*clusterTent c r (x i))-r*(∑ i,if label i then w i else 0)| ≤ d:=by
  have E:(∑ i,w i*clusterTent c r (x i))-r*(∑ i,if label i then w i else 0)=
    ∑ i,w i*(clusterTent c r (x i)-(if label i then r else 0)):=by
      simp only [mul_sub,sum_sub_distrib,mul_sum]
      congr 2
      funext i
      cases h:label i <;> simp [h,mul_comm]
  rw [E]
  calc
    |∑ i,w i*(clusterTent c r (x i)-(if label i then r else 0))| ≤ 
      ∑ i,|w i*(clusterTent c r (x i)-(if label i then r else 0))|:=abs_sum_le_sum_abs _ _
    _≤∑ i,w i*d:=by
      apply sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (wp i)]
      apply mul_le_mul_of_nonneg_left _ (wp i)
      cases h:label i
      · simp [h,clusterTent_far _ _ _ (far i h),dp]
      · simp only [h,if_true]
        exact clusterTent_near c r _ d rp dp (near i h)
    _=d:=by rw [←sum_mul,wm,one_mul]

/-- Three stage evaluations at the fixed tent breakpoints determine a
cluster mass to first order, with quantitative error. Ghosts cancel. -/
theorem tent_cluster_mass_bound {n:ℕ}(w x:Fin n→ℝ)(label:Fin n→Bool)
    (z c r d e base:ℝ)(rp:0<r)(dp:0≤d)(ep:0≤e)
    (wp:∀ i,0≤w i)(wm:∑ i,w i=1)
    (near:∀ i,label i = true →  |x i-c| ≤ d)(far:∀ i,label i = false → r ≤  |x i-c|)
    (h:|clusterStage w x z (c-r)-2*clusterStage w x z c+
      clusterStage w x z (c+r)-r*base| ≤ e):
    |(∑ i,if label i then w i else 0)-base| ≤ (d+e)/r:=by
  rw [tent_stage_identity w x z c r rp.le] at h
  have H:=tent_approximates_mass w x label c r d rp dp wp wm near far
  apply (le_div_iff₀ rp).mpr
  rw [←abs_of_pos rp,←abs_mul]
  have Eq:((∑ i,if label i then w i else 0)-base)*r=
    ((∑ i,w i*clusterTent c r (x i))-r*base)-
    ((∑ i,w i*clusterTent c r (x i))-r*(∑ i,if label i then w i else 0)):=by ring
  rw [Eq]
  exact (by
    calc
      |((∑ i,w i*clusterTent c r (x i))-r*base)-((∑ i,w i*clusterTent c r (x i))-r*(∑ i,if label i then w i else 0))| ≤ 
       |(∑ i,w i*clusterTent c r (x i))-r*base|+|(∑ i,w i*clusterTent c r (x i))-r*(∑ i,if label i then w i else 0)|:=by
         simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le ((∑ i,w i*clusterTent c r (x i))-r*base) 0 ((∑ i,w i*clusterTent c r (x i))-r*(∑ i,if label i then w i else 0))
      _≤d+e:=by linarith only [H,h])

#print axioms tent_hinge_identity
#print axioms tent_stage_identity
#print axioms tent_approximates_mass
#print axioms tent_cluster_mass_bound
end
end OrderValue
