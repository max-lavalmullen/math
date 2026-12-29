import MathProofs.CorrelationGapTwoSureAffineStrongCertificate
namespace MathProofs.TwoSureAffineEnvelope
open Finset MeasureTheory intervalIntegral Set
open scoped Interval
noncomputable section
set_option maxHeartbeats 0

def lineArea (g:Line)(a b:ℝ):ℝ :=
  2*g.1*(b^3-a^3)/3+g.2*(b^2-a^2)

theorem weighted_line (g:Line)(a b:ℝ):
    (∫ p in a..b,2*p*line g p)=lineArea g a b:=by
  have E:(fun p:ℝ=>2*p*line g p)=(fun p=>2*g.1*p^2+2*g.2*p):=by
    funext p;unfold line;ring
  rw [E,intervalIntegral.integral_add
    ((by fun_prop : Continuous (fun t:ℝ=>2*g.1*t^2)).intervalIntegrable a b)
    ((by fun_prop : Continuous (fun t:ℝ=>2*g.2*t)).intervalIntegrable a b),
    intervalIntegral.integral_const_mul,integral_pow,
    intervalIntegral.integral_const_mul,integral_id]
  unfold lineArea
  ring

/-- Each support line need only dominate the original function, not
coincide with a globally constructed concave hull. -/
theorem bern_line (as:List ℝ)(A:∀a∈as,0≤a)(S:as.sum=1)
    (f:ℝ→ℝ)(g:Line)(p E:ℝ)(hp:p∈Icc (0:ℝ) 1)
    (B:∀r∈Icc (0:ℝ) 1,f r≤line g r+E):
    bernAvg p as f≤line g p+E:=by
  have K:=bern_mono as p hp.1 hp.2 A f (fun r=>g.1*r+(g.2+E)) (by
    intro x hx
    rw [S] at hx
    have H:=B x hx
    unfold line at H
    linarith only [H])
  rw [bern_affine,S] at K
  unfold line
  linarith only [K]

theorem weighted_line_bound (as:List ℝ)(A:∀a∈as,0≤a)(S:as.sum=1)
    (f:ℝ→ℝ)(g:Line)(a b E:ℝ)(a0:0≤a)(ab:a≤b)(b1:b≤1)
    (B:∀r∈Icc (0:ℝ) 1,f r≤line g r+E):
    (∫ p in a..b,2*p*bernAvg p as f)≤lineArea g a b+E*(b^2-a^2):=by
  have C:Continuous (fun p:ℝ=>2*p*bernAvg p as f):=
    (continuous_const.mul continuous_id).mul (bern_cont as f)
  let G:Line:=(g.1,g.2+E)
  have D:Continuous (fun p:ℝ=>2*p*line G p):=by unfold line;fun_prop
  have K:=intervalIntegral.integral_mono_on (μ:=volume) ab (C.intervalIntegrable a b)
    (D.intervalIntegrable a b) (fun p hp=>by
      have P:=bern_line as A S f g p E ⟨a0.trans hp.1,hp.2.trans b1⟩ B
      have Q:0≤2*p:=by linarith [hp.1]
      apply mul_le_mul_of_nonneg_left _ Q
      unfold G line at *
      linarith only [P])
  rw [weighted_line] at K
  have EQ:lineArea G a b=lineArea g a b+E*(b^2-a^2):=by
    unfold G lineArea;ring
  rwa [EQ] at K

/-- A list of consecutive intervals annotated by affine upper supports.
The endpoints themselves need not be points of contact. -/
inductive LineCover (f:ℝ→ℝ)(E:ℝ):ℝ→ℝ→ℝ→Prop
  | nil (a:ℝ):LineCover f E a a 0
  | cons (a b c:ℝ)(g:Line)(area:ℝ)
      (a0:0≤a)(ab:a≤b)(b1:b≤1)
      (dom:∀r∈Icc (0:ℝ) 1,f r≤line g r+E)
      (tail:LineCover f E b c area):
      LineCover f E a c (lineArea g a b+area)

theorem lineCover_bound (as:List ℝ)(A:∀a∈as,0≤a)(S:as.sum=1)
    (f:ℝ→ℝ)(E a b area:ℝ)(K:LineCover f E a b area):
    (∫ p in a..b,2*p*bernAvg p as f)≤area+E*(b^2-a^2):=by
  have C:Continuous (fun p:ℝ=>2*p*bernAvg p as f):=
    (continuous_const.mul continuous_id).mul (bern_cont as f)
  induction K with
  | nil a => simp
  | cons a b c g area a0 ab b1 dom tail ih =>
    have B:=weighted_line_bound as A S f g a b E a0 ab b1 dom
    have J:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      (C.intervalIntegrable a b) (C.intervalIntegrable b c)
    linarith only [B,ih,J]

/-- A translated rational certificate is valid in its complete rectangle,
including the edges and vertices. -/
theorem strong_cover_bound (as:List ℝ)(A:∀a∈as,0≤a)(S:as.sum=1)
    (d v D V ed ev E area vmin:ℝ)
    (ed0:0≤ed)(ev0:0≤ev)(dhi:d≤D+ed)(dlo:D≤d+ed)(vhi:v≤V+ev)
    (E1:ed≤E)(E2:2*ev≤E)(E3:ed+ev≤E)(vlow:vmin≤v)
    (K:LineCover (fun r=>strongTent r D V) 0 0 1 area)
    (cert:area+E<(173/1000:ℝ)*(1/2+vmin)):
    (∫ p in (0:ℝ)..1,2*p*bernAvg p as (fun r=>strongTent r d v))<
      (173/1000:ℝ)*(1/2+v):=by
  have T {a b area:ℝ}(L:LineCover (fun r=>strongTent r D V) 0 a b area):
      LineCover (fun r=>strongTent r d v) E a b area:=by
    induction L with
    | nil a => exact LineCover.nil a
    | cons a b c g area a0 ab b1 dom tail ih =>
      apply LineCover.cons a b c g area a0 ab b1 _ ih
      intro r hr
      have B:=strong_lipschitz r d v D V ed ev E ed0 ev0 dhi dlo vhi E1 E2 E3
      have L:=dom r hr
      linarith only [B,L]
  have B:=lineCover_bound as A S (fun r=>strongTent r d v) E 0 1 area (T K)
  norm_num at B
  linarith only [B,cert,vlow]

#print axioms weighted_line_bound
#print axioms lineCover_bound
#print axioms strong_cover_bound
end
end MathProofs.TwoSureAffineEnvelope
