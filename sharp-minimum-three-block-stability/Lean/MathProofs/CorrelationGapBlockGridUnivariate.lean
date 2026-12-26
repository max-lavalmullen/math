import MathProofs.CorrelationGapBlockGridReduction
namespace MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000

def cubic (a b c e x:ℝ):ℝ:=a+b*x+c*x^2-e*x^3
def delta (b c e x:ℝ):ℝ:=b+c*(2*x+1)-e*(3*x^2+3*x+1)
def deltaSlope (c e x:ℝ):ℝ:=2*c-3*e-6*e*x

theorem cubic_step (a b c e x:ℝ):
    cubic a b c e (x+1)-cubic a b c e x=delta b c e x:=by unfold cubic delta;ring
theorem delta_diff (b c e x y:ℝ):
    delta b c e y-delta b c e x=(y-x)*(deltaSlope c e x-3*e*(y-x)):=by
  unfold delta deltaSlope;ring

theorem cubic_low_step {b c e x q:ℝ}(he:0 ≤ e)(h:x ≤ q)
    (hs:0 ≤ deltaSlope c e q)(hd:delta b c e q ≤ 0):
    delta b c e x ≤ 0:=by
  have E:=delta_diff b c e q x
  have P:0 ≤ deltaSlope c e q-3*e*(x-q):=by
    linarith only [hs,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 3*e from by linarith) (sub_nonpos.mpr h)]
  have H:=mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) P
  linarith only [E,H,hd]

theorem cubic_high_step {b c e a x y:ℝ}(he:0 ≤ e)(ha:a ≤ x)(hy:x ≤ y)
    (hd:0 ≤ delta b c e a)(hn:delta b c e x < 0):
    delta b c e y ≤ 0:=by
  have D:=delta_diff b c e a x
  have T:deltaSlope c e a-3*e*(x-a) < 0:=by
    by_contra H
    have V:=mul_nonneg (sub_nonneg.mpr ha) (le_of_not_gt H)
    linarith only [D,V,hd,hn]
  have S:deltaSlope c e x-3*e*(y-x) ≤ 0:=by
    unfold deltaSlope at *
    have H:=mul_nonneg he (sub_nonneg.mpr ha)
    have I:=mul_nonneg he (sub_nonneg.mpr hy)
    nlinarith only [H,I,T]
  have E:=delta_diff b c e x y
  have H:=mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy) S
  linarith only [E,H,hn]

theorem walk_nonincreasing {f:ℕ→ℝ}{i j:ℕ}(h:i ≤ j)
    (hs:∀ n,i ≤ n→n < j→f (n+1) ≤ f n):f j ≤ f i:=by
  induction j,h using Nat.le_induction with
  | base=> rfl
  | succ j hj ih =>
    have H:=ih (fun n hn hn' => hs n hn (by omega))
    exact le_trans (hs j hj (by omega)) H

theorem walk_nondecreasing {f:ℕ→ℝ}{i j:ℕ}(h:i ≤ j)
    (hs:∀ n,i ≤ n→n < j→f n ≤ f (n+1)):f i ≤ f j:=by
  induction j,h using Nat.le_induction with
  | base=> rfl
  | succ j hj ih =>
    have H:=ih (fun n hn hn' => hs n hn (by omega))
    exact le_trans H (hs j hj (by omega))

theorem cubic_grid_minimum {a b c e:ℝ}{m endpt:ℕ}
    (hm:2 ≤ m)(hEnd:m+1 ≤ endpt)(he:0 ≤ e)
    (hLow:delta b c e ((m:ℝ)-2) ≤ 0)
    (hSlope:0 ≤ deltaSlope c e ((m:ℝ)-2))
    (hHigh:0 ≤ delta b c e ((m:ℝ)+1))
    (hC1:0 ≤ cubic a b c e ((m:ℝ)-1))
    (hC2:0 ≤ cubic a b c e m)
    (hC3:0 ≤ cubic a b c e ((m:ℝ)+1))
    (hE:0 ≤ cubic a b c e endpt):
    ∀ q ≤ endpt,0 ≤ cubic a b c e q:=by
  intro q hq
  let f:ℕ→ℝ:=fun x=> cubic a b c e x
  have step:∀ n:ℕ,f (n+1)-f n=delta b c e n:=by
    intro n;unfold f;push_cast;exact cubic_step _ _ _ _ _
  have E1:0 ≤ f (m-1):=by unfold f;rw [Nat.cast_sub (by omega:1 ≤ m)];simpa using hC1
  have E3:0 ≤ f (m+1):=by unfold f;push_cast;exact hC3
  by_cases hq1:q ≤ m-1
  · have H:=walk_nonincreasing (f:=f) hq1 (fun n hn hnm=> by
      have N:(n:ℝ) ≤ (m:ℝ)-2:=by
        have E:(n:ℝ)+2 ≤ m:=by exact_mod_cast (show n+2 ≤ m from by omega)
        linarith
      have D:=cubic_low_step he N hSlope hLow
      linarith only [step n,D])
    exact le_trans E1 H
  by_cases hq2:q=m
  · subst q;exact hC2
  have Hq:m+1 ≤ q:=by omega
  by_cases H:∀ n:ℕ,m+1 ≤ n→n < q→0 ≤ delta b c e n
  · have D:=walk_nondecreasing (f:=f) Hq (fun n hn hnq=> by linarith only [step n,H n hn hnq])
    exact le_trans E3 D
  · push_neg at H
    obtain ⟨n,hn,hnq,hd⟩:=H
    have D:=walk_nonincreasing (f:=f) hq (fun z hz hzE=> by
      have I:((m:ℝ)+1) ≤ (n:ℝ):=by exact_mod_cast hn
      have J:(n:ℝ) ≤ (z:ℝ):=by exact_mod_cast (show n ≤ z from by omega)
      have V:=cubic_high_step he I J hHigh hd
      linarith only [step z,V])
    exact le_trans hE D

theorem quadratic_from_neighbors {a b c j:ℝ}(hc:0 ≤ c)
    (hz:a+b*j+c*j^2=0)
    (hl:0 ≤ a+b*(j-1)+c*(j-1)^2)(hr:0 ≤ a+b*(j+1)+c*(j+1)^2):
    ∀ d:ℤ,0 ≤ a+b*(j+d)+c*(j+d)^2:=by
  intro d
  have HL:-(b+2*c*j) ≤ c:=by nlinarith only [hz,hr] -- corrected below
  have HR:b+2*c*j ≤ c:=by nlinarith only [hz,hl]
  have E:a+b*(j+d)+c*(j+d)^2=c*(d:ℝ)^2+(b+2*c*j)*d:=by nlinarith only [hz]
  by_cases D:0 ≤ d
  · have D':0 ≤ (d:ℝ):=by exact_mod_cast D
    have DD:(d:ℝ) ≤ (d:ℝ)^2:=by
      have T:d=0 ∨ 1≤d:=by omega
      rcases T with rfl|T
      · norm_num
      · have P:1≤(d:ℝ):=by exact_mod_cast T
        nlinarith only [mul_nonneg D' (sub_nonneg.mpr P)]
    have X:=mul_nonneg hc (sub_nonneg.mpr DD)
    have Y:=mul_nonneg D' (show 0 ≤ c+(b+2*c*j) from by linarith)
    nlinarith only [E,X,Y]
  · have D':(d:ℝ) ≤ 0:=by exact_mod_cast (le_of_not_ge D)
    have DD:-(d:ℝ) ≤ (d:ℝ)^2:=by
      have T:d≤ -1:=by omega
      have P:(d:ℝ)≤ -1:=by exact_mod_cast T
      nlinarith only [mul_nonneg (neg_nonneg.mpr D') (show 0≤-(d:ℝ)-1 from by linarith)]
    have X:=mul_nonneg hc (sub_nonneg.mpr DD)
    have Y:=mul_nonneg (neg_nonneg.mpr D') (show 0 ≤ c-(b+2*c*j) from by linarith)
    nlinarith only [E,X,Y]

theorem concave_quadratic_minimum {a b c x hi:ℝ}
    (hc:c ≤ 0)(hx:0 ≤ x)(hxh:x ≤ hi)
    (h0:0 ≤ a)(h1:0 ≤ a+b*hi+c*hi^2):
    0 ≤ a+b*x+c*x^2:=by
  by_cases hhi:hi=0
  · have X:x=0:=by linarith
    simp [X,h0]
  have H:0 < hi:=lt_of_le_of_ne (le_trans hx hxh) (Ne.symm hhi)
  have D':hi*(a+b*x+c*x^2)=(hi-x)*a+x*(a+b*hi+c*hi^2)-c*x*(hi-x)*hi:=by ring
  have T:=mul_nonneg (sub_nonneg.mpr hxh) h0
  have U:=mul_nonneg hx h1
  have V:=mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc hx) (sub_nonneg.mpr hxh)
  have W:0 ≤ hi*(a+b*x+c*x^2):=by linarith only [D',T,U,mul_nonpos_of_nonpos_of_nonneg V (le_of_lt H)]
  exact nonneg_of_mul_nonneg_right W H

#print axioms cubic_grid_minimum
#print axioms quadratic_from_neighbors
#print axioms concave_quadratic_minimum
end
end MathProofs.CorrelationGapBlockGridReduction
