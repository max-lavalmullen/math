import MathProofs.CorrelationGapBlockGridUnivariate
namespace MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000
theorem quadratic_neighbors_strict {a b c j:ℝ}(hc:0 ≤ c)
    (hz:a+b*j+c*j^2=0)
    (hl:0 < a+b*(j-1)+c*(j-1)^2)(hr:0 < a+b*(j+1)+c*(j+1)^2)
    (d:ℤ)(hd:d≠0):0 < a+b*(j+d)+c*(j+d)^2:=by
  have HL:-(b+2*c*j) < c:=by nlinarith only [hz,hr]
  have HR:b+2*c*j < c:=by nlinarith only [hz,hl]
  have E:a+b*(j+d)+c*(j+d)^2=c*(d:ℝ)^2+(b+2*c*j)*d:=by nlinarith only [hz]
  by_cases D:0 ≤ d
  · have D':0 < (d:ℝ):=by exact_mod_cast (show 0 < d from by omega)
    have DD:(d:ℝ) ≤ (d:ℝ)^2:=by
      have P:1≤(d:ℝ):=by exact_mod_cast (show 1≤d from by omega)
      nlinarith only [mul_nonneg (le_of_lt D') (sub_nonneg.mpr P)]
    have X:=mul_nonneg hc (sub_nonneg.mpr DD)
    have Y:=mul_pos D' (show 0 < c+(b+2*c*j) from by linarith)
    nlinarith only [E,X,Y]
  · have D':(d:ℝ) < 0:=by exact_mod_cast (lt_of_not_ge D)
    have DD:-(d:ℝ) ≤ (d:ℝ)^2:=by
      have P:(d:ℝ)≤ -1:=by exact_mod_cast (show d≤ -1 from by omega)
      nlinarith only [mul_nonneg (le_of_lt (neg_pos.mpr D')) (show 0≤-(d:ℝ)-1 from by linarith)]
    have X:=mul_nonneg hc (sub_nonneg.mpr DD)
    have Y:=mul_pos (neg_pos.mpr D') (show 0 < c-(b+2*c*j) from by linarith)
    nlinarith only [E,X,Y]
theorem concave_quadratic_strict_left {a b c x hi:ℝ}
    (hc:c≤0)(hx:0≤x)(hxh:x < hi)(h0:0<a)(h1:0≤a+b*hi+c*hi^2):
    0<a+b*x+c*x^2:=by
  have H:0<hi:=lt_of_le_of_lt hx hxh
  have D:hi*(a+b*x+c*x^2)=(hi-x)*a+x*(a+b*hi+c*hi^2)-c*x*(hi-x)*hi:=by ring
  have T:=mul_pos (sub_pos.mpr hxh) h0
  have U:=mul_nonneg hx h1
  have V:=mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc hx) (sub_nonneg.mpr (le_of_lt hxh))
  have W:0<hi*(a+b*x+c*x^2):=by linarith only [D,T,U,mul_nonpos_of_nonpos_of_nonneg V (le_of_lt H)]
  exact pos_of_mul_pos_right W (le_of_lt H)
theorem concave_quadratic_strict {a b c x hi:ℝ}
    (hc:c≤0)(hx:0≤x)(hxh:x≤hi)(h0:0<a)(h1:0<a+b*hi+c*hi^2):
    0<a+b*x+c*x^2:=by
  rcases lt_or_eq_of_le hxh with H|rfl
  · exact concave_quadratic_strict_left hc hx H h0 (le_of_lt h1)
  · exact h1
theorem cubic_grid_strict_away {a b c e:ℝ}{m endpt:ℕ}
    (hm:2≤m)(hEnd:m+1≤endpt)(he:0≤e)
    (hLow:delta b c e ((m:ℝ)-2)<0)
    (hSlope:0≤deltaSlope c e ((m:ℝ)-2))
    (hHigh:0≤delta b c e ((m:ℝ)+1))
    (hC1:0≤cubic a b c e ((m:ℝ)-1))
    (hC3:0<cubic a b c e ((m:ℝ)+1))
    (hE:0≤cubic a b c e endpt)
    (q:ℕ)(hq:q≤endpt)(Q1:q≠m-1)(Q2:q≠m)(QE:q≠endpt):
    0<cubic a b c e q:=by
  let f:ℕ→ℝ:=fun x=>cubic a b c e x
  have step:∀ n:ℕ,f (n+1)-f n=delta b c e n:=by
    intro n;unfold f;push_cast;exact cubic_step _ _ _ _ _
  have E1:0≤f (m-1):=by unfold f;rw [Nat.cast_sub (by omega:1≤m)];simpa using hC1
  have E3:0<f (m+1):=by unfold f;push_cast;exact hC3
  by_cases H:q < m-1
  · have Low:∀ n:ℕ,n < m-1→delta b c e n<0:=by
      intro n hn
      have N:(n:ℝ)≤(m:ℝ)-2:=by
        have E:(n:ℝ)+2≤m:=by exact_mod_cast (show n+2≤m from by omega)
        linarith
      have D:=delta_diff b c e ((m:ℝ)-2) n
      have P:0≤deltaSlope c e ((m:ℝ)-2)-3*e*((n:ℝ)-((m:ℝ)-2)):=by
        linarith only [hSlope,mul_nonpos_of_nonneg_of_nonpos (show 0≤3*e from by linarith) (sub_nonpos.mpr N)]
      have M:=mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr N) P
      linarith only [D,M,hLow]
    have W:=walk_nonincreasing (f:=f) (show q+1≤m-1 from by omega) (fun n hn hj=>by linarith only [step n,Low n hj])
    linarith only [E1,W,step q,Low q H]
  · have Hq:m+1≤q:=by omega
    by_cases D:∀ n:ℕ,m+1≤n→n < q→0≤delta b c e n
    · have W:=walk_nondecreasing (f:=f) Hq (fun n hn hq=>by linarith only [step n,D n hn hq])
      exact lt_of_lt_of_le E3 W
    · push_neg at D
      obtain ⟨n,hn,hnq,hd⟩:=D
      have I:((m:ℝ)+1)≤(n:ℝ):=by exact_mod_cast hn
      have Neg:∀z:ℕ,n≤z→delta b c e z<0:=by
        intro z hz
        -- Existing high-step bound supplies nonpositive difference; use its
        -- proof with the strictly negative anchor to retain strictness.
        have Hnz:(n:ℝ)≤z:=by exact_mod_cast hz
        have X:=delta_diff b c e ((m:ℝ)+1) n
        have T:deltaSlope c e ((m:ℝ)+1)-3*e*((n:ℝ)-((m:ℝ)+1))<0:=by
          by_contra U
          have V:=mul_nonneg (sub_nonneg.mpr I) (le_of_not_gt U)
          linarith only [X,V,hHigh,hd]
        have S:deltaSlope c e n-3*e*((z:ℝ)-n)≤0:=by
          unfold deltaSlope at *
          have A:=mul_nonneg he (sub_nonneg.mpr I)
          have B:=mul_nonneg he (sub_nonneg.mpr Hnz)
          nlinarith only [A,B,T]
        have X:=delta_diff b c e n z
        have M:=mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr Hnz) S
        linarith only [X,M,hd]
      have W:=walk_nonincreasing (f:=f) (show q+1≤endpt from by omega) (fun z hz hE=>by linarith only [step z,Neg z (by omega)])
      have T:=Neg q (by omega)
      linarith only [E1,hE,W,step q,T]
#print axioms quadratic_neighbors_strict
#print axioms concave_quadratic_strict
#print axioms cubic_grid_strict_away
end
end MathProofs.CorrelationGapBlockGridReduction
