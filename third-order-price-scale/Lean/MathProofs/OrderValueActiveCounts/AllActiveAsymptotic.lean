import MathProofs.OrderValueHeterogeneousSure.RepeatedActual
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section

/-- At fixed cutoff index, the cardinality-scaled limiting repeated-sure
loss is nondecreasing. This fills the gaps between square horizons. -/
theorem scaled_loss_mono (j n m:ℕ)(j1:1≤j)(jn:j≤n)(nm:n≤m):
    (n:ℝ)*loss n j≤(m:ℝ)*loss m j:=by
  rw [loss_closed _ _ jn,loss_closed _ _ (jn.trans nm)]
  push_cast
  let a:ℝ:=j
  let b:ℝ:=n
  let c:ℝ:=m
  have a1:1≤a:=by dsimp [a];exact_mod_cast j1
  have ab:a≤b:=by dsimp [a,b];exact_mod_cast jn
  have bc:b≤c:=by dsimp [b,c];exact_mod_cast nm
  have a0:0≤a:=by linarith
  have b1:1≤b:=by linarith
  have c1:1≤c:=by linarith
  let N (z:ℝ):=z*(a*(2*z-a+1))
  let D (z:ℝ):=(z+1)*((5*z+10)*a+4*z+6)
  have bp:0<D b:=by dsimp [D];positivity
  have cp:0<D c:=by dsimp [D];positivity
  change b*(a*(2*b-a+1)/D b)≤c*(a*(2*c-a+1)/D c)
  rw [←mul_div_assoc,←mul_div_assoc]
  change N b/D b≤N c/D c
  apply (div_le_div_iff₀ bp cp).mpr
  have ident:N c*D b-N b*D c=
      a*(c-b)*(5*a^2*c*b-10*a^2+29*a*c*b+20*a*c+20*a*b+4*a+16*c*b+12*c+12*b+6):=by
    dsimp [N,D];ring
  have cb:a≤c*b:=by
    have H:=mul_nonneg (show 0≤c by linarith) (show 0≤b-1 by linarith)
    nlinarith only [H,ab,bc]
  have J:=mul_nonneg a0 (sub_nonneg.mpr cb)
  have nonneg:0≤5*a^2*c*b-10*a^2+29*a*c*b+20*a*c+20*a*b+4*a+16*c*b+12*c+12*b+6:=by
    have h1:0≤5*a^2*c*b:=by positivity
    have h2:0≤19*a*c*b:=by positivity
    have h3:0≤20*a*c+20*a*b+4*a+16*c*b+12*c+12*b+6:=by positivity
    nlinarith only [J,h1,h2,h3]
  have P:0≤N c*D b-N b*D c:=by rw [ident];exact mul_nonneg (mul_nonneg a0 (sub_nonneg.mpr bc)) nonneg
  linarith

theorem all_active_sharp_asymptotic (k m:ℕ)(hk:1≤k)(hm:k*k≤m)(ε:ℝ)(he:0<ε):
    ∃ (X:Law 2)(B:NNReal),
      let x:Fin (m+2):=⟨0,by omega⟩
      let b:Fin (m+2):=⟨1,by omega⟩
      let c:=repeatedSure b B
      let G:=oneRandomStages (stop X) c x
      0<revealedOrder G ∧
      (activeSet (stop X) B c (((univ:Finset (Fin (m+2))).erase x).erase b)).card=m ∧
      (2/5:ℝ)-2/(k:ℝ)-ε< (m:ℝ)*(1-hiddenOrder G/revealedOrder G):=by
  let η:=ε/((m:ℝ)+1)
  have ep:0<η:=by dsimp [η];positivity
  obtain ⟨X,B,hR,hcard,H⟩:=actual_repeated_near m k η ep
  have ks:k≤k*k:=by nlinarith
  have K:=scaled_loss_mono k (k*k) m hk ks hm
  have bound: (2/5:ℝ)-2/(k:ℝ)≤(m:ℝ)*loss m k:=(square_loss_scaled_lower k hk).trans K
  let x:Fin (m+2):=⟨0,by omega⟩
  let b:Fin (m+2):=⟨1,by omega⟩
  let c:=repeatedSure b B
  let G:=oneRandomStages (stop X) c x
  have mp:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have err:(m:ℝ)*η<ε:=by
    dsimp [η]
    rw [←mul_div_assoc]
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith only [he]
  refine ⟨X,B,hR,hcard,?_⟩
  change (2/5:ℝ)-2/(k:ℝ)-ε<(m:ℝ)*(1-hiddenOrder G/revealedOrder G)
  have J:=mul_lt_mul_of_pos_left H mp
  change (m:ℝ)*(hiddenOrder G/revealedOrder G)<(m:ℝ)*(1-loss m k+η) at J
  nlinarith only [bound,err,J]

#print axioms scaled_loss_mono
#print axioms all_active_sharp_asymptotic
end
end HeterogeneousSure
end OrderValue
