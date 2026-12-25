import MathProofs.OrderValueSureSymmetry.GroupHighClip
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {α:Type*}[DecidableEq α]

/-- The two reciprocal factors in the mesoscopic approximation are
uniformly close to their deterministic counterparts whenever ar/m grows. -/
theorem reciprocal_uniform_factors (q m a r t:ℝ)(q0:0≤q)(ap:0<a)(am:a≤m)(tp:0<t)(tr:t≤r)(rm:r≤m):
    let μ:=r*a/m+1
    let B:=μ*(m+1)/((a+1)*(r+1))
    let A:=q*(r+1)/(t*μ)
    let Astar:=q*m/(t*a)
    let η:=m/(a*t)
    0≤B-1 ∧ B-1≤η ∧ 0≤A ∧ A≤Astar ∧ Astar-A≤Astar*η:=by
  dsimp only
  have mp:0<m:=lt_of_lt_of_le ap am
  have rp:0<r:=lt_of_lt_of_le tp tr
  let μ:=r*a/m+1
  let B:=μ*(m+1)/((a+1)*(r+1))
  let A:=q*(r+1)/(t*μ)
  let Astar:=q*m/(t*a)
  let η:=m/(a*t)
  have μp:0<μ:=by dsimp [μ];positivity
  have η0:0≤η:=by dsimp [η];positivity
  have A0:0≤A:=by dsimp [A];positivity
  have S:0≤Astar:=by dsimp [Astar];positivity
  have E:B-1=((m-a)*(m-r))/(m*(a+1)*(r+1)):=by dsimp [B,μ];field_simp;ring
  have B0:0≤B-1:=by rw [E];exact div_nonneg (mul_nonneg (sub_nonneg.mpr am) (sub_nonneg.mpr rm)) (by positivity)
  have BE:B-1≤η:=by
    rw [E]
    calc
      _≤m^2/(m*(a+1)*(r+1)):=by
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith only [mul_le_mul (show m-a≤m by linarith) (show m-r≤m by linarith)
          (sub_nonneg.mpr rm) mp.le]
      _=m/((a+1)*(r+1)):=by field_simp;ring
      _≤η:=by
        dsimp [η]
        apply div_le_div_of_nonneg_left mp.le (by positivity)
        exact mul_le_mul (show a≤a+1 by linarith) (show t≤r+1 by linarith) tp.le (show 0≤a+1 by linarith)
  have F:Astar-A=Astar*((m-a)/(r*a+m)):=by dsimp [Astar,A,μ];field_simp;ring
  have K:0≤Astar-A:=by rw [F];exact mul_nonneg S (div_nonneg (sub_nonneg.mpr am) (by positivity))
  have T:(m-a)/(r*a+m)≤η:=by
    dsimp [η]
    calc
      _≤m/(r*a+m):=div_le_div_of_nonneg_right (by linarith) (by positivity)
      _≤m/(a*t):=by
        apply div_le_div_of_nonneg_left mp.le (by positivity)
        have J:=mul_le_mul_of_nonneg_right tr ap.le
        linarith only [J,mp,show a*t=t*a by ring]
  exact ⟨B0,BE,A0,sub_nonneg.mp K,by rw [F];exact mul_le_mul_of_nonneg_left T S⟩

theorem high_clip_uniform_error (U:Finset α)(p:α→Prop)[DecidablePred p]
    (q:ℝ)(q0:0≤q)(r t:ℕ)(tp:0<t)(tr:t≤r)(hr:r≤U.card)(ap:0<groupCount p U)
    (ε:ℝ)(ep:0<ε):
    let Astar:ℝ:=q*(U.card:ℝ)/((t:ℝ)*(groupCount p U:ℝ))
    let η:ℝ:=(U.card:ℝ)/((groupCount p U:ℝ)*(t:ℝ))
    |subsetAvg U r (fun T=>q-(1/(t:ℝ))*(groupCount p T:ℝ)/(r:ℝ)-
        groupGap q (1/(t:ℝ)) r p T)-
      max 0 (Astar-q*((r:ℝ)+1-t)/(t:ℝ))|≤
      Astar*(ε*(1+η)+η/(4*ε)+η)+(groupCount p U:ℝ)/((t:ℝ)*(U.card:ℝ)):=by
  dsimp only
  let μ:ℝ:=(r:ℝ)*(groupCount p U:ℝ)/(U.card:ℝ)+1
  let B:ℝ:=μ*((U.card:ℝ)+1)/(((groupCount p U:ℝ)+1)*((r:ℝ)+1))
  let A:ℝ:=q*((r:ℝ)+1)/((t:ℝ)*μ)
  let S:ℝ:=q*(U.card:ℝ)/((t:ℝ)*(groupCount p U:ℝ))
  let η:ℝ:=(U.card:ℝ)/((groupCount p U:ℝ)*(t:ℝ))
  let D:ℝ:=q*((r:ℝ)+1-t)/(t:ℝ)
  let F:=subsetAvg U r (fun T=>q-(1/(t:ℝ))*(groupCount p T:ℝ)/(r:ℝ)-groupGap q (1/(t:ℝ)) r p T)
  have am:groupCount p U≤U.card:=by unfold groupCount;exact card_filter_le _ _
  have K:=reciprocal_uniform_factors q (U.card:ℝ) (groupCount p U:ℝ) (r:ℝ) (t:ℝ) q0
      (by exact_mod_cast ap) (by exact_mod_cast am) (by exact_mod_cast tp) (by exact_mod_cast tr) (by exact_mod_cast hr)
  change 0≤B-1 ∧ B-1≤η ∧ 0≤A ∧ A≤S ∧ S-A≤S*η at K
  obtain ⟨B0,B1,A0,AS,SA⟩:=K
  have L:=high_clip_avg_error U p q q0 r t (by omega) tp hr ε ep
  change |F-max 0 (A-D)|≤A*(ε*B+(B-1)/(4*ε))+(groupCount p U:ℝ)/((t:ℝ)*(U.card:ℝ)) at L
  have H:=positive_part_lipschitz (A-D) (S-D)
  have E:|(A-D)-(S-D)|=S-A:=by rw [show (A-D)-(S-D)=A-S by ring,abs_of_nonpos (sub_nonpos.mpr AS)];ring
  rw [E] at H
  have J:ε*B+(B-1)/(4*ε)≤ε*(1+η)+η/(4*ε):=by
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith only [B1]) ep.le) (div_le_div_of_nonneg_right B1 (by positivity))
  have J0:0≤ε*B+(B-1)/(4*ε):=by positivity
  have S0:0≤S:=A0.trans AS
  have M:=mul_le_mul AS J J0 S0
  change |F-max 0 (S-D)|≤_
  calc
    _≤|F-max 0 (A-D)|+|max 0 (A-D)-max 0 (S-D)|:=by
      rw [←show (F-max 0 (A-D))+(max 0 (A-D)-max 0 (S-D))=F-max 0 (S-D) by ring]
      exact abs_add_le _ _
    _≤_:=by linarith only [L,H,SA,M,show S*(ε*(1+η)+η/(4*ε)+η)=S*(ε*(1+η)+η/(4*ε))+S*η by ring]

#print axioms reciprocal_uniform_factors
#print axioms high_clip_uniform_error
end
end HeterogeneousSure
end OrderValue
