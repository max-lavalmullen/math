import MathProofs.CorrelationGapBlockMinimumThreeGlobalCore
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 600000

/-- Equality in the distance envelope forces at least one of the
finite signed constraints to be tight. -/
theorem tight_mask_required (p:SortedGrid 3→ℝ)(pn:∀x,0 ≤ p x)(mom:GridMoments p)(C:ℝ)
    (cert:∀i:Fin 151,(∑x,p x*rewardR pt (fun j=>(maskData i j:ℝ)) x)≤ C+(endData i:ℝ))
    (lower:∀t:ℝ,0 ≤ t → t ≤ 1/6 → C/2≤ tvDistance p (massN pt (weight t))):
    ∃i:Fin 151,(∑x,p x*rewardR pt (fun j=>(maskData i j:ℝ)) x)=C+(endData i:ℝ):=by
  by_contra hn
  let s:Fin 151→ℝ:=fun i=>C+(endData i:ℝ)-(∑x,p x*rewardR pt (fun j=>(maskData i j:ℝ)) x)
  have s_pos (i:Fin 151):0 < s i:=by
    unfold s
    apply sub_pos.mpr
    exact lt_of_le_of_ne (cert i) (fun E=>hn ⟨i,E⟩)
  obtain ⟨j,_,J⟩:=Finset.exists_min_image (Finset.univ:Finset (Fin 151)) s Finset.univ_nonempty
  have B (i:Fin 151):(∑x,p x*rewardR pt (fun k=>(maskData i k:ℝ)) x)≤ (C-s j)+(endData i:ℝ):=by
    have H:=J i (mem_univ i)
    unfold s at H ⊢
    linarith only [H]
  obtain ⟨t,t0,t1,T⟩:=segment_bound p pn mom (C-s j) B
  linarith only [T,lower t t0 t1,s_pos j]

/-- At equality, a pointwise moment certificate cannot have positive
slack at any atom of positive probability. -/
theorem affine_tight_support {L:ℕ}(p:SortedGrid L→ℝ)(pn:∀x,0 ≤ p x)
    (reward:SortedGrid L→ℝ)(k:ℝ)(a:Fin 4→ℝ)
    (pointwise:∀x,reward x≤ k*gridProd x+∑i,a i*gridFeature x i)
    (tight:(∑x,p x*reward x)=∑x,p x*(k*gridProd x+∑i,a i*gridFeature x i)):
    ∀x,0 < p x → reward x=k*gridProd x+∑i,a i*gridFeature x i:=by
  let d:SortedGrid L→ℝ:=fun x=>p x*(k*gridProd x+(∑i,a i*gridFeature x i)-reward x)
  have dn (x:SortedGrid L):0 ≤ d x:=mul_nonneg (pn x) (sub_nonneg.mpr (pointwise x))
  have D:(∑x,d x)=0:=by
    simp only [d,mul_sub,sum_sub_distrib,tight,sub_self]
  intro x hp
  have H:d x≤ ∑y,d y:=Finset.single_le_sum (fun y _=>dn y) (mem_univ x)
  rw [D] at H
  have Z:d x=0:=le_antisymm H (dn x)
  have S: k*gridProd x+(∑i,a i*gridFeature x i)-reward x=0:=(mul_eq_zero.mp Z).resolve_left hp.ne'
  linarith only [S]

/-- Any bounded signed reward gives a lower bound on TV. -/
theorem mixed_reward_tv {L n:ℕ}(c:Fin n→SortedGrid L)(inj:Function.Injective c)
    (p:SortedGrid L→ℝ)(w:Fin n→ℝ)(s:Fin n→ℝ)(hs:∀i,|s i|≤ 1):
    (∑x,p x*rewardR c s x)-(∑i,w i*s i)≤ 2*tvDistance p (massN c w):=by
  have E:(∑i,w i*s i)=∑x,massN c w x*rewardR c s x:=by
    rw [massN_weighted_sum]
    simp_rw [rewardR_at c inj]
  rw [E,←sum_sub_distrib]
  simp_rw [←sub_mul]
  unfold tvDistance
  rw [show 2*((∑x,|p x-massN c w x|)/2)=∑x,|p x-massN c w x| by ring]
  apply sum_le_sum
  intro x _
  have B:|rewardR c s x|≤ 1:=by
    by_cases H:∃i,x=c i
    · obtain ⟨i,rfl⟩:=H
      rw [rewardR_at c inj]
      exact hs i
    · rw [rewardR_out c s x (fun i h=>H ⟨i,h⟩)]
      norm_num
  calc
    _ ≤ |(p x-massN c w x)*rewardR c s x|:=le_abs_self _
    _ = |p x-massN c w x| *|rewardR c s x|:=abs_mul _ _
    _ ≤ _:=by simpa using mul_le_mul_of_nonneg_left B (abs_nonneg (p x-massN c w x))

/-- If a signed mask is tight and its value on the minimizing segment
is bounded by the endpoint value, every minimizer is at least C/2 away. -/
theorem tight_mask_suffices (p:SortedGrid 3→ℝ)(C:ℝ)(i:Fin 151)
    (hs:∀j,|(maskData i j:ℝ)|≤ 1)
    (he:∀t:ℝ,0 ≤ t → t ≤ 1/6 → (∑j,weight t j*(maskData i j:ℝ))≤ (endData i:ℝ))
    (tight:(∑x,p x*rewardR pt (fun j=>(maskData i j:ℝ)) x)=C+(endData i:ℝ)):
    ∀t:ℝ,0 ≤ t → t ≤ 1/6 → C/2≤ tvDistance p (massN pt (weight t)):=by
  intro t t0 t1
  have H:=mixed_reward_tv pt FiniteMinimum3.point_inj p (weight t) (fun j=>(maskData i j:ℝ)) hs
  rw [tight] at H
  linarith only [H,he t t0 t1]

theorem mask_abs_bound (i:Fin 151)(j:Fin 5):|(maskData i j:ℝ)|≤ 1:=by
  have H:∀i:Fin 151,∀j:Fin 5,|(maskData i j:ℚ)|≤ 1:=by decide +kernel
  exact_mod_cast H i j

theorem mask_family_bound (i:Fin 151)(t:ℝ)(t0:0 ≤ t)(t1:t ≤ 1/6):
    (∑j,weight t j*(maskData i j:ℝ))≤ (endData i:ℝ):=by
  have E0:∀i:Fin 151,(∑j,baseQ j*maskData i j)≤ endData i:=by decide +kernel
  have E1:∀i:Fin 151,(∑j,(baseQ j+slopeQ j/6)*maskData i j)≤ endData i:=by decide +kernel
  have H0:∑j,(baseQ j:ℝ)*(maskData i j:ℝ)≤ (endData i:ℝ):=by exact_mod_cast E0 i
  have H1:∑j,((baseQ j:ℝ)+(slopeQ j:ℝ)/6)*(maskData i j:ℝ)≤ (endData i:ℝ):=by exact_mod_cast E1 i
  have E (u:ℝ):(∑j,weight u j*(maskData i j:ℝ))=
      (∑j,(baseQ j:ℝ)*(maskData i j:ℝ))+u*(∑j,(slopeQ j:ℝ)*(maskData i j:ℝ)):=by
    simp_rw [weight_affine,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
  have F:(∑j,((baseQ j:ℝ)+(slopeQ j:ℝ)/6)*(maskData i j:ℝ))=
      (∑j,(baseQ j:ℝ)*(maskData i j:ℝ))+(1/6)*(∑j,(slopeQ j:ℝ)*(maskData i j:ℝ)):=by
    simp_rw [add_mul,sum_add_distrib,div_mul_eq_mul_div,←sum_div]
    ring
  rw [F] at H1
  rw [E]
  have T:=mul_le_mul_of_nonneg_left H0 (show 0 ≤ 1-6*t by linarith)
  have U:=mul_le_mul_of_nonneg_left H1 (show 0 ≤ 6*t by positivity)
  nlinarith only [T,U]

/-- At fixed product, equality of a signed affine dual on the interior
of a certified line forces equality at both interval endpoints. -/
theorem affine_line_tight (a b l r y0 y1 g:ℝ)(lr:l < r)(lo:l < g)(hi:g < r)
    (L:a*l+b≤ y0)(R:a*r+b≤ y1)
    (T:a*g+b=((r-g)*y0+(g-l)*y1)/(r-l)):
    a*l+b=y0∧a*r+b=y1:=by
  have D:0 < r-l:=sub_pos.mpr lr
  have E:= (eq_div_iff D.ne').mp T
  have S: (r-g)*(y0-(a*l+b))+(g-l)*(y1-(a*r+b))=0:=by nlinarith only [E]
  have P:0 ≤ (r-g)*(y0-(a*l+b)):=mul_nonneg (sub_nonneg.mpr hi.le) (sub_nonneg.mpr L)
  have Q:0 ≤ (g-l)*(y1-(a*r+b)):=mul_nonneg (sub_nonneg.mpr lo.le) (sub_nonneg.mpr R)
  have F:(r-g)*(y0-(a*l+b))=0:=by linarith only [S,P,Q]
  have G:(g-l)*(y1-(a*r+b))=0:=by linarith only [S,P,Q]
  have U: y0-(a*l+b)=0:=(mul_eq_zero.mp F).resolve_left (sub_pos.mpr hi).ne'
  have V: y1-(a*r+b)=0:=(mul_eq_zero.mp G).resolve_left (sub_pos.mpr lo).ne'
  constructor <;> linarith only [U,V]
#print axioms mask_abs_bound
#print axioms mask_family_bound
#print axioms affine_line_tight
#print axioms mixed_reward_tv
#print axioms tight_mask_suffices
#print axioms tight_mask_required
#print axioms affine_tight_support
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global
