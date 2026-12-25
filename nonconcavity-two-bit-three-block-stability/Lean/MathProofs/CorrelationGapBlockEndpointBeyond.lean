import MathProofs.CorrelationGapBlockSharpTVDefect
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000

/-- An endpoint supporting bound valid beyond the sharp equality segment.
The residual on the exceptional off-ray types stays explicit. -/
theorem tv_endpoint_dual {T:Type*}[Fintype T][DecidableEq T]
    (c:Fin 4→T)(inj:Function.Injective c)(α:T→Fin 4→ℝ)
    (p:T→ℝ)(w:Fin 4→ℝ)(v:T)(j:Fin 4)
    (pn:∀x,0≤p x)(A:∀i,α (c i)=basisCoord i)
    (H:∀i,w i=∑x,p x*α x i)(out:∀i,v≠c i)(Hj:0<α v j):
    let s:ℝ:=(1+∑i,|α v i|)/(2*α v j)
    tvDistance p (basisMass c w)≤s*w j+
      ∑x,if x=v∨∃i,x=c i then 0 else
        p x*((1+∑i,|α x i|)/2-s*α x j):=by
  let s:ℝ:=(1+∑i,|α v i|)/(2*α v j)
  have sp:0<s:=by unfold s;positivity
  have TV:tvDistance p (basisMass c w)≤(∑x,p x*dirNorm c α x)/2:=by
    unfold tvDistance
    simp_rw [direction_reconstruct c α p w H]
    have E:∑x,|∑u,p u*direction c α u x|≤∑x,∑u,p u*|direction c α u x|:=by
      apply sum_le_sum
      intro x _
      simpa [abs_mul,abs_of_nonneg (pn _)] using (Finset.abs_sum_le_sum_abs (fun u=>p u*direction c α u x) Finset.univ)
    rw [sum_comm] at E
    simp_rw [←mul_sum] at E
    exact div_le_div_of_nonneg_right E (by norm_num)
  have E: (∑x,p x*dirNorm c α x)/2-s*w j =
      ∑x,p x*(dirNorm c α x/2-s*α x j):=by
    rw [H j,sum_div, mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    ring
  have P:∀x,p x*(dirNorm c α x/2-s*α x j)≤
      if x=v∨∃i,x=c i then 0 else p x*((1+∑i,|α x i|)/2-s*α x j):=by
    intro x
    by_cases C:∃i,x=c i
    · obtain ⟨i,rfl⟩:=C
      rw [if_pos (Or.inr ⟨i,rfl⟩),A i]
      have Z:dirNorm c α (c i)=0:=by
        unfold dirNorm
        simp [direction_basis_zero c α A]
      rw [Z]
      have B:0≤basisCoord i j:=by unfold basisCoord;split_ifs <;> norm_num
      have N:=mul_nonneg sp.le B
      exact mul_nonpos_of_nonneg_of_nonpos (pn _) (by linarith)
    · have C':∀i,x≠c i:=fun i h=>C ⟨i,h⟩
      unfold dirNorm
      rw [direction_norm_outside c inj α x C']
      by_cases V:x=v
      · subst x
        rw [if_pos (Or.inl rfl)]
        have Z:s*α v j=(1+∑i,|α v i|)/2:=by
          unfold s
          field_simp [Hj.ne'] <;> ring
        rw [Z,sub_self,mul_zero]
      · rw [if_neg (fun Q=>Q.elim V C)]
  have F:(∑x,p x*(dirNorm c α x/2-s*α x j))≤
      ∑x,if x=v∨∃i,x=c i then 0 else p x*((1+∑i,|α x i|)/2-s*α x j):=
    sum_le_sum (fun x _=>P x)
  rw [←E] at F
  dsimp only
  change tvDistance p (basisMass c w)≤s*w j+∑x,if x=v∨∃i,x=c i then 0 else p x*((1+∑i,|α x i|)/2-s*α x j)
  linarith only [TV,F]

/-- Combining the endpoint dual with an off-ray defect penalty gives a new
affine estimate, strictly stronger than the sharp homogeneous inequality
once its predicted distance exceeds the realizable equality interval. -/
theorem endpoint_defect_improvement (d KGap cap m C R:ℝ)
    (hC:0≤C)(hR:0≤R)(hm:m≤R*(KGap-d))
    (hd:d≤cap+C*m):d≤(cap+C*R*KGap)/(1+C*R):=by
  have H:=mul_le_mul_of_nonneg_left hm hC
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [H,hd]

theorem endpoint_defect_strict (KGap cap C R:ℝ)
    (hC:0≤C)(hR:0≤R)(H:cap<KGap):
    (cap+C*R*KGap)/(1+C*R)<KGap:=by
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith only [H]

/-- A pointwise residual ratio is sufficient for an improved affine bound.
It avoids multiplying separate worst-case residual and defect constants. -/
theorem endpoint_ratio_bound {T:Type*}[Fintype T][DecidableEq T]
    (c:Fin 4→T)(inj:Function.Injective c)(α:T→Fin 4→ℝ)
    (p:T→ℝ)(w:Fin 4→ℝ)(v:T)(j:Fin 4)
    (pn:∀x,0≤p x)(A:∀i,α (c i)=basisCoord i)
    (H:∀i,w i=∑x,p x*α x i)(out:∀i,v≠c i)(Hj:0<α v j)
    (cost:T→ℝ)(K ρ:ℝ)(hρ:0≤ρ)(Z:∀i,cost (c i)=0)
    (B:∀x,(∀i,x≠c i)→(1+∑i,|α x i|)/2≤K*cost x)
    (R:∀x,(∀i,x≠c i)→x≠v→
      (1+∑i,|α x i|)/2-
        ((1+∑i,|α v i|)/(2*α v j))*α x j≤
          ρ*(K*cost x-(1+∑i,|α x i|)/2)):
    tvDistance p (basisMass c w)≤
      (((1+∑i,|α v i|)/(2*α v j))*w j+ρ*K*(∑x,p x*cost x))/(1+ρ):=by
  let s:ℝ:=(1+∑i,|α v i|)/(2*α v j)
  have TV:tvDistance p (basisMass c w)≤(∑x,p x*dirNorm c α x)/2:=by
    unfold tvDistance
    simp_rw [direction_reconstruct c α p w H]
    have E:∑x,|∑u,p u*direction c α u x|≤∑x,∑u,p u*|direction c α u x|:=by
      apply sum_le_sum
      intro x _
      simpa [abs_mul,abs_of_nonneg (pn _)] using (Finset.abs_sum_le_sum_abs (fun u=>p u*direction c α u x) Finset.univ)
    rw [sum_comm] at E
    simp_rw [←mul_sum] at E
    exact div_le_div_of_nonneg_right E (by norm_num)
  have D:=tv_endpoint_dual c inj α p w v j pn A H out Hj
  change tvDistance p (basisMass c w)≤s*w j+
    ∑x,if x=v∨∃i,x=c i then 0 else
        p x*((1+∑i,|α x i|)/2-s*α x j) at D
  have P:∀x,(if x=v∨∃i,x=c i then 0 else
        p x*((1+∑i,|α x i|)/2-s*α x j))≤
      ρ*(K*(p x*cost x)-p x*dirNorm c α x/2):=by
    intro x
    by_cases C:∃i,x=c i
    · obtain ⟨i,rfl⟩:=C
      rw [if_pos (Or.inr ⟨i,rfl⟩),Z i]
      unfold dirNorm
      simp [direction_basis_zero c α A]
    · have C':∀i,x≠c i:=fun i h=>C ⟨i,h⟩
      unfold dirNorm
      rw [direction_norm_outside c inj α x C']
      by_cases V:x=v
      · rw [if_pos (Or.inl V)]
        have h:=mul_nonneg hρ (mul_nonneg (pn x) (sub_nonneg.mpr (B x C')))
        nlinarith only [h]
      · rw [if_neg (fun Q=>Q.elim V C)]
        have h:=mul_le_mul_of_nonneg_left (R x C' V) (pn x)
        change p x*((1+∑i,|α x i|)/2-s*α x j)≤_ at h
        nlinarith only [h]
  have Q:=sum_le_sum (fun x (_:x∈(Finset.univ:Finset T))=>P x)
  have E:∑x,ρ*(K*(p x*cost x)-p x*dirNorm c α x/2)=
      ρ*(K*(∑x,p x*cost x)-(∑x,p x*dirNorm c α x)/2):=by
    rw [←mul_sum,sum_sub_distrib,←mul_sum,←sum_div]
  rw [E] at Q
  have U:=mul_le_mul_of_nonneg_left TV hρ
  apply (le_div_iff₀ (by linarith:0<1+ρ)).mpr
  change _≤s*w j+ρ*K*(∑x,p x*cost x)
  nlinarith only [D,Q,U]

#print axioms endpoint_ratio_bound
#print axioms tv_endpoint_dual
#print axioms endpoint_defect_improvement
#print axioms endpoint_defect_strict
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly
