import MathProofs.CorrelationGapBlockRayEndpoint
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Matrix
open Finset hiding expect
noncomputable section

/-- The distance interval on a realized equality ray is exact, with no gaps.
The endpoint is positive if the bottleneck weight is positive. -/
theorem ray_tv_range {L:ℕ}(hL:1<L)
    (c:Fin 4→SortedGrid L)(inj:Function.Injective c)(hdet:(gridMatrix c).det≠0)
    (w:Fin 4→ℝ)(W:Matrix.vecMul w (gridMatrix c)=momentVector L)
    (v:SortedGrid L)(out:∀i,v≠c i)(j:Fin 4)
    (Hw:∀i,0≤w i)(Hj:0<gridCoordinate c v j)
    (H:∀i,w j*gridCoordinate c v i≤w i*gridCoordinate c v j)(d:ℝ):
    (∃(q:Law (Ground 3 L))(t:ℝ),IsPI q (fun _=>1/3)∧
      0≤t∧(∀i,0≤w i-t*gridCoordinate c v i)∧
      gridProb q=perturbMass c w (gridCoordinate c) v t∧
      tvDistance (gridProb q) (basisMass c w)=d) ↔
      0≤d∧d≤(w j/gridCoordinate c v j)*((1+∑i,|gridCoordinate c v i|)/2):=by
  let C:ℝ:=(1+∑i,|gridCoordinate c v i|)/2
  have Cp:0<C:=by
    unfold C
    have Hs:0≤∑i,|gridCoordinate c v i|:=sum_nonneg (fun _ _=>abs_nonneg _)
    linarith
  constructor
  · rintro ⟨q,t,hq,ht,htw,E,hd⟩
    rw [E,perturb_tv c inj w (gridCoordinate c) v out t ht] at hd
    have Deq:t*C=d:=by unfold C;linarith
    have T: t≤w j/gridCoordinate c v j:=
      ((ray_parameter_interval w (gridCoordinate c v) j Hw Hj H t).mp ⟨ht,htw⟩).2
    exact ⟨Deq ▸ mul_nonneg ht Cp.le,Deq ▸ mul_le_mul_of_nonneg_right T Cp.le⟩
  · rintro ⟨hd,hmax⟩
    change d≤(w j/gridCoordinate c v j)*C at hmax
    let t:=d/C
    have ht:0≤t:=div_nonneg hd Cp.le
    have htm:t≤w j/gridCoordinate c v j:=(div_le_iff₀ Cp).mpr hmax
    have htw:=((ray_parameter_interval w (gridCoordinate c v) j Hw Hj H t).mpr ⟨ht,htm⟩).2
    obtain ⟨q,hq,E⟩:=ray_realizable hL c inj hdet w W v out t ht htw
    refine ⟨q,t,hq,ht,htw,E,?_⟩
    rw [E,perturb_tv c inj w (gridCoordinate c) v out t ht]
    change t*(1+∑i,|gridCoordinate c v i|)/2=d
    have T:t*C=d:=div_mul_cancel₀ _ Cp.ne'
    unfold C at T
    linarith

/-- A convenient exact Cramer formula for the endpoint of the distance interval. -/
theorem ray_tv_endpoint_formula {L:ℕ}
    (c:Fin 4→SortedGrid L)(v:SortedGrid L)(w:Fin 4→ℝ)(j:Fin 4)
    (hdet:0<(gridMatrix c).det)(Hj:0<gridCoordinate c v j):
    (w j/gridCoordinate c v j)*((1+∑i,|gridCoordinate c v i|)/2)=
      w j*gridNormNumerator c v/(2*gridNumerator c v j):=by
  rw [gridNormNumerator_eq c hdet,gridNumerator_eq c hdet.ne']
  field_simp [hdet.ne',Hj.ne'] <;> ring <;> simp
/-- Transfer the exact ray interval to any sharpness predicate already
classified by the ray, without assuming that every legal law is optimal. -/
theorem classified_sharp_tv_range {L:ℕ}(hL:1<L)
    (c:Fin 4→SortedGrid L)(inj:Function.Injective c)(hdet:(gridMatrix c).det≠0)
    (w:Fin 4→ℝ)(W:Matrix.vecMul w (gridMatrix c)=momentVector L)
    (v:SortedGrid L)(out:∀i,v≠c i)(j:Fin 4)
    (Hw:∀i,0≤w i)(Hj:0<gridCoordinate c v j)
    (H:∀i,w j*gridCoordinate c v i≤w i*gridCoordinate c v j)
    (Sharp:Law (Ground 3 L)→Prop)
    (classify:∀q:Law (Ground 3 L),IsPI q (fun _=>1/3)→
        (Sharp q ↔ ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c v i)∧
          gridProb q=perturbMass c w (gridCoordinate c) v t))(d:ℝ):
    (∃q:Law (Ground 3 L),IsPI q (fun _=>1/3)∧Sharp q∧
      tvDistance (gridProb q) (basisMass c w)=d) ↔
      0≤d∧d≤(w j/gridCoordinate c v j)*((1+∑i,|gridCoordinate c v i|)/2):=by
  rw [←ray_tv_range hL c inj hdet w W v out j Hw Hj H d]
  constructor
  · rintro ⟨q,hq,hS,hd⟩
    obtain ⟨t,ht,htw,E⟩:=(classify q hq).mp hS
    exact ⟨q,t,hq,ht,htw,E,hd⟩
  · rintro ⟨q,t,hq,ht,htw,E,hd⟩
    exact ⟨q,hq,(classify q hq).mpr ⟨t,ht,htw,E⟩,hd⟩
#print axioms classified_sharp_tv_range
#print axioms ray_tv_range
#print axioms ray_tv_endpoint_formula
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly
