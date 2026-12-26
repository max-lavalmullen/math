import MathProofs.CorrelationGapBlockMinimumStabilityFamily
import MathProofs.CorrelationGapBlockMinimumThreeStability
import MathProofs.CorrelationGapBlockMinimumStabilityFinite01
import MathProofs.CorrelationGapBlockMinimumStabilityFinite02
import MathProofs.CorrelationGapBlockMinimumStabilityFinite04
import MathProofs.CorrelationGapBlockMinimumStabilityFinite05
import MathProofs.CorrelationGapBlockMinimumStabilityFinite06
import MathProofs.CorrelationGapBlockMinimumStabilityFinite08
import MathProofs.CorrelationGapBlockMinimumStabilityFinite11
import MathProofs.CorrelationGapBlockMinimumStabilityFinite14
import MathProofs.CorrelationGapBlockMinimumStabilityFinite17
import MathProofs.CorrelationGapBlockMinimumStabilityFinite20
import MathProofs.CorrelationGapBlockMinimumStabilityFinite23
import MathProofs.CorrelationGapBlockMinimumStabilityFinite26
import MathProofs.CorrelationGapBlockMinimumStabilitySharpR0
import MathProofs.CorrelationGapBlockMinimumStabilitySharpR1
import MathProofs.CorrelationGapBlockMinimumStabilitySharpR2

namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockMinimumGrid
noncomputable section
set_option maxHeartbeats 0

def minStabilityK (L:ℕ):ℝ:=
  if L=1 then 4 else
  if L=2 then 36 else
  if L=3 then 243/2 else
  if L=4 then 1728 else
  if L=5 then 1425 else
  if L=6 then 15120/17 else
  if L=8 then 23808 else
  if L=11 then 171699/17 else
  if L=14 then 11319 else
  if L=17 then 19652 else
  if L=20 then 32000 else
  if L=23 then 48668 else
  if L=26 then 70304 else
  let m:ℝ:=(L/3:ℕ)
  if L%3=0 then 27*m^2*(3*m+1)*(12*m-5)/(4*m^2+3*m-3)
  else if L%3=1 then 3*(3*m+1)^3*(12*m^2+7*m-1)/(m*(4*m^2-3*m-3))
  else 4*(3*m+2)^3

theorem min_stability_three:SharpMinimumTV 3 (243/2):=by
  constructor
  · exact ThreeMinimumTV.actual_upper
  · obtain ⟨q,hq,G,H,_⟩:=ThreeMinimumTV.actual_sharp
    refine ⟨q,hq,by rw [G];norm_num,?_⟩
    intro r hr R
    rw [G]
    have V:=H r hr R
    linarith

theorem min_stability_2:SharpMinimumTV 2 (36):=by
  apply minimum_tv_from_unique (by decide) (36) (massN FiniteMinTV2.c (fun j=>(FiniteMinTV2.wQ j:ℝ)))
  · exact FiniteMinTV2.rigidity
  · exact FiniteMinTV2.upper
  · obtain ⟨q,hq,G,E⟩:=FiniteMinTV2.sharp
    exact ⟨q,hq,by rw [G];norm_num,E⟩
theorem min_stability_4:SharpMinimumTV 4 (1728):=by
  apply minimum_tv_from_unique (by decide) (1728) (massN FiniteMinTV4.c (fun j=>(FiniteMinTV4.wQ j:ℝ)))
  · exact FiniteMinTV4.rigidity
  · exact FiniteMinTV4.upper
  · obtain ⟨q,hq,G,E⟩:=FiniteMinTV4.sharp
    exact ⟨q,hq,by rw [G];norm_num,E⟩
theorem min_stability_5:SharpMinimumTV 5 (1425):=by
  apply minimum_tv_from_unique (by decide) (1425) (massN FiniteMinTV5.c (fun j=>(FiniteMinTV5.wQ j:ℝ)))
  · exact FiniteMinTV5.rigidity
  · exact FiniteMinTV5.upper
  · obtain ⟨q,hq,G,E⟩:=FiniteMinTV5.sharp
    exact ⟨q,hq,by rw [G];norm_num,E⟩
theorem min_stability_6:SharpMinimumTV 6 (15120/17):=by
  apply minimum_tv_from_unique (by decide) (15120/17) (massN FiniteMinTV6.c (fun j=>(FiniteMinTV6.wQ j:ℝ)))
  · exact FiniteMinTV6.rigidity
  · exact FiniteMinTV6.upper
  · obtain ⟨q,hq,G,E⟩:=FiniteMinTV6.sharp
    exact ⟨q,hq,by rw [G];norm_num,E⟩
theorem min_stability_8:SharpMinimumTV 8 (23808):=by
  apply minimum_tv_from_unique (by decide) (23808) (massN FiniteMinTV8.c (fun j=>(FiniteMinTV8.wQ j:ℝ)))
  · exact FiniteMinTV8.rigidity
  · exact FiniteMinTV8.upper
  · obtain ⟨q,hq,G,E⟩:=FiniteMinTV8.sharp
    exact ⟨q,hq,by rw [G];norm_num,E⟩
theorem min_stability_11:SharpMinimumTV 11 (171699/17):=by
  apply minimum_tv_from_unique (by decide) (171699/17) (massN FiniteMinTV11.c (fun j=>(FiniteMinTV11.wQ j:ℝ)))
  · exact FiniteMinTV11.rigidity
  · exact FiniteMinTV11.upper
  · obtain ⟨q,hq,G,E⟩:=FiniteMinTV11.sharp
    exact ⟨q,hq,by rw [G];norm_num,E⟩
theorem min_stability_14:SharpMinimumTV 14 (11319):=by
  apply minimum_tv_from_unique (by decide) (11319) (massN FiniteMinTV14.c (fun j=>(FiniteMinTV14.wQ j:ℝ)))
  · exact FiniteMinTV14.rigidity
  · exact FiniteMinTV14.upper
  · obtain ⟨q,hq,G,E⟩:=FiniteMinTV14.sharp
    exact ⟨q,hq,by rw [G];norm_num,E⟩
theorem min_stability_17:SharpMinimumTV 17 (19652):=by
  apply minimum_tv_from_unique (by decide) (19652) (massN FiniteMinTV17.c (fun j=>(FiniteMinTV17.wQ j:ℝ)))
  · exact FiniteMinTV17.rigidity
  · exact FiniteMinTV17.upper
  · obtain ⟨q,hq,G,E⟩:=FiniteMinTV17.sharp
    exact ⟨q,hq,by rw [G];norm_num,E⟩
theorem min_stability_20:SharpMinimumTV 20 (32000):=by
  apply minimum_tv_from_unique (by decide) (32000) (massN FiniteMinTV20.c (fun j=>(FiniteMinTV20.wQ j:ℝ)))
  · exact FiniteMinTV20.rigidity
  · exact FiniteMinTV20.upper
  · obtain ⟨q,hq,G,E⟩:=FiniteMinTV20.sharp
    exact ⟨q,hq,by rw [G];norm_num,E⟩
theorem min_stability_23:SharpMinimumTV 23 (48668):=by
  apply minimum_tv_from_unique (by decide) (48668) (massN FiniteMinTV23.c (fun j=>(FiniteMinTV23.wQ j:ℝ)))
  · exact FiniteMinTV23.rigidity
  · exact FiniteMinTV23.upper
  · obtain ⟨q,hq,G,E⟩:=FiniteMinTV23.sharp
    exact ⟨q,hq,by rw [G];norm_num,E⟩
theorem min_stability_26:SharpMinimumTV 26 (70304):=by
  apply minimum_tv_from_unique (by decide) (70304) (massN FiniteMinTV26.c (fun j=>(FiniteMinTV26.wQ j:ℝ)))
  · exact FiniteMinTV26.rigidity
  · exact FiniteMinTV26.upper
  · obtain ⟨q,hq,G,E⟩:=FiniteMinTV26.sharp
    exact ⟨q,hq,by rw [G];norm_num,E⟩

theorem min_stability_r0 (m:ℕ)(hm:3≤ m):SharpMinimumTV (3*m+0) (R0Coord.K m):=by
  have Hm:2≤ m:=by omega
  apply minimum_tv_from_unique (by omega) (R0Coord.K m) (basisMass (R0.point m Hm) (R0.weight m))
  · exact R0.residue_rigidity m Hm
  · exact (R0MinSharp.sharp m hm).1
  · exact (R0MinSharp.sharp m hm).2

theorem min_stability_K_r0 (m:ℕ)(hm:3≤ m):
    minStabilityK (3*m+0)=R0Coord.K m:=by
  have Q:(3*m+0)/3=m:=by omega
  have R:(3*m+0)%3=0:=by omega
  have N1:3*m+0≠1:=by omega
  have N2:3*m+0≠2:=by omega
  have N3:3*m+0≠3:=by omega
  have N4:3*m+0≠4:=by omega
  have N5:3*m+0≠5:=by omega
  have N6:3*m+0≠6:=by omega
  have N8:3*m+0≠8:=by omega
  have N11:3*m+0≠11:=by omega
  have N14:3*m+0≠14:=by omega
  have N17:3*m+0≠17:=by omega
  have N20:3*m+0≠20:=by omega
  have N23:3*m+0≠23:=by omega
  have N26:3*m+0≠26:=by omega
  simp only [minStabilityK,Q,R,N1,N2,N3,N4,N5,N6,N8,N11,N14,N17,N20,N23,N26,if_false,if_true,R0Coord.K,R0Coord.hcoef,R0Coord.hn,R0Coord.hd]
  have M:2≤(m:ℝ):=by exact_mod_cast (show 2≤ m by omega)
  have H:= (R0Coord.hd_pos m M).ne'
  unfold R0Coord.hd at H
  have D:4*(m:ℝ)^2+3*m-3≠0:=by nlinarith [sq_nonneg ((m:ℝ)-2)]
  norm_num <;> field_simp [H,D] <;> ring

theorem min_stability_r1 (m:ℕ)(hm:2≤ m):SharpMinimumTV (3*m+1) (R1Coord.K m):=by
  have Hm:2≤ m:=by omega
  apply minimum_tv_from_unique (by omega) (R1Coord.K m) (basisMass (R1.point m Hm) (R1.weight m))
  · exact R1.residue_rigidity m Hm
  · exact (R1MinSharp.sharp m hm).1
  · exact (R1MinSharp.sharp m hm).2

theorem min_stability_K_r1 (m:ℕ)(hm:2≤ m):
    minStabilityK (3*m+1)=R1Coord.K m:=by
  have Q:(3*m+1)/3=m:=by omega
  have R:(3*m+1)%3=1:=by omega
  have N1:3*m+1≠1:=by omega
  have N2:3*m+1≠2:=by omega
  have N3:3*m+1≠3:=by omega
  have N4:3*m+1≠4:=by omega
  have N5:3*m+1≠5:=by omega
  have N6:3*m+1≠6:=by omega
  have N8:3*m+1≠8:=by omega
  have N11:3*m+1≠11:=by omega
  have N14:3*m+1≠14:=by omega
  have N17:3*m+1≠17:=by omega
  have N20:3*m+1≠20:=by omega
  have N23:3*m+1≠23:=by omega
  have N26:3*m+1≠26:=by omega
  simp only [minStabilityK,Q,R,N1,N2,N3,N4,N5,N6,N8,N11,N14,N17,N20,N23,N26,if_false,if_true,R1Coord.K,R1Coord.hcoef,R1Coord.hn,R1Coord.hd]
  have M:2≤(m:ℝ):=by exact_mod_cast (show 2≤ m by omega)
  have H:= (R1Coord.hd_pos m M).ne'
  unfold R1Coord.hd at H
  have D:4*(m:ℝ)^2-3*m-3≠0:=by nlinarith [sq_nonneg ((m:ℝ)-2)]
  have E:(m:ℝ)≠0:=by linarith
  norm_num <;> field_simp [H,D,E] <;> ring

theorem min_stability_r2 (m:ℕ)(hm:9≤ m):SharpMinimumTV (3*m+2) (R2Coord.K m):=by
  have Hm:2≤ m:=by omega
  apply minimum_tv_from_unique (by omega) (R2Coord.K m) (basisMass (R2.point m Hm) (R2.weight m))
  · exact R2.residue_rigidity m Hm
  · exact (R2MinSharp.sharp m hm).1
  · exact (R2MinSharp.sharp m hm).2

theorem min_stability_K_r2 (m:ℕ)(hm:9≤ m):
    minStabilityK (3*m+2)=R2Coord.K m:=by
  have Q:(3*m+2)/3=m:=by omega
  have R:(3*m+2)%3=2:=by omega
  have N1:3*m+2≠1:=by omega
  have N2:3*m+2≠2:=by omega
  have N3:3*m+2≠3:=by omega
  have N4:3*m+2≠4:=by omega
  have N5:3*m+2≠5:=by omega
  have N6:3*m+2≠6:=by omega
  have N8:3*m+2≠8:=by omega
  have N11:3*m+2≠11:=by omega
  have N14:3*m+2≠14:=by omega
  have N17:3*m+2≠17:=by omega
  have N20:3*m+2≠20:=by omega
  have N23:3*m+2≠23:=by omega
  have N26:3*m+2≠26:=by omega
  simp only [minStabilityK,Q,R,N1,N2,N3,N4,N5,N6,N8,N11,N14,N17,N20,N23,N26,if_false,if_true,R2Coord.K,R2Coord.hcoef,R2Coord.hn,R2Coord.hd]
  have M:2≤(m:ℝ):=by exact_mod_cast (show 2≤ m by omega)
  have H:= (R2Coord.hd_pos m M).ne'
  unfold R2Coord.hd at H
  norm_num <;> ring

theorem sharp_minimum_tv_every_size (L:ℕ)(hL:0 < L):SharpMinimumTV L (minStabilityK L):=by
  by_cases E1:L=1
  · subst L; norm_num [minStabilityK]; exact binary_min_sharp
  by_cases E2:L=2
  · subst L; norm_num [minStabilityK]; exact min_stability_2
  by_cases E3:L=3
  · subst L; norm_num [minStabilityK]; exact min_stability_three
  by_cases E4:L=4
  · subst L; norm_num [minStabilityK]; exact min_stability_4
  by_cases E5:L=5
  · subst L; norm_num [minStabilityK]; exact min_stability_5
  by_cases E6:L=6
  · subst L; norm_num [minStabilityK]; exact min_stability_6
  by_cases E8:L=8
  · subst L; norm_num [minStabilityK]; exact min_stability_8
  by_cases E11:L=11
  · subst L; norm_num [minStabilityK]; exact min_stability_11
  by_cases E14:L=14
  · subst L; norm_num [minStabilityK]; exact min_stability_14
  by_cases E17:L=17
  · subst L; norm_num [minStabilityK]; exact min_stability_17
  by_cases E20:L=20
  · subst L; norm_num [minStabilityK]; exact min_stability_20
  by_cases E23:L=23
  · subst L; norm_num [minStabilityK]; exact min_stability_23
  by_cases E26:L=26
  · subst L; norm_num [minStabilityK]; exact min_stability_26
  have E:∃m:ℕ,(3≤ m∧L=3*m+0)∨(2≤ m∧L=3*m+1)∨(9≤ m∧L=3*m+2):=by
    refine ⟨L/3,?_⟩
    omega
  obtain ⟨m,⟨hm,E⟩|⟨hm,E⟩|⟨hm,E⟩⟩:=E
  · subst L; rw [min_stability_K_r0 m hm];exact min_stability_r0 m hm
  · subst L; rw [min_stability_K_r1 m hm];exact min_stability_r1 m hm
  · subst L; rw [min_stability_K_r2 m hm];exact min_stability_r2 m hm

#print axioms min_stability_three
#print axioms min_stability_r0
#print axioms min_stability_r1
#print axioms min_stability_r2
#print axioms min_stability_K_r0
#print axioms min_stability_K_r1
#print axioms min_stability_K_r2
#print axioms sharp_minimum_tv_every_size
end
end MathProofs.CorrelationGapBlockGridReduction
