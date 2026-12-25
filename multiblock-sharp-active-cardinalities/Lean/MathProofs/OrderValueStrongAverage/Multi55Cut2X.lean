import MathProofs.OrderValueStrongAverage.Multi55Cut2Data
import MathProofs.OrderValueStrongAverage.CompactXSlice
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut2
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def xRows:List (Fin 6→ℚ):=[![(4393/166950:ℚ), (4393/166950:ℚ), (4393/166950:ℚ), (4393/166950:ℚ), (4393/166950:ℚ), (0/1:ℚ)], ![(48211/1836450:ℚ), (48211/1836450:ℚ), (48211/1836450:ℚ), (48211/1836450:ℚ), (48211/1836450:ℚ), (2757/102025:ℚ)], ![(629/24486:ℚ), (629/24486:ℚ), (629/24486:ℚ), (629/24486:ℚ), (629/24486:ℚ), (8243/306075:ℚ)], ![(57683/2497572:ℚ), (57683/2497572:ℚ), (192881/8325240:ℚ), (192881/8325240:ℚ), (192881/8325240:ℚ), (217939/8325240:ℚ)], ![(66785/3819816:ℚ), (66785/3819816:ℚ), (230473/12732720:ℚ), (230473/12732720:ℚ), (50579/2387385:ℚ), (225179/9549540:ℚ)], ![(333/24115:ℚ), (333/24115:ℚ), (333/24115:ℚ), (333/24115:ℚ), (333/24115:ℚ), (1502/72345:ℚ)], ![(19499/3400215:ℚ), (294557/51003225:ℚ), (294557/51003225:ℚ), (407/64155:ℚ), (25049/3923325:ℚ), (220642/17001075:ℚ)], ![(1147/809575:ℚ), (81437/51003225:ℚ), (81437/51003225:ℚ), (69967/17001075:ℚ), (69967/17001075:ℚ), (312542/51003225:ℚ)], ![(2294/3400215:ℚ), (12617/15640989:ℚ), (12617/15640989:ℚ), (12617/15640989:ℚ), (83731/78204945:ℚ), (39866/11172135:ℚ)], ![(33263/78204945:ℚ), (33263/78204945:ℚ), (33263/78204945:ℚ), (365893/703844505:ℚ), (365893/703844505:ℚ), (1798/744809:ℚ)], ![(0/1:ℚ), (0/1:ℚ), (0/1:ℚ), (133052/502746075:ℚ), (133052/502746075:ℚ), (3596/7734555:ℚ)], ![(0/1:ℚ), (0/1:ℚ), (0/1:ℚ), (0/1:ℚ), (33263/204822475:ℚ), (899/3724045:ℚ)], ![(0/1:ℚ), (0/1:ℚ), (0/1:ℚ), (0/1:ℚ), (66526/677489725:ℚ), (1798/12317995:ℚ)], ![(0/1:ℚ), (0/1:ℚ), (0/1:ℚ), (0/1:ℚ), (33263/569091369:ℚ), (4495/51735579:ℚ)], ![(0/1:ℚ), (0/1:ℚ), (0/1:ℚ), (0/1:ℚ), (266104/7777582043:ℚ), (35960/707052913:ℚ)], ![(0/1:ℚ), (0/1:ℚ), (0/1:ℚ), (0/1:ℚ), (0/1:ℚ), (7192/338155741:ℚ)]]
def xRow (r:ℕ)(j:Fin 6):ℚ:=(xRows.getD r (fun _=>0)) j
theorem xRow0:∀ j:Fin 6,compactXSlice 55 sizes ext choice j 5 0=xRow 0 j:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms xRow0
theorem xRow1:∀ j:Fin 6,compactXSlice 55 sizes ext choice j 5 1=xRow 1 j:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms xRow1
theorem xRow2:∀ j:Fin 6,compactXSlice 55 sizes ext choice j 5 2=xRow 2 j:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms xRow2
theorem xRow3:∀ j:Fin 6,compactXSlice 55 sizes ext choice j 5 3=xRow 3 j:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms xRow3
theorem xRow4:∀ j:Fin 6,compactXSlice 55 sizes ext choice j 5 4=xRow 4 j:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms xRow4
theorem xRow5:∀ j:Fin 6,compactXSlice 55 sizes ext choice j 5 5=xRow 5 j:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms xRow5
theorem xRow6:∀ j:Fin 6,compactXSlice 55 sizes ext choice j 5 6=xRow 6 j:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms xRow6
theorem xRow7:∀ j:Fin 6,compactXSlice 55 sizes ext choice j 5 7=xRow 7 j:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms xRow7
theorem xRow8:∀ j:Fin 6,compactXSlice 55 sizes ext choice j 5 8=xRow 8 j:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms xRow8
theorem xRow9:∀ j:Fin 6,compactXSlice 55 sizes ext choice j 5 9=xRow 9 j:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms xRow9
theorem xRow10:∀ j:Fin 6,compactXSlice 55 sizes ext choice j 5 10=xRow 10 j:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms xRow10
theorem xRow11:∀ j:Fin 6,compactXSlice 55 sizes ext choice j 5 11=xRow 11 j:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms xRow11
theorem xRow12:∀ j:Fin 6,compactXSlice 55 sizes ext choice j 5 12=xRow 12 j:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms xRow12
theorem xRow13:∀ j:Fin 6,compactXSlice 55 sizes ext choice j 5 13=xRow 13 j:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms xRow13
theorem xRow14:∀ j:Fin 6,compactXSlice 55 sizes ext choice j 5 14=xRow 14 j:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms xRow14
theorem xRow15:∀ j:Fin 6,compactXSlice 55 sizes ext choice j 5 15=xRow 15 j:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms xRow15
theorem xRows_ok (r:Fin 16)(j:Fin 6):compactXSlice 55 sizes ext choice j 5 r.val=xRow r.val j:=by
  fin_cases r
  · exact xRow0 j
  · exact xRow1 j
  · exact xRow2 j
  · exact xRow3 j
  · exact xRow4 j
  · exact xRow5 j
  · exact xRow6 j
  · exact xRow7 j
  · exact xRow8 j
  · exact xRow9 j
  · exact xRow10 j
  · exact xRow11 j
  · exact xRow12 j
  · exact xRow13 j
  · exact xRow14 j
  · exact xRow15 j
theorem outside_flow:∀ k∈fastGrid sizes,k∉compactGrid ext→choice k=true:=by
  exact outside_choice_prefix sizes ext rangeExt thresholds 5 (by decide +kernel) (by decide +kernel)
theorem xp:∀ j,p j=fastX 55 sizes choice j:=by
  intro j
  rw [←compactXNeg_eq A sizes ext sz dj cover ane (by decide +kernel) choice outside_flow j, compactXNeg_slices 55 sizes ext choice j 5]
  have E:(∑ r∈range (ext 5),compactXSlice 55 sizes ext choice j 5 r)=∑ r∈range (ext 5),xRow r j:=by
    apply sum_congr rfl
    intro r hr
    have H:r<16:=by simpa [ext] using mem_range.mp hr
    exact xRows_ok ⟨r,H⟩ j
  rw [E]
  fin_cases j <;> decide +kernel
#print axioms outside_flow
#print axioms xp
end
end Multi55Cut2
end StrongAverage
end HeterogeneousSure
end OrderValue
