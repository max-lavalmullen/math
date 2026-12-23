import MathProofs.OrderValueFourBernoulli.BernVertexProgramDefs
namespace OrderValue
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
theorem bernH01_eval (v : Fin 4→ℝ) : bernH01.eval v (fun _=>none)=(bernMap v 0) 0 := by
  rfl
theorem bernH02_eval (v : Fin 4→ℝ) : bernH02.eval v (fun _=>none)=(bernMap v 1) 0 := by
  rfl
theorem bernH03_eval (v : Fin 4→ℝ) : bernH03.eval v (fun _=>none)=avgF (bernMap v 0) (bernMap v 1) := by
  simp only [bernH03,BernExpr.eval]; rw [bernH02_eval,bernH01_eval]
  norm_num [bernMap,avgF,pairF]
theorem bernH04_eval (v : Fin 4→ℝ) : bernH04.eval v (fun _=>none)=(bernMap v 2) 0 := by
  rfl
theorem bernH05_eval (v : Fin 4→ℝ) : bernH05.eval v (fun _=>none)=avgF (bernMap v 0) (bernMap v 2) := by
  simp only [bernH05,BernExpr.eval]; rw [bernH04_eval,bernH01_eval]
  norm_num [bernMap,avgF,pairF]
theorem bernH06_eval (v : Fin 4→ℝ) : bernH06.eval v (fun _=>none)=avgF (bernMap v 1) (bernMap v 2) := by
  simp only [bernH06,BernExpr.eval]; rw [bernH04_eval,bernH02_eval]
  norm_num [bernMap,avgF,pairF]
theorem bernH07_eval (v : Fin 4→ℝ) : bernH07.eval v (fun _=>none)=hF (bernMap v 0) (bernMap v 1) (bernMap v 2) := by
  simp only [bernH07,BernExpr.eval]; rw [bernH06_eval,bernH05_eval,bernH03_eval]
  rw [avgF_swap (bernMap v 0) (bernMap v 2)]
  norm_num [bernMap,hF]
theorem bernH08_eval (v : Fin 4→ℝ) : bernH08.eval v (fun _=>none)=(bernMap v 3) 0 := by
  rfl
theorem bernH09_eval (v : Fin 4→ℝ) : bernH09.eval v (fun _=>none)=avgF (bernMap v 0) (bernMap v 3) := by
  simp only [bernH09,BernExpr.eval]; rw [bernH08_eval,bernH01_eval]
  norm_num [bernMap,avgF,pairF]
theorem bernH10_eval (v : Fin 4→ℝ) : bernH10.eval v (fun _=>none)=avgF (bernMap v 1) (bernMap v 3) := by
  simp only [bernH10,BernExpr.eval]; rw [bernH08_eval,bernH02_eval]
  norm_num [bernMap,avgF,pairF]
theorem bernH11_eval (v : Fin 4→ℝ) : bernH11.eval v (fun _=>none)=hF (bernMap v 0) (bernMap v 1) (bernMap v 3) := by
  simp only [bernH11,BernExpr.eval]; rw [bernH10_eval,bernH09_eval,bernH03_eval]
  rw [avgF_swap (bernMap v 0) (bernMap v 3)]
  norm_num [bernMap,hF]
theorem bernH12_eval (v : Fin 4→ℝ) : bernH12.eval v (fun _=>none)=avgF (bernMap v 2) (bernMap v 3) := by
  simp only [bernH12,BernExpr.eval]; rw [bernH08_eval,bernH04_eval]
  norm_num [bernMap,avgF,pairF]
theorem bernH13_eval (v : Fin 4→ℝ) : bernH13.eval v (fun _=>none)=hF (bernMap v 0) (bernMap v 2) (bernMap v 3) := by
  simp only [bernH13,BernExpr.eval]; rw [bernH12_eval,bernH09_eval,bernH05_eval]
  rw [avgF_swap (bernMap v 0) (bernMap v 3)]
  norm_num [bernMap,hF]
theorem bernH14_eval (v : Fin 4→ℝ) : bernH14.eval v (fun _=>none)=hF (bernMap v 1) (bernMap v 2) (bernMap v 3) := by
  simp only [bernH14,BernExpr.eval]; rw [bernH12_eval,bernH10_eval,bernH06_eval]
  rw [avgF_swap (bernMap v 1) (bernMap v 3)]
  norm_num [bernMap,hF]
theorem bernH15_eval (v : Fin 4→ℝ) : bernH15.eval v (fun _=>none)=h4F (bernMap v 0) (bernMap v 1) (bernMap v 2) (bernMap v 3) := by
  simp only [bernH15,BernExpr.eval]; rw [bernH14_eval,bernH13_eval,bernH11_eval,bernH07_eval]
  norm_num [bernMap,h4F]

theorem bernHExpr_eval (v : Fin 4→ℝ) :
 bernHExpr.eval v (fun _=>none)=h4F (eq4BernW (v 0)) (eq4BernW (v 1)) (eq4BernW (v 2)) (eq4BernW (v 3)) := bernH15_eval v

#print axioms bernHExpr_eval
end
end OrderValue
