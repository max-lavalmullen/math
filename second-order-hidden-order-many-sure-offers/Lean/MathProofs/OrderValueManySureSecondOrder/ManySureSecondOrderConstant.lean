import MathProofs.OrderValueManySureSecondOrder.ManySureSecondOrderBase
namespace ManySure
noncomputable section

theorem ys_bounds : 0<ys ∧ ys<1 := by
  have P:=c_properties.1
  have C : c<1 := by unfold c;nlinarith [Real.sq_sqrt (show (0:ℝ)≤11 by norm_num),Real.sqrt_nonneg 11]
  have D : 0<3*c+2 := by linarith
  unfold ys
  exact ⟨div_pos (by linarith) D,(div_lt_iff₀ D).2 (by linarith)⟩

theorem ys_identity : c*(1+(3/2:ℝ)*ys)=1-ys := by
  have D : 0<3*c+2 := by linarith [c_properties.1]
  unfold ys
  field_simp [D.ne']
  <;> ring

theorem ys_limiting : limiting 1 ys=c := by
  have E:=limit_one_exact_gap ys ys_bounds.1.le
  simp at E
  linarith

def secondG : ℝ := ys*(Real.sqrt 2+(1-ys)*Real.sqrt (2+c))/(1+2*ys+(3/2:ℝ)*ys^2)
def psi (y L R : ℝ) : ℝ :=
    (y*((2-y)-limiting 1 y*(1+(3/2:ℝ)*y))/L+y*L/2+
      y*(1-y)*(1+limiting 1 y/2)/R+y*(1-y)*R/2)/(1+2*y+(3/2:ℝ)*y^2)

theorem root_min (k t : ℝ) (hk : 0<k) (ht : 0<t) :
    Real.sqrt k≤k/(2*t)+t/2 := by
  have s2 := Real.sq_sqrt hk.le
  have E : (2*t)*(k/(2*t)+t/2-Real.sqrt k)=(t-Real.sqrt k)^2 := by
    calc
      _ = k+t^2-2*t*Real.sqrt k := by field_simp [ht.ne'] <;> ring
      _ = _ := by nlinarith only [s2]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (E.symm ▸ sq_nonneg _) (by positivity))

theorem root_min_eq (k : ℝ) (hk : 0<k) :
    k/(2*Real.sqrt k)+Real.sqrt k/2=Real.sqrt k := by
  have p := Real.sqrt_pos.2 hk
  have s2:=Real.sq_sqrt hk.le
  field_simp [p.ne']
  nlinarith only [s2]

theorem psi_min (L R : ℝ) (hL : 0<L) (hR : 0<R) :
    secondG≤psi ys L R := by
  have Y:=ys_bounds
  have y0:=Y.1.le
  have P : 0<1+2*ys+(3/2:ℝ)*ys^2 := by positivity
  have C : 0<2+c := by linarith [c_properties.1]
  have F:=root_min 2 L (by norm_num) hL
  have G:=root_min (2+c) R C hR
  have F' := mul_le_mul_of_nonneg_left F Y.1.le
  have Z : 0≤1-ys := by linarith [Y.2]
  have G' := mul_le_mul_of_nonneg_left G (mul_nonneg Y.1.le Z)
  have FL : 2/(2*L)=1/L := by field_simp [hL.ne']
  have JR : (2+c)/(2*R)=(1+c/2)/R := by field_simp [hR.ne'] <;> ring
  rw [FL] at F'
  rw [JR] at G'
  unfold secondG psi
  rw [ys_limiting,ys_identity]
  apply div_le_div_of_nonneg_right _ P.le
  ring_nf at F' G' ⊢
  linarith only [F',G']

theorem psi_min_attains : psi ys (Real.sqrt 2) (Real.sqrt (2+c))=secondG := by
  have C : 0<2+c := by linarith [c_properties.1]
  unfold secondG psi
  rw [ys_limiting,ys_identity]
  congr 1
  have F:=root_min_eq 2 (by norm_num)
  have G:=root_min_eq (2+c) C
  have A:=congrArg (fun z=>ys*z) F
  have B:=congrArg (fun z=>ys*(1-ys)*z) G
  ring_nf at A B ⊢
  linarith only [A,B]

#print axioms ys_identity
#print axioms psi_min
#print axioms psi_min_attains
end
end ManySure
