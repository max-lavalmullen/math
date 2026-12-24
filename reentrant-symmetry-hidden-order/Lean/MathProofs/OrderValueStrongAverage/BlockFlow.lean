import MathProofs.OrderValueStrongAverage.BlockSum
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section

def rect (u v:ℕ)(f:ℕ→ℕ→ℝ):ℝ:=∑ a∈range (u+1),∑ b∈range (v+1),f a b

theorem rect_add (u v:ℕ)(f g:ℕ→ℕ→ℝ):
    rect u v (fun a b=>f a b+g a b)=rect u v f+rect u v g:=by
  simp [rect,sum_add_distrib]

theorem rect_congr (u v:ℕ)(f g:ℕ→ℕ→ℝ)
    (h:∀ a≤u,∀ b≤v,f a b=g a b):rect u v f=rect u v g:=by
  unfold rect
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  exact h a (by have K:=mem_range.mp ha;omega) b (by have K:=mem_range.mp hb;omega)

theorem rect_le (u v:ℕ)(f g:ℕ→ℕ→ℝ)
    (h:∀ a≤u,∀ b≤v,f a b≤g a b):rect u v f≤rect u v g:=by
  unfold rect
  apply sum_le_sum
  intro a ha
  apply sum_le_sum
  intro b hb
  exact h a (by have K:=mem_range.mp ha;omega) b (by have K:=mem_range.mp hb;omega)

theorem rect_swap (u v:ℕ)(f:ℕ→ℕ→ℝ):rect u v f=rect v u (fun b a=>f a b):=by
  unfold rect
  exact sum_comm

def incomingA (u:ℕ)(β:ℕ→ℕ→ℝ)(a b:ℕ):ℝ:=
  if a<u then β (a+1) b*((a:ℝ)+1)/((a:ℝ)+b+1) else 0
def incomingB (v:ℕ)(β:ℕ→ℕ→ℝ)(a b:ℕ):ℝ:=
  if b<v then β a (b+1)*((b:ℝ)+1)/((a:ℝ)+b+1) else 0

theorem shift_sum (u:ℕ)(β Z:ℕ→ℝ)(h0:β 0=0):
    (∑ a∈range (u+1),β a*Z (a-1))=
      ∑ a∈range (u+1),(if a<u then β (a+1) else 0)*Z a:=by
  rw [sum_range_succ',sum_range_succ]
  simp only [h0,zero_mul,add_zero,if_neg (lt_irrefl u),Nat.add_sub_cancel]
  apply sum_congr rfl
  intro a ha
  rw [if_pos (mem_range.mp ha)]

theorem rect_shiftA (u v:ℕ)(β Z:ℕ→ℕ→ℝ):
    rect u v (fun a b=>β a b*(a:ℝ)/((a:ℝ)+b)*Z (a-1) b)=
      rect u v (fun a b=>incomingA u β a b*Z a b):=by
  rw [rect_swap u v,rect_swap u v]
  unfold rect
  apply sum_congr rfl
  intro b hb
  have K:=shift_sum u (fun a=>β a b*(a:ℝ)/((a:ℝ)+b)) (fun a=>Z a b) (by simp)
  rw [K]
  apply sum_congr rfl
  intro a ha
  by_cases h:a<u <;> simp [incomingA,h,Nat.cast_succ,add_assoc,add_left_comm,add_comm]

theorem rect_shiftB (u v:ℕ)(β Z:ℕ→ℕ→ℝ):
    rect u v (fun a b=>β a b*(b:ℝ)/((a:ℝ)+b)*Z a (b-1))=
      rect u v (fun a b=>incomingB v β a b*Z a b):=by
  unfold rect
  apply sum_congr rfl
  intro a ha
  have K:=shift_sum v (fun b=>β a b*(b:ℝ)/((a:ℝ)+b)) (fun b=>Z a b) (by simp)
  rw [K]
  apply sum_congr rfl
  intro b hb
  by_cases h:b<v <;> simp [incomingB,h,Nat.cast_succ,add_assoc,add_left_comm,add_comm]

/-- Adjoint of the two-count deletion recurrence. The flow at the origin
does not matter because V(0,0)=0. -/
theorem rect_adjoint (u v:ℕ)(β w V Y:ℕ→ℕ→ℝ)
    (zeroV:V 0 0=0)(zeroY:Y 0 0=0)
    (rec:∀ a≤u,∀ b≤v,0<a+b→V a b=Y a b+(a:ℝ)/((a:ℝ)+b)*V (a-1) b+
        (b:ℝ)/((a:ℝ)+b)*V a (b-1))
    (flow:∀ a≤u,∀ b≤v,0<a+b→β a b=w a b+incomingA u β a b+incomingB v β a b):
    rect u v (fun a b=>w a b*V a b)=rect u v (fun a b=>β a b*Y a b):=by
  have L:rect u v (fun a b=>β a b*V a b)=
      rect u v (fun a b=>β a b*Y a b+β a b*(a:ℝ)/((a:ℝ)+b)*V (a-1) b+
        β a b*(b:ℝ)/((a:ℝ)+b)*V a (b-1)):=by
    apply rect_congr
    intro a ha b hb
    by_cases h:a+b=0
    · have h1:a=0:=by omega
      have h2:b=0:=by omega
      simp [h1,h2,zeroV,zeroY]
    · rw [rec a ha b hb (by omega)]
      ring
  have R:rect u v (fun a b=>β a b*V a b)=
      rect u v (fun a b=>w a b*V a b+incomingA u β a b*V a b+incomingB v β a b*V a b):=by
    apply rect_congr
    intro a ha b hb
    by_cases h:a+b=0
    · have h1:a=0:=by omega
      have h2:b=0:=by omega
      simp [h1,h2,zeroV]
    · conv_lhs=>rw [flow a ha b hb (by omega)]
      ring
  rw [rect_add,rect_add,rect_shiftA,rect_shiftB] at L
  rw [rect_add,rect_add] at R
  linarith only [L,R]

#print axioms rect_adjoint
end
end StrongAverage
end HeterogeneousSure
end OrderValue
