import MathProofs.DecisionStoppingTimingGame
namespace DecisionStoppingTiming
noncomputable section

/-- Correct-classification reward for either immediate constant action,
or either constant / nonconstant terminal action after delay. Here a,
b are the two state masses in this first-signal cell and z is the
state-1 minus state-0 mass among observations of second signal 1. -/
def cellPay (a b z c:ℝ) (i:Fin 6):ℝ :=
  if i.val=0 then a else if i.val=1 then b else if i.val=2 then a-c*(a+b)
  else if i.val=3 then b-c*(a+b) else if i.val=4 then a+z-c*(a+b)
  else b-z-c*(a+b)
def stopBase (a b:ℝ):=max a b
def lo (a b c:ℝ):=min 0 (b-a)-c*(a+b)
def hi (a b c:ℝ):=max 0 (b-a)+c*(a+b)

theorem lower_upper (a b c:ℝ) (A:0 ≤ a) (B:0 ≤ b) (C:0 ≤ c) : lo a b c ≤ hi a b c := by
  unfold lo hi
  have L:=min_le_left (0:ℝ) (b-a)
  have U:=le_max_left (0:ℝ) (b-a)
  have N:=mul_nonneg C (add_nonneg A B)
  linarith

theorem wait_identity (a b z c:ℝ) :
    cellPay a b z c 4=stopBase a b+z-hi a b c ∧
    cellPay a b z c 5=stopBase a b+lo a b c-z := by
  norm_num [cellPay,stopBase,hi,lo]
  rcases le_total a b with H|H
  · rw [max_eq_right H,max_eq_right (sub_nonneg.mpr H),min_eq_left (sub_nonneg.mpr H)]
    constructor <;> ring
  · rw [max_eq_left H,max_eq_left (sub_nonpos.mpr H),min_eq_right (sub_nonpos.mpr H)]
    constructor <;> ring

theorem cell_upper (a b z c:ℝ) (A:0 ≤ a) (B:0 ≤ b) (C:0 ≤ c) (i:Fin 6):
    cellPay a b z c i ≤ stopBase a b+distI (lo a b c) (hi a b c) z := by
  have H:=le_max_left a b
  have J:=le_max_right a b
  have N:=mul_nonneg C (add_nonneg A B)
  have L:=le_max_left (0:ℝ) (max (lo a b c-z) (z-hi a b c))
  have M:lo a b c-z ≤ max 0 (max (lo a b c-z) (z-hi a b c)):=le_max_of_le_right (le_max_left (lo a b c-z) (z-hi a b c))
  have R:z-hi a b c ≤ max 0 (max (lo a b c-z) (z-hi a b c)):=le_max_of_le_right (le_max_right (lo a b c-z) (z-hi a b c))
  have W:=wait_identity a b z c
  unfold stopBase at W ⊢
  unfold distI
  fin_cases i
  · norm_num [cellPay];linarith only [H,L]
  · norm_num [cellPay];linarith only [J,L]
  · norm_num [cellPay];linarith only [H,L,N]
  · norm_num [cellPay];linarith only [J,L,N]
  · change cellPay a b z c 4 ≤ _; rw [W.1];linarith only [R]
  · change cellPay a b z c 5 ≤ _; rw [W.2];linarith only [M]

def action (a b:ℝ) (i:Fin 3):Fin 6 :=
  if i.val=0 then if a ≤ b then 1 else 0 else if i.val=1 then 5 else 4
def reverseAction (a b:ℝ) (i:Fin 3):Fin 6 :=
  if i.val=0 then if a ≤ b then 1 else 0 else if i.val=1 then 4 else 5

theorem branch_realized (a b z c:ℝ) (i:Fin 3) :
    cellPay a b z c (action a b i)=stopBase a b+branch (lo a b c) (hi a b c) z i := by
  fin_cases i
  · by_cases H:a ≤ b
    · norm_num [action,branch,cellPay,stopBase,max_eq_right H,H]
    · norm_num [action,branch,cellPay,stopBase,max_eq_left (le_of_not_ge H),H]
  · norm_num [action,branch]
    rw [(wait_identity a b z c).2];ring
  · norm_num [action,branch]
    rw [(wait_identity a b z c).1];ring

theorem reverse_realized (a b k z c:ℝ) (i:Fin 3) :
    cellPay a b (k-z) c (reverseAction a b i)=
      stopBase a b+branch (k-hi a b c) (k-lo a b c) z i := by
  fin_cases i
  · by_cases H:a ≤ b
    · norm_num [reverseAction,branch,cellPay,stopBase,max_eq_right H,H]
    · norm_num [reverseAction,branch,cellPay,stopBase,max_eq_left (le_of_not_ge H),H]
  · norm_num [reverseAction,branch]
    rw [(wait_identity a b (k-z) c).1];ring
  · norm_num [reverseAction,branch]
    rw [(wait_identity a b (k-z) c).2];ring

theorem reversed_dist (l u k z:ℝ) : distI l u (k-z)=distI (k-u) (k-l) z := by
  unfold distI
  have A:l-(k-z)=z-(k-l):=by ring
  have B:k-z-u=k-u-z:=by ring
  rw [A,B,max_comm (z-(k-l))]

/-- Exact robust value with two arbitrary binary marginal experiments,
binary state and actions, equal correct-classification rewards, and
a real cost of waiting. The conditional couplings are fixed ex ante.
All masses are unconditional: p is prior mass of state zero, a,b
are first-signal-1 masses in states 0,1, s,t second-signal-1 masses. -/
theorem timing_robust_exact (p a b s t c:ℝ)
    (P:0 ≤ p ∧ p ≤ 1) (A:0 ≤ a ∧ a ≤ p) (B:0 ≤ b ∧ b ≤ 1-p)
    (S:0 ≤ s ∧ s ≤ p) (T:0 ≤ t ∧ t ≤ 1-p) (C:0 ≤ c):
    let L:=lowerCoupling (1-p) b t-upperCoupling a s
    let U:=upperCoupling b t-lowerCoupling p a s
    let k:=t-s
    let l₀:=k-hi (p-a) (1-p-b) c
    let u₀:=k-lo (p-a) (1-p-b) c
    let l₁:=lo a b c
    let u₁:=hi a b c
    let base:=stopBase (p-a) (1-p-b)+stopBase a b
    let V:=base+intervalFloor l₀ u₀ l₁ u₁ L U
    ∃ i j:Fin 6,
      (∀ v₀ v₁,couplingValid p a s v₀→couplingValid (1-p) b t v₁→
        V ≤ cellPay (p-a) (1-p-b) (k-(v₁-v₀)) c i+cellPay a b (v₁-v₀) c j) ∧
      ∃ v₀ v₁,couplingValid p a s v₀ ∧ couplingValid (1-p) b t v₁ ∧
        ∀ i j:Fin 6,cellPay (p-a) (1-p-b) (k-(v₁-v₀)) c i+cellPay a b (v₁-v₀) c j ≤ V := by
  dsimp only
  let L:=lowerCoupling (1-p) b t-upperCoupling a s
  let U:=upperCoupling b t-lowerCoupling p a s
  let k:=t-s
  let l₀:=k-hi (p-a) (1-p-b) c
  let u₀:=k-lo (p-a) (1-p-b) c
  let l₁:=lo a b c
  let u₁:=hi a b c
  have E₀:lowerCoupling p a s ≤ upperCoupling a s:=by
    unfold lowerCoupling upperCoupling
    exact max_le (le_min A.1 S.1) (le_min (by linarith [S.2]) (by linarith [A.2]))
  have E₁:lowerCoupling (1-p) b t ≤ upperCoupling b t:=by
    unfold lowerCoupling upperCoupling
    exact max_le (le_min B.1 T.1) (le_min (by linarith [T.2]) (by linarith [B.2]))
  have J₀:l₀ ≤ u₀:=sub_le_sub_left (lower_upper _ _ _ (sub_nonneg.mpr A.2) (sub_nonneg.mpr B.2) C) _
  have J₁:l₁ ≤ u₁:=lower_upper _ _ _ A.1 B.1 C
  have J:L ≤ U:=by dsimp [L,U];linarith only [E₀,E₁]
  obtain ⟨i,j,z,ZL,ZU,M,N⟩:=pure_robust_saddle l₀ u₀ l₁ u₁ L U J₀ J₁ J
  refine ⟨reverseAction (p-a) (1-p-b) i, action a b j,?_,?_⟩
  · intro v₀ v₁ V₀ V₁
    obtain ⟨V₀a,V₀b⟩:=(coupling_iff _ _ _ _).mp V₀
    obtain ⟨V₁a,V₁b⟩:=(coupling_iff _ _ _ _).mp V₁
    have H:L ≤ v₁-v₀:=by dsimp [L];linarith only [V₁a,V₀b]
    have I:v₁-v₀ ≤ U:=by dsimp [U];linarith only [V₁b,V₀a]
    have Q:=M _ H I
    rw [reverse_realized,branch_realized]
    change stopBase _ _+stopBase _ _+intervalFloor l₀ u₀ l₁ u₁ L U ≤ 
      stopBase _ _+branch l₀ u₀ (v₁-v₀) i+(stopBase _ _+branch l₁ u₁ (v₁-v₀) j)
    linarith only [Q]
  · obtain ⟨v₀,v₁,V₀a,V₀b,V₁a,V₁b,H⟩:=(difference_interval _ _ _ _ z E₀ E₁).mpr ⟨ZL,ZU⟩
    refine ⟨v₀,v₁,(coupling_iff _ _ _ _).mpr ⟨V₀a,V₀b⟩,(coupling_iff _ _ _ _).mpr ⟨V₁a,V₁b⟩,?_⟩
    intro i j
    have Q:=cell_upper (p-a) (1-p-b) (k-z) c (sub_nonneg.mpr A.2) (sub_nonneg.mpr B.2) C i
    rw [reversed_dist] at Q
    have R:=cell_upper a b z c A.1 B.1 C j
    have D:distI l₀ u₀ z+distI l₁ u₁ z ≤ intervalFloor l₀ u₀ l₁ u₁ L U:=by
      have maxbranch (l u z:ℝ):∃ i:Fin 3,distI l u z=branch l u z i:=by
        unfold distI
        rcases max_choice (0:ℝ) (max (l-z) (z-u)) with h|h
        · exact ⟨0,h.trans (by norm_num [branch])⟩
        · rcases max_choice (l-z) (z-u) with h'|h'
          · exact ⟨1,h.trans (h'.trans (by norm_num [branch]))⟩
          · exact ⟨2,h.trans (h'.trans (by norm_num [branch]))⟩
      obtain ⟨a,Ea⟩:=maxbranch l₀ u₀ z
      obtain ⟨b,Eb⟩:=maxbranch l₁ u₁ z
      rw [Ea,Eb];exact N _ _
    rw [H]
    change cellPay _ _ (k-z) c i+cellPay _ _ z c j ≤ stopBase _ _+stopBase _ _+intervalFloor l₀ u₀ l₁ u₁ L U
    change cellPay _ _ (k-z) c i ≤ stopBase _ _+distI l₀ u₀ z at Q
    change cellPay _ _ z c j ≤ stopBase _ _+distI l₁ u₁ z at R
    linarith only [Q,R,D]

#print axioms timing_robust_exact
end
end DecisionStoppingTiming
