import MathProofs.OrderValueBernsteinTensor

namespace OrderValue
noncomputable section

structure BernsteinBox where
  xl : ℝ
  xu : ℝ
  yl : ℝ
  yu : ℝ
  zl : ℝ
  zu : ℝ

def BernsteinBox.leftX (b : BernsteinBox) := {b with xu := (b.xl+b.xu)/2}
def BernsteinBox.rightX (b : BernsteinBox) := {b with xl := (b.xl+b.xu)/2}
def BernsteinBox.leftY (b : BernsteinBox) := {b with yu := (b.yl+b.yu)/2}
def BernsteinBox.rightY (b : BernsteinBox) := {b with yl := (b.yl+b.yu)/2}
def BernsteinBox.leftZ (b : BernsteinBox) := {b with zu := (b.zl+b.zu)/2}
def BernsteinBox.rightZ (b : BernsteinBox) := {b with zl := (b.zl+b.zu)/2}

def BernsteinBox.value (b : BernsteinBox) (x y z : ℝ) : ℝ × ℝ × ℝ :=
  (b.xl+(b.xu-b.xl)*x,b.yl+(b.yu-b.yl)*y,b.zl+(b.zu-b.zl)*z)

/-- On a box, each point is either accepted by an analytic predicate
in global coordinates or certified by one nonnegative polynomial. -/
def BernsteinCover (L : ℝ × ℝ × ℝ → Prop) (box : BernsteinBox) (p : Fin 4 → BernsteinTensor) :=
  ∀ x y z : ℝ, 0≤x → x≤1 → 0≤y → y≤1 → 0≤z → z≤1 →
    L (box.value x y z) ∨ ∃ j,0≤tensorEval (p j) x y z

theorem cover_tensor {L box p} (j : Fin 4) (h : ∀ u v w, 0≤p j u v w) :
    BernsteinCover L box p := by
  intro x y z x0 x1 y0 y1 z0 z1
  exact Or.inr ⟨j,tensorEval_nonneg _ h x0 x1 y0 y1 z0 z1⟩

theorem cover_analytic {L box p}
    (h : ∀ x y z : ℝ, 0≤x → x≤1 → 0≤y → y≤1 → 0≤z → z≤1 → L (box.value x y z)) :
    BernsteinCover L box p := by
  intro x y z x0 x1 y0 y1 z0 z1
  exact Or.inl (h x y z x0 x1 y0 y1 z0 z1)

theorem cover_split_x {L box p}
    (left : BernsteinCover L (box.leftX) (fun j => tensorXL (p j)))
    (right : BernsteinCover L (box.rightX) (fun j => tensorXR (p j))) :
    BernsteinCover L box p := by
  intro x y z x0 x1 y0 y1 z0 z1
  by_cases h : x≤1/2
  · rcases left (2*x) y z (by linarith) (by linarith) y0 y1 z0 z1 with O | ⟨j,J⟩
    · left
      have E : box.leftX.value (2*x) y z=box.value x y z := by
        simp [BernsteinBox.leftX,BernsteinBox.value]
        ring
      exact E ▸ O
    · right
      refine ⟨j,?_⟩
      rw [eval_tensorXL,show 2*x/2=x by ring] at J
      linarith
  · rcases right (2*x-1) y z (by linarith) (by linarith) y0 y1 z0 z1 with O | ⟨j,J⟩
    · left
      have E : box.rightX.value (2*x-1) y z=box.value x y z := by
        simp [BernsteinBox.rightX,BernsteinBox.value]
        ring
      exact E ▸ O
    · right
      refine ⟨j,?_⟩
      rw [eval_tensorXR,show (1+(2*x-1))/2=x by ring] at J
      linarith

#print axioms cover_split_x
theorem cover_split_y {L box p}
    (left : BernsteinCover L (box.leftY) (fun j => tensorYL (p j)))
    (right : BernsteinCover L (box.rightY) (fun j => tensorYR (p j))) :
    BernsteinCover L box p := by
  intro x y z x0 x1 y0 y1 z0 z1
  by_cases h : y≤1/2
  · rcases left x (2*y) z x0 x1 (by linarith) (by linarith) z0 z1 with O | ⟨j,J⟩
    · left
      have E : box.leftY.value x (2*y) z=box.value x y z := by
        simp [BernsteinBox.leftY,BernsteinBox.value]
        ring
      exact E ▸ O
    · right
      refine ⟨j,?_⟩
      rw [eval_tensorYL,show 2*y/2=y by ring] at J
      linarith
  · rcases right x (2*y-1) z x0 x1 (by linarith) (by linarith) z0 z1 with O | ⟨j,J⟩
    · left
      have E : box.rightY.value x (2*y-1) z=box.value x y z := by
        simp [BernsteinBox.rightY,BernsteinBox.value]
        ring
      exact E ▸ O
    · right
      refine ⟨j,?_⟩
      rw [eval_tensorYR,show (1+(2*y-1))/2=y by ring] at J
      linarith

#print axioms cover_split_y
theorem cover_split_z {L box p}
    (left : BernsteinCover L (box.leftZ) (fun j => tensorZL (p j)))
    (right : BernsteinCover L (box.rightZ) (fun j => tensorZR (p j))) :
    BernsteinCover L box p := by
  intro x y z x0 x1 y0 y1 z0 z1
  by_cases h : z≤1/2
  · rcases left x y (2*z) x0 x1 y0 y1 (by linarith) (by linarith) with O | ⟨j,J⟩
    · left
      have E : box.leftZ.value x y (2*z)=box.value x y z := by
        simp [BernsteinBox.leftZ,BernsteinBox.value]
        ring
      exact E ▸ O
    · right
      refine ⟨j,?_⟩
      rw [eval_tensorZL,show 2*z/2=z by ring] at J
      linarith
  · rcases right x y (2*z-1) x0 x1 y0 y1 (by linarith) (by linarith) with O | ⟨j,J⟩
    · left
      have E : box.rightZ.value x y (2*z-1)=box.value x y z := by
        simp [BernsteinBox.rightZ,BernsteinBox.value]
        ring
      exact E ▸ O
    · right
      refine ⟨j,?_⟩
      rw [eval_tensorZR,show (1+(2*z-1))/2=z by ring] at J
      linarith

#print axioms cover_split_z
end
end OrderValue
