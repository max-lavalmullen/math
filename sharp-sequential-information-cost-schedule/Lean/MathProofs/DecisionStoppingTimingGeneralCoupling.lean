import Mathlib
namespace DecisionStoppingTiming.General
open Finset
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

def mass {A:Type*} [Fintype A] (p:A→ℝ):ℝ := ∑ x,p x
def overlap {A:Type*} [Fintype A] (p q:A→ℝ):ℝ := ∑ x,min (p x) (q x)
def bayes {A:Type*} [Fintype A] (p q:A→ℝ):ℝ := ∑ x,max (p x) (q x)

theorem bayes_overlap {A:Type*} [Fintype A] (p q:A→ℝ) :
    bayes p q+overlap p q=mass p+mass q:=by
  unfold bayes overlap mass
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [add_comm (max _ _),min_add_max]

/-- Product coupling of finite nonnegative measures of equal total
mass, including the zero-mass case. -/
def productCouple (a:X→ℝ) (b:Y→ℝ) (x:X) (y:Y):ℝ :=
  a x*b y/mass a
theorem product_nonneg (a:X→ℝ) (b:Y→ℝ) (A:∀ x,0 ≤ a x) (B:∀ y,0 ≤ b y) (x:X) (y:Y):
    0 ≤ productCouple a b x y :=
  div_nonneg (mul_nonneg (A x) (B y)) (sum_nonneg fun x _=>A x)

theorem product_rows (a:X→ℝ) (b:Y→ℝ) (A:∀ x,0 ≤ a x) (E:mass a=mass b) (x:X):
    ∑ y,productCouple a b x y=a x := by
  by_cases H:mass a=0
  · have Q:∀ x,a x=0:=by
      intro x
      have U:a x ≤ mass a:=single_le_sum (fun i _=>A i) (mem_univ x)
      linarith [A x]
    simp [productCouple,Q x]
  · unfold productCouple
    simp_rw [←sum_div,←mul_sum]
    change a x*mass b/mass a=a x
    rw [←E]
    field_simp
theorem product_cols (a:X→ℝ) (b:Y→ℝ) (B:∀ y,0 ≤ b y) (E:mass a=mass b) (y:Y):
    ∑ x,productCouple a b x y=b y := by
  by_cases H:mass a=0
  · have Z:mass b=0:=E.symm.trans H
    have U:b y ≤ mass b:=single_le_sum (fun i _=>B i) (mem_univ y)
    have Q:b y=0:=by linarith [B y]
    simp [productCouple,Q]
  · unfold productCouple
    simp_rw [←sum_div,←sum_mul]
    change mass a*b y/mass a=b y
    field_simp

/-- A common submeasure of the desired mass. -/
theorem submass_exists {A:Type*} [Fintype A] (b:A→ℝ) (B:∀ y,0 ≤ b y)
    (m:ℝ) (M:0 ≤ m ∧ m ≤ mass b) :
    ∃ c:A→ℝ,(∀ y,0 ≤ c y ∧ c y ≤ b y) ∧ mass c=m := by
  by_cases H:mass b=0
  · have Z:m=0:=by linarith [M.1,M.2]
    exact ⟨fun _=>0,fun y=>⟨le_rfl,B y⟩,by simp [mass,Z]⟩
  · have P:0 < mass b:=lt_of_le_of_ne (sum_nonneg (fun y _=>B y)) (Ne.symm H)
    let c:=fun y=>m/mass b*b y
    have L:0 ≤ m/mass b:=div_nonneg M.1 P.le
    have U:m/mass b ≤ 1:=(div_le_one P).mpr M.2
    refine ⟨c,fun y=>⟨mul_nonneg L (B y),?_⟩,?_⟩
    · dsimp [c]
      simpa using mul_le_mul_of_nonneg_right U (B y)
    · unfold mass
      dsimp [c]
      rw [←mul_sum]
      change m/mass b*mass b=m
      field_simp

def Joint (a:X→ℝ) (b:Y→ℝ) (j:X→Y→ℝ):Prop :=
  (∀ x y,0 ≤ j x y) ∧ (∀ x,∑ y,j x y=a x) ∧ (∀ y,∑ x,j x y=b y)
def jointBayes (j₀ j₁:X→Y→ℝ):ℝ := ∑ x,∑ y,max (j₀ x y) (j₁ x y)

theorem joint_at_least_rows (a₀ a₁:X→ℝ) (b₀ b₁:Y→ℝ) (j₀ j₁:X→Y→ℝ)
    (J₀:Joint a₀ b₀ j₀) (J₁:Joint a₁ b₁ j₁):
    bayes a₀ a₁ ≤ jointBayes j₀ j₁ := by
  unfold bayes jointBayes
  apply sum_le_sum
  intro x _
  apply max_le
  · rw [←J₀.2.1 x]
    exact sum_le_sum fun y _=>le_max_left _ _
  · rw [←J₁.2.1 x]
    exact sum_le_sum fun y _=>le_max_right _ _
theorem joint_at_least_cols (a₀ a₁:X→ℝ) (b₀ b₁:Y→ℝ) (j₀ j₁:X→Y→ℝ)
    (J₀:Joint a₀ b₀ j₀) (J₁:Joint a₁ b₁ j₁):
    bayes b₀ b₁ ≤ jointBayes j₀ j₁ := by
  unfold bayes jointBayes
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  apply max_le
  · rw [←J₀.2.2 y]
    exact sum_le_sum fun x _=>le_max_left _ _
  · rw [←J₁.2.2 y]
    exact sum_le_sum fun x _=>le_max_right _ _

/-- Construct a single least-favorable coupling when the first source
has no larger overlap (hence no smaller binary classification value).
The common component is coupled once, and the remaining state masses
are coupled separately. No abstract minimax theorem is needed. -/
theorem common_component_coupling (a₀ a₁:X→ℝ) (b₀ b₁:Y→ℝ)
    (A₀:∀ x,0 ≤ a₀ x) (A₁:∀ x,0 ≤ a₁ x)
    (B₀:∀ y,0 ≤ b₀ y) (B₁:∀ y,0 ≤ b₁ y)
    (E₀:mass a₀=mass b₀) (E₁:mass a₁=mass b₁)
    (O:overlap a₀ a₁ ≤ overlap b₀ b₁):
    ∃ j₀ j₁:X→Y→ℝ,Joint a₀ b₀ j₀ ∧ Joint a₁ b₁ j₁ ∧
      jointBayes j₀ j₁=bayes a₀ a₁ := by
  let d:X→ℝ:=fun x=>min (a₀ x) (a₁ x)
  have D:∀ x,0 ≤ d x:=fun x=>le_min (A₀ x) (A₁ x)
  obtain ⟨e,EB,EM⟩:=submass_exists (fun y=>min (b₀ y) (b₁ y))
    (fun y=>le_min (B₀ y) (B₁ y)) (mass d) ⟨sum_nonneg (fun x _=>D x),O⟩
  let k:=productCouple d e
  have KE:mass d=mass e:=EM.symm
  have KD:∀ x y,0 ≤ k x y:=product_nonneg d e D (fun y=>(EB y).1)
  have KR:∀ x,∑ y,k x y=d x:=product_rows d e D KE
  have KC:∀ y,∑ x,k x y=e y:=product_cols d e (fun y=>(EB y).1) KE
  have residual (a:X→ℝ) (b:Y→ℝ) (AA:∀ x,d x ≤ a x) (BB:∀ y,e y ≤ b y) (E:mass a=mass b):
      ∃ j:X→Y→ℝ,Joint a b j ∧ ∀ x y,k x y ≤ j x y := by
    let r:X→ℝ:=fun x=>a x-d x
    let s:Y→ℝ:=fun y=>b y-e y
    have R:∀ x,0 ≤ r x:=fun x=>sub_nonneg.mpr (AA x)
    have S:∀ y,0 ≤ s y:=fun y=>sub_nonneg.mpr (BB y)
    have RS:mass r=mass s:=by
      unfold mass
      simp_rw [r,s,sum_sub_distrib]
      change mass a-mass d=mass b-mass e
      rw [E,KE]
    let q:=productCouple r s
    let j:=fun x y=>k x y+q x y
    have Q:∀ x y,0 ≤ q x y:=product_nonneg r s R S
    refine ⟨j,⟨fun x y=>add_nonneg (KD x y) (Q x y),?_,?_⟩,fun x y=>le_add_of_nonneg_right (Q x y)⟩
    · intro x
      simp only [j,sum_add_distrib,KR,product_rows r s R RS,q]
      dsimp [r];ring
    · intro y
      simp only [j,sum_add_distrib,KC,product_cols r s S RS,q]
      dsimp [s];ring
  obtain ⟨j₀,J₀,U₀⟩:=residual a₀ b₀ (fun x=>min_le_left _ _) (fun y=>(EB y).2.trans (min_le_left _ _)) E₀
  obtain ⟨j₁,J₁,U₁⟩:=residual a₁ b₁ (fun x=>min_le_right _ _) (fun y=>(EB y).2.trans (min_le_right _ _)) E₁
  refine ⟨j₀,j₁,J₀,J₁,le_antisymm ?_ (joint_at_least_rows a₀ a₁ b₀ b₁ j₀ j₁ J₀ J₁)⟩
  have K:mass d ≤ ∑ x,∑ y,min (j₀ x y) (j₁ x y):=by
    unfold mass
    rw [←show ∑ x,∑ y,k x y=∑ x,d x by simp_rw [KR]]
    exact sum_le_sum fun x _=>sum_le_sum fun y _=>le_min (U₀ x y) (U₁ x y)
  have E:jointBayes j₀ j₁+(∑ x,∑ y,min (j₀ x y) (j₁ x y))=mass a₀+mass a₁:=by
    unfold jointBayes mass
    rw [←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [←J₀.2.1 x,←J₁.2.1 x,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro y _
    rw [add_comm (max _ _),min_add_max]
  have H:=bayes_overlap a₀ a₁
  change overlap a₀ a₁ ≤ _ at K
  linarith only [E,H,K]

/-- Known zero-cost best-source principle, independently reconstructed
constructively for arbitrary finite marginal signal alphabets. -/
theorem least_favorable_joint (a₀ a₁:X→ℝ) (b₀ b₁:Y→ℝ)
    (A₀:∀ x,0 ≤ a₀ x) (A₁:∀ x,0 ≤ a₁ x)
    (B₀:∀ y,0 ≤ b₀ y) (B₁:∀ y,0 ≤ b₁ y)
    (E₀:mass a₀=mass b₀) (E₁:mass a₁=mass b₁):
    ∃ j₀ j₁:X→Y→ℝ,Joint a₀ b₀ j₀ ∧ Joint a₁ b₁ j₁ ∧
      jointBayes j₀ j₁=max (bayes a₀ a₁) (bayes b₀ b₁) := by
  have H:=bayes_overlap a₀ a₁
  have K:=bayes_overlap b₀ b₁
  rcases le_total (overlap a₀ a₁) (overlap b₀ b₁) with O|O
  · obtain ⟨j₀,j₁,J₀,J₁,Q⟩:=common_component_coupling a₀ a₁ b₀ b₁ A₀ A₁ B₀ B₁ E₀ E₁ O
    exact ⟨j₀,j₁,J₀,J₁,Q.trans (max_eq_left (by linarith only [H,K,E₀,E₁,O])).symm⟩
  · obtain ⟨j₀,j₁,J₀,J₁,Q⟩:=common_component_coupling b₀ b₁ a₀ a₁ B₀ B₁ A₀ A₁ E₀.symm E₁.symm O
    refine ⟨fun x y=>j₀ y x,fun x y=>j₁ y x,⟨fun x y=>J₀.1 y x,J₀.2.2,J₀.2.1⟩,
      ⟨fun x y=>J₁.1 y x,J₁.2.2,J₁.2.1⟩,?_⟩
    unfold jointBayes at Q ⊢
    rw [sum_comm,Q,max_eq_right (by linarith only [H,K,E₀,E₁,O])]

#print axioms least_favorable_joint
end
end DecisionStoppingTiming.General
