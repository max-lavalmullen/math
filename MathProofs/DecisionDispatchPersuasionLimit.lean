import MathProofs.DecisionDispatchPersuasionAffineUpper
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {J:Type} [Fintype J]
/-- Any finite family of affine minorants admits a common small interval
on which their positive contribution is arbitrarily small. -/
theorem persuasion_affine_small (A D:J→ℝ) (D0:∀ j,D j≤0) (δ:ℝ) (δp:0 < δ):
    ∃ c:ℝ,0 < c ∧ ∀ j x,|x|<c → A j*x+D j≤δ:=by
  let K:ℝ:=1+∑ j,|A j|
  have KP:0 < K:=by unfold K; positivity
  let c:=δ/K
  have cp:0 < c:=div_pos δp KP
  refine ⟨c,cp,?_⟩
  intro j x hx
  have Ak:|A j|≤K:=by
    have H:|A j|≤∑ k,|A k|:=single_le_sum (fun k _=>abs_nonneg (A k)) (mem_univ j)
    unfold K;linarith
  have H:A j*x≤δ:=calc
    _≤|A j*x|:=le_abs_self _
    _=|A j| *|x| :=abs_mul _ _
    _≤K*|x| :=mul_le_mul_of_nonneg_right Ak (abs_nonneg _)
    _≤K*c:=mul_le_mul_of_nonneg_left hx.le KP.le
    _=δ:=by unfold c;field_simp [KP.ne']
  linarith [D0 j]

/-- Abstract closed-limit bridge: the localized, epsilon-relaxed prices
imply the exact finite posterior-demand inequality. -/
theorem persuasion_limit_price (b y A D:J→ℝ) (m q:ℕ→J→ℝ) (B C:ℝ)
    (bn:∀ j,0≤b j) (cn:0≤C)
    (bm:∀ j,Tendsto (fun n=>m n j) atTop (𝓝 (b j)))
    (ym:∀ j,Tendsto (fun n=>q n j) atTop (𝓝 (y j)))
    (H:∀ δ ε:ℝ,0 < δ → 0 < ε →
      ∀ᶠ n in atTop,(∑ j,m n j*(A j*q n j+D j-δ))≤B+ε*C):
    (∑ j,b j*(A j*y j+D j))≤B:=by
  have K(δ:ℝ) (dp:0 < δ) (ε:ℝ) (ep:0 < ε):
      (∑ j,b j*(A j*y j+D j-δ))≤B+ε*C:=by
    have Q:Tendsto (fun n=>∑ j,m n j*(A j*q n j+D j-δ)) atTop
      (𝓝 (∑ j,b j*(A j*y j+D j-δ))):=by
      apply tendsto_finset_sum
      intro j _
      exact (bm j).mul ((((ym j).const_mul (A j)).add_const (D j)).sub_const δ)
    exact le_of_tendsto Q (H δ ε dp ep)
  by_contra! N
  let gap:ℝ:=(∑ j,b j*(A j*y j+D j))-B
  have gp:0 < gap:=sub_pos.mpr N
  let M:ℝ:=∑ j,b j
  have MN:0≤M:=sum_nonneg fun j _=>bn j
  let δ:ℝ:=gap/(2*(1+M+C))
  have dp:0 < δ:=by unfold δ;positivity
  have L:=K δ dp δ dp
  have E:(∑ j,b j*(A j*y j+D j-δ))=(∑ j,b j*(A j*y j+D j))-δ*M:=by
    unfold M;rw [mul_sum,←sum_sub_distrib];apply sum_congr rfl;intro _ _;ring
  rw [E] at L
  have D:δ*(2*(1+M+C))=gap:=by unfold δ;field_simp [show 2*(1+M+C)≠0 by positivity]
  unfold gap at D
  nlinarith
#print axioms persuasion_affine_small
#print axioms persuasion_limit_price
end
end DecisionDispatch
