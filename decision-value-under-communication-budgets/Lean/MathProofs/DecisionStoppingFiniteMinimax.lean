import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic
namespace DecisionStoppingMinimax
noncomputable section
open Finset Set
/-- Coordinate expansion of a continuous linear functional on a finite product. -/
theorem coordinate_expansion {D:Type*} [Fintype D] [DecidableEq D]
    (f:(D→ℝ) →L[ℝ] ℝ) (x:D→ℝ):
    f x=∑ i, x i * f (Pi.single i 1) :=by
  have h : x = ∑ i, x i • (Pi.single i (1:ℝ) : D→ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
  conv_lhs => rw [h]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- Finite decision minimax in threshold form, with no compactness
required on the nonempty convex payoff image. -/
theorem robust_mixture_threshold {D:Type*} [Fintype D] [DecidableEq D]
    (K:Set (D→ℝ)) (hK:Convex ℝ K) (ne:K.Nonempty) (β:ℝ)
    (h:∀ x∈K, ∃ d, β≤x d):
    ∃ w:D→ℝ, (∀ d,0≤w d) ∧ (∑ d,w d)=1 ∧
      ∀ x∈K, β≤∑ d,w d*x d :=by
  let O : Set (D→ℝ) := {z | ∀ d,z d<β}
  have cv : Convex ℝ O :=by
    intro x hx y hy a b ha hb hab d
    change (a*x d+b*y d)<β
    have X : x d<β:=hx d
    have Y : y d<β:=hy d
    rcases eq_or_lt_of_le ha with rfl|ha'
    · simp at hab
      simpa [hab] using Y
    · have A := mul_lt_mul_of_pos_left X ha'
      have B := mul_le_mul_of_nonneg_left Y.le hb
      have C : a*β+b*β=β := by rw [←add_mul, hab, one_mul]
      linarith
  have op : IsOpen O :=by
    have eq : O = ⋂ d:D, (fun z:D→ℝ=>z d) ⁻¹' Iio β := by
      ext z; simp [O]
    rw [eq]
    exact isOpen_iInter_of_finite fun d=>isOpen_Iio.preimage (continuous_apply d)
  have dis : Disjoint O K :=by
    rw [Set.disjoint_left]
    intro x hx hk
    obtain ⟨d,hd⟩:=h x hk
    exact (not_lt_of_ge hd) (hx d)
  obtain ⟨f,q,lo,hi⟩:=geometric_hahn_banach_open cv op hK dis
  let e : D→ℝ :=fun d=>f (Pi.single d 1)
  let z : D→ℝ :=fun _=>β-1
  have el : ∀ d,0≤e d :=by
    intro d
    by_contra! neg
    let t := (|q-f z|+1)/(-e d)
    have tp : 0≤t:=div_nonneg (by positivity) (by linarith)
    let y := z-t • (Pi.single d (1:ℝ) : D→ℝ)
    have yo:y∈O :=by
      intro j
      change β-1-t * ((Pi.single d (1:ℝ) : D→ℝ)) j <β
      by_cases dj:d=j
      · subst j; simp; linarith
      · rw [Pi.single_eq_of_ne (Ne.symm dj)]
        simp
    have H:=lo y yo
    change f (z-t • (Pi.single d (1:ℝ) : D→ℝ)) < q at H
    rw [map_sub,map_smul,smul_eq_mul] at H
    change f z-t*e d<q at H
    have te:t*(-e d)=|q-f z|+1:=div_mul_cancel₀ _ (by linarith)
    linarith [le_abs_self (q-f z)]
  have pos : 0<∑ d,e d :=by
    by_contra! hp
    have ez:∀ d,e d=0:=by
      intro d
      have := single_le_sum (fun i (_:i∈Finset.univ)=>el i) (mem_univ d)
      linarith [el d]
    obtain ⟨x,hx⟩:=ne
    have fzero:∀ x,f x=0:=by
      intro x; rw [coordinate_expansion]; change ∑ i,x i*e i=0
      simp [ez]
    have hz:z∈O:=by intro d; change β-1<β; linarith
    have A:=lo z hz
    have B:=hi x hx
    rw [fzero] at A B
    linarith
  let S:=∑ d,e d
  have cap : β*S≤q:=by
    by_contra! bad
    let δ := (β*S-q)/(2*S)
    have dp:0<δ:=div_pos (by linarith) (by positivity)
    let y:D→ℝ:=fun _=>β-δ
    have hy:y∈O:=by intro d; change β-δ<β; linarith
    have H:=lo y hy
    rw [coordinate_expansion] at H
    change (∑ i,(β-δ)*e i)<q at H
    rw [←mul_sum] at H
    change (β-δ)*S<q at H
    have he:δ*(2*S)=β*S-q:=div_mul_cancel₀ _ (by positivity)
    nlinarith
  refine ⟨fun d=>e d/S,fun d=>div_nonneg (el d) pos.le,?_,?_⟩
  · rw [←sum_div]; exact div_self pos.ne'
  · intro x hx
    have H:=hi x hx
    rw [coordinate_expansion] at H
    change q≤∑ d,x d*e d at H
    have T:β*S≤∑ d,x d*e d:=cap.trans H
    apply (le_div_iff₀ pos).2 at T
    calc
      β ≤ (∑ d,x d*e d)/S := T
      _ = ∑ d,e d/S*x d := by rw [sum_div]; apply sum_congr rfl; intro d _; ring
#print axioms robust_mixture_threshold
end
end DecisionStoppingMinimax
