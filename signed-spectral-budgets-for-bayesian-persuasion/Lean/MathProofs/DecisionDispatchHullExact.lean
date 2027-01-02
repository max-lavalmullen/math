import MathProofs.DecisionDispatchMomentHull
namespace DecisionDispatch
open Finset
noncomputable section
variable {S Ω:Type} [Fintype S] [DecidableEq S] [Fintype Ω]
def admissiblePair (x:S→ℝ) (m:ℝ) (z:S×S):Prop := x z.1≤m∧m≤x z.2
def chordScore (x g:S→ℝ) (m:ℝ) (z:S×S):ℝ :=
  if x z.1=x z.2 then g z.1 else
    ((x z.2-m)*g z.1+(m-x z.1)*g z.2)/(x z.2-x z.1)
/-- Exact finite one-moment extremizer, including a singleton at the prescribed mean. -/
theorem chord_threshold (x g:S→ℝ) (m B:ℝ) (p:Ω→ℝ) (f:Ω→S)
    (pn:∀ ω,0≤p ω) (ps:∑ ω,p ω=1) (pm:∑ ω,p ω*x (f ω)=m)
    (upper:∀ z,admissiblePair x m z→chordScore x g m z≤B):
    (∑ ω,p ω*g (f ω))≤B := by
  apply mean_hull_bound p (x ∘ f) (g ∘ f) m B pn ps pm
  · intro i hi
    have H:=upper (f i,f i) ⟨le_of_eq hi,le_of_eq hi.symm⟩
    simpa [chordScore] using H
  · intro i j hi hj
    have hpos:0<x (f j)-x (f i):=by dsimp [Function.comp] at hi hj;linarith
    have H:=upper (f i,f j) ⟨hi.le,hj.le⟩
    simp only [chordScore,Prod.fst,Prod.snd] at H
    have hn : x (f i) ≠ x (f j) := ne_of_lt (hi.trans hj)
    rw [if_neg hn] at H
    have K:=(div_le_iff₀ hpos).mp H
    dsimp [Function.comp]
    nlinarith
/-- A maximizing chord exists on the finite set of admissible pairs. -/
theorem maximum_chord (x g:S→ℝ) (m:ℝ) (exists_pair:∃ z,admissiblePair x m z):
    ∃ z,admissiblePair x m z ∧
      ∀ z',admissiblePair x m z'→chordScore x g m z'≤chordScore x g m z := by
  classical
  let A:Finset (S×S):=univ.filter (admissiblePair x m)
  have AN:A.Nonempty:=by obtain ⟨z,hz⟩:=exists_pair;exact ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  obtain ⟨z,hz,H⟩:=exists_max_image A (chordScore x g m) AN
  exact ⟨z,(mem_filter.mp hz).2,fun z' h=>H z' (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
/-- Every admissible chord is realized by two weighted atoms (possibly a singleton). -/
theorem chord_two_weights (x g:S→ℝ) (m:ℝ) (z:S×S) (hz:admissiblePair x m z):
    ∃ w:ℝ,0≤w∧w≤1∧
      (1-w)*x z.1+w*x z.2=m∧
      (1-w)*g z.1+w*g z.2=chordScore x g m z := by
  rcases hz with ⟨ha,hb⟩
  by_cases h:x z.1=x z.2
  · refine ⟨0,by norm_num,by norm_num,?_,?_⟩
    · have E:x z.1=m:=by linarith
      simp [E]
    · simp [chordScore,h]
  · have pos:0<x z.2-x z.1:=by
      have H:x z.1<x z.2:=lt_of_le_of_ne (ha.trans hb) h
      linarith
    let w:ℝ:=(m-x z.1)/(x z.2-x z.1)
    refine ⟨w,div_nonneg (sub_nonneg.mpr ha) pos.le,(div_le_iff₀ pos).mpr (by linarith),?_,?_⟩
    · unfold w;field_simp <;> ring
    · rw [chordScore,if_neg h];unfold w;field_simp <;> ring
#print axioms chord_threshold
#print axioms maximum_chord
#print axioms chord_two_weights
end
end DecisionDispatch
