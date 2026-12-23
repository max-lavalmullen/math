import MathProofs.ThreeWiseSharp.OddTVWindow

namespace OddTVBranch
open scoped BigOperators
open Finset Set
open MathProofs.CorrelationGapAlmostIndependent
open MathProofs.CorrelationGapFinite (expect hit)
open EvenTVBalance
noncomputable section

def counts (m : ℕ) (l : ℝ) : Finset ℕ :=
  (Finset.range m).filter fun j=> l≤((m-j:ℕ):ℝ)*base m

def candidate (m j : ℕ) (l w : ℝ) :=
  levelScore m j w (high m j l w) (low m j l)

def BranchRule (m j : ℕ) (l w : ℝ) : Prop :=
  (j=0 ∧ w=right m l) ∨ (0<j ∧
    let f := indicator (base m) l (low m j l) (j-1) (m-j)
    (w=left m j l ∧ 0≤ f (left m j l)) ∨
    (w=right m l ∧ f (right m l)≤0) ∨
    (f w=0 ∧ ∀ t∈Icc (left m j l) (right m l), f t=0 → t=w))

theorem level_lower_strict_count (m : ℕ) (hm : m=2 ∨ 4≤m)
    (x : Fin (m+1)→ℝ) (hx : ∀ i,0≤x i ∧ x i≤1) (hs : (∑ i,x i)=1)
    (k : Fin (m+1)) (hk : ∀ i,x i≤x k) (l : ℝ) (hl : halfVariation (m+1) x=l) :
    ∃ j w u v, j∈counts m l ∧ Feasible m j l w u v ∧
      levelScore m j w u v≤oddScore m k x := by
  obtain ⟨j,u,v,F,lower⟩ := odd_level_lower m hm x hx hs k hk l hl
  by_cases H : j<m
  · exact ⟨j,x k,u,v,mem_filter.mpr ⟨mem_range.mpr H,(feasible_to_window m j l (x k) u v F).2⟩,F,lower⟩
  · have e : j=m := le_antisymm F.jle (le_of_not_gt H)
    subst j
    have hL := F.lowerMass
    simp only [Nat.sub_self,Nat.cast_zero,zero_mul] at hL
    have hl0 : l=0 := hL.symm
    have hmR : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
    have hM := mul_nonneg hmR.le (sub_nonneg.mpr F.ua)
    have eqW : x k=base m := by linarith only [F.wa,F.upperMass,hl0,hM]
    have eqU : u=base m := le_antisymm (eqW ▸ F.uw) F.ua
    have h0 : 0∈counts m l := mem_filter.mpr ⟨mem_range.mpr (by omega),
      by simpa only [hl0,Nat.sub_zero] using mul_nonneg (show (0:ℝ)≤m by positivity) (base_nonneg m)⟩
    refine ⟨0,base m,base m,base m,h0,?_,?_⟩
    · exact ⟨by omega,le_rfl,(base_lt_one m (by omega)).le,le_rfl,le_rfl,
        base_nonneg m,le_rfl,by simp [hl0],by simp [hl0]⟩
    · rw [eqW,eqU] at lower
      simpa [levelScore] using lower

theorem finite_branch_formula (m : ℕ) (hm : m=2 ∨ 4≤m) (l : ℝ) (hl : 0≤l)
    (hMax : l≤(m:ℝ)*base m) :
    ∃ W : ℕ→ℝ, (∀ j∈counts m l, W j∈Icc (left m j l) (right m l) ∧ BranchRule m j l (W j)) ∧
      ∃ j∈counts m l,
        (∀ i∈counts m l,candidate m j l (W j)≤candidate m i l (W i)) ∧
        (∀ x : Fin (m+1)→ℝ, (∀ i,0≤x i ∧ x i≤1) → (∑ i,x i)=1 →
          halfVariation (m+1) x=l → ∀ k, (∀ i,x i≤x k) →
          candidate m j l (W j)≤oddScore m k x) ∧
        ∃ x : Fin (m+1)→ℝ, (∀ i,0≤x i ∧ x i≤1) ∧ (∑ i,x i)=1 ∧
          halfVariation (m+1) x=l ∧ (∀ i,x i≤x 0) ∧ oddScore m 0 x=candidate m j l (W j) := by
  classical
  have C (j : ℕ) (hj : j∈counts m l) :
      ∃ w∈Icc (left m j l) (right m l),
        Feasible m j l w (high m j l w) (low m j l) ∧ BranchRule m j l w ∧
        ∀ t u v, Feasible m j l t u v → candidate m j l w≤levelScore m j t u v := by
    have ⟨h1,h2⟩ := mem_filter.mp hj
    exact branch_certificate m j (mem_range.mp h1) l hl h2
  let W (j : ℕ) : ℝ := if h:j∈counts m l then Classical.choose (C j h) else 0
  have hw (j : ℕ) (hj : j∈counts m l) :
      W j∈Icc (left m j l) (right m l) ∧
        Feasible m j l (W j) (high m j l (W j)) (low m j l) ∧ BranchRule m j l (W j) ∧
        ∀ t u v, Feasible m j l t u v → candidate m j l (W j)≤levelScore m j t u v := by
    simpa only [W,dif_pos hj] using Classical.choose_spec (C j hj)
  have h0 : 0∈counts m l := mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa using hMax⟩
  obtain ⟨j,hj,hmin⟩ := exists_min_image (counts m l) (fun j=>candidate m j l (W j)) ⟨0,h0⟩
  refine ⟨W,fun i hi=>⟨(hw i hi).1,(hw i hi).2.2.1⟩,j,hj,hmin,?_,?_⟩
  · intro x hx hs hv k hk
    obtain ⟨i,w,u,v,hi,F,J⟩:=level_lower_strict_count m hm x hx hs k hk l hv
    exact (hmin i hi).trans (((hw i hi).2.2.2 w u v F).trans J)
  · obtain ⟨x,hx,hs,hL,_,hM,hE⟩ := odd_level_attained m j l (W j) _ _ (hw j hj).2.1
    exact ⟨x,hx,hs,hL,hM,hE⟩

theorem exact_odd_union_profile (m : ℕ) (hm : 2≤m) (ho : Odd (m+1))
    (l : ℝ) (hl : 0≤l) (hMax : l≤(m:ℝ)*base m) :
    ∃ W : ℕ→ℝ, (∀ j∈counts m l, W j∈Icc (left m j l) (right m l) ∧ BranchRule m j l (W j)) ∧
      ∃ j∈counts m l,
        (∀ i∈counts m l,candidate m j l (W j)≤candidate m i l (W i)) ∧
        (∀ x : Fin (m+1)→ℝ, (∀ i,0≤x i ∧ x i≤1) → (∑ i,x i)=1 →
          halfVariation (m+1) x=l →
          ∃ q : Law (Fin (m+1)), IsAlmostIndependent x q ∧ candidate m j l (W j)≤expect q (hit univ)) ∧
        ∃ x : Fin (m+1)→ℝ, (∀ i,0≤x i ∧ x i≤1) ∧ (∑ i,x i)=1 ∧ halfVariation (m+1) x=l ∧
          (∃ q : Law (Fin (m+1)), IsAlmostIndependent x q ∧ expect q (hit univ)=candidate m j l (W j)) ∧
          ∀ q : Law (Fin (m+1)), IsAlmostIndependent x q → expect q (hit univ)≤candidate m j l (W j) := by
  have hm' : m=2 ∨ 4≤m := by
    obtain ⟨r,hr⟩ := ho
    omega
  obtain ⟨W,hw,j,hj,hmin,hlo,x,hx,hs,hL,hM,hE⟩ := finite_branch_formula m hm' l hl hMax
  refine ⟨W,hw,j,hj,hmin,?_,x,hx,hs,hL,?_⟩
  · intro y hy hyS hyL
    obtain ⟨k,_,hk⟩ := exists_max_image (univ : Finset (Fin (m+1))) y univ_nonempty
    have hk' : ∀ i,y i≤y k := fun i=>hk i (mem_univ i)
    obtain ⟨q,hq,hqE,_⟩ := odd_best_union_score m (by omega) ho y hy hyS.le k hk'
    exact ⟨q,hq,(hlo y hy hyS hyL k hk').trans_eq hqE.symm⟩
  · obtain ⟨q,hq,hqE,hqM⟩ := odd_best_union_score m (by omega) ho x hx hs.le 0 hM
    have E := hqE.trans hE
    exact ⟨⟨q,hq,E⟩,fun p hp=>(hqM p hp).trans_eq E⟩

#print axioms level_lower_strict_count
#print axioms finite_branch_formula
#print axioms exact_odd_union_profile
end
end OddTVBranch
