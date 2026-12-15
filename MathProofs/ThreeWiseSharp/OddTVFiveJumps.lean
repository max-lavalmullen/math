import MathProofs.ThreeWiseSharp.OddTVFiveExact

namespace OddTVFive
open Filter Set
open scoped Topology
noncomputable section

theorem rootArg3_at_end : rootArg3 (2/5)=0 := by
  obtain ⟨h,H,_⟩ := rootArg3_spec (2/5) (by norm_num) le_rfl
  have E : q3 (2/5) 0=0 := by norm_num [q3]
  have M := q3_mono (2/5) (by norm_num)
  rcases eq_or_lt_of_le h.1 with K|K
  · exact K.symm
  · have T := M (show (0:ℝ)∈Set.Ici 0 from (show (0:ℝ)≤0 from le_rfl)) h.1 K
    rw [E,H] at T
    exact (lt_irrefl _ T).elim

theorem five_values_at_feasibility_boundaries (a b : ℝ)
    (ha : a∈Ioo (21/1000:ℝ) (22/1000)) (hb : b∈Ioo (51/500:ℝ) (13/125)) :
    fivePhase a b (2/5)=19/27 ∧ fivePhase a b (3/5)=3/4 := by
  have ha2 : ¬(2/5:ℝ)≤a := by linarith only [ha.2]
  have hb2 : ¬(2/5:ℝ)≤b := by linarith only [hb.2]
  have ha3 : ¬(3/5:ℝ)≤a := by linarith only [ha.2]
  have hb3 : ¬(3/5:ℝ)≤b := by linarith only [hb.2]
  constructor
  · rw [fivePhase,if_neg ha2,if_neg hb2,if_pos le_rfl,rootArg3_at_end]
    norm_num [v31]
  · rw [fivePhase,if_neg ha3,if_neg hb3,if_neg (by norm_num : ¬(3/5:ℝ)≤2/5),if_pos le_rfl]
    norm_num [val2,arg2,root2,denom2,lo2,w2,u2,OddTVBranch.levelScore]

theorem five_right_limits (a b : ℝ)
    (ha : a∈Ioo (21/1000:ℝ) (22/1000)) (hb : b∈Ioo (51/500:ℝ) (13/125)) :
    Tendsto (fivePhase a b) (𝓝[>] (2/5:ℝ)) (𝓝 (26213651/37057500:ℝ)) ∧
    Tendsto (fivePhase a b) (𝓝[>] (3/5:ℝ)) (𝓝 (8371/10000:ℝ)) := by
  constructor
  · let f := fun l : ℝ=>val2 l (root2 l)
    have h1 : ContinuousAt f (2/5:ℝ) := by
      unfold f val2 root2 denom2 lo2 w2 u2 OddTVBranch.levelScore
      fun_prop (disch := norm_num)
    have hh : f (2/5:ℝ)=26213651/37057500 := by norm_num
      [f,val2,root2,denom2,lo2,w2,u2,OddTVBranch.levelScore]
    have HT := h1.continuousWithinAt (s:=Ioi (2/5:ℝ))
    change Tendsto f (𝓝[>] (2/5:ℝ)) (𝓝 (f (2/5))) at HT
    rw [hh] at HT
    apply HT.congr'
    have Ht : ∀ᶠ t in 𝓝[>] (2/5:ℝ), t<3/5 :=
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by norm_num : (2/5:ℝ)<3/5))
    filter_upwards [Ht,(self_mem_nhdsWithin : Ioi (2/5:ℝ)∈𝓝[>] (2/5:ℝ))] with l hu hL
    have hl : (2/5:ℝ)<l := hL
    have N₁ : ¬l≤a := by linarith only [ha.2,hl]
    have N₂ : ¬l≤b := by linarith only [hb.2,hl]
    rw [fivePhase,if_neg N₁,if_neg N₂,if_neg (not_le.mpr hl),if_pos hu.le,after_clip l (by linarith) hu.le]
  · have h1 : Continuous val1 := by
      unfold val1 OddTVBranch.candidate OddTVBranch.levelScore OddTVBranch.right
        OddTVBranch.high OddTVBranch.low OddTVBranch.base
      simp only [ite_true]
      fun_prop
    have HT := h1.continuousAt (x:= (3/5:ℝ)) |>.continuousWithinAt (s:=Ioi (3/5:ℝ))
    have hh : val1 (3/5:ℝ)=8371/10000 := by
      norm_num [val1,OddTVBranch.candidate,OddTVBranch.levelScore,OddTVBranch.right,
        OddTVBranch.high,OddTVBranch.low,OddTVBranch.base]
    change Tendsto val1 (𝓝[>] (3/5:ℝ)) (𝓝 (val1 (3/5))) at HT
    rw [hh] at HT
    apply HT.congr'
    filter_upwards [(self_mem_nhdsWithin : Ioi (3/5:ℝ)∈𝓝[>] (3/5:ℝ))] with l hL
    have hl : (3/5:ℝ)<l := hL
    have N₁ : ¬l≤a := by linarith only [ha.2,hl]
    have N₂ : ¬l≤b := by linarith only [hb.2,hl]
    rw [fivePhase,if_neg N₁,if_neg N₂,if_neg (by linarith only [hl] : ¬l≤2/5),if_neg (not_le.mpr hl)]

theorem five_algebraic_ties :
    ∃ a∈Ioo (21/1000:ℝ) (22/1000), ∃ b∈Ioo (51/500:ℝ) (13/125),
      p12 a=0 ∧ poly23 b=0 ∧
      val1 a=val2 a (arg2 a) ∧ val2 b (arg2 b)=v31 3 b (rootArg3 b) := by
  obtain ⟨a,ha,hqa,H₁,H₂⟩ := one_two_phase
  obtain ⟨b,hb,hqb,H₃,H₄⟩ := two_three_phase
  refine ⟨a,ha,b,hb,hqa,hqb,?_,?_⟩
  · exact le_antisymm (H₁ a (by linarith only [ha.1]) le_rfl)
      (H₂ a le_rfl (by linarith only [ha.2]))
  · exact le_antisymm (H₃ b (by linarith only [hb.1]) le_rfl)
      (H₄ b le_rfl (by linarith only [hb.2]))

#print axioms five_algebraic_ties
#print axioms five_values_at_feasibility_boundaries
#print axioms five_right_limits
end
end OddTVFive
