import MathProofs.OrderValueFourBernoulli.BernVertexAllRawGlobal
import MathProofs.OrderValueFourBernoulli.EqualFourWitness
import MathProofs.OrderValueFourBernoulli.EqualFourNoSureReduction
import MathProofs.OrderValueFourBernoulli.EqualFourMixtureCounterexample
import MathProofs.OrderValueFourBernoulli.EqualFourMixedLimitWitness
import MathProofs.OrderValueFourBernoulli.EqualFourBoundary
namespace FourBernoulliIntervals
open OrderValue Filter Topology
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem h4_eq4_swap23 (A B C D : ℝ→ℝ) : h4F A B C D=h4F A B D C := by
 unfold h4F
 rw [hF_eq4_swap23 B C D,hF_eq4_swap23 A C D]
 ring
theorem r4_eq4_swap23 (A B C D : ℝ→ℝ) : r4F A B C D=r4F A B D C := by unfold r4F; ring

def allBernH (a b c d : ℝ) : ℝ := h4F (eq4BernW a) (eq4BernW b) (eq4BernW c) (eq4BernW d)
def allBernR (a b c d : ℝ) : ℝ := r4F (eq4BernW a) (eq4BernW b) (eq4BernW c) (eq4BernW d)
def allBernClaim (a b c d : ℝ) : Prop :=
 eq4Rho (Real.sqrt 3)*allBernR a b c d≤allBernH a b c d ∧
 (0<a → 0<b → 0<c → 0<d → eq4Rho (Real.sqrt 3)*allBernR a b c d<allBernH a b c d)

theorem allBernClaim_swap01 (a b c d : ℝ) :
 allBernClaim a b c d ↔ allBernClaim b a c d := by
 unfold allBernClaim allBernH allBernR
 rw [h4_eq4_swap01 (eq4BernW a) (eq4BernW b) (eq4BernW c) (eq4BernW d),
     r4_eq4_swap01 (eq4BernW a) (eq4BernW b) (eq4BernW c) (eq4BernW d)]
 tauto

theorem allBernClaim_swap12 (a b c d : ℝ) :
 allBernClaim a b c d ↔ allBernClaim a c b d := by
 unfold allBernClaim allBernH allBernR
 rw [h4_eq4_swap12 (eq4BernW a) (eq4BernW b) (eq4BernW c) (eq4BernW d),
     r4_eq4_swap12 (eq4BernW a) (eq4BernW b) (eq4BernW c) (eq4BernW d)]
 tauto

theorem allBernClaim_swap23 (a b c d : ℝ) :
 allBernClaim a b c d ↔ allBernClaim a b d c := by
 unfold allBernClaim allBernH allBernR
 rw [h4_eq4_swap23 (eq4BernW a) (eq4BernW b) (eq4BernW c) (eq4BernW d),
     r4_eq4_swap23 (eq4BernW a) (eq4BernW b) (eq4BernW c) (eq4BernW d)]
 tauto

theorem allBern_sorted (a b c d : ℝ) (a0 : 0≤a) (a1 : a≤1)
 (b0 : 0≤b) (b1 : b≤1) (c0 : 0≤c) (c1 : c≤1) (d0 : 0≤d) (d1 : d≤1)
 (ab : a≤b) (bc : b≤c) (cd : c≤d) : allBernClaim a b c d := by
 have B (x : ℝ) (x0 : 0≤x) (x1 : x≤1) : Inside (⟨0,281474976710656⟩ : FourBernoulliIntervals.B) x := by
   constructor
   · convert x0 using 1 <;> norm_num [val,Q]
   · convert x1 using 1 <;> norm_num [val,Q]
 have z0 : 0≤1-d := by linarith
 have z1 : 1-d≤1 := by linarith
 have K := eq4_all_global_cover a c b (1-d) (B a a0 a1) (B c c0 c1) (B b b0 b1) (B (1-d) z0 z1)
   a0 z0 ab bc (by linarith)
 unfold eq4AllClaim eq4AllH eq4AllR at K
 rw [show 1-(1-d)=d by ring] at K
 rw [h4_eq4_swap12 (eq4BernW a) (eq4BernW c) (eq4BernW b) (eq4BernW d),
     r4_eq4_swap12 (eq4BernW a) (eq4BernW c) (eq4BernW b) (eq4BernW d)] at K
 exact ⟨K.1,fun ha _ _ _=>K.2.1 ha⟩

/-- The only equality point in the sorted closed stage cube. -/
theorem all_four_bernoulli_sorted_equality (a b c d : ℝ)
 (a0 : 0≤a) (a1 : a≤1) (b0 : 0≤b) (b1 : b≤1)
 (c0 : 0≤c) (c1 : c≤1) (d0 : 0≤d) (d1 : d≤1)
 (ab : a≤b) (bc : b≤c) (cd : c≤d)
 (E : eq4Rho (Real.sqrt 3)*allBernR a b c d=allBernH a b c d) :
 a=0 ∧ b=eq4Q (Real.sqrt 3) ∧ c=eq4P (Real.sqrt 3) ∧ d=1 := by
 have B (x : ℝ) (x0 : 0≤x) (x1 : x≤1) : Inside (⟨0,281474976710656⟩ : FourBernoulliIntervals.B) x := by
   constructor
   · convert x0 using 1 <;> norm_num [val,Q]
   · convert x1 using 1 <;> norm_num [val,Q]
 have z0 : 0≤1-d := by linarith
 have z1 : 1-d≤1 := by linarith
 have K := eq4_all_global_cover a c b (1-d) (B a a0 a1) (B c c0 c1) (B b b0 b1) (B (1-d) z0 z1)
   a0 z0 ab bc (by linarith)
 have F : eq4Rho (Real.sqrt 3)*eq4AllR a c b (1-d)=eq4AllH a c b (1-d) := by
   unfold eq4AllR eq4AllH
   rw [show 1-(1-d)=d by ring]
   rw [h4_eq4_swap12 (eq4BernW a) (eq4BernW c) (eq4BernW b) (eq4BernW d),
       r4_eq4_swap12 (eq4BernW a) (eq4BernW c) (eq4BernW b) (eq4BernW d)]
   exact E
 obtain ⟨A,Z,C,B'⟩ := K.2.2 F
 exact ⟨A,B',C,by linarith only [Z]⟩

theorem all_four_bernoulli_sorted_equality_iff (a b c d : ℝ)
 (a0 : 0≤a) (a1 : a≤1) (b0 : 0≤b) (b1 : b≤1)
 (c0 : 0≤c) (c1 : c≤1) (d0 : 0≤d) (d1 : d≤1)
 (ab : a≤b) (bc : b≤c) (cd : c≤d) :
 (eq4Rho (Real.sqrt 3)*allBernR a b c d=allBernH a b c d) ↔
 a=0 ∧ b=eq4Q (Real.sqrt 3) ∧ c=eq4P (Real.sqrt 3) ∧ d=1 := by
 constructor
 · exact all_four_bernoulli_sorted_equality a b c d a0 a1 b0 b1 c0 c1 d0 d1 ab bc cd
 · rintro ⟨rfl,rfl,rfl,rfl⟩
   exact eq4_sorted_boundary_equality

theorem allBern_claim (a b c d : ℝ) (a0 : 0≤a) (a1 : a≤1)
 (b0 : 0≤b) (b1 : b≤1) (c0 : 0≤c) (c1 : c≤1) (d0 : 0≤d) (d1 : d≤1) :
 allBernClaim a b c d := by
 rcases le_total b a with cmp0_0l|cmp0_0r
 · rcases le_total c b with cmp1_0l|cmp1_0r
   · rcases le_total d c with cmp2_0l|cmp2_0r
     · exact ((allBernClaim_swap23 a b c d).2 ((allBernClaim_swap12 a b d c).2 ((allBernClaim_swap01 a d b c).2 ((allBernClaim_swap23 d a b c).2 ((allBernClaim_swap12 d a c b).2 ((allBernClaim_swap23 d c a b).2 (allBern_sorted d c b a d0 d1 c0 c1 b0 b1 a0 a1 (by linarith) (by linarith) (by linarith))))))))
     · rcases le_total d b with cmp2_1l|cmp2_1r
       · exact ((allBernClaim_swap12 a b c d).2 ((allBernClaim_swap01 a c b d).2 ((allBernClaim_swap23 c a b d).2 ((allBernClaim_swap12 c a d b).2 ((allBernClaim_swap23 c d a b).2 (allBern_sorted c d b a c0 c1 d0 d1 b0 b1 a0 a1 (by linarith) (by linarith) (by linarith)))))))
       · rcases le_total d a with cmp2_2l|cmp2_2r
         · exact ((allBernClaim_swap12 a b c d).2 ((allBernClaim_swap01 a c b d).2 ((allBernClaim_swap12 c a b d).2 ((allBernClaim_swap23 c b a d).2 (allBern_sorted c b d a c0 c1 b0 b1 d0 d1 a0 a1 (by linarith) (by linarith) (by linarith))))))
         · exact ((allBernClaim_swap12 a b c d).2 ((allBernClaim_swap01 a c b d).2 ((allBernClaim_swap12 c a b d).2 (allBern_sorted c b a d c0 c1 b0 b1 a0 a1 d0 d1 (by linarith) (by linarith) (by linarith)))))
   · rcases le_total c a with cmp1_1l|cmp1_1r
     · rcases le_total d b with cmp2_0l|cmp2_0r
       · exact ((allBernClaim_swap23 a b c d).2 ((allBernClaim_swap12 a b d c).2 ((allBernClaim_swap01 a d b c).2 ((allBernClaim_swap12 d a b c).2 ((allBernClaim_swap23 d b a c).2 (allBern_sorted d b c a d0 d1 b0 b1 c0 c1 a0 a1 (by linarith) (by linarith) (by linarith)))))))
       · rcases le_total d c with cmp2_1l|cmp2_1r
         · exact ((allBernClaim_swap01 a b c d).2 ((allBernClaim_swap23 b a c d).2 ((allBernClaim_swap12 b a d c).2 ((allBernClaim_swap23 b d a c).2 (allBern_sorted b d c a b0 b1 d0 d1 c0 c1 a0 a1 (by linarith) (by linarith) (by linarith))))))
         · rcases le_total d a with cmp2_2l|cmp2_2r
           · exact ((allBernClaim_swap01 a b c d).2 ((allBernClaim_swap12 b a c d).2 ((allBernClaim_swap23 b c a d).2 (allBern_sorted b c d a b0 b1 c0 c1 d0 d1 a0 a1 (by linarith) (by linarith) (by linarith)))))
           · exact ((allBernClaim_swap01 a b c d).2 ((allBernClaim_swap12 b a c d).2 (allBern_sorted b c a d b0 b1 c0 c1 a0 a1 d0 d1 (by linarith) (by linarith) (by linarith))))
     · rcases le_total d b with cmp2_0l|cmp2_0r
       · exact ((allBernClaim_swap23 a b c d).2 ((allBernClaim_swap12 a b d c).2 ((allBernClaim_swap01 a d b c).2 ((allBernClaim_swap12 d a b c).2 (allBern_sorted d b a c d0 d1 b0 b1 a0 a1 c0 c1 (by linarith) (by linarith) (by linarith))))))
       · rcases le_total d a with cmp2_1l|cmp2_1r
         · exact ((allBernClaim_swap01 a b c d).2 ((allBernClaim_swap23 b a c d).2 ((allBernClaim_swap12 b a d c).2 (allBern_sorted b d a c b0 b1 d0 d1 a0 a1 c0 c1 (by linarith) (by linarith) (by linarith)))))
         · rcases le_total d c with cmp2_2l|cmp2_2r
           · exact ((allBernClaim_swap01 a b c d).2 ((allBernClaim_swap23 b a c d).2 (allBern_sorted b a d c b0 b1 a0 a1 d0 d1 c0 c1 (by linarith) (by linarith) (by linarith))))
           · exact ((allBernClaim_swap01 a b c d).2 (allBern_sorted b a c d b0 b1 a0 a1 c0 c1 d0 d1 (by linarith) (by linarith) (by linarith)))
 · rcases le_total c a with cmp1_0l|cmp1_0r
   · rcases le_total d c with cmp2_0l|cmp2_0r
     · exact ((allBernClaim_swap23 a b c d).2 ((allBernClaim_swap12 a b d c).2 ((allBernClaim_swap01 a d b c).2 ((allBernClaim_swap23 d a b c).2 ((allBernClaim_swap12 d a c b).2 (allBern_sorted d c a b d0 d1 c0 c1 a0 a1 b0 b1 (by linarith) (by linarith) (by linarith)))))))
     · rcases le_total d a with cmp2_1l|cmp2_1r
       · exact ((allBernClaim_swap12 a b c d).2 ((allBernClaim_swap01 a c b d).2 ((allBernClaim_swap23 c a b d).2 ((allBernClaim_swap12 c a d b).2 (allBern_sorted c d a b c0 c1 d0 d1 a0 a1 b0 b1 (by linarith) (by linarith) (by linarith))))))
       · rcases le_total d b with cmp2_2l|cmp2_2r
         · exact ((allBernClaim_swap12 a b c d).2 ((allBernClaim_swap01 a c b d).2 ((allBernClaim_swap23 c a b d).2 (allBern_sorted c a d b c0 c1 a0 a1 d0 d1 b0 b1 (by linarith) (by linarith) (by linarith)))))
         · exact ((allBernClaim_swap12 a b c d).2 ((allBernClaim_swap01 a c b d).2 (allBern_sorted c a b d c0 c1 a0 a1 b0 b1 d0 d1 (by linarith) (by linarith) (by linarith))))
   · rcases le_total c b with cmp1_1l|cmp1_1r
     · rcases le_total d a with cmp2_0l|cmp2_0r
       · exact ((allBernClaim_swap23 a b c d).2 ((allBernClaim_swap12 a b d c).2 ((allBernClaim_swap01 a d b c).2 ((allBernClaim_swap23 d a b c).2 (allBern_sorted d a c b d0 d1 a0 a1 c0 c1 b0 b1 (by linarith) (by linarith) (by linarith))))))
       · rcases le_total d c with cmp2_1l|cmp2_1r
         · exact ((allBernClaim_swap23 a b c d).2 ((allBernClaim_swap12 a b d c).2 ((allBernClaim_swap23 a d b c).2 (allBern_sorted a d c b a0 a1 d0 d1 c0 c1 b0 b1 (by linarith) (by linarith) (by linarith)))))
         · rcases le_total d b with cmp2_2l|cmp2_2r
           · exact ((allBernClaim_swap12 a b c d).2 ((allBernClaim_swap23 a c b d).2 (allBern_sorted a c d b a0 a1 c0 c1 d0 d1 b0 b1 (by linarith) (by linarith) (by linarith))))
           · exact ((allBernClaim_swap12 a b c d).2 (allBern_sorted a c b d a0 a1 c0 c1 b0 b1 d0 d1 (by linarith) (by linarith) (by linarith)))
     · rcases le_total d a with cmp2_0l|cmp2_0r
       · exact ((allBernClaim_swap23 a b c d).2 ((allBernClaim_swap12 a b d c).2 ((allBernClaim_swap01 a d b c).2 (allBern_sorted d a b c d0 d1 a0 a1 b0 b1 c0 c1 (by linarith) (by linarith) (by linarith)))))
       · rcases le_total d b with cmp2_1l|cmp2_1r
         · exact ((allBernClaim_swap23 a b c d).2 ((allBernClaim_swap12 a b d c).2 (allBern_sorted a d b c a0 a1 d0 d1 b0 b1 c0 c1 (by linarith) (by linarith) (by linarith))))
         · rcases le_total d c with cmp2_2l|cmp2_2r
           · exact ((allBernClaim_swap23 a b c d).2 (allBern_sorted a b d c a0 a1 b0 b1 d0 d1 c0 c1 (by linarith) (by linarith) (by linarith)))
           · exact (allBern_sorted a b c d a0 a1 b0 b1 c0 c1 d0 d1 (by linarith) (by linarith) (by linarith))

theorem allBernR_pos (a b c d : ℝ) : 0<allBernR a b c d := by
 have H := eq4AllR_pos a b c (1-d)
 unfold eq4AllR at H
 rw [show 1-(1-d)=d by ring] at H
 exact H

theorem all_four_bernoulli_stage_bound (a b c d : ℝ)
 (a0 : 0≤a) (a1 : a≤1) (b0 : 0≤b) (b1 : b≤1)
 (c0 : 0≤c) (c1 : c≤1) (d0 : 0≤d) (d1 : d≤1) :
 eq4Rho (Real.sqrt 3)≤allBernH a b c d/allBernR a b c d :=
 (le_div_iff₀ (allBernR_pos _ _ _ _)).2 (allBern_claim a b c d a0 a1 b0 b1 c0 c1 d0 d1).1

theorem all_four_bernoulli_stage_strict (a b c d : ℝ)
 (a0 : 0<a) (a1 : a≤1) (b0 : 0<b) (b1 : b≤1)
 (c0 : 0<c) (c1 : c≤1) (d0 : 0<d) (d1 : d≤1) :
 eq4Rho (Real.sqrt 3)<allBernH a b c d/allBernR a b c d :=
 (lt_div_iff₀ (allBernR_pos _ _ _ _)).2
 ((allBern_claim a b c d a0.le a1 b0.le b1 c0.le c1 d0.le d1).2 a0 b0 c0 d0)

theorem all_four_finite_payoffs (a b c d : ℝ)
 (a0 : 0<a) (a1 : a≤1) (b0 : 0<b) (b1 : b≤1)
 (c0 : 0<c) (c1 : c≤1) (d0 : 0<d) (d1 : d≤1) :
 h4F (stop (rare 1 a (by norm_num) a0 a1)) (stop (rare 1 b (by norm_num) b0 b1))
     (stop (rare 1 c (by norm_num) c0 c1)) (stop (rare 1 d (by norm_num) d0 d1))=allBernH a b c d ∧
 r4F (stop (rare 1 a (by norm_num) a0 a1)) (stop (rare 1 b (by norm_num) b0 b1))
     (stop (rare 1 c (by norm_num) c0 c1)) (stop (rare 1 d (by norm_num) d0 d1))=allBernR a b c d := by
 unfold allBernH allBernR
 apply four_panel_matches
 · exact eq4_rare_stop a 0 a0 a1 le_rfl
 · exact eq4_rare_stop b 0 b0 b1 le_rfl
 · exact eq4_rare_stop c 0 c0 c1 le_rfl
 · exact eq4_rare_stop d 0 d0 d1 le_rfl
 · intro j; exact eq4_rare_stop a _ a0 a1 (fourPanel_nonneg _ _ _ (eq4BernW_nonneg b) (eq4BernW_nonneg c) (eq4BernW_nonneg d) j)
 · intro j; exact eq4_rare_stop b _ b0 b1 (fourPanel_nonneg _ _ _ (eq4BernW_nonneg a) (eq4BernW_nonneg c) (eq4BernW_nonneg d) j)
 · intro j; exact eq4_rare_stop c _ c0 c1 (fourPanel_nonneg _ _ _ (eq4BernW_nonneg a) (eq4BernW_nonneg b) (eq4BernW_nonneg d) j)
 · intro j; exact eq4_rare_stop d _ d0 d1 (fourPanel_nonneg _ _ _ (eq4BernW_nonneg a) (eq4BernW_nonneg b) (eq4BernW_nonneg c) j)

theorem all_four_bernoulli_finite_strict (a b c d : ℝ)
 (a0 : 0<a) (a1 : a≤1) (b0 : 0<b) (b1 : b≤1)
 (c0 : 0<c) (c1 : c≤1) (d0 : 0<d) (d1 : d≤1) :
 eq4Rho (Real.sqrt 3)<
 h4F (stop (rare 1 a (by norm_num) a0 a1)) (stop (rare 1 b (by norm_num) b0 b1))
     (stop (rare 1 c (by norm_num) c0 c1)) (stop (rare 1 d (by norm_num) d0 d1))/
 r4F (stop (rare 1 a (by norm_num) a0 a1)) (stop (rare 1 b (by norm_num) b0 b1))
     (stop (rare 1 c (by norm_num) c0 c1)) (stop (rare 1 d (by norm_num) d0 d1)) := by
 obtain ⟨H,R⟩ := all_four_finite_payoffs a b c d a0 a1 b0 b1 c0 c1 d0 d1
 rw [H,R]
 exact all_four_bernoulli_stage_strict a b c d a0 a1 b0 b1 c0 c1 d0 d1

def allFourBernoulliRatios : Set ℝ :=
 {x | ∃ a b c d : ℝ, a∈Set.Ioc 0 1 ∧ b∈Set.Ioc 0 1 ∧ c∈Set.Ioc 0 1 ∧ d∈Set.Ioc 0 1 ∧
 x=allBernH a b c d/allBernR a b c d}

theorem all_four_bernoulli_sharp :
 IsGLB allFourBernoulliRatios (eq4Rho (Real.sqrt 3)) := by
 refine ⟨?_,?_⟩
 · intro x hx
   obtain ⟨a,b,c,d,ha,hb,hc,hd,rfl⟩ := hx
   exact (all_four_bernoulli_stage_strict a b c d ha.1 ha.2 hb.1 hb.2 hc.1 hc.2 hd.1 hd.2).le
 · intro c hc
   have D : eq4BernW 1=eq4D := by funext t; simp [eq4BernW,eq4D,max_comm]
   apply ge_of_tendsto (show Tendsto (fun i => h4F (stop (eq4LawE i)) (stop eq4LawP) (stop eq4LawQ) (stop counterZ)/
      r4F (stop (eq4LawE i)) (stop eq4LawP) (stop eq4LawQ) (stop counterZ)) atTop (𝓝 (eq4Rho (Real.sqrt 3))) from eq4_witness_limit)
   exact Eventually.of_forall (fun i => hc (by
     refine ⟨eq4E i,eq4P (Real.sqrt 3),eq4Q (Real.sqrt 3),1,
       ⟨eq4E_pos i,eq4E_le i⟩,eq4_candidate_p_bounds,eq4_candidate_q_bounds,⟨by norm_num,le_rfl⟩,?_⟩
     obtain ⟨H,R⟩ := eq4_finite_payoffs _ _ _ (eq4E_pos i) (eq4E_le i)
       eq4_candidate_p_bounds.1 eq4_candidate_p_bounds.2 eq4_candidate_q_bounds.1 eq4_candidate_q_bounds.2
     unfold eq4LawE eq4LawP eq4LawQ allBernH allBernR
     rw [H,R,D]))

theorem all_four_bernoulli_not_attained : eq4Rho (Real.sqrt 3) ∉ allFourBernoulliRatios := by
 intro h
 obtain ⟨a,b,c,d,ha,hb,hc,hd,h⟩ := h
 exact (ne_of_lt (all_four_bernoulli_stage_strict a b c d ha.1 ha.2 hb.1 hb.2 hc.1 hc.2 hd.1 hd.2)) h

#print axioms all_four_bernoulli_sorted_equality
#print axioms all_four_bernoulli_sorted_equality_iff
#print axioms allBern_claim
#print axioms all_four_bernoulli_stage_bound
#print axioms all_four_bernoulli_stage_strict
#print axioms all_four_finite_payoffs
#print axioms all_four_bernoulli_finite_strict
#print axioms all_four_bernoulli_sharp
#print axioms all_four_bernoulli_not_attained
end
end FourBernoulliIntervals
