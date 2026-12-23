import MathProofs.OrderValueFourBernoulli.VertexInterval
import MathProofs.OrderValueFourBernoulli.EqualFourLocalAlgebra
import MathProofs.OrderValueFourBernoulli.EqualFourWitness
import MathProofs.OrderValueFourBernoulli.EqualFourFullLocalBound
namespace FourBernoulliIntervals
open OrderValue
noncomputable section
def rhoHi : ℝ := (1067362599210 : ℝ)/1099511627776
theorem hF_eq4_swap12 (F G J : ℝ→ℝ) : hF F G J=hF G F J := by
  unfold hF
  rw [avgF_swap J F,avgF_swap J G,avgF_swap G F]
  ring

theorem hF_eq4_cycle (F G J : ℝ→ℝ) : hF F G J=hF G J F := by unfold hF; ring

theorem hF_eq4_swap23 (F G J : ℝ→ℝ) : hF F G J=hF F J G := by
  calc
    _ = hF G J F := hF_eq4_cycle _ _ _
    _ = hF J G F := hF_eq4_swap12 _ _ _
    _ = hF F J G := (hF_eq4_cycle _ _ _).symm

def eq4FullGlobalH (e p q : ℝ) : ℝ := h4F (eq4BernW e) (eq4BernW p) (eq4BernW q) eq4D
def eq4FullGlobalR (e p q : ℝ) : ℝ := r4F (eq4BernW e) (eq4BernW p) (eq4BernW q) eq4D

structure Eq4FullBox where
 (e p q : B)

theorem h4_eq4_swap01 (A B C D : ℝ→ℝ) : h4F A B C D=h4F B A C D := by
  unfold h4F
  rw [hF_eq4_swap12 A B D,hF_eq4_swap12 A B C]
  ring

theorem h4_eq4_swap12 (A B C D : ℝ→ℝ) : h4F A B C D=h4F A C B D := by
  unfold h4F
  rw [hF_eq4_swap12 B C D,hF_eq4_swap23 A B C]
  ring

theorem r4_eq4_swap01 (A B C D : ℝ→ℝ) : r4F A B C D=r4F B A C D := by unfold r4F; ring
theorem r4_eq4_swap12 (A B C D : ℝ→ℝ) : r4F A B C D=r4F A C B D := by unfold r4F; ring

def eq4FullClaim (e p q : ℝ) : Prop :=
  eq4Rho (Real.sqrt 3)*eq4FullGlobalR e p q≤eq4FullGlobalH e p q ∧
  (0<e → 0<p → 0<q → eq4Rho (Real.sqrt 3)*eq4FullGlobalR e p q<eq4FullGlobalH e p q)

theorem eq4_full_claim_swap01 (e p q : ℝ) : eq4FullClaim e p q ↔ eq4FullClaim p e q := by
  unfold eq4FullClaim eq4FullGlobalH eq4FullGlobalR
  rw [h4_eq4_swap01 (eq4BernW e) (eq4BernW p) (eq4BernW q) eq4D,
      r4_eq4_swap01 (eq4BernW e) (eq4BernW p) (eq4BernW q) eq4D]
  tauto

theorem eq4_full_claim_swap12 (e p q : ℝ) : eq4FullClaim e p q ↔ eq4FullClaim e q p := by
  unfold eq4FullClaim eq4FullGlobalH eq4FullGlobalR
  rw [h4_eq4_swap12 (eq4BernW e) (eq4BernW p) (eq4BernW q) eq4D,
      r4_eq4_swap12 (eq4BernW e) (eq4BernW p) (eq4BernW q) eq4D]
  tauto

def eq4FullCover (C : Eq4FullBox) : Prop := ∀ e p q : ℝ,
  Inside C.e e → Inside C.p p → Inside C.q q → 0≤e → e≤q → q≤p → eq4FullClaim e p q

def FullEL (C : Eq4FullBox) : Eq4FullBox := ⟨⟨C.e.lo,(C.e.lo+C.e.hi)/2⟩,C.p,C.q⟩
def FullER (C : Eq4FullBox) : Eq4FullBox := ⟨⟨(C.e.lo+C.e.hi)/2,C.e.hi⟩,C.p,C.q⟩
def FullPL (C : Eq4FullBox) : Eq4FullBox := ⟨C.e,⟨C.p.lo,(C.p.lo+C.p.hi)/2⟩,C.q⟩
def FullPR (C : Eq4FullBox) : Eq4FullBox := ⟨C.e,⟨(C.p.lo+C.p.hi)/2,C.p.hi⟩,C.q⟩
def FullQL (C : Eq4FullBox) : Eq4FullBox := ⟨C.e,C.p,⟨C.q.lo,(C.q.lo+C.q.hi)/2⟩⟩
def FullQR (C : Eq4FullBox) : Eq4FullBox := ⟨C.e,C.p,⟨(C.q.lo+C.q.hi)/2,C.q.hi⟩⟩

theorem eq4_full_joinE {C : Eq4FullBox} (L : eq4FullCover (FullEL C)) (R : eq4FullCover (FullER C)) : eq4FullCover C := by
  intro e p q he hp hq hn heq hqp
  rcases le_total e (val ((C.e.lo+C.e.hi)/2)) with le|ge
  · exact L _ _ _ ⟨he.1,le⟩ hp hq hn heq hqp
  · exact R _ _ _ ⟨ge,he.2⟩ hp hq hn heq hqp
theorem eq4_full_joinP {C : Eq4FullBox} (L : eq4FullCover (FullPL C)) (R : eq4FullCover (FullPR C)) : eq4FullCover C := by
  intro e p q he hp hq hn heq hqp
  rcases le_total p (val ((C.p.lo+C.p.hi)/2)) with le|ge
  · exact L _ _ _ he ⟨hp.1,le⟩ hq hn heq hqp
  · exact R _ _ _ he ⟨ge,hp.2⟩ hq hn heq hqp
theorem eq4_full_joinQ {C : Eq4FullBox} (L : eq4FullCover (FullQL C)) (R : eq4FullCover (FullQR C)) : eq4FullCover C := by
  intro e p q he hp hq hn heq hqp
  rcases le_total q (val ((C.q.lo+C.q.hi)/2)) with le|ge
  · exact L _ _ _ he hp ⟨hq.1,le⟩ hn heq hqp
  · exact R _ _ _ he hp ⟨ge,hq.2⟩ hn heq hqp

theorem eq4_full_cover_sym {C : Eq4FullBox} (h : C.p.hi < C.q.lo ∨ C.q.hi < C.e.lo) : eq4FullCover C := by
  intro e p q he hp hq hn heq hqp
  exfalso
  rcases h with hpq|hqe
  · have E : val C.p.hi<val C.q.lo := by
      unfold val; exact (div_lt_div_iff_of_pos_right qpos).mpr (by exact_mod_cast hpq)
    exact not_lt_of_ge ((hq.1.trans hqp).trans hp.2) E
  · have E : val C.q.hi<val C.e.lo := by
      unfold val; exact (div_lt_div_iff_of_pos_right qpos).mpr (by exact_mod_cast hqe)
    exact not_lt_of_ge ((he.1.trans heq).trans hq.2) E

theorem eq4_full_cover_patch {C : Eq4FullBox}
    (ue : C.e.hi ≤ 8796093022208)
    (lp : 233096465088512 ≤ C.p.lo) (up : C.p.hi ≤ 241892558110720)
    (lq : 171523813933056 ≤ C.q.lo) (uq : C.q.hi ≤ 184717953466368) : eq4FullCover C := by
  intro e p q he hp hq he0 _ _
  have E1 : e≤(1:ℝ)/32 := calc
    _ ≤ val C.e.hi := he.2
    _ ≤ val 8796093022208 := val_mon ue
    _ = _ := by norm_num [val,Q]
  have P0 : (53:ℝ)/64 ≤ p := calc
    _ = val 233096465088512 := by norm_num [val,Q]
    _ ≤ val C.p.lo := val_mon lp
    _ ≤ p := hp.1
  have P1 : p ≤ (55:ℝ)/64 := calc
    _ ≤ val C.p.hi := hp.2
    _ ≤ val 241892558110720 := val_mon up
    _ = _ := by norm_num [val,Q]
  have Q0 : (39:ℝ)/64 ≤ q := calc
    _ = val 171523813933056 := by norm_num [val,Q]
    _ ≤ val C.q.lo := val_mon lq
    _ ≤ q := hq.1
  have Q1 : q ≤ (42:ℝ)/64 := calc
    _ ≤ val C.q.hi := hq.2
    _ ≤ val 184717953466368 := val_mon uq
    _ = _ := by norm_num [val,Q]
  have H := eq4_full_patch_bound e p q he0 E1 P0 P1 Q0 Q1
  change eq4Rho (Real.sqrt 3)*eq4FullGlobalR e p q+e/240≤eq4FullGlobalH e p q at H
  constructor
  · linarith only [H,he0]
  · intro he _ _
    linarith only [H,he]


#print axioms eq4_full_cover_patch
end
end FourBernoulliIntervals
