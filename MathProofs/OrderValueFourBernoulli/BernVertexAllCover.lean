import MathProofs.OrderValueFourBernoulli.BernVertexChecker
import MathProofs.OrderValueFourBernoulli.EqualFourAllLocalFormulas
import MathProofs.OrderValueFourBernoulli.EqualFourLocalEquality
namespace FourBernoulliIntervals
open OrderValue
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

structure Eq4AllBox where
 (e p q z : B)

def eq4AllClaim (e p q z : ℝ) : Prop :=
 eq4Rho (Real.sqrt 3)*eq4AllR e p q z≤eq4AllH e p q z ∧
 (0<e → eq4Rho (Real.sqrt 3)*eq4AllR e p q z<eq4AllH e p q z) ∧
 (eq4Rho (Real.sqrt 3)*eq4AllR e p q z=eq4AllH e p q z →
  e=0 ∧ z=0 ∧ p=eq4P (Real.sqrt 3) ∧ q=eq4Q (Real.sqrt 3))
def eq4AllCover (C : Eq4AllBox) : Prop := ∀ e p q z : ℝ,
 Inside C.e e → Inside C.p p → Inside C.q q → Inside C.z z →
 0≤e → 0≤z → e≤q → q≤p → p≤1-z → eq4AllClaim e p q z
def AllEL (C : Eq4AllBox) : Eq4AllBox := ⟨⟨C.e.lo,(C.e.lo+C.e.hi)/2⟩,C.p,C.q,C.z⟩
def AllER (C : Eq4AllBox) : Eq4AllBox := ⟨⟨(C.e.lo+C.e.hi)/2,C.e.hi⟩,C.p,C.q,C.z⟩

theorem eq4_all_joinE {C : Eq4AllBox} (L : eq4AllCover (AllEL C)) (R : eq4AllCover (AllER C)) : eq4AllCover C := by
 intro e p q z he hp hq hz hn hzn heq hqp hpr
 rcases le_total e (val ((C.e.lo+C.e.hi)/2)) with le|ge
 · exact L _ _ _ _ ⟨he.1,le⟩ hp hq hz hn hzn heq hqp hpr
 · exact R _ _ _ _ ⟨ge,he.2⟩ hp hq hz hn hzn heq hqp hpr
def AllPL (C : Eq4AllBox) : Eq4AllBox := ⟨C.e,⟨C.p.lo,(C.p.lo+C.p.hi)/2⟩,C.q,C.z⟩
def AllPR (C : Eq4AllBox) : Eq4AllBox := ⟨C.e,⟨(C.p.lo+C.p.hi)/2,C.p.hi⟩,C.q,C.z⟩

theorem eq4_all_joinP {C : Eq4AllBox} (L : eq4AllCover (AllPL C)) (R : eq4AllCover (AllPR C)) : eq4AllCover C := by
 intro e p q z he hp hq hz hn hzn heq hqp hpr
 rcases le_total p (val ((C.p.lo+C.p.hi)/2)) with le|ge
 · exact L _ _ _ _ he ⟨hp.1,le⟩ hq hz hn hzn heq hqp hpr
 · exact R _ _ _ _ he ⟨ge,hp.2⟩ hq hz hn hzn heq hqp hpr
def AllQL (C : Eq4AllBox) : Eq4AllBox := ⟨C.e,C.p,⟨C.q.lo,(C.q.lo+C.q.hi)/2⟩,C.z⟩
def AllQR (C : Eq4AllBox) : Eq4AllBox := ⟨C.e,C.p,⟨(C.q.lo+C.q.hi)/2,C.q.hi⟩,C.z⟩

theorem eq4_all_joinQ {C : Eq4AllBox} (L : eq4AllCover (AllQL C)) (R : eq4AllCover (AllQR C)) : eq4AllCover C := by
 intro e p q z he hp hq hz hn hzn heq hqp hpr
 rcases le_total q (val ((C.q.lo+C.q.hi)/2)) with le|ge
 · exact L _ _ _ _ he hp ⟨hq.1,le⟩ hz hn hzn heq hqp hpr
 · exact R _ _ _ _ he hp ⟨ge,hq.2⟩ hz hn hzn heq hqp hpr
def AllZL (C : Eq4AllBox) : Eq4AllBox := ⟨C.e,C.p,C.q,⟨C.z.lo,(C.z.lo+C.z.hi)/2⟩⟩
def AllZR (C : Eq4AllBox) : Eq4AllBox := ⟨C.e,C.p,C.q,⟨(C.z.lo+C.z.hi)/2,C.z.hi⟩⟩

theorem eq4_all_joinZ {C : Eq4AllBox} (L : eq4AllCover (AllZL C)) (R : eq4AllCover (AllZR C)) : eq4AllCover C := by
 intro e p q z he hp hq hz hn hzn heq hqp hpr
 rcases le_total z (val ((C.z.lo+C.z.hi)/2)) with le|ge
 · exact L _ _ _ _ he hp hq ⟨hz.1,le⟩ hn hzn heq hqp hpr
 · exact R _ _ _ _ he hp hq ⟨ge,hz.2⟩ hn hzn heq hqp hpr

theorem eq4_all_cover_sym {C : Eq4AllBox}
 (h : C.p.hi<C.q.lo ∨ C.q.hi<C.e.lo ∨ 281474976710656<C.p.lo+C.z.lo) : eq4AllCover C := by
 intro e p q z he hp hq hz hn hzn heq hqp hpr
 exfalso
 rcases h with hpq|hqe|hpz
 · have E : val C.p.hi<val C.q.lo := by
    unfold val; exact (div_lt_div_iff_of_pos_right qpos).mpr (by exact_mod_cast hpq)
   exact not_lt_of_ge ((hq.1.trans hqp).trans hp.2) E
 · have E : val C.q.hi<val C.e.lo := by
    unfold val; exact (div_lt_div_iff_of_pos_right qpos).mpr (by exact_mod_cast hqe)
   exact not_lt_of_ge ((he.1.trans heq).trans hq.2) E
 · have E : val 281474976710656<val (C.p.lo+C.z.lo) := by
    unfold val; exact (div_lt_div_iff_of_pos_right qpos).mpr (by exact_mod_cast hpz)
   have A : val 281474976710656=1 := by norm_num [val,Q]
   have Z : val (C.p.lo+C.z.lo)=val C.p.lo+val C.z.lo := by unfold val; push_cast; ring
   linarith only [E,A,Z,hp.1,hz.1,hpr]
theorem eq4_all_cover_patch {C : Eq4AllBox}
 (ue : C.e.hi≤8796093022208)
 (lp : 233096465088512≤C.p.lo) (up : C.p.hi≤241892558110720)
 (lq : 171523813933056≤C.q.lo) (uq : C.q.hi≤184717953466368)
 (uz : C.z.hi≤8796093022208) : eq4AllCover C := by
 intro e p q z he hp hq hz he0 hz0 _ _ _
 have E1 : e≤(1:ℝ)/32 := calc
   _ ≤ val C.e.hi := he.2
   _ ≤ val 8796093022208 := val_mon ue
   _ = _ := by norm_num [val,Q]
 have Z1 : z≤(1:ℝ)/32 := calc
   _ ≤ val C.z.hi := hz.2
   _ ≤ val 8796093022208 := val_mon uz
   _ = _ := by norm_num [val,Q]
 have P0 : (53:ℝ)/64≤p := calc
   _ = val 233096465088512 := by norm_num [val,Q]
   _ ≤ val C.p.lo := val_mon lp
   _ ≤ p := hp.1
 have P1 : p≤(55:ℝ)/64 := calc
   _ ≤ val C.p.hi := hp.2
   _ ≤ val 241892558110720 := val_mon up
   _ = _ := by norm_num [val,Q]
 have Q0 : (39:ℝ)/64≤q := calc
   _ = val 171523813933056 := by norm_num [val,Q]
   _ ≤ val C.q.lo := val_mon lq
   _ ≤ q := hq.1
 have Q1 : q≤(42:ℝ)/64 := calc
   _ ≤ val C.q.hi := hq.2
   _ ≤ val 184717953466368 := val_mon uq
   _ = _ := by norm_num [val,Q]
 have H := eq4_all_patch_bound e p q z he0 E1 P0 P1 Q0 Q1 hz0 Z1
 constructor
 · linarith only [H,he0,hz0]
 · constructor
   · intro he'
     linarith only [H,he',hz0]
   · intro E
     have E0 : e=0 := by linarith only [H,E,he0,hz0]
     have Z0 : z=0 := by linarith only [H,E,he0,hz0]
     refine ⟨E0,Z0,?_⟩
     subst e
     subst z
     obtain ⟨Hf,Rf⟩ := eq4_all_local_formulas 0 p q 0 le_rfl (by norm_num) P0 P1 Q0 Q1 le_rfl (by norm_num)
     rw [Hf,Rf] at E
     have Lh : eq4AllLocalH 0 p q 0=eq4LocalH p q := by
       simp [eq4AllLocalH,eq4LocalH,eq4UZ,eq4FV,eq4U,eq4V]
     have Lr : eq4AllLocalR 0 p q 0=eq4LocalR p q := by
       simp [eq4AllLocalR,eq4LocalR]
       ring
     rw [Lh,Lr] at E
     exact equal_four_local_formula_eq _ p q (Real.sq_sqrt (by norm_num))
       eq4_candidate_rational_bounds.1 eq4_candidate_rational_bounds.2
       (by linarith only [P0]) (by linarith only [P1]) E

def eq4AllVtxQBox (C : Eq4AllBox) : BernQBox :=
 ⟨![bernQVal C.e.lo,bernQVal C.p.lo,bernQVal C.q.lo,1-bernQVal C.z.hi],
 ![bernQVal C.e.hi,bernQVal C.p.hi,bernQVal C.q.hi,1-bernQVal C.z.lo]⟩
theorem eq4AllR_pos (e p q z : ℝ) : 0<eq4AllR e p q z := by
  have a (t : ℝ) (ht : 0<t) : 0<eq4BernW e t := ht.trans_le (le_max_left _ _)
  have b (t : ℝ) (ht : 0<t) : 0<eq4BernW p t := ht.trans_le (le_max_left _ _)
  have c (t : ℝ) (ht : 0<t) : 0<eq4BernW q t := ht.trans_le (le_max_left _ _)
  have d (t : ℝ) (ht : 0<t) : 0<eq4BernW (1-z) t := ht.trans_le (le_max_left _ _)
  have a0 : 0<eq4BernW e 0 := by simp [eq4BernW]
  have b0 : 0<eq4BernW p 0 := by simp [eq4BernW]
  have c0 : 0<eq4BernW q 0 := by simp [eq4BernW]
  have d0 : 0<eq4BernW (1-z) 0 := by simp [eq4BernW]
  unfold eq4AllR r4F pairF
  apply div_pos _ (by norm_num)
  linarith only [a _ (b _ (c _ d0)),
    a _ (b _ (d _ c0)),
    a _ (c _ (b _ d0)),
    a _ (c _ (d _ b0)),
    a _ (d _ (b _ c0)),
    a _ (d _ (c _ b0)),
    b _ (a _ (c _ d0)),
    b _ (a _ (d _ c0)),
    b _ (c _ (a _ d0)),
    b _ (c _ (d _ a0)),
    b _ (d _ (a _ c0)),
    b _ (d _ (c _ a0)),
    c _ (a _ (b _ d0)),
    c _ (a _ (d _ b0)),
    c _ (b _ (a _ d0)),
    c _ (b _ (d _ a0)),
    c _ (d _ (a _ b0)),
    c _ (d _ (b _ a0)),
    d _ (a _ (b _ c0)),
    d _ (a _ (c _ b0)),
    d _ (b _ (a _ c0)),
    d _ (b _ (c _ a0)),
    d _ (c _ (a _ b0)),
    d _ (c _ (b _ a0))]


theorem eq4AllVtx_cover {C : Eq4AllBox} {m : Nat}
 (e0 : 0≤C.e.lo) (e1 : C.e.hi≤281474976710656)
 (p0 : 0≤C.p.lo) (p1 : C.p.hi≤281474976710656)
 (q0 : 0≤C.q.lo) (q1 : C.q.hi≤281474976710656)
 (z0 : 0≤C.z.lo) (z1 : C.z.hi≤281474976710656)
 (ok : bernVertexCheck (eq4AllVtxQBox C) m=true) : eq4AllCover C := by
 intro e p q z he hp hq hz _ _ _ _ _
 let B:=eq4AllVtxQBox C
 have a0 : val 0=0 := by norm_num [val,Q]
 have a1 : val 281474976710656=1 := by norm_num [val,Q]
 have L (i : Fin 4) : 0≤(B.lo i:ℝ) := by
   fin_cases i
   · simpa [B,eq4AllVtxQBox,bernQVal_cast,a0] using val_mon e0
   · simpa [B,eq4AllVtxQBox,bernQVal_cast,a0] using val_mon p0
   · simpa [B,eq4AllVtxQBox,bernQVal_cast,a0] using val_mon q0
   · simp [B,eq4AllVtxQBox,bernQVal_cast]
     linarith only [val_mon z1,a1]
 have U (i : Fin 4) : (B.hi i:ℝ)≤1 := by
   fin_cases i
   · simpa [B,eq4AllVtxQBox,bernQVal_cast,a1] using val_mon e1
   · simpa [B,eq4AllVtxQBox,bernQVal_cast,a1] using val_mon p1
   · simpa [B,eq4AllVtxQBox,bernQVal_cast,a1] using val_mon q1
   · simp [B,eq4AllVtxQBox,bernQVal_cast]
     linarith only [val_mon z0,a0]
 let x : Fin 4→ℝ := ![e,p,q,1-z]
 have hx : VertexBox (fun i=>(B.lo i:ℝ)) (fun i=>(B.hi i:ℝ)) x := by
   intro i
   fin_cases i
   · simpa [B,eq4AllVtxQBox,bernQVal_cast,x] using he
   · simpa [B,eq4AllVtxQBox,bernQVal_cast,x] using hp
   · simpa [B,eq4AllVtxQBox,bernQVal_cast,x] using hq
   · simp [B,eq4AllVtxQBox,bernQVal_cast,x]
     exact ⟨by linarith only [hz.2],by linarith only [hz.1]⟩
 have K := bernVertexCheck_sound B m L U ok x hx
 rw [bernHExpr_eval,bernRExpr_eval] at K
 have h : rhoHi*eq4AllR e p q z≤eq4AllH e p q z := by
   simpa [x,eq4AllH,eq4AllR] using K
 have lt := (mul_lt_mul_of_pos_right eq4_rhoHi_strict (eq4AllR_pos e p q z)).trans_le h
 exact ⟨lt.le,fun _=>lt,fun E=>False.elim ((ne_of_lt lt) E)⟩

#print axioms eq4_all_cover_sym
#print axioms eq4_all_cover_patch
#print axioms eq4AllVtx_cover
end
end FourBernoulliIntervals
