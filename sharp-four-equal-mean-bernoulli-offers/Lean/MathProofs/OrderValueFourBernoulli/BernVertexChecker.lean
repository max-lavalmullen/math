import MathProofs.OrderValueFourBernoulli.BernVertexPrograms
import MathProofs.OrderValueFourBernoulli.VertexBase
namespace FourBernoulliIntervals
open OrderValue
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

structure BernQBox where
 (lo hi : Fin 4→ℚ)

def bernQVertex (C : BernQBox) (b : Fin 4→Bool) : Fin 4→ℚ :=
 fun i => if b i then C.hi i else C.lo i

def rhoHiQ : ℚ := 1067362599210/1099511627776

def bernVertexCheck (C : BernQBox) (m : Nat) : Bool :=
 decide (∀ b : Fin 4→Bool,
   rhoHiQ*bernRExpr.evalQ (bernQVertex C b) (fun _=>none)≤
   bernHExpr.evalQ (bernQVertex C b) (fun k=>some (bernPolicy m k)))

theorem rhoHiQ_cast : ((rhoHiQ:ℚ):ℝ)=rhoHi := by norm_num [rhoHiQ,rhoHi]

theorem bernVertexCheck_sound (C : BernQBox) (m : Nat)
    (lo0 : ∀ i,0≤(C.lo i:ℝ)) (hi1 : ∀ i,(C.hi i:ℝ)≤1)
    (ok : bernVertexCheck C m=true) (x : Fin 4→ℝ)
    (hx : VertexBox (fun i=>(C.lo i:ℝ)) (fun i=>(C.hi i:ℝ)) x) :
    rhoHi*bernRExpr.eval x (fun _=>none)≤bernHExpr.eval x (fun _=>none) := by
  apply bern_vertex_cover bernHExpr bernRExpr bernH_valid bernR_valid (bernPolicy m) rhoHi
    (by norm_num [rhoHi]) _ _ lo0 hi1 _ x hx
  intro y hy
  classical
  let b : Fin 4→Bool := fun i=>decide (y i=(C.hi i:ℝ))
  have E : y=(fun i=>(bernQVertex C b i:ℝ)) := by
    funext i
    rcases hy i with l|r
    · by_cases eq : y i=(C.hi i:ℝ)
      · simp [bernQVertex,b,eq]
      · simp [bernQVertex,b,eq,l]
    · simp [bernQVertex,b,r]
  rw [E]
  simp only [bernVertexCheck,decide_eq_true_eq] at ok
  have K : (rhoHiQ*bernRExpr.evalQ (bernQVertex C b) (fun _=>none):ℚ)≤
      bernHExpr.evalQ (bernQVertex C b) (fun k=>some (bernPolicy m k)) := ok b
  have KR : ((rhoHiQ*bernRExpr.evalQ (bernQVertex C b) (fun _=>none):ℚ):ℝ)≤
      ((bernHExpr.evalQ (bernQVertex C b) (fun k=>some (bernPolicy m k)) : ℚ):ℝ) := by exact_mod_cast K
  simpa only [Rat.cast_mul,rhoHiQ_cast,BernExpr.evalQ_cast] using KR

def bernQVal (n : Int) : ℚ := n/281474976710656

theorem bernQVal_cast (n : Int) : ((bernQVal n:ℚ):ℝ)=val n := by
  norm_num [bernQVal,val,Q,Rat.cast_div]

def eq4VtxQBox (C : Eq4FullBox) : BernQBox :=
 ⟨![bernQVal C.e.lo,bernQVal C.p.lo,bernQVal C.q.lo,1],
  ![bernQVal C.e.hi,bernQVal C.p.hi,bernQVal C.q.hi,1]⟩

theorem eq4_rhoHi_strict : eq4Rho (Real.sqrt 3)<rhoHi := by
  have h := eq4_candidate_rational_bounds.2
  unfold eq4Rho rhoHi
  linarith only [h]

theorem eq4FullR_pos (e p q : ℝ) : 0<eq4FullGlobalR e p q := by
  have a (t : ℝ) (ht : 0<t) : 0<eq4BernW e t := ht.trans_le (le_max_left _ _)
  have b (t : ℝ) (ht : 0<t) : 0<eq4BernW p t := ht.trans_le (le_max_left _ _)
  have c (t : ℝ) (ht : 0<t) : 0<eq4BernW q t := ht.trans_le (le_max_left _ _)
  have d (t : ℝ) (_ : 0<t) : 0<eq4D t := zero_lt_one.trans_le (le_max_left _ _)
  have a0 : 0<eq4BernW e 0 := by simp [eq4BernW]
  have b0 : 0<eq4BernW p 0 := by simp [eq4BernW]
  have c0 : 0<eq4BernW q 0 := by simp [eq4BernW]
  have d0 : 0<eq4D 0 := by simp [eq4D]
  unfold eq4FullGlobalR r4F pairF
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

theorem eq4Vtx_cover {C : Eq4FullBox} {m : Nat}
    (e0 : 0≤C.e.lo) (e1 : C.e.hi≤281474976710656)
    (p0 : 0≤C.p.lo) (p1 : C.p.hi≤281474976710656)
    (q0 : 0≤C.q.lo) (q1 : C.q.hi≤281474976710656)
    (ok : bernVertexCheck (eq4VtxQBox C) m=true) : eq4FullCover C := by
  intro e p q he hp hq _ _ _
  let B:=eq4VtxQBox C
  have a0 : val 0=0 := by norm_num [val,Q]
  have a1 : val 281474976710656=1 := by norm_num [val,Q]
  have L (i : Fin 4) : 0≤(B.lo i:ℝ) := by
    fin_cases i
    · simpa [B,eq4VtxQBox,bernQVal_cast,a0] using val_mon e0
    · simpa [B,eq4VtxQBox,bernQVal_cast,a0] using val_mon p0
    · simpa [B,eq4VtxQBox,bernQVal_cast,a0] using val_mon q0
    · norm_num [B,eq4VtxQBox]
  have U (i : Fin 4) : (B.hi i:ℝ)≤1 := by
    fin_cases i
    · simpa [B,eq4VtxQBox,bernQVal_cast,a1] using val_mon e1
    · simpa [B,eq4VtxQBox,bernQVal_cast,a1] using val_mon p1
    · simpa [B,eq4VtxQBox,bernQVal_cast,a1] using val_mon q1
    · norm_num [B,eq4VtxQBox]
  let x : Fin 4→ℝ := ![e,p,q,1]
  have hx : VertexBox (fun i=>(B.lo i:ℝ)) (fun i=>(B.hi i:ℝ)) x := by
    intro i
    fin_cases i
    · simpa [B,eq4VtxQBox,bernQVal_cast,x] using he
    · simpa [B,eq4VtxQBox,bernQVal_cast,x] using hp
    · simpa [B,eq4VtxQBox,bernQVal_cast,x] using hq
    · norm_num [B,eq4VtxQBox,x]
  have K := bernVertexCheck_sound B m L U ok x hx
  rw [bernHExpr_eval,bernRExpr_eval] at K
  have D : eq4BernW 1=eq4D := by funext t; simp [eq4BernW,eq4D,max_comm]
  have h : rhoHi*eq4FullGlobalR e p q≤eq4FullGlobalH e p q := by
    simpa [x,eq4FullGlobalH,eq4FullGlobalR,D] using K
  have lt := (mul_lt_mul_of_pos_right eq4_rhoHi_strict (eq4FullR_pos e p q)).trans_le h
  exact ⟨lt.le,fun _ _ _=>lt⟩

#print axioms bernVertexCheck_sound
#print axioms eq4Vtx_cover
end
end FourBernoulliIntervals
