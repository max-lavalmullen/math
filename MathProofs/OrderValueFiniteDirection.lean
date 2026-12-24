import MathProofs.OrderValueAbstractUniform
import MathProofs.OrderValueFiniteStageTransfer
import MathProofs.OrderValueFiniteCoordinateCompact
namespace OrderValue
open Finset Filter Set Topology
noncomputable section

/-- All finite local direction parameters in one finite coordinate space:
four regular shift laws, three off-cluster intensity arrays, and four rates. -/
abbrev DirIndex (n:ℕ):=Sum (Fin 14 × Fin n) (Fin 4)
abbrev FDirection (n:ℕ):=DirIndex n→ℝ

def dRegW {n:ℕ}(D:FDirection n)(i:Fin 4)(j:Fin n):ℝ:=D (.inl (⟨i.val,by omega⟩,j))
def dRegX {n:ℕ}(D:FDirection n)(i:Fin 4)(j:Fin n):ℝ:=D (.inl (⟨4+i.val,by omega⟩,j))
def dOffW {n:ℕ}(D:FDirection n)(i:Fin 3)(j:Fin n):ℝ:=D (.inl (⟨8+i.val,by omega⟩,j))
def dOffX {n:ℕ}(D:FDirection n)(i:Fin 3)(j:Fin n):ℝ:=D (.inl (⟨11+i.val,by omega⟩,j))
def dLam {n:ℕ}(D:FDirection n)(i:Fin 3):ℝ:=∑ j,dOffW D i j
def dDa {n:ℕ}(D:FDirection n):ℝ:=D (.inr 0)
def dDq {n:ℕ}(D:FDirection n):ℝ:=D (.inr 1)
def dZB {n:ℕ}(D:FDirection n):ℝ:=D (.inr 2)
def dZC {n:ℕ}(D:FDirection n):ℝ:=D (.inr 3)

structure DirectionValid {n:ℕ}(D:FDirection n)(K:ℝ):Prop where
  regW_nonneg:∀ i j,0≤dRegW D i j
  regW_mass:∀ i,∑ j,dRegW D i j=1
  lowX_nonneg:∀ j,0≤dRegX D 0 j
  offW_nonneg:∀ i j,0≤dOffW D i j
  offX_nonneg:∀ i j,0≤dOffX D i j
  offX_bound:∀ i j,dOffX D i j≤K
  zB_nonneg:0≤dZB D
  zC_nonneg:0≤dZC D

theorem direction_lambda_nonneg {n:ℕ}{D:FDirection n}{K:ℝ}(h:DirectionValid D K)(i:Fin 3):0≤dLam D i:=
  sum_nonneg (fun j _=>h.offW_nonneg i j)

def dProf {n:ℕ}(D:FDirection n)(i:Fin 4):ℝ→ℝ:=signedProfile (dRegW D i) (dRegX D i)
def dMean {n:ℕ}(D:FDirection n)(i:Fin 4):ℝ:=signedMean (dRegW D i) (dRegX D i)
def dU {n:ℕ}(D:FDirection n)(i:Fin 3)(z:ℝ):ℝ→ℝ:=finiteExcess (dOffW D i) (dOffX D i) z
def dShift {n:ℕ}(D:FDirection n)(i:Fin 4)(c e t:ℝ):ℝ:=shiftedFinite (dRegW D i) (dRegX D i) c e t
def dOff {n:ℕ}(D:FDirection n)(i:Fin 3):ℝ→ℝ:=offFinite (dOffW D i) (dOffX D i)

def compactA {n:ℕ}(s:ℝ)(D:FDirection n)(e t:ℝ):ℝ:=
  jLo s+e*dDa D+(1-e*dLam D 0)*dShift D 0 0 e t+e*dOff D 0 t

def compactB {n:ℕ}(s:ℝ)(D:FDirection n)(e t:ℝ):ℝ:=
  (1-e*dLam D 1)*((1-(jQ s+e*dDq D))*dShift D 1 (jLo s) e t+
    (jQ s+e*dDq D)*dShift D 2 (jHi s) e t)+e*dOff D 1 t+e*dZB D

def compactC {n:ℕ}(D:FDirection n)(e t:ℝ):ℝ:=
  (1-e*dLam D 2)*dShift D 3 1 e t+e*dOff D 2 t+e*dZC D

def abstractA {n:ℕ}(s:ℝ)(D:FDirection n):ℝ→ℝ→ℝ:=
  lowShiftMixA s (dDa D+dLam D 0*jLo s) (fun e=>e^2) (dProf D 0) (dU D 0 0) (dLam D 0)

def abstractB {n:ℕ}(s:ℝ)(D:FDirection n):ℝ→ℝ→ℝ:=
  spreadMixB s (dDq D) (dProf D 1) (dProf D 2) (dU D 1 (dZB D)) (dLam D 1)

def abstractC {n:ℕ}(D:FDirection n):ℝ→ℝ→ℝ:=
  spreadMixC (dProf D 3) (dU D 2 (dZC D)) (dLam D 2)

theorem direction_abstract_uniform {n:ℕ}(D:FDirection n)(K:ℝ)(h:DirectionValid D K):
    let s:=Real.sqrt (102:ℝ)
    let A:=abstractA s D
    let B:=abstractB s D
    let C:=abstractC D
    (∀ η>0,∀ᶠ e in 𝓝[>] (0:ℝ),∀ g,FourthProfile g→
       jointMargin-η≤(h4F (A e) (B e) (C e) (jointStageD g e)-jointRho*r4F (A e) (B e) (C e) (jointStageD g e))/e) ∧
    (∀ δ>0,∀ᶠ e in 𝓝[>] (0:ℝ),∀ g,FourthProfile g→
       |r4F (A e) (B e) (C e) (jointStageD g e)-jointR0|<δ) ∧
    (∀ η>0,∀ᶠ e in 𝓝[>] (0:ℝ),∀ g,FourthProfile g→
       0<r4F (A e) (B e) (C e) (jointStageD g e) ∧
       jointMargin/jointR0-η≤(h4F (A e) (B e) (C e) (jointStageD g e)/
         r4F (A e) (B e) (C e) (jointStageD g e)-jointRho)/e):=by
  let s:=Real.sqrt (102:ℝ)
  have U (i:Fin 3)(z:ℝ)(zp:0≤z):=finiteExcess_properties (dOffW D i) (dOffX D i) z (h.offW_nonneg i) zp
  obtain ⟨C0,A0,V0,N0,L0⟩:=U 0 0 (by norm_num)
  obtain ⟨C1,A1,V1,N1,L1⟩:=U 1 (dZB D) h.zB_nonneg
  obtain ⟨C2,A2,V2,N2,L2⟩:=U 2 (dZC D) h.zC_nonneg
  have P (i:Fin 4):=signedProfile_tails (dRegW D i) (dRegX D i) (h.regW_mass i)
  have L (i:Fin 4):=signedProfile_lip (dRegW D i) (dRegX D i) (h.regW_nonneg i) (h.regW_mass i)
  have C (i:Fin 4):=signedProfile_cont (dRegW D i) (dRegX D i)
  have M (i:Fin 4)(t:ℝ):=signedProfile_lower (dRegW D i) (dRegX D i) (h.regW_nonneg i) (h.regW_mass i) t
  obtain ⟨p00,p01,p11,p10⟩:=signedProfile_zero_one (dRegW D 0) (dRegX D 0) (h.regW_nonneg 0) (h.regW_mass 0) h.lowX_nonneg
  have E:RightJet (fun e:ℝ=>e) 0 1:=by simpa using rightJet_affine 0 1
  have hp:RightJet (fun e:ℝ=>e^2) 0 0:=by
    convert rightJet_mul E E using 1 <;> norm_num <;> funext t <;> ring
  have pp:∀ᶠ e in 𝓝[>] (0:ℝ),0<e^2:=by filter_upwards [self_mem_nhdsWithin] with e he; exact sq_pos_of_pos (show 0<e from he)
  exact fourth_uniform_abstract_low_shift (dU D 0 0) (dU D 1 (dZB D)) (dU D 2 (dZC D))
    (dLam D 0) (dLam D 1) (dLam D 2)
    (direction_lambda_nonneg h 0) (direction_lambda_nonneg h 1) (direction_lambda_nonneg h 2)
    C0 C1 C2 A0 A1 A2 V0 V1 V2 N0 N1 N2 L0 L1 L2
    (dDa D+dLam D 0*jLo s) (dMean D 1) (dMean D 2) (dDq D) (dMean D 3) 0
    (fun e=>e^2) (dProf D 0) (dProf D 1) (dProf D 2) (dProf D 3)
    hp pp (C 0) (C 1) (C 2) (C 3) (L 0) (L 1) (L 2) (L 3)
    (P 0).2 p00 p01 p11 p10 (P 1).1 (P 1).2 (P 2).1 (P 2).2 (P 3).1 (P 3).2
    (fun t=>(M 1 t).1) (fun t=>(M 1 t).2) (fun t=>(M 2 t).1) (fun t=>(M 2 t).2) (fun t=>(M 3 t).1) (fun t=>(M 3 t).2)

#print axioms direction_abstract_uniform
end
end OrderValue
