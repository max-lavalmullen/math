import Mathlib
namespace MathProofs.TwoSureAffineSpike
open Finset
noncomputable section
set_option maxHeartbeats 0

def affine (a t:ℝ):ℝ:=a+t
def spike (a p t:ℝ):ℝ:=(1-p)*t+p*max (a/p) t

/-- A nonnegative two-point offer with mass p at a/p has mean a.
Its stop-loss stage differs from the affine escaped limit by at most p*t.
No support cutoff or asymptotic expansion is needed. -/
theorem spike_error (a p t:ℝ)(a0:0≤a)(p0:0<p)(p1:p≤1)(t0:0≤t):
    0≤spike a p t ∧ spike a p t≤affine a t ∧ affine a t-spike a p t≤p*t:=by
  have E:p*(a/p)=a:=by field_simp [ne_of_gt p0]
  have K:0≤spike a p t:=by
    unfold spike
    exact add_nonneg (mul_nonneg (by linarith) t0)
      (mul_nonneg p0.le (t0.trans (le_max_right _ _)))
  refine ⟨K,?_,?_⟩
  · unfold spike affine
    by_cases H:a/p≤t
    · rw [max_eq_right H]
      linarith
    · rw [max_eq_left (le_of_not_ge H)]
      linarith only [E,mul_nonneg p0.le t0]
  · unfold spike affine
    by_cases H:a/p≤t
    · rw [max_eq_right H]
      have B:=mul_le_mul_of_nonneg_left H p0.le
      linarith only [B,E]
    · rw [max_eq_left (le_of_not_ge H)]
      linarith only [E]

variable {ι:Type*} [DecidableEq ι]
abbrev Stages (ι:Type*) := ι→ℝ→ℝ

/-- Reference stages dominate the finite approximation, are monotone and
one-Lipschitz, and each reference output is at most max(v,t)+a_i. -/
structure StagePair (F G:Stages ι)(a e:ι→ℝ)(v:ℝ):Prop where
  a0 : ∀i,0≤a i
  e0 : ∀i,0≤e i
  bounds : ∀i t,0≤t→0≤G i t ∧ G i t≤F i t ∧ F i t≤ max v t+a i ∧ F i t-G i t≤e i*t
  lip : ∀i x y,0≤x→x≤y→0≤F i y-F i x ∧ F i y-F i x≤y-x

def cap (a:ι→ℝ)(v:ℝ)(S:Finset ι):ℝ:=v+∑i∈S,a i
def budget (e:ι→ℝ)(S:Finset ι):ℝ:=∑i∈S,e i

theorem cap_erase (a:ι→ℝ)(v:ℝ)(S:Finset ι)(i:ι)(hi:i∈S):
    cap a v (S.erase i)+a i=cap a v S:=by
  unfold cap
  rw [add_assoc,sum_erase_add _ _ hi]

theorem budget_erase (e:ι→ℝ)(S:Finset ι)(i:ι)(hi:i∈S):
    budget e (S.erase i)+e i=budget e S:=by
  unfold budget
  rw [sum_erase_add _ _ hi]

/-- Every labelled-order hidden Bellman equation inherits a uniform
finite-horizon perturbation bound. The proof does not assume the optimal
policy remains unchanged under the perturbation. -/
theorem hidden_perturbation (F G:Stages ι)(a e:ι→ℝ)(v:ℝ)(v0:0≤v)
    (P:StagePair F G a e v)(H J:Finset ι→ℝ)
    (H0:H ∅=0)(J0:J ∅=0)
    (HF:∀S,(S.card:ℝ)*H S=∑i∈S,F i (H (S.erase i)))
    (JF:∀S,(S.card:ℝ)*J S=∑i∈S,G i (J (S.erase i))):
    ∀S,0≤J S ∧ J S≤H S ∧ H S≤cap a v S ∧ H S-J S≤cap a v S*budget e S:=by
  intro S
  induction S using Finset.strongInductionOn
  · rename_i S ih
    by_cases E:S=∅
    · subst S
      simp [H0,J0,cap,budget,v0]
    · have C:(0:ℝ)<S.card:=by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr E)
      have V(T:Finset ι):v≤cap a v T:=by unfold cap;linarith [(sum_nonneg (fun i _=>P.a0 i) : 0≤∑i∈T,a i)]
      have B(i:ι)(hi:i∈S):
          0≤G i (J (S.erase i)) ∧
          G i (J (S.erase i))≤F i (H (S.erase i)) ∧
          F i (H (S.erase i))≤cap a v S ∧
          F i (H (S.erase i))-G i (J (S.erase i))≤cap a v S*budget e S:=by
        obtain ⟨B0,B1,B2,B3⟩:=ih (S.erase i) (erase_ssubset hi)
        have K:=P.bounds i _ B0
        have L:=P.lip i _ _ B0 B1
        have W:=P.bounds i _ (B0.trans B1)
        have R:=cap_erase a v S i hi
        have Q:=budget_erase e S i hi
        have U:cap a v (S.erase i)≤cap a v S:=by linarith [P.a0 i]
        have Z:0≤cap a v (S.erase i):=v0.trans (V _)
        have D:0≤budget e S:=sum_nonneg (fun j _=>P.e0 j)
        refine ⟨K.1,by linarith only [K.2.1,L.1],?_,?_⟩
        · have M:max v (H (S.erase i))≤cap a v (S.erase i):=max_le (V _) B2
          linarith only [W.2.2.1,M,R]
        · have X:=mul_le_mul_of_nonneg_left (B1.trans B2) (P.e0 i)
          have Y:=mul_le_mul_of_nonneg_right U D
          have I:cap a v (S.erase i)*budget e (S.erase i)+ e i*cap a v (S.erase i)=
              cap a v (S.erase i)*budget e S:=by rw [←Q];ring
          linarith only [K.2.2.2,L.2,B3,X,Y,I]
      have P0:0≤∑i∈S,G i (J (S.erase i)):=sum_nonneg (fun i hi=>(B i hi).1)
      have P1:(∑i∈S,G i (J (S.erase i)))≤∑i∈S,F i (H (S.erase i)):=sum_le_sum (fun i hi=>(B i hi).2.1)
      have P2:(∑i∈S,F i (H (S.erase i)))≤∑i∈S,cap a v S:=sum_le_sum (fun i hi=>(B i hi).2.2.1)
      have P3:(∑i∈S,(F i (H (S.erase i))-G i (J (S.erase i))))≤∑i∈S,cap a v S*budget e S:=
        sum_le_sum (fun i hi=>(B i hi).2.2.2)
      rw [←JF] at P0
      rw [←JF,←HF] at P1
      rw [←HF,sum_const,nsmul_eq_mul] at P2
      rw [sum_sub_distrib,←HF,←JF,sum_const,nsmul_eq_mul] at P3
      refine ⟨nonneg_of_mul_nonneg_right P0 C,le_of_mul_le_mul_left P1 C,le_of_mul_le_mul_left P2 C,?_⟩
      apply le_of_mul_le_mul_left _ C
      linarith only [P3]

/-- A sharper error budget uses probability one half that any given
distinct affine label is later than the perturbed label. -/
def sumA (a:ι→ℝ)(S:Finset ι):ℝ:=∑i∈S,a i
def diagonal (a e:ι→ℝ)(S:Finset ι):ℝ:=∑i∈S,a i*e i
def pairBudget (a e:ι→ℝ)(v:ℝ)(S:Finset ι):ℝ:=
  v*budget e S+(sumA a S*budget e S-diagonal a e S)/2

theorem pairBudget_rec (a e:ι→ℝ)(v:ℝ)(S:Finset ι):
    (∑i∈S,(pairBudget a e v (S.erase i)+e i*cap a v (S.erase i)))=
      (S.card:ℝ)*pairBudget a e v S:=by
  calc
    _ = ∑i∈S,(pairBudget a e v S+(sumA a S*e i-a i*budget e S)/2):=by
      apply sum_congr rfl
      intro i hi
      have A:sumA a (S.erase i)=sumA a S-a i:=by
        unfold sumA
        linarith only [sum_erase_add S a hi]
      have E:budget e (S.erase i)=budget e S-e i:=by
        linarith only [budget_erase e S i hi]
      have D:diagonal a e (S.erase i)=diagonal a e S-a i*e i:=by
        unfold diagonal
        linarith only [sum_erase_add S (fun j=>a j*e j) hi]
      have C:cap a v (S.erase i)=v+sumA a (S.erase i):=rfl
      unfold pairBudget
      rw [C,A,E,D]
      ring
    _ = _ :=by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_div,sum_sub_distrib,←mul_sum,←sum_mul]
      change (S.card:ℝ)*pairBudget a e v S+
        (sumA a S*budget e S-sumA a S*budget e S)/2=_
      ring

theorem hidden_pair_perturbation (F G:Stages ι)(a e:ι→ℝ)(v:ℝ)(v0:0≤v)
    (P:StagePair F G a e v)(H J:Finset ι→ℝ)
    (H0:H ∅=0)(J0:J ∅=0)
    (HF:∀S,(S.card:ℝ)*H S=∑i∈S,F i (H (S.erase i)))
    (JF:∀S,(S.card:ℝ)*J S=∑i∈S,G i (J (S.erase i))):
    ∀S,H S-J S≤pairBudget a e v S:=by
  have K:=hidden_perturbation F G a e v v0 P H J H0 J0 HF JF
  intro S
  induction S using Finset.strongInductionOn
  · rename_i S ih
    by_cases E:S=∅
    · subst S
      simp [H0,J0,pairBudget,sumA,budget,diagonal]
    · have C:(0:ℝ)<S.card:=by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr E)
      have B:(∑i∈S,(F i (H (S.erase i))-G i (J (S.erase i))))≤
        ∑i∈S,(pairBudget a e v (S.erase i)+e i*cap a v (S.erase i)):=by
        apply sum_le_sum
        intro i hi
        have L:=K (S.erase i)
        have X:=P.lip i _ _ L.1 L.2.1
        have Y:=P.bounds i _ L.1
        have W:=mul_le_mul_of_nonneg_left (L.2.1.trans L.2.2.1) (P.e0 i)
        have Z:=ih (S.erase i) (erase_ssubset hi)
        linarith only [X.2,Y.2.2.2,W,Z]
      rw [sum_sub_distrib,←HF,←JF,pairBudget_rec] at B
      apply le_of_mul_le_mul_left _ C
      linarith only [B]

/-- Known order: composition of stages from last to first. -/
def compose (F:Stages ι)(order:List ι):ℝ :=
  order.foldr (fun i t=>F i t) 0

theorem known_perturbation (F G:Stages ι)(a e:ι→ℝ)(v:ℝ)(v0:0≤v)
    (P:StagePair F G a e v):
    ∀order:List ι,0≤compose G order ∧ compose G order≤compose F order ∧
      compose F order≤v+(order.map a).sum ∧
      compose F order-compose G order≤(v+(order.map a).sum)*(order.map e).sum:=by
  intro order
  induction order with
  | nil=>simp [compose,v0]
  | cons i order ih =>
    obtain ⟨B0,B1,B2,B3⟩:=ih
    have X:=P.bounds i _ B0
    have Y:=P.lip i _ _ B0 B1
    have Z:=P.bounds i _ (B0.trans B1)
    have C:0≤(order.map a).sum:=List.sum_nonneg (by
      intro x hx;obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx;exact P.a0 j)
    have D:0≤(order.map e).sum:=List.sum_nonneg (by
      intro x hx;obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx;exact P.e0 j)
    change 0≤G i (compose G order) ∧ G i (compose G order)≤F i (compose F order) ∧
      F i (compose F order)≤v+(a i+(order.map a).sum) ∧
      F i (compose F order)-G i (compose G order)≤
        (v+(a i+(order.map a).sum))*(e i+(order.map e).sum)
    refine ⟨X.1,by linarith only [X.2.1,Y.1],?_,?_⟩
    · have K:max v (compose F order)≤v+(order.map a).sum:=max_le (by linarith) B2
      linarith only [Z.2.2.1,K]
    · have K:=mul_le_mul_of_nonneg_left (B1.trans B2) (P.e0 i)
      have Q:=mul_nonneg (P.a0 i) (add_nonneg (P.e0 i) D)
      nlinarith only [X.2.2.2,Y.2,B3,K,Q]

/-- The uniform perturbation estimate transfers retention to ordinary finite
two-point laws. The factor two uses the reference lower bound s/2+v,
rather than an unproved bound on the approximating stopped value. -/
theorem ratio_transfer (H R h r s v e:ℝ)
    (s0:0≤s)(v0:0≤v)(e0:0≤e)
    (R0:s/2+v≤R)(RP:0<R)(rP:0<r)(h0:0≤h)(rR:r≤R)
    (B:(4000/4173:ℝ)<H/R)(E:H-h≤(s+v)*e):
    (4000/4173:ℝ)-2*e<h/r:=by
  have K:s+v≤2*R:=by linarith only [R0,v0]
  have L:=mul_le_mul_of_nonneg_right K e0
  have M:(4000/4173:ℝ)*R<H:=(lt_div_iff₀ RP).mp B
  have X:(4000/4173:ℝ)-2*e<h/R:=by
    apply (lt_div_iff₀ RP).2
    linarith only [E,L,M]
  have Y:h/R≤h/r:=div_le_div_of_nonneg_left h0 rP rR
  exact X.trans_le Y

/-- Pair-budget version: the loss of retention is at most the sum of
escape probabilities (with an additional diagonal improvement). -/
theorem ratio_pair_transfer (H R h r s v e diag:ℝ)
    (s0:0≤s)(v0:0≤v)(e0:0≤e)(d0:0≤diag)
    (R0:s/2+v≤R)(RP:0<R)(rP:0<r)(h0:0≤h)(rR:r≤R)
    (B:(4000/4173:ℝ)<H/R)(E:H-h≤v*e+(s*e-diag)/2):
    (4000/4173:ℝ)-e+diag/(2*R)<h/r:=by
  have L:=mul_le_mul_of_nonneg_right R0 e0
  have M:(4000/4173:ℝ)*R<H:=(lt_div_iff₀ RP).mp B
  have D:(diag/(2*R))*R=diag/2:=by field_simp [ne_of_gt RP];ring
  have X:(4000/4173:ℝ)-e+diag/(2*R)<h/R:=by
    apply (lt_div_iff₀ RP).2
    linarith only [E,L,M,D]
  exact X.trans_le (div_le_div_of_nonneg_left h0 rP rR)

#print axioms pairBudget_rec
#print axioms hidden_pair_perturbation
#print axioms ratio_pair_transfer

theorem sure_lip (q x y:ℝ)(xy:x≤y):
    0≤ max q y-max q x ∧ max q y-max q x≤y-x:=by
  have M:max q x≤ max q y:=max_le_max le_rfl xy
  refine ⟨sub_nonneg.mpr M,?_⟩
  by_cases Q:q≤x
  · rw [max_eq_right Q,max_eq_right (Q.trans xy)]
  · rw [max_eq_left (le_of_not_ge Q)]
    by_cases R:q≤y
    · rw [max_eq_right R];linarith
    · rw [max_eq_left (le_of_not_ge R)];linarith

/-- Concrete nonnegative affine/rare-spike and unchanged sure stage pair. -/
def refStage (isAffine:ι→Bool)(a q:ι→ℝ):Stages ι:=
  fun i t=>if isAffine i then affine (a i) t else max (q i) t
def approxStage (isAffine:ι→Bool)(a p q:ι→ℝ):Stages ι:=
  fun i t=>if isAffine i then spike (a i) (p i) t else max (q i) t
def errorSize (isAffine:ι→Bool)(p:ι→ℝ)(i:ι):ℝ:=if isAffine i then p i else 0

theorem spike_stage_pair (isAffine:ι→Bool)(a p q:ι→ℝ)(v:ℝ)
    (A:∀i,0≤a i)(P0:∀i,0<p i)(P1:∀i,p i≤1)(Q:∀i,q i≤v):
    StagePair (refStage isAffine a q) (approxStage isAffine a p q) a (errorSize isAffine p) v:=by
  refine ⟨A,?_,?_,?_⟩
  · intro i
    unfold errorSize
    split <;> linarith [P0 i]
  · intro i t t0
    unfold refStage approxStage errorSize
    by_cases I:isAffine i=true
    · simp only [I,if_true]
      obtain ⟨Z,L,E⟩:=spike_error (a i) (p i) t (A i) (P0 i) (P1 i) t0
      refine ⟨Z,L,?_,E⟩
      unfold affine
      linarith [le_max_right v t]
    · have J:isAffine i=false:=Bool.eq_false_of_not_eq_true I
      simp only [J,Bool.false_eq_true,if_false,zero_mul,sub_self]
      refine ⟨t0.trans (le_max_right _ _),le_rfl,?_,le_rfl⟩
      have X:max (q i) t≤ max v t:=max_le_max (Q i) le_rfl
      linarith [A i]
  · intro i x y x0 xy
    unfold refStage
    by_cases I:isAffine i=true
    · simp only [I,if_true,affine]
      constructor <;> linarith
    · have J:isAffine i=false:=Bool.eq_false_of_not_eq_true I
      simpa only [J,Bool.false_eq_true,if_false] using sure_lip (q i) x y xy

#print axioms ratio_transfer
#print axioms spike_stage_pair
#print axioms spike_error
#print axioms hidden_perturbation
#print axioms known_perturbation
end
end MathProofs.TwoSureAffineSpike
