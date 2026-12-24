import MathProofs.OrderValueSureSymmetry.GroupedRecurrences
import MathProofs.OrderValueStrongAverage.Affine49Table
import MathProofs.OrderValueStrongAverage.StagePerturbation
import MathProofs.OrderValueHeterogeneousSure.RepeatedActual
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
namespace Affine48
open Affine49
set_option maxHeartbeats 0

def F42(t:ℝ):ℝ:=1+t

theorem affineShape:StageShape F42 where
  mono:=by intro x y h;dsimp [F42];linarith
  lower:=by intro t;dsimp [F42];linarith
  mean_nonneg:=by norm_num [F42]
  upper:=by intro t ht;norm_num [F42]
  put:=by intro a b ha hab;unfold F42;ring_nf;exact le_rfl

theorem stop42 (t:ℝ)(ht:0≤t)(hT:t≤10000):F42 t=1+(1-0)*t:=by
  simp [F42]

theorem stop_top42 (i j:ℕ):
    F42 (groupTop (a:ℝ) (d:ℝ) i j)=((Affine49.f (Affine49.top i j):ℚ):ℝ):=by
  unfold groupTop Affine49.top
  split_ifs <;> rw [stop42] <;> norm_num [a,d,f]

theorem stop_B42:F42 (B:ℝ)=(f B:ℚ):=by
  rw [stop42] <;> norm_num [B,f]

def table42 (A D:ℕ)(ha:A≤13)(hd:D≤36):GroupTable (F42) (a:ℝ) (d:ℝ) (B:ℝ) A D where
  H i j:=(h i j:ℝ)
  R i j:=(r i j:ℝ)
  HB i j:=(hb i j:ℝ)
  RB i j:=(rb i j:ℝ)
  h_rec:=by
    intro i hi j hj
    have E:=congrArg (fun z:ℚ=>(z:ℝ)) (all_checks i j (hi.trans ha) (hj.trans hd)).1
    push_cast [Rat.cast_max] at E
    rw [stop_top42]
    exact E
  r_rec:=by
    intro i hi j hj
    have E:=congrArg (fun z:ℚ=>(z:ℝ)) (all_checks i j (hi.trans ha) (hj.trans hd)).2.1
    push_cast [Rat.cast_max] at E
    rw [stop_top42]
    exact E
  hb_rec:=by
    intro i hi j hj
    have E:=congrArg (fun z:ℚ=>(z:ℝ)) (all_checks i j (hi.trans ha) (hj.trans hd)).2.2.1
    push_cast [Rat.cast_max] at E
    rw [stop_B42]
    exact E
  rb_rec:=by
    intro i hi j hj
    have E:=congrArg (fun z:ℚ=>(z:ℝ)) (all_checks i j (hi.trans ha) (hj.trans hd)).2.2.2
    push_cast [Rat.cast_max] at E
    rw [stop_B42]
    exact E

def Ann:NNReal:=⟨(a:ℝ),by norm_num [a]⟩
def Dnn:NNReal:=⟨(d:ℝ),by norm_num [d]⟩
def Bnn:NNReal:=⟨(B:ℝ),by norm_num [B]⟩
def high (i:Fin 50):Prop:=i.val<15
instance (i:Fin 50):Decidable (high i):=by unfold high;infer_instance
def c42(i:Fin 50):NNReal:=if i=1 then Bnn else if high i then Ann else Dnn
def U42:Finset (Fin 50):=((univ:Finset (Fin 50)).erase 0).erase 1

theorem counts42 : groupCount high U42=13 ∧ groupCount (fun i=>¬high i) U42= 35:=by decide

theorem actual_group42 :
    let G:=oneRandomStages (F42) c42 (0:Fin 50)
    hiddenOrder G=(hb 13 35:ℝ) ∧ revealedOrder G=(rb 13 35:ℝ) ∧
    (activeSet (F42) (B:ℝ) c42 U42).card=48:=by
  dsimp only
  let G:=oneRandomStages (F42) c42 (0:Fin 50)
  have xu:(0:Fin 50)∉U42:=by simp [U42]
  have bu:(1:Fin 50)∉U42:=by simp [U42]
  have cb:c42 1=Bnn:=by simp [c42]
  have hc:∀ k∈U42,c42 k=if high k then Ann else Dnn:=by
    intro k hk
    simp [c42,(mem_erase.mp hk).1]
  have ad:Dnn≤Ann:=by
    change (d:ℝ)≤(a:ℝ);norm_num [a,d]
  have bounds:∀ i∈U42,(c42 i:ℝ)≤(c42 1:ℝ):=by
    intro i hi
    rw [hc i hi,cb]
    split <;> norm_num [Ann,Dnn,Bnn,a,d,B]
  let M:=actualRecurrences (F42) affineShape c42 0 1 (by decide) U42 xu bu bounds
  let T:GroupTable (F42) (Ann:ℝ) (Dnn:ℝ) (c42 1:ℝ) (groupCount high U42) (groupCount (fun i=>¬high i) U42):=table42 _ _ counts42.1.le (counts42.2.le.trans (by decide))
  have E:=group_table_exact M high Ann Dnn ad hc T U42 Subset.rfl
  -- avoid dependent rewriting of the table by reducing its projections.
  have HH:M.HB U42=(hb (groupCount high U42) (groupCount (fun i=>¬high i) U42):ℝ):=by
    simpa [T,table42] using E.2.2.1
  have RR:M.RB U42=(rb (groupCount high U42) (groupCount (fun i=>¬high i) U42):ℝ):=by
    simpa [T,table42] using E.2.2.2
  rw [counts42.1,counts42.2] at HH RR
  have full:insert (1:Fin 50) (insert 0 U42)=univ:=by
    ext i;simp [U42];tauto
  change hidSet G (insert 1 (insert 0 U42))=(hb 13 35:ℝ) at HH
  change revTest G id (insert 1 (insert 0 U42))=(rb 13 35:ℝ) at RR
  rw [full] at HH RR
  have active:activeSet (F42) (B:ℝ) c42 U42=U42:=by
    ext i
    rw [active_mem]
    constructor
    · exact And.left
    · intro hi
      refine ⟨hi,?_⟩
      rw [hc i hi]
      split
      · change (B:ℝ)≤F42 (a:ℝ)
        rw [stop42] <;> norm_num [a,B]
      · change (B:ℝ)≤F42 (d:ℝ)
        rw [stop42] <;> norm_num [d,B]
  refine ⟨?_,?_,?_⟩
  · simpa [hiddenOrder,hidSet] using HH
  · simpa [revealedOrder,revTest] using RR
  · rw [active]
    decide

#print axioms actual_group42
end Affine48
end
end HeterogeneousSure
end OrderValue
