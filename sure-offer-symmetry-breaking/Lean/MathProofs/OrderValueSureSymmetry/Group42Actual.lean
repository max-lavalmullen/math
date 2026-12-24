import MathProofs.OrderValueSureSymmetry.GroupedRecurrences
import MathProofs.OrderValueSureSymmetry.Group42Table
import MathProofs.OrderValueHeterogeneousSure.RepeatedActual
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
namespace Group42
set_option maxHeartbeats 0

def X42:Law 2:=spike (1/10000) (by norm_num) (by norm_num)

theorem stop42 (t:ℝ)(ht:0≤t)(hT:t≤10000):stop X42 t=1+(1-1/10000)*t:=by
  unfold X42
  apply spike_stop
  · exact ht
  · norm_num
    exact hT

theorem stop_top42 (i j:ℕ):
    stop X42 (groupTop (a:ℝ) (d:ℝ) i j)=((f (top i j):ℚ):ℝ):=by
  unfold groupTop top
  split_ifs <;> rw [stop42] <;> norm_num [a,d,f]

theorem stop_B42:stop X42 (B:ℝ)=(f B:ℚ):=by
  rw [stop42] <;> norm_num [B,f]

def table42 (A D:ℕ)(ha:A≤11)(hd:D≤31):GroupTable (stop X42) (a:ℝ) (d:ℝ) (B:ℝ) A D where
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
def high (i:Fin 44):Prop:=i.val<13
instance (i:Fin 44):Decidable (high i):=by unfold high;infer_instance
def c42(i:Fin 44):NNReal:=if i=1 then Bnn else if high i then Ann else Dnn
def U42:Finset (Fin 44):=((univ:Finset (Fin 44)).erase 0).erase 1

theorem counts42 : groupCount high U42=11 ∧ groupCount (fun i=>¬high i) U42=31:=by decide

theorem actual_group42 :
    let G:=oneRandomStages (stop X42) c42 (0:Fin 44)
    hiddenOrder G=(hb 11 31:ℝ) ∧ revealedOrder G=(rb 11 31:ℝ) ∧
    (activeSet (stop X42) (B:ℝ) c42 U42).card=42:=by
  dsimp only
  let G:=oneRandomStages (stop X42) c42 (0:Fin 44)
  have xu:(0:Fin 44)∉U42:=by simp [U42]
  have bu:(1:Fin 44)∉U42:=by simp [U42]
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
  let M:=actualRecurrences (stop X42) (finite_stage_shape X42) c42 0 1 (by decide) U42 xu bu bounds
  let T:GroupTable (stop X42) (Ann:ℝ) (Dnn:ℝ) (c42 1:ℝ) (groupCount high U42) (groupCount (fun i=>¬high i) U42):=table42 _ _ counts42.1.le counts42.2.le
  have E:=group_table_exact M high Ann Dnn ad hc T U42 Subset.rfl
  -- avoid dependent rewriting of the table by reducing its projections.
  have HH:M.HB U42=(hb (groupCount high U42) (groupCount (fun i=>¬high i) U42):ℝ):=by
    simpa [T,table42] using E.2.2.1
  have RR:M.RB U42=(rb (groupCount high U42) (groupCount (fun i=>¬high i) U42):ℝ):=by
    simpa [T,table42] using E.2.2.2
  rw [counts42.1,counts42.2] at HH RR
  have full:insert (1:Fin 44) (insert 0 U42)=univ:=by
    ext i;simp [U42];tauto
  change hidSet G (insert 1 (insert 0 U42))=(hb 11 31:ℝ) at HH
  change revTest G id (insert 1 (insert 0 U42))=(rb 11 31:ℝ) at RR
  rw [full] at HH RR
  have active:activeSet (stop X42) (B:ℝ) c42 U42=U42:=by
    ext i
    rw [active_mem]
    constructor
    · exact And.left
    · intro hi
      refine ⟨hi,?_⟩
      rw [hc i hi]
      split
      · change (B:ℝ)≤stop X42 (a:ℝ)
        rw [stop42] <;> norm_num [a,B]
      · change (B:ℝ)≤stop X42 (d:ℝ)
        rw [stop42] <;> norm_num [d,B]
  refine ⟨?_,?_,?_⟩
  · simpa [hiddenOrder,hidSet] using HH
  · simpa [revealedOrder,revTest] using RR
  · rw [active]
    decide

theorem max_repeated_42 (k:ℕ)(hk:k≤42):loss 42 k≤loss 42 7:=by
  rw [loss_closed _ _ hk,loss_closed _ _ (by decide)]
  interval_cases k <;> norm_num

theorem heterogeneous_42_beats_repeated :
    let G:=oneRandomStages (stop X42) c42 (0:Fin 44)
    0<revealedOrder G ∧ (activeSet (stop X42) (B:ℝ) c42 U42).card=42 ∧
    hiddenOrder G<(1-loss 42 7)*revealedOrder G:=by
  dsimp only
  have H:=actual_group42
  rw [H.1,H.2.1]
  refine ⟨?_,H.2.2,?_⟩
  · rw [r_final];norm_num
  · have L:loss 42 7=(273/36851:ℝ):=by rw [loss_closed _ _ (by decide)];norm_num
    rw [L]
    rw [h_final,r_final]
    norm_num

/-- The comparison is with the entire repeated-lower-sure family,
not just a numerical optimization of a selected Bernoulli example. -/
theorem every_repeated_42_bound {n:ℕ}(X:Law n)(a b:ℝ)(ha:0≤a)(hab:a≤b):
    (1-loss 42 7)*revealedFamily X a b 42≤hiddenFamily X a b 42:=
  family_bound 42 7 (by decide) max_repeated_42 X a b ha hab

#print axioms actual_group42
#print axioms max_repeated_42
#print axioms heterogeneous_42_beats_repeated
#print axioms every_repeated_42_bound
end Group42
end
end HeterogeneousSure
end OrderValue
