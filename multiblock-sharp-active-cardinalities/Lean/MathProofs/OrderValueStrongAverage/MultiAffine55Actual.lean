import MathProofs.OrderValueStrongAverage.MultiAffine55Checks
import MathProofs.OrderValueStrongAverage.MultiWitnessBase
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace MultiAffine55
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def valuesNN(j:Fin 4):NNReal:=⟨(values j:ℝ),by fin_cases j <;> norm_num [values]⟩
def Bnn:NNReal:=⟨(B:ℝ),by norm_num [B]⟩
theorem sorted_values:Antitone valuesNN:=by
  intro i j hij
  change i.val≤j.val at hij
  change (values j:ℝ)≤(values i:ℝ)
  fin_cases i <;> fin_cases j <;> norm_num [values] at hij ⊢
theorem cast_values (j:Fin 4):(valuesNN j:ℝ)=(values j:ℝ):=rfl
theorem stage_top (k:Fin 4→ℕ):affineStage (groupMultiTop valuesNN k)=(f (orderedGroupTopQ values k):ℝ):=by
  rw [orderedGroupTop_eq values valuesNN k sorted_values cast_values]
  simp [affineStage,f]
theorem stage_B:affineStage (B:ℝ)=(f B:ℝ):=by simp [affineStage,f]

def tableFor (K:Fin 4→ℕ)(hK:∀ j,K j≤caps j):MultiGroupTable affineStage valuesNN (B:ℝ) K where
  H k:=(h k:ℝ)
  R k:=(r k:ℝ)
  HB k:=(hb k:ℝ)
  RB k:=(rb k:ℝ)
  h_rec:=by
    intro k hk
    have E:=congrArg (fun z:ℚ=>(z:ℝ)) (all_checks k (fun j=>(hk j).trans (hK j))).1
    push_cast [Rat.cast_max] at E
    rw [stage_top]
    simpa [pred,cast_values] using E
  r_rec:=by
    intro k hk
    have E:=congrArg (fun z:ℚ=>(z:ℝ)) (all_checks k (fun j=>(hk j).trans (hK j))).2.1
    push_cast [Rat.cast_max] at E
    rw [stage_top]
    simpa [pred] using E
  hb_rec:=by
    intro k hk
    have E:=congrArg (fun z:ℚ=>(z:ℝ)) (all_checks k (fun j=>(hk j).trans (hK j))).2.2.1
    push_cast [Rat.cast_max] at E
    rw [stage_B]
    simpa [pred,cast_values] using E
  rb_rec:=by
    intro k hk
    have E:=congrArg (fun z:ℚ=>(z:ℝ)) (all_checks k (fun j=>(hk j).trans (hK j))).2.2.2
    push_cast [Rat.cast_max] at E
    rw [stage_B]
    simpa [pred] using E

def g:Fin 57→Fin 4:=![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
def c(i:Fin 57):NNReal:=if i=1 then Bnn else valuesNN (g i)
def U:Finset (Fin 57):=((univ:Finset (Fin 57)).erase 0).erase 1

theorem counts:groupCounts g U=caps:=by
  funext j
  fin_cases j <;> decide +kernel

theorem c_one:(c 1:ℝ)=(B:ℝ):=by simp [c,Bnn]
theorem value_bounds:∀ j:Fin 4,1≤(valuesNN j:ℝ) ∧ (valuesNN j:ℝ)≤(B:ℝ):=by
  intro j
  fin_cases j <;> norm_num [valuesNN,values,B]
theorem c_bounds:∀ i∈U,1≤(c i:ℝ) ∧ (c i:ℝ)≤c 1:=by
  intro i hi
  rw [c_one]
  simpa [c,(mem_erase.mp hi).1] using value_bounds (g i)
theorem actual_group:
    let G:=oneRandomStages affineStage c (0:Fin 57)
    hiddenOrder G=(hb caps:ℝ) ∧ revealedOrder G=(rb caps:ℝ):=by
  dsimp only
  let G:=oneRandomStages affineStage c (0:Fin 57)
  have xu:(0:Fin 57)∉U:=by simp [U]
  have bu:(1:Fin 57)∉U:=by simp [U]
  have hc:∀ i∈U,c i=valuesNN (g i):=by
    intro i hi
    simp [c,(mem_erase.mp hi).1]
  have bounds:∀ i∈U,(c i:ℝ)≤(c 1:ℝ):=fun i hi=>(c_bounds i hi).2
  let M:=actualRecurrences affineStage affineStage_shape c 0 1 (by decide) U xu bu bounds
  let T:MultiGroupTable affineStage valuesNN (c 1:ℝ) (groupCounts g U):=
    tableFor _ (fun j=>by rw [counts])
  have E:=multi_group_table_exact M g valuesNN hc T U Subset.rfl
  have HH:M.HB U=(hb (groupCounts g U):ℝ):=by simpa [T,tableFor] using E.2.2.1
  have RR:M.RB U=(rb (groupCounts g U):ℝ):=by simpa [T,tableFor] using E.2.2.2
  rw [counts] at HH RR
  have full:insert (1:Fin 57) (insert 0 U)=univ:=by
    ext i;simp [U];tauto
  change hidSet G (insert 1 (insert 0 U))=(hb caps:ℝ) at HH
  change revTest G id (insert 1 (insert 0 U))=(rb caps:ℝ) at RR
  rw [full] at HH RR
  exact ⟨by simpa [hiddenOrder,hidSet] using HH,by simpa [revealedOrder,revTest] using RR⟩

theorem actual_near (ε:ℝ)(he:0<ε):
    ∃ (X:Law 2),
      let G:=oneRandomStages (stop X) c (0:Fin 57)
      0<revealedOrder G ∧ (activeSet (stop X) (c 1:ℝ) c U).card=55 ∧
        hiddenOrder G/revealedOrder G<(5724643057345345367410569/5758487109347072405905600:ℝ)+ε:=by
  have R:2<revealedOrder (oneRandomStages affineStage c (0:Fin 57)):=by
    rw [actual_group.2,r_final];norm_num
  have H:hiddenOrder (oneRandomStages affineStage c (0:Fin 57))=
    (5724643057345345367410569/5758487109347072405905600:ℝ)*revealedOrder (oneRandomStages affineStage c (0:Fin 57)):=by
    rw [actual_group.1,actual_group.2,h_final,r_final];norm_num
  obtain ⟨X,hR,hA,hH⟩:=affine_actual_near_base c 0 1 (by decide) (5724643057345345367410569/5758487109347072405905600:ℝ)
    (by norm_num) (by norm_num) (by rw [c_one];norm_num [B]) U rfl c_bounds R H ε he
  refine ⟨X,hR,?_,hH⟩
  rw [hA]
  decide

#print axioms actual_group
#print axioms actual_near
end
end MultiAffine55
end StrongAverage
end HeterogeneousSure
end OrderValue
