import MathProofs.OrderValueHeterogeneousSure.Repeated
import MathProofs.OrderValueHeterogeneousSure.CardinalityWitness
import MathProofs.OrderValueHeterogeneousSure.SpikeActive
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section

def repeatedSure {m:ℕ}(b:Fin (m+2))(B:NNReal)(i:Fin (m+2)):NNReal:=
  if i=b then B else 1

/-- The repeated low-sure model is precisely the scalar family previously
analyzed; no surrogate family is substituted for the full permutation game. -/
theorem actual_repeated_family (m:ℕ)(X:Law 2)(B:NNReal)
    (b1:(1:ℝ)≤B)(hA:yLow X 1≤B)(hB:B≤yHigh X 1):
    let x:Fin (m+2):=⟨0,by omega⟩
    let b:Fin (m+2):=⟨1,by omega⟩
    let c:=repeatedSure b B
    let G:=oneRandomStages (stop X) c x
    hiddenOrder G=hiddenFamily X 1 B m ∧
    revealedOrder G=revealedFamily X 1 B m ∧
    (activeSet (stop X) B c (((univ:Finset (Fin (m+2))).erase x).erase b)).card=m:=by
  dsimp only
  let x:Fin (m+2):=⟨0,by omega⟩
  let b:Fin (m+2):=⟨1,by omega⟩
  let c:=repeatedSure b B
  let G:=oneRandomStages (stop X) c x
  let U:=((univ:Finset (Fin (m+2))).erase x).erase b
  have bx:b≠x:=by intro e;have J:=congrArg Fin.val e;change (1:ℕ)=0 at J;omega
  have xu:x∉U:=by simp [U]
  have bu:b∉U:=by simp [U]
  have cb:c b=B:=by simp [c,repeatedSure]
  have const:∀ i∈U,c i=(1:NNReal):=by
    intro i hi
    simp [c,repeatedSure,(mem_erase.mp hi).1]
  have bounds:∀ i∈U,(c i:ℝ)≤(c b:ℝ):=by
    intro i hi;rw [const i hi,cb]; exact_mod_cast b1
  let M:=actualRecurrences (stop X) (finite_stage_shape X) c x b bx U xu bu bounds
  have A: yLow X 1≤(c b:ℝ):=by rw [cb];exact hA
  have D: (c b:ℝ)≤yHigh X 1:=by rw [cb];exact hB
  have H:=repeated_HB X M (1:NNReal) const U Subset.rfl bounds ((le_max_right _ _).trans A)
  have R:=repeated_RB X M (1:NNReal) const U Subset.rfl A D
  have cardU:U.card=m:=by
    have Bmem:b∈(univ:Finset (Fin (m+2))).erase x:=by simp [bx]
    simp [U,card_erase_of_mem Bmem,card_erase_of_mem (mem_univ x)]
  have E:insert b (insert x U)=(univ:Finset (Fin (m+2))):=by ext i; simp [U];tauto
  have act:activeSet (stop X) B c U=U:=by
    ext i;rw [active_mem]
    constructor
    · exact And.left
    · intro hi; refine ⟨hi,?_⟩
      rw [const i hi];exact hB
  change hidSet G (insert b (insert x U))=hiddenFamily X 1 (c b) U.card at H
  change revTest G id (insert b (insert x U))=revealedFamily X 1 (c b) U.card at R
  rw [E,cb,cardU] at H R
  refine ⟨?_,?_,?_⟩
  · simpa [hidSet,hiddenOrder] using H
  · simpa [revTest,revealedOrder] using R
  · change (activeSet (stop X) B c U).card=m
    rw [act,cardU]

theorem actual_repeated_near (m j:ℕ)(ε:ℝ)(he:0<ε):
    ∃ (X:Law 2)(B:NNReal),
      let x:Fin (m+2):=⟨0,by omega⟩
      let b:Fin (m+2):=⟨1,by omega⟩
      let c:=repeatedSure b B
      let G:=oneRandomStages (stop X) c x
      0<revealedOrder G ∧
      (activeSet (stop X) B c (((univ:Finset (Fin (m+2))).erase x).erase b)).card=m ∧
      hiddenOrder G/revealedOrder G<1-loss m j+ε:=by
  obtain ⟨X,z,z1,hA,hB,Rpos,H⟩:=spike_family_near_active m j ε he
  let B:NNReal:=⟨z,by linarith⟩
  have E:=actual_repeated_family m X B z1 hA hB
  dsimp only at E
  refine ⟨X,B,?_⟩
  dsimp only
  refine ⟨?_,E.2.2,?_⟩
  · rw [E.2.1];exact Rpos
  · rw [E.1,E.2.1]
    exact (div_lt_iff₀ Rpos).mpr H

/-- Sharpness of the uniform 2/5 first-order coefficient along m=k². -/
theorem square_active_sharpness (k:ℕ)(hk:1≤k)(ε:ℝ)(he:0<ε):
    ∃ (X:Law 2)(B:NNReal),
      let m:=k*k
      let x:Fin (m+2):=⟨0,by omega⟩
      let b:Fin (m+2):=⟨1,by omega⟩
      let c:=repeatedSure b B
      let G:=oneRandomStages (stop X) c x
      0<revealedOrder G ∧
      (activeSet (stop X) B c (((univ:Finset (Fin (m+2))).erase x).erase b)).card=m ∧
      (2/5:ℝ)-2/(k:ℝ)-ε< (m:ℝ)*(1-hiddenOrder G/revealedOrder G):=by
  let m:=k*k
  let η:=ε/((m:ℝ)+1)
  have ep:0<η:=by dsimp [η];positivity
  obtain ⟨X,B,hR,hcard,H⟩:=actual_repeated_near m k η ep
  let x:Fin (m+2):=⟨0,by omega⟩
  let b:Fin (m+2):=⟨1,by omega⟩
  let c:=repeatedSure b B
  let G:=oneRandomStages (stop X) c x
  have mp:0<(m:ℝ):=by dsimp [m];exact_mod_cast (show 0<k*k by positivity)
  have bound:=square_loss_scaled_lower k hk
  change (2/5:ℝ)-2/(k:ℝ)≤(m:ℝ)*loss m k at bound
  have err:(m:ℝ)*η<ε:=by
    dsimp [η]
    have K:(m:ℝ)+1>0:=by positivity
    rw [←mul_div_assoc]
    apply (div_lt_iff₀ K).mpr
    nlinarith only [he]
  refine ⟨X,B,hR,hcard,?_⟩
  change (2/5:ℝ)-2/(k:ℝ)-ε<(m:ℝ)*(1-hiddenOrder G/revealedOrder G)
  have J:=mul_lt_mul_of_pos_left H mp
  change (m:ℝ)*(hiddenOrder G/revealedOrder G)<(m:ℝ)*(1-loss m k+η) at J
  nlinarith only [bound,err,J]

/-- For exactly two active lower sure offers the upper bound 2/51 is
approached by actual Bernoulli laws. -/
theorem two_active_sharpness (ε:ℝ)(he:0<ε):
    ∃ (X:Law 2)(B:NNReal),
      let x:Fin 4:=0
      let b:Fin 4:=1
      let c:=repeatedSure b B
      let G:=oneRandomStages (stop X) c x
      0<revealedOrder G ∧
      (activeSet (stop X) B c (((univ:Finset (Fin 4)).erase x).erase b)).card=2 ∧
      hiddenOrder G/revealedOrder G<49/51+ε:=by
  obtain ⟨X,B,R,A,H⟩:=actual_repeated_near 2 1 ε he
  have L:loss 2 1=2/51:=by rw [loss_closed _ _ (by norm_num)];norm_num
  rw [L] at H
  refine ⟨X,B,R,A,?_⟩
  convert H using 1 <;> ring

#print axioms actual_repeated_near
#print axioms square_active_sharpness
#print axioms two_active_sharpness
#print axioms actual_repeated_family
end
end HeterogeneousSure
end OrderValue
