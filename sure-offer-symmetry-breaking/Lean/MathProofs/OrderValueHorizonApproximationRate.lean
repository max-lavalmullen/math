import MathProofs.OrderValueHorizonEscape
namespace OrderValue
open MeasureTheory Filter Topology Set Finset
noncomputable section
set_option maxHeartbeats 1500000

theorem freeStage_upper {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(i:Fin n){t:ℝ}(ht:0≤t):
    momStage D i t≤m i+t:=by
  unfold momStage
  calc
    _ ≤ ∑ j,(D.2.1 i j+D.1 i j*t):=by
      apply sum_le_sum
      intro j hj
      exact max_le (le_add_of_nonneg_right (mul_nonneg (free_coords h i j).1.1 ht))
        (le_add_of_nonneg_left (free_coords h i j).2.1.1)
    _ = _ :=by rw [sum_add_distrib,←sum_mul,show (∑ j,D.1 i j)=1 from (free_sums h i).1,show (∑ j,D.2.1 i j)=m i from (free_sums h i).2,one_mul]

theorem freeStage_nonneg {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(i:Fin n)(t:ℝ):0≤momStage D i t:=by
  exact sum_nonneg (fun j _=>(free_coords h i j).2.1.1.trans (le_max_left _ _))

theorem freeStage_lip {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(i:Fin n)(t u:ℝ):
    |momStage D i t-momStage D i u|≤|t-u|:=by
  unfold momStage
  rw [←sum_sub_distrib]
  calc
    _ ≤ ∑ j,|max (D.2.1 i j) (D.1 i j*t)-max (D.2.1 i j) (D.1 i j*u)|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑ j,D.1 i j*|t-u|:=by
      apply sum_le_sum
      intro j hj
      have A:=abs_max_sub_max_le_max (D.2.1 i j) (D.1 i j*t) (D.2.1 i j) (D.1 i j*u)
      rw [sub_self,abs_zero,max_eq_right (abs_nonneg (D.1 i j*t-D.1 i j*u)),←mul_sub,abs_mul,abs_of_nonneg (free_coords h i j).1.1] at A
      exact A
    _ = _ :=by rw [←sum_mul,show (∑ j,D.1 i j)=1 from (free_sums h i).1,one_mul]

theorem freeCurve_admissible {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(hk:0<k){e:ℝ}(he:0<e)(he':e≤1):
    freeCurve D e∈freeAdmissible m:=by
  let W:=freeRealLaw h hk he he'
  have A:freeData W=freeCurve D e:=by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · funext i j
        change (freeCurve D e).1 i j*(D.2.1 i j/(freeCurve D e).1 i j)=D.2.1 i j
        field_simp [(freeCurve_positive h hk he he' i j).ne']
      · funext i j
        exact (free_coords h i j).2.2.symm
  rw [←A]
  exact freeData_admissible m W (fun i=>freeRealLaw_mean h hk he he' i)

theorem freeCurve_stage_error {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(hk:0<k){e:ℝ}(he:0<e)(he':e≤1)
    (i:Fin n){t:ℝ}(ht:0≤t):
    |momStage (freeCurve D e) i t-momStage D i t|≤2*e*t:=by
  have K:(0:ℝ)<k:=by exact_mod_cast hk
  unfold momStage
  rw [←sum_sub_distrib]
  calc
    _ ≤ ∑ j,|max ((freeCurve D e).2.1 i j) ((freeCurve D e).1 i j*t)-max (D.2.1 i j) (D.1 i j*t)|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑ j,e*(D.1 i j+1/(k:ℝ))*t:=by
      apply sum_le_sum
      intro j hj
      change |max (D.2.1 i j) (((1-e)*D.1 i j+e/(k:ℝ))*t)-max (D.2.1 i j) (D.1 i j*t)|≤_
      have A:=abs_max_sub_max_le_max (D.2.1 i j) (((1-e)*D.1 i j+e/(k:ℝ))*t) (D.2.1 i j) (D.1 i j*t)
      rw [sub_self,abs_zero,max_eq_right (abs_nonneg (((1-e)*D.1 i j+e/(k:ℝ))*t-D.1 i j*t))] at A
      apply A.trans
      rw [show ((1-e)*D.1 i j+e/(k:ℝ))*t-D.1 i j*t=e*(1/(k:ℝ)-D.1 i j)*t by ring,abs_mul,abs_mul,abs_of_nonneg he.le,abs_of_nonneg ht]
      apply mul_le_mul_of_nonneg_right _ ht
      apply mul_le_mul_of_nonneg_left _ he.le
      apply abs_le.mpr
      constructor <;> linarith [(free_coords h i j).1.1,(show 0≤(1:ℝ)/k by positivity)]
    _ = _ :=by
      rw [←sum_mul,←mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,show (∑ j,D.1 i j)=1 from (free_sums h i).1]
      have E:(k:ℝ)*(1/(k:ℝ))=1:=by field_simp [K.ne']
      rw [E]
      ring

/-- All continuations are nonnegative and at most fuel times an upper
bound on the individual means. -/
theorem hidden_stage_bounds {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m){M:ℝ}(hM:0≤M)(hm:∀ i,m i≤M)
    (l:ℕ)(S:Finset (Fin n)):
    0≤hiddenStage (momStage D) l S ∧ hiddenStage (momStage D) l S≤l*M:=by
  induction l generalizing S with
  | zero=>simp [hiddenStage]
  | succ l ih=>
    simp only [hiddenStage,Nat.cast_succ]
    constructor
    · exact div_nonneg (sum_nonneg (fun i _=>freeStage_nonneg h i _)) (Nat.cast_nonneg _)
    · by_cases T:S.card=0
      · have E:S=∅:=card_eq_zero.mp T
        simp [E] <;> positivity
      · have C:(0:ℝ)<S.card:=by exact_mod_cast Nat.pos_of_ne_zero T
        apply (div_le_iff₀ C).2
        calc
          _ ≤ ∑ i∈S,((l:ℝ)+1)*M:=by
            apply sum_le_sum
            intro i hi
            have H:=ih (S.erase i)
            have U:=freeStage_upper h i H.1
            linarith only [U,H.2,hm i]
          _ = _ :=by rw [sum_const,nsmul_eq_mul]; ring

theorem revealed_stage_bounds {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m){M:ℝ}(hM:0≤M)(hm:∀ i,m i≤M)(L:List (Fin n)):
    0≤revealedStage (momStage D) L ∧ revealedStage (momStage D) L≤L.length*M:=by
  induction L with
  | nil=>simp [revealedStage]
  | cons i L ih=>
    simp only [revealedStage,List.length_cons,Nat.cast_succ]
    exact ⟨freeStage_nonneg h _ _,by linarith only [freeStage_upper h i ih.1,ih.2,hm i]⟩

/-- Uniform stage perturbation accumulates at most linearly in the number
of stages. The error bound is evaluated only within the reachable cutoffs. -/
theorem hidden_stage_perturbation {n k:ℕ}{m:Fin n→ℝ}{D E:HorizonMomentData n k}
    (hD:D∈freeAdmissible m)(hE:E∈freeAdmissible m){M A:ℝ}(hM:0≤M)(hm:∀ i,m i≤M)(hA:0≤A)
    (N:ℕ)(stage:∀ i t,0≤t→t≤N*M→|momStage E i t-momStage D i t|≤A)
    (l:ℕ)(hl:l≤N)(S:Finset (Fin n)):
    |hiddenStage (momStage E) l S-hiddenStage (momStage D) l S|≤l*A:=by
  induction l generalizing S with
  | zero=>simp [hiddenStage]
  | succ l ih=>
    simp only [hiddenStage,Nat.cast_succ,←sub_div,abs_div,abs_of_nonneg (show (0:ℝ)≤S.card from Nat.cast_nonneg _),←sum_sub_distrib]
    by_cases C:S.card=0
    · have E0:S=∅:=card_eq_zero.mp C
      simp [E0] <;> positivity
    · have CP:(0:ℝ)<S.card:=by exact_mod_cast Nat.pos_of_ne_zero C
      apply (div_le_iff₀ CP).2
      calc
        _ ≤ ∑ i∈S,|momStage E i (hiddenStage (momStage E) l (S.erase i))-momStage D i (hiddenStage (momStage D) l (S.erase i))|:=abs_sum_le_sum_abs _ _
        _ ≤ ∑ i∈S,((l:ℝ)+1)*A:=by
          apply sum_le_sum
          intro i hi
          let t:=hiddenStage (momStage D) l (S.erase i)
          let u:=hiddenStage (momStage E) l (S.erase i)
          have B:=hidden_stage_bounds hD hM hm l (S.erase i)
          have L:(l:ℝ)≤N:=by exact_mod_cast (show l≤N by omega)
          have T:t≤N*M:=B.2.trans (mul_le_mul_of_nonneg_right L hM)
          have I:=ih (by omega) (S.erase i)
          have LA:=freeStage_lip hE i u t
          have ST:=stage i t B.1 T
          have triangle:|momStage E i u-momStage D i t|≤|momStage E i u-momStage E i t|+|momStage E i t-momStage D i t|:=abs_sub_le _ _ _
          change |momStage E i u-momStage D i t|≤_
          change |u-t|≤(l:ℝ)*A at I
          exact triangle.trans (by linarith only [LA,ST,I])
        _ = _ :=by rw [sum_const,nsmul_eq_mul]; ring

theorem revealed_stage_perturbation {n k:ℕ}{m:Fin n→ℝ}{D E:HorizonMomentData n k}
    (hD:D∈freeAdmissible m)(hE:E∈freeAdmissible m){M A:ℝ}(hM:0≤M)(hm:∀ i,m i≤M)(hA:0≤A)
    (N:ℕ)(stage:∀ i t,0≤t→t≤N*M→|momStage E i t-momStage D i t|≤A)
    (L:List (Fin n))(hl:L.length≤N):
    |revealedStage (momStage E) L-revealedStage (momStage D) L|≤L.length*A:=by
  induction L with
  | nil=>simp [revealedStage]
  | cons i L ih=>
    simp only [revealedStage,List.length_cons,Nat.cast_succ]
    let t:=revealedStage (momStage D) L
    let u:=revealedStage (momStage E) L
    have B:=revealed_stage_bounds hD hM hm L
    have L0:(L.length:ℝ)≤N:=by exact_mod_cast (show L.length≤N by simp at hl; omega)
    have T:t≤N*M:=B.2.trans (mul_le_mul_of_nonneg_right L0 hM)
    have I:=ih (by simp at hl; omega)
    have LA:=freeStage_lip hE i u t
    have ST:=stage i t B.1 T
    have triangle:|momStage E i u-momStage D i t|≤|momStage E i u-momStage E i t|+|momStage E i t-momStage D i t|:=abs_sub_le _ _ _
    change |momStage E i u-momStage D i t|≤_
    change |u-t|≤(L.length:ℝ)*A at I
    exact triangle.trans (by linarith only [LA,ST,I])

theorem freeValues_error {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(hk:0<k){e M:ℝ}(he:0<e)(he':e≤1)(hM:0≤M)(hm:∀ i,m i≤M):
    |momHidden (freeCurve D e)-momHidden D|≤2*e*(n:ℝ)^2*M ∧
    |momRevealed (freeCurve D e)-momRevealed D|≤2*e*(n:ℝ)^2*M:=by
  let E:=freeCurve D e
  have Egood:=freeCurve_admissible h hk he he'
  let A:=2*e*(n:ℝ)*M
  have hA:0≤A:=by dsimp [A]; positivity
  have S (i:Fin n)(t:ℝ)(ht:0≤t)(hT:t≤n*M):|momStage E i t-momStage D i t|≤A:=by
    exact (freeCurve_stage_error h hk he he' i ht).trans (by dsimp [A]; nlinarith only [mul_le_mul_of_nonneg_left hT (show 0≤2*e by positivity)])
  have en:(n:ℝ)*A=2*e*(n:ℝ)^2*M:=by dsimp [A]; ring
  constructor
  · rw [←en]
    exact hidden_stage_perturbation h Egood hM hm hA n S n le_rfl Finset.univ
  · rw [←en]
    unfold momRevealed revealedOrder
    rw [←sub_div,abs_div,abs_of_nonneg (by positivity:(0:ℝ)≤n.factorial)]
    have fact:(0:ℝ)<n.factorial:=by positivity
    apply (div_le_iff₀ fact).2
    let L:=((Finset.univ:Finset (Fin n)).toList.permutations)
    have H (l:List (Fin n))(hl:l∈L):
        |revealedStage (momStage E) l-revealedStage (momStage D) l|≤(n:ℝ)*A:=by
      have P:l.length=n:=by simpa using (List.mem_permutations.mp hl).length_eq
      have T:=revealed_stage_perturbation h Egood hM hm hA n S l P.le
      simpa only [P] using T
    have B (L':List (List (Fin n))) (h':∀ l∈L',
        |revealedStage (momStage E) l-revealedStage (momStage D) l|≤(n:ℝ)*A):
        |(L'.map (revealedStage (momStage E))).sum-(L'.map (revealedStage (momStage D))).sum|≤(n:ℝ)*A*L'.length:=by
      induction L' with
      | nil=>simp
      | cons l L' ih=>
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
        rw [show revealedStage (momStage E) l+(List.map (revealedStage (momStage E)) L').sum-
          (revealedStage (momStage D) l+(List.map (revealedStage (momStage D)) L').sum)=
          (revealedStage (momStage E) l-revealedStage (momStage D) l)+
          ((List.map (revealedStage (momStage E)) L').sum-(List.map (revealedStage (momStage D)) L').sum) by ring]
        exact (abs_add_le _ _).trans (by linarith only [h' l (by simp),ih (fun l hl=>h' l (by simp [hl]))])
    have P:L.length=n.factorial:=by simp [L,List.length_permutations]
    simpa only [P] using B L H

/-- Each compactified attainable value pair is uniformly approximable
by an ordinary finite model with a *prescribed* sufficiently large payoff
ceiling. Explicit bounds for both values, at fixed means. -/
theorem compactified_bounded_approximation {n:ℕ}{m:Fin n→ℝ}
    (D:HorizonMomentData n (horizonSize n))(h:D∈freeAdmissible m)
    {M B:ℝ}(hM:0<M)(hm:∀ i,m i≤M)(hB:(horizonSize n:ℝ)*M≤B):
    ∃ W:Fin n→Law (horizonSize n),
      (∀ i,mu (W i)=m i) ∧ (∀ i j,(W i).x j≤B) ∧
      |hiddenOrder (fun i=>stop (W i))-momHidden D|≤2*(horizonSize n:ℝ)*(n:ℝ)^2*M^2/B ∧
      |revealedOrder (fun i=>stop (W i))-momRevealed D|≤2*(horizonSize n:ℝ)*(n:ℝ)^2*M^2/B:=by
  let k:=horizonSize n
  have hk:0<k:=horizonSize_pos n
  have K:(0:ℝ)<k:=by exact_mod_cast hk
  have B0:0<B:=(mul_pos K hM).trans_le hB
  let e:ℝ:=(k:ℝ)*M/B
  have e0:0<e:=div_pos (mul_pos K hM) B0
  have e1:e≤1:=(div_le_one B0).2 hB
  let W:=freeRealLaw h hk e0 e1
  refine ⟨W,fun i=>freeRealLaw_mean h hk e0 e1 i,?_,?_⟩
  · intro i j
    have S:=freeRealLaw_bound h hk e0 e1 i j
    refine S.trans ?_
    apply (div_le_iff₀ e0).2
    have E:B*e=(k:ℝ)*M:=by dsimp [e]; field_simp <;> ring
    rw [E]
    exact mul_le_mul_of_nonneg_left (hm i) K.le
  · have H:=freeValues_error h hk e0 e1 hM.le hm
    have S:(fun i=>stop (W i))=momStage (freeCurve D e):=freeRealLaw_stage h hk e0 e1
    rw [S]
    have R:2*e*(n:ℝ)^2*M=2*(k:ℝ)*(n:ℝ)^2*M^2/B:=by dsimp [e]; field_simp <;> ring
    rw [R] at H
    exact H

#print axioms compactified_bounded_approximation
#print axioms freeCurve_stage_error
#print axioms hidden_stage_perturbation
#print axioms revealed_stage_perturbation
end
end OrderValue
