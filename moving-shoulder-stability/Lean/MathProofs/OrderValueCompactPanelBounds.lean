import MathProofs.OrderValueNeighbourhoodResult
namespace OrderValue
open Filter Topology Finset Set
noncomputable section

theorem weighted_max_lip {n:ℕ}(w x:Fin n→ℝ)(h:∀ i,0≤w i)(t u:ℝ):
    |offFinite w x t-offFinite w x u|≤(∑ i,w i)*|t-u|:=by
  unfold offFinite
  rw [←sum_sub_distrib,sum_mul]
  calc
    |∑ i,(w i*max (x i) t-w i*max (x i) u)|≤∑ i,|w i*max (x i) t-w i*max (x i) u|:=abs_sum_le_sum_abs _ _
    _≤∑ i,w i*|t-u|:=by
      apply sum_le_sum
      intro i _
      rw [←mul_sub,abs_mul,abs_of_nonneg (h i)]
      exact mul_le_mul_of_nonneg_left (stage_max_lip (x i) t u) (h i)

theorem weighted_max_nonneg {n:ℕ}(w x:Fin n→ℝ)(h:∀ i,0≤w i)(t:ℝ)(ht:0≤t):
    0≤offFinite w x t:=sum_nonneg (fun i _=>mul_nonneg (h i) (ht.trans (le_max_right _ _)))

theorem shiftedFinite_lip {n:ℕ}(w x:Fin n→ℝ)(c e:ℝ)(h:∀ i,0≤w i)(hm:∑ i,w i=1):
    StageLip (shiftedFinite w x c e):=by
  intro t u
  simpa only [shiftedFinite,offFinite,hm,one_mul] using weighted_max_lip w (fun i=>c+e*x i) h t u

theorem shiftedFinite_nonneg {n:ℕ}(w x:Fin n→ℝ)(c e t:ℝ)(h:∀ i,0≤w i)(ht:0≤t):
    0≤shiftedFinite w x c e t:=weighted_max_nonneg w (fun i=>c+e*x i) h t ht

theorem compact_mixture_lip {n:ℕ}(F:ℝ→ℝ)(w x:Fin n→ℝ)(z e:ℝ)(ep:0≤e)
    (wp:∀ i,0≤w i)(W:e*(∑ i,w i)≤1)(L:StageLip F):
    StageLip (fun t=>z+(1-e*(∑ i,w i))*F t+e*offFinite w x t):=by
  intro t u
  rw [show z+(1-e*(∑ i,w i))*F t+e*offFinite w x t-
    (z+(1-e*(∑ i,w i))*F u+e*offFinite w x u)=
    (1-e*(∑ i,w i))*(F t-F u)+e*(offFinite w x t-offFinite w x u) by ring]
  calc
    _≤|(1-e*(∑ i,w i))*(F t-F u)|+|e*(offFinite w x t-offFinite w x u)|:=abs_add_le _ _
    _≤|t-u|:=by
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr W),abs_of_nonneg ep]
      nlinarith only [mul_le_mul_of_nonneg_left (L t u) (sub_nonneg.mpr W),
        mul_le_mul_of_nonneg_left (weighted_max_lip w x wp t u) ep]

theorem compact_mixture_nonneg {n:ℕ}(F:ℝ→ℝ)(w x:Fin n→ℝ)(z e t:ℝ)(zp:0≤z)(ep:0≤e)
    (wp:∀ i,0≤w i)(W:e*(∑ i,w i)≤1)(h:0≤F t)(ht:0≤t):
    0≤z+(1-e*(∑ i,w i))*F t+e*offFinite w x t:=
  add_nonneg (add_nonneg zp (mul_nonneg (sub_nonneg.mpr W) h))
    (mul_nonneg ep (weighted_max_nonneg w x wp t ht))

theorem compact_stage_shape {n:ℕ}(D:FDirection n)(s e K:ℝ)(h:DirectionValid D K)
    (ep:0≤e)(W:∀ i:Fin 3,e*dLam D i≤1)(Q:0≤jQ s+e*dDq D ∧ jQ s+e*dDq D≤1)
    (A:0≤jLo s+e*dDa D):
    (StageLip (compactA s D e) ∧ StageLip (compactB s D e) ∧ StageLip (compactC D e)) ∧
    (∀ t,0≤t→0≤compactA s D e t ∧ 0≤compactB s D e t ∧ 0≤compactC D e t):=by
  have L (i:Fin 4)(c:ℝ):StageLip (dShift D i c e):=shiftedFinite_lip _ _ _ _ (h.regW_nonneg i) (h.regW_mass i)
  have N (i:Fin 4)(c t:ℝ)(ht:0≤t):0≤dShift D i c e t:=shiftedFinite_nonneg _ _ _ _ _ (h.regW_nonneg i) ht
  let B:=fun t=>(1-(jQ s+e*dDq D))*dShift D 1 (jLo s) e t+(jQ s+e*dDq D)*dShift D 2 (jHi s) e t
  have BL:StageLip B:=stage_mix_lip (L 1 _) (L 2 _) Q.1 Q.2
  have BN(t:ℝ)(ht:0≤t):0≤B t:=add_nonneg (mul_nonneg (sub_nonneg.mpr Q.2) (N 1 _ t ht)) (mul_nonneg Q.1 (N 2 _ t ht))
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · exact compact_mixture_lip _ _ _ _ e ep (h.offW_nonneg 0) (W 0) (L 0 0)
  · have H:=compact_mixture_lip B (dOffW D 1) (dOffX D 1) (e*dZB D) e ep (h.offW_nonneg 1) (W 1) BL
    have eq:compactB s D e=fun t=>e*dZB D+(1-e*dLam D 1)*B t+e*dOff D 1 t:=by funext t;unfold compactB B;ring
    rwa [eq]
  · have H:=compact_mixture_lip (dShift D 3 1 e) (dOffW D 2) (dOffX D 2) (e*dZC D) e ep (h.offW_nonneg 2) (W 2) (L 3 1)
    have eq:compactC D e=fun t=>e*dZC D+(1-e*dLam D 2)*dShift D 3 1 e t+e*dOff D 2 t:=by funext t;unfold compactC;ring
    rwa [eq]
  · intro t ht
    refine ⟨compact_mixture_nonneg _ _ _ _ e t A ep (h.offW_nonneg 0) (W 0) (N 0 0 t ht) ht,?_,?_⟩
    · have R:=compact_mixture_nonneg B (dOffW D 1) (dOffX D 1) (e*dZB D) e t (mul_nonneg ep h.zB_nonneg) ep (h.offW_nonneg 1) (W 1) (BN t ht) ht
      change 0≤e*dZB D+(1-e*dLam D 1)*B t+e*dOff D 1 t at R
      unfold compactB B at *
      linarith only [R]
    · have R:=compact_mixture_nonneg (dShift D 3 1 e) (dOffW D 2) (dOffX D 2) (e*dZC D) e t (mul_nonneg ep h.zC_nonneg) ep (h.offW_nonneg 2) (W 2) (N 3 1 t ht) ht
      change 0≤e*dZC D+(1-e*dLam D 2)*dShift D 3 1 e t+e*dOff D 2 t at R
      unfold compactC
      linarith only [R]

#print axioms compact_stage_shape
end
end OrderValue
