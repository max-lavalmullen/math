import MathProofs.CorrelationGapFiniteLowMassPairStability

namespace MathProofs.CorrelationGapFinite
noncomputable section
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem normalized_witness_slack_nonneg (x : I → ℝ) (k : I) {t : ℝ}
    (ht : 0<t) (hk : x k=t) (hx : ∀ l,0≤x l ∧ x l≤t)
    (ts : t<total x) (s1 : total x≤1) {p : Law I} (hp : HasMarginals p x)
    {f : Bundle I → ℝ} (hf : Admissible f) :
    0≤expect (maxDilutedLaw x t) f-retained (total x) t*expect p f
           -(1-retained (total x) t)*f empty := by
  have r0 : 0≤retained (total x) t :=
    add_nonneg (sub_nonneg.mpr (ts.le.trans s1)) (div_nonneg (sq_nonneg _) (ht.trans ts).le)
  have hq := (fixed_marginal_uniform_witness x k ht hk hx (ht.trans ts) s1).1
  have H := compare_of_hit r0 hp hq.toHasMarginals
    (maxDiluted_hit_bound x k ht hk hx (ht.trans ts))
    (fun S=>f S-f empty) (normalized_admissible hf) (sub_self _)
  rw [expect_shift _ _ hp,expect_shift _ _ hq.toHasMarginals] at H
  linarith only [H]

/-- A pair value above the largest active singleton can be subtracted
from every bundle containing that pair without losing the layer-cake
lower envelope. This yields a stronger pair-moment stability bound. -/
theorem sharp_witness_pair_excess_over_max (x : I → ℝ) (k : I) {t : ℝ}
    (ht : 0<t) (hk : x k=t) (hx : ∀ l,0≤x l ∧ x l≤t)
    (ts : t<total x) (s1 : total x≤1)
    {p : Law I} (hp : HasMarginals p x) {f : Bundle I → ℝ} (hf : Admissible f)
    {M : ℝ} (ub : ∀ l,0<x l → f (single l)≤M)
    {i j : I} (xi : 0<x i) (xj : 0<x j) (ne : i≠j) :
    x i*x j*(f (union (single i) (single j))-M) ≤
      expect (maxDilutedLaw x t) f-retained (total x) t*expect p f
      -(1-retained (total x) t)*f empty := by
  let s := total x
  let r := retained s t
  let q := maxDilutedLaw x t
  let K := active x
  let f0 := f empty
  let g (S : Bundle I) := f S-f0
  let v := f (union (single i) (single j))-M
  let pairI (S : Bundle I) := bit (S i && S j)
  let h (S : Bundle I) := g S-v*pairI S
  have s0 : 0<s := ht.trans ts
  have hq := (fixed_marginal_uniform_witness x k ht hk hx s0 s1).1
  have r0 : 0≤r := add_nonneg (sub_nonneg.mpr (ts.le.trans s1)) (div_nonneg (sq_nonneg _) s0.le)
  have gn : Admissible g := normalized_admissible hf
  have gz : g empty=0 := sub_self _
  have E0 := normalized_witness_slack_nonneg x k ht hk hx ts s1 hp hf
  by_cases v0 : 0≤v
  · have pair_dom (S : Bundle I) (pS : (S i && S j)=true) :
        f (union (single i) (single j))≤f S := by
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp pS
      apply hf.2.1 _ _
      intro l hl
      have h : l=i ∨ l=j := by simpa [union,single] using hl
      rcases h with rfl | rfl <;> assumption
    have dom (S : Bundle I) (l : I) (lK : l∈K) (lS : S l=true) : g (single l)≤h S := by
      by_cases pS : (S i && S j)=true
      · have xlp : 0<x l := (Finset.mem_filter.mp lK).2
        have e : pairI S=1 := by unfold pairI bit; rw [if_pos pS]
        have R := pair_dom S pS
        have U := ub l xlp
        change f (single l)-f0≤f S-f0-v*pairI S
        rw [e,mul_one]
        dsimp [v]
        linarith only [R,U]
      · have e : pairI S=0 := by unfold pairI bit; rw [if_neg pS]
        unfold h
        rw [e,mul_zero,sub_zero]
        apply gn.2.1 _ _
        intro b hb
        have E : b=l := by simpa [single] using hb
        rwa [E]
    have hn (S : Bundle I) : 0≤h S := by
      by_cases ps : (S i && S j)=true
      · have iK : i∈K := Finset.mem_filter.mpr ⟨Finset.mem_univ _,xi⟩
        exact (gn.1 (single i)).trans (dom S i iK (Bool.and_eq_true_iff.mp ps).1)
      · have e : pairI S=0 := by unfold pairI bit; rw [if_neg ps]
        unfold h
        rw [e,mul_zero,sub_zero]
        exact gn.1 S
    have L := weighted_hit_lower hq.toHasMarginals.nonneg
      (maxDiluted_hit_bound x k ht hk hx s0) K (fun l=>g (single l)) h
      (fun l _=>gn.1 _) hn dom
    have sum : (∑ l∈K,x l*g (single l))=∑ l,x l*g (single l) := by
      unfold K active
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro l _
      by_cases ps : 0<x l
      · simp [ps]
      · have e : x l=0 := le_antisymm (not_lt.mp ps) (hx l).1
        simp [e]
    have Eh : expect q h=expect q g-v*pairMoment q i j := by
      unfold h
      simp only [expect,pairMoment,pairI,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro S _
      ring
    have U := mul_le_mul_of_nonneg_left (normalized_expect_upper gn gz hp) r0
    change r*expect p g≤r*(∑ l,x l*g (single l)) at U
    change r*(∑ l∈K,x l*g (single l))≤expect q h at L
    rw [sum,Eh,hq.pair i j ne,expect_shift _ _ hq.toHasMarginals] at L
    rw [expect_shift _ _ hp] at U
    change x i*x j*v≤expect q f-r*expect p f-(1-r)*f0
    linarith only [L,U]
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg xi.le xj.le) (not_le.mp v0).le).trans E0

/-- The coordinate indicator already witnesses that the quadratic rate
in a small marginal cannot be improved uniformly. With two active
marginals t and a, its active singleton oscillation is one and its
actual normalized slack is precisely t*a^2/(t+a). -/
theorem rare_coordinate_exact_slack (x : I → ℝ) (k j : I) {t a : ℝ}
    (ht : 0<t) (hk : x k=t) (hx : ∀ l,0≤x l ∧ x l≤t)
    (ha : 0<a) (hj : x j=a) (mass : total x=t+a) (s1 : total x≤1)
    (neq : k≠j) {p : Law I} (hp : HasMarginals p x) :
    let f : Bundle I → ℝ := fun S => bit (S j)
    Admissible f ∧ f (single j)-f (single k)=1 ∧
      expect (maxDilutedLaw x t) f-retained (total x) t*expect p f
        -(1-retained (total x) t)*f empty=t*a^2/(t+a) := by
  let f : Bundle I → ℝ := fun S => bit (S j)
  have admissible : Admissible f := by
    refine ⟨?_,?_,?_⟩
    · intro S
      cases h:S j <;> simp [f,bit,h]
    · intro S T inc
      cases h:S j
      · cases H:T j <;> simp [f,bit,h,H]
      · have H := inc j h
        simp [f,bit,h,H]
    · intro S T
      cases h:S j <;> cases H:T j <;> simp [f,bit,union,inter,h,H]
  have s0 : 0<total x := by rw [mass]; exact add_pos ht ha
  have hq := (fixed_marginal_uniform_witness x k ht hk hx s0 s1).1
  refine ⟨admissible,?_,?_⟩
  · simp [single,bit,neq.symm]
  · have ep : expect p f=a := by rw [show expect p f=marginal p j from rfl,hp.first,hj]
    have eq : expect (maxDilutedLaw x t) f=a := by
      rw [show expect (maxDilutedLaw x t) f=marginal (maxDilutedLaw x t) j from rfl,
        hq.toHasMarginals.first,hj]
    have fz : f empty=0 := by simp [f,empty,bit]
    change expect (maxDilutedLaw x t) f-retained (total x) t*expect p f
      -(1-retained (total x) t)*f empty=t*a^2/(t+a)
    rw [ep,eq,fz,mul_zero,sub_zero,mass]
    unfold retained
    field_simp [(add_pos ht ha).ne'] <;> ring

/-- In dimension two, no positive constant times the least marginal
can uniformly control the singleton oscillation. -/
theorem no_linear_marginal_stability (C : ℝ) (C0 : 0<C) :
    ∃ (a : ℝ) (x : Bool → ℝ) (u v : ℝ),
      0<a ∧ a≤1/2 ∧ x false=1/2 ∧ x true=a ∧
      ExactValue (fun p=>HasMarginals p x) (fun S=>bit (S true)) u ∧
      ExactValue (fun q=>IsPI q x) (fun S=>bit (S true)) v ∧
      v-retained (total x) (1/2)*u<C*a := by
  let t : ℝ := 1/2
  let a : ℝ := min (1/4) (C/2)
  let x (l : Bool) := if l then a else t
  have t0 : 0<t := by norm_num [t]
  have a0 : 0<a := lt_min (by norm_num) (div_pos C0 (by norm_num))
  have a1 : a≤1/4 := min_le_left _ _
  have aT : a≤t := by norm_num [t] at ⊢; linarith only [a1]
  have aC : a<C := (min_le_right _ _).trans_lt (by linarith only [C0])
  have mass : total x=t+a := by simp [total,x,add_comm]
  have s1 : total x≤1 := by rw [mass]; norm_num [t]; linarith only [a1]
  have hx (l : Bool) : 0≤x l ∧ x l≤t := by cases l <;> simp [x,a0.le,aT,t0.le]
  have hq := (fixed_marginal_uniform_witness x false t0 (rfl : x false=t) hx
    (by rw [mass]; exact add_pos t0 a0) s1).1
  obtain ⟨_,_,eq⟩ := rare_coordinate_exact_slack x false true t0 rfl hx a0 rfl mass s1
    (by decide) hq.toHasMarginals
  let f : Bundle Bool → ℝ := fun S=>bit (S true)
  have hxval {p : Law Bool} (hp : HasMarginals p x) : expect p f=a := hp.first true
  have e : a-retained (total x) t*a=t*a^2/(t+a) := by
    change expect (maxDilutedLaw x t) f-retained (total x) t*expect (maxDilutedLaw x t) f
      -(1-retained (total x) t)*f empty=t*a^2/(t+a) at eq
    rw [hxval hq.toHasMarginals] at eq
    simpa [f,bit,empty] using eq
  refine ⟨a,x,a,a,a0,aT,rfl,rfl,⟨⟨_,hq.toHasMarginals,hxval hq.toHasMarginals⟩,?_⟩,
    ⟨⟨_,hq,hxval hq.toHasMarginals⟩,?_⟩,?_⟩
  · intro p hp
    exact (hxval hp).le
  · intro q hq'
    exact (hxval hq'.toHasMarginals).le
  · change a-retained (total x) t*a<C*a
    rw [e]
    have h : t*a^2/(t+a)≤a^2 := by
      apply (div_le_iff₀ (add_pos t0 a0)).mpr
      nlinarith only [mul_nonneg (sq_nonneg a) a0.le]
    exact h.trans_lt (by simpa [pow_two] using mul_lt_mul_of_pos_right aC a0)

#print axioms normalized_witness_slack_nonneg
#print axioms sharp_witness_pair_excess_over_max
#print axioms rare_coordinate_exact_slack
#print axioms no_linear_marginal_stability
end
end MathProofs.CorrelationGapFinite
