import MathProofs.CorrelationGapFiniteLowMassLayerStrict

/-! A separate equality refinement. This file is not part of the already
published low-mass certificate. -/
namespace MathProofs.CorrelationGapFinite
noncomputable section
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

def active (x : I → ℝ) : Finset I := Finset.univ.filter fun i => 0<x i

theorem active_mass {x : I → ℝ} (hx : ∀ i,0≤x i) :
    (∑ i∈active x,x i)=total x := by
  unfold active total
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : 0<x i
  · simp [h]
  · have e : x i=0 := le_antisymm (not_lt.mp h) (hx i)
    simp [h,e]

theorem active_atom_positive (x : I → ℝ) {t : ℝ}
    (ht : 0<t) (ht1 : t≤1) (hx : ∀ i,0≤x i ∧ x i≤t) (hs : total x≤1) :
    0<maxDilutedLaw x t (bits (active x)) := by
  unfold maxDilutedLaw
  have pos : 0<productLaw (fun i=>x i/t) (bits (active x)) := by
    unfold productLaw
    apply Finset.prod_pos
    intro i _
    by_cases h:0<x i
    · have e : bits (active x) i=true := by simp [bits,active,h]
      rw [e]
      simpa [weight] using div_pos h ht
    · have e : x i=0 := le_antisymm (not_lt.mp h) (hx i).1
      have k : bits (active x) i=false := by simp [bits,active,h]
      simp [weight,k,e]
  have u : 0≤pointMix x (bits (active x)) := Finset.sum_nonneg
    (fun i _ => mul_nonneg (hx i).1 (dirac_nonneg _ _))
  have z : 0≤1-(∑ i,x i)+t := by
    change 0≤1-total x+t
    linarith only [hs,ht]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (mul_pos (sq_pos_of_pos ht) pos) (mul_nonneg (sub_nonneg.mpr ht1) u))
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr ht1) z) (dirac_nonneg _ _))

theorem active_hit_value (x : I → ℝ) (k : I) {t : ℝ}
    (ht : 0<t) (hk : x k=t) (hx : ∀ i,0≤x i) :
    expect (maxDilutedLaw x t) (hit (active x)) =
      retained (total x) t * total x := by
  have hxk : x k≤total x := Finset.single_le_sum (fun i _ => hx i) (Finset.mem_univ k)
  have h0 : 0<total x := ht.trans_le (hk ▸ hxk)
  rw [maxDiluted_hit,active_mass hx]
  have pe : (∏ i∈active x,(1-x i/t))=0 :=
    Finset.prod_eq_zero (i:=k) (by simp [active,hk,ht]) (by rw [hk,div_self ht.ne',sub_self])
  rw [pe,sub_zero,mul_one]
  change t^2+(1-t)*total x=_
  unfold retained
  field_simp [h0.ne']
  <;> ring

/-- For a genuine positive-mass two-coordinate problem, equality under the
universal law forces the empty value to vanish and all positive-marginal
singleton values to be equal. -/
theorem sharp_witness_eq_singletons (x : I → ℝ) (k : I) {t : ℝ}
    (ht : 0<t) (hk : x k=t) (hx : ∀ i,0≤x i ∧ x i≤t)
    (ts : t<total x) (s1 : total x≤1)
    {p : Law I} (hp : HasMarginals p x) {f : Bundle I → ℝ} (hf : Admissible f)
    (eq : expect (maxDilutedLaw x t) f=retained (total x) t*expect p f) :
    f empty=0 ∧ ∀ i,0<x i → f (single i)=f (single k) := by
  let q := maxDilutedLaw x t
  let r := retained (total x) t
  have s0 := ht.trans ts
  have t1 := ts.le.trans s1
  have hq := (fixed_marginal_uniform_witness x k ht hk hx s0 s1).1
  have r0 : 0≤r := add_nonneg (sub_nonneg.mpr t1) (div_nonneg (sq_nonneg _) s0.le)
  have r1 : r<1 := by
    have h : t^2 / total x<t := (div_lt_iff₀ s0).mpr (by
      rw [pow_two]; exact mul_lt_mul_of_pos_left ts ht)
    unfold r retained
    linarith only [h]
  have H := compare_of_hit r0 hp hq.toHasMarginals
    (maxDiluted_hit_bound x k ht hk hx s0)
    (fun S => f S-f empty) (normalized_admissible hf) (by simp)
  rw [expect_shift _ _ hp,expect_shift _ _ hq.toHasMarginals] at H
  change expect q f = r*expect p f at eq
  have prod0 : (1-r)*f empty=0 := by
    have e := mul_nonneg (sub_nonneg.mpr r1.le) (hf.1 empty)
    nlinarith only [H,eq,e]
  have zero : f empty=0 := (mul_eq_zero.mp prod0).resolve_left (sub_pos.mpr r1).ne'
  refine ⟨zero,fun i hi => ?_⟩
  have upper := mul_le_mul_of_nonneg_left (normalized_expect_upper hf zero hp) r0
  have hK : 0<x k := hk.symm ▸ ht
  rcases lt_trichotomy (f (single i)) (f (single k)) with h|h|h
  · have st := unequal_singleton_strict_envelope x k ht hk hx s0 s1 hf hi hK h
    change r*(∑ l,x l*f (single l))<expect q f at st
    exact (lt_irrefl _ (by rw [eq] at st; exact upper.trans_lt st)).elim
  · exact h
  · have st := unequal_singleton_strict_envelope x k ht hk hx s0 s1 hf hK hi h
    change r*(∑ l,x l*f (single l))<expect q f at st
    exact (lt_irrefl _ (by rw [eq] at st; exact upper.trans_lt st)).elim

/-- Equality against the simultaneous witness forces a rank-one coverage
objective on the entire positive-marginal support. Values on subsets
including zero-marginal elements are not constrained by this statement. -/
theorem sharp_witness_eq_support (x : I → ℝ) (k : I) {t : ℝ}
    (ht : 0<t) (hk : x k=t) (hx : ∀ i,0≤x i ∧ x i≤t)
    (ts : t<total x) (s1 : total x≤1)
    {p : Law I} (hp : HasMarginals p x) {f : Bundle I → ℝ} (hf : Admissible f)
    (eq : expect (maxDilutedLaw x t) f=retained (total x) t*expect p f) :
    f empty=0 ∧
    ∀ S, included S (bits (active x)) → (∃ i,S i=true) → f S=f (single k) := by
  let q := maxDilutedLaw x t
  let r := retained (total x) t
  let K := active x
  let c := f (single k)
  let g (S : Bundle I) := c*hit K S
  have s0 := ht.trans ts
  have t1 := ts.le.trans s1
  have hq := (fixed_marginal_uniform_witness x k ht hk hx s0 s1).1
  have r0 : 0≤r := add_nonneg (sub_nonneg.mpr t1) (div_nonneg (sq_nonneg _) s0.le)
  obtain ⟨zero,const⟩ := sharp_witness_eq_singletons x k ht hk hx ts s1 hp hf eq
  have km : k∈K := by simp [K,active,hk,ht]
  have g_le (S : Bundle I) : g S≤f S := by
    unfold g hit
    split
    next h =>
      obtain ⟨i,hi,hS⟩ := h
      have hix : 0<x i := (Finset.mem_filter.mp hi).2
      rw [mul_one]
      change f (single k)≤f S
      rw [← const i hix]
      apply hf.2.1 _ _
      intro j hj
      have e : j=i := by simpa [single] using hj
      rwa [e]
    next => simpa using hf.1 S
  have hx_eq (i : I) : x i*f (single i)=x i*c := by
    by_cases h : 0<x i
    · rw [const i h]
    · have h0 : x i=0 := le_antisymm (not_lt.mp h) (hx i).1
      rw [h0,zero_mul,zero_mul]
  have up : expect p f≤total x*c := by
    have h := normalized_expect_upper hf zero hp
    simp_rw [hx_eq] at h
    change expect p f≤(∑ i,x i)*c
    rwa [Finset.sum_mul]
  have Eg : expect q g=r*total x*c := by
    calc
      _ = c*expect q (hit K) := by
        unfold expect g
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        ring
      _ = _ := by rw [active_hit_value x k ht hk (fun i => (hx i).1)]; ring
  have same : expect q f = expect q g := by
    apply le_antisymm
    · rw [eq,Eg]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left up r0
    · unfold expect
      exact Finset.sum_le_sum (fun S _ => mul_le_mul_of_nonneg_left (g_le S) (hq.toHasMarginals.nonneg S))
  let z (S : Bundle I) := q S*(f S-g S)
  have z0 (S : Bundle I) : 0≤z S :=
    mul_nonneg (hq.toHasMarginals.nonneg S) (sub_nonneg.mpr (g_le S))
  have zs : (∑ S,z S)=0 := by
    unfold z
    simp only [mul_sub,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr same
  have full0 : z (bits K)=0 := by
    have hu := Finset.single_le_sum (fun S _ => z0 S) (Finset.mem_univ (bits K))
    rw [zs] at hu
    exact le_antisymm hu (z0 _)
  have qK : 0<q (bits K) := active_atom_positive x ht t1 hx s1
  have full : f (bits K)=c := by
    have zf := (mul_eq_zero.mp full0).resolve_left qK.ne'
    have hitK : hit K (bits K)=1 := hit_eq_one_of km (by simp [bits,km])
    simpa only [g,hitK,mul_one,sub_eq_zero] using zf
  refine ⟨zero,?_⟩
  intro S inc hS
  have htop := hf.2.1 _ _ inc
  rw [full] at htop
  refine le_antisymm htop ?_
  obtain ⟨j,hj⟩ := hS
  have hK : j∈K := by
    have b := inc j hj
    simpa [bits] using b
  have jpos := (Finset.mem_filter.mp hK).2
  change f (single k)≤f S
  rw [← const j jpos]
  apply hf.2.1 _ _
  intro l hl
  have e : l=j := by simpa [single] using hl
  rwa [e]

#print axioms sharp_witness_eq_support
#print axioms active_atom_positive
#print axioms active_hit_value
#print axioms sharp_witness_eq_singletons
end
end MathProofs.CorrelationGapFinite
