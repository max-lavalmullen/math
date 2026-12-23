import MathProofs.CorrelationGapFiniteLowMassOptimalRate

namespace MathProofs.CorrelationGapFinite
noncomputable section
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Weighted layer-cake with an explicit gap for one slice, without
requiring the residual objective to be submodular. -/
theorem weighted_split_with_hit_bonus (x : I → ℝ) (k : I) {t d : ℝ}
    (ht : 0<t) (hk : x k=t) (hx : ∀ l,0≤x l ∧ x l≤t)
    (s0 : 0<total x) (s1 : total x≤1)
    {w : I → ℝ} (w0 : ∀ l,0≤w l) {f : Bundle I → ℝ} (f0 : ∀ S,0≤f S)
    (mono : ∀ S l,S l=true → w l≤f S) {i j : I}
    (lt : w i<w j)
    (bonus : ∀ C : Finset I, i∉C → j∈C →
      retained (total x) t*(∑ l∈C,x l)+d≤expect (maxDilutedLaw x t) (hit C)) :
    retained (total x) t*(∑ l,x l*w l) + d*(w j-w i) ≤
      expect (maxDilutedLaw x t) f := by
  let q := maxDilutedLaw x t
  let r := retained (total x) t
  let b := w i
  let A := Finset.univ.filter fun l => b<w l
  let lo (S : Bundle I) := min (f S) b
  let hi (S : Bundle I) := max (f S-b) 0
  have b0 : 0≤b := w0 _
  have hq := (fixed_marginal_uniform_witness x k ht hk hx s0 s1).1
  have hb (C : Finset I) : r*(∑ l∈C,x l)≤expect q (hit C) :=
    maxDiluted_hit_bound x k ht hk hx s0 C
  have jm : j∈A := Finset.mem_filter.mpr ⟨Finset.mem_univ j,lt⟩
  have im : i∉A := by simp [A,b]
  have L := weighted_hit_lower hq.toHasMarginals.nonneg hb Finset.univ
    (fun l => min (w l) b) lo
    (fun l _ => le_min (w0 l) b0)
    (fun S => le_min (f0 S) b0)
    (fun S l _ h => min_le_min_right _ (mono S l h))
  have hb' (C : Finset I) (sub : C⊆A) :
      r*(∑ l∈C,x l)+(if j∈C then d else 0)≤expect q (hit C) := by
    by_cases jC : j∈C
    · rw [if_pos jC]
      exact bonus C (fun iC=>im (sub iC)) jC
    · simpa [jC] using hb C
  have U := weighted_hit_with_bonus hq.toHasMarginals.nonneg A j jm hb'
    (fun l => w l-b) hi
    (fun l hl => sub_nonneg.mpr (Finset.mem_filter.mp hl).2.le)
    (fun _ => le_max_right _ _)
    (fun S l _ h => (sub_le_sub_right (mono S l h) b).trans (le_max_left _ _))
  have hw : (∑ l,x l*w l) =
      (∑ l,x l*min (w l) b)+(∑ l∈A,x l*(w l-b)) := by
    rw [show (∑ l∈A,x l*(w l-b)) = ∑ l,x l*max (w l-b) 0 from by
      unfold A
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro l _
      by_cases hb : b<w l
      · rw [if_pos hb,max_eq_left (sub_nonneg.mpr hb.le)]
      · rw [if_neg hb,max_eq_right (sub_nonpos.mpr (not_lt.mp hb)),mul_zero]]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [← mul_add]
    by_cases ht : b ≤ w l
    · rw [min_eq_right ht,max_eq_left (sub_nonneg.mpr ht)]
      ring
    · have h := (not_le.mp ht).le
      rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),add_zero]
  have hg : (fun S => lo S+hi S)=f := by
    funext S
    by_cases h : b≤f S
    · change min (f S) b+max (f S-b) 0=_
      rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
      ring
    · have hn := (not_le.mp h).le
      change min (f S) b+max (f S-b) 0=_
      rw [min_eq_left hn,max_eq_right (sub_nonpos.mpr hn),add_zero]
  have H := expect_obj_add_layer q lo hi
  rw [hg] at H
  change r*(∑ l,x l*w l)+d*(w j-b)≤expect q f
  rw [hw,mul_add,H]
  linarith only [L,U]


theorem sharp_witness_two_bonuses (x : I → ℝ) (k : I) {t : ℝ}
    (ht : 0<t) (hk : x k=t) (hx : ∀ l,0≤x l ∧ x l≤t)
    (ts : t<total x) (s1 : total x≤1)
    {p : Law I} (hp : HasMarginals p x) {f : Bundle I → ℝ} (hf : Admissible f)
    {l₀ l₁ : I} (x₀ : 0<x l₀) (x₁ : 0<x l₁)
    (ub : ∀ l,0<x l → f (single l)≤f (single l₁))
    {i j : I} (xi : 0<x i) (ne : i≠j)
    (act : f (single l₀)<f (single l₁)) :
    (min (t^2*x l₀/total x) (t^2*(x l₁)^2/(total x)^2))*
       (f (single l₁)-f (single l₀))+
      x i*x j*(f (union (single i) (single j))-f (single l₁)) ≤
      expect (maxDilutedLaw x t) f-retained (total x) t*expect p f
      -(1-retained (total x) t)*f empty := by
  let s := total x
  let r := retained s t
  let q := maxDilutedLaw x t
  let K := active x
  let f0 := f empty
  let g (S : Bundle I) := f S-f0
  let M := f (single l₁)
  let v := f (union (single i) (single j))-M
  let d := min (t^2*x l₀/s) (t^2*(x l₁)^2/s^2)
  let w (l : I) := if l∈K then g (single l) else 0
  let pairI (S : Bundle I) := bit (S i && S j)
  let h (S : Bundle I) := g S-v*pairI S
  have s0 : 0<s := ht.trans ts
  have hq := (fixed_marginal_uniform_witness x k ht hk hx s0 s1).1
  have r0 : 0≤r := add_nonneg (sub_nonneg.mpr (ts.le.trans s1)) (div_nonneg (sq_nonneg _) s0.le)
  have gn : Admissible g := normalized_admissible hf
  have gz : g empty=0 := sub_self _
  have pair_dom (S : Bundle I) (pS : (S i && S j)=true) :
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
  have w0 (l : I) : 0≤w l := by unfold w; split; exact gn.1 _; rfl
  have dom' (S : Bundle I) (l : I) (cond : S l=true) : w l≤h S := by
    by_cases lK : l∈K
    · simpa [w,lK] using dom S l lK cond
    · simpa [w,lK] using hn S
  have w_act {l : I} (hx : 0<x l) : w l=g (single l) := by
    have lK : l∈K := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
    simp [w,lK]
  have a01 : w l₀<w l₁ := by
    rw [w_act x₀,w_act x₁]
    exact sub_lt_sub_right act _
  have L := weighted_split_with_hit_bonus x k ht hk hx s0 s1 w0 hn dom' a01
    (fun A hi hj => maxDiluted_hit_margin x k ht hk hx s0 A hi hj)
  rw [w_act x₀,w_act x₁] at L
  have sum : (∑ l,x l*w l)=∑ l,x l*g (single l) := by
    apply Finset.sum_congr rfl
    intro l _
    by_cases ps : 0<x l
    · rw [w_act ps]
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
  change r*(∑ l,x l*w l)+d*(g (single l₁)-g (single l₀))≤expect q h at L
  rw [sum,Eh,hq.pair i j ne,expect_shift _ _ hq.toHasMarginals] at L
  rw [expect_shift _ _ hp] at U
  change d*(f (single l₁)-f (single l₀))+x i*x j*v≤expect q f-r*expect p f-(1-r)*f0
  dsimp [g] at L
  linarith only [L,U]

/-- Combining the singleton and pair bonuses improves the bundle-size
coefficient to one for pairs and to `card A - 1` for larger bundles. -/
theorem sharp_witness_sharper_quadratic_stability (x : I → ℝ) (k : I) {t a : ℝ}
    (ht : 0<t) (hk : x k=t) (hx : ∀ l,0≤x l ∧ x l≤t)
    (ts : t<total x) (s1 : total x≤1)
    (a0 : 0<a) (ha : ∀ l,0<x l → a≤x l)
    {p : Law I} (hp : HasMarginals p x) {f : Bundle I → ℝ} (hf : Admissible f) :
    ∃ m, ∀ S, included S (bits (active x)) → (∃ i,S i=true) →
      m≤f S ∧
      (min (t^2*a/total x) (t^2*a^2/(total x)^2))*(f S-m) ≤
      max 1 (↑((carrier S).card-1) : ℝ) *
        (expect (maxDilutedLaw x t) f-retained (total x) t*expect p f
           -(1-retained (total x) t)*f empty) := by
  let s := total x
  let r := retained s t
  let q := maxDilutedLaw x t
  let K := active x
  let w (l : I) := f (single l)
  let d := min (t^2*a/s) (t^2*a^2/s^2)
  let E := expect q f-r*expect p f-(1-r)*f empty
  have s0 : 0<s := ht.trans ts
  have km : k∈K := by simp [K,active,hk,ht]
  have x_K {l : I} (hl : l∈K) : 0<x l := (Finset.mem_filter.mp hl).2
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image K w ⟨k,km⟩
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image K w ⟨k,km⟩
  have d0 : 0≤d := le_min (div_nonneg (mul_nonneg (sq_nonneg t) a0.le) s0.le)
    (div_nonneg (mul_nonneg (sq_nonneg t) (sq_nonneg a)) (sq_nonneg _))
  have E0 : 0≤E := normalized_witness_slack_nonneg x k ht hk hx ts s1 hp hf
  have delta : d*(w j-w i)≤E := by
    by_cases lt : w i<w j
    · have B := sharp_witness_stability x k ht hk hx ts s1 hp hf lt
      let dd := min (t^2*x i/s) (t^2*(x j)^2/s^2)
      have dd0 : d≤dd := by
        refine min_le_min ?_ ?_
        · exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (ha i (x_K hi)) (sq_nonneg t)) s0.le
        · have H := ha j (x_K hj)
          have Hb : a^2≤(x j)^2 := by
            nlinarith only [mul_nonneg a0.le (sub_nonneg.mpr H),
              mul_nonneg (x_K hj).le (sub_nonneg.mpr H)]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Hb (sq_nonneg t)) (sq_nonneg _)
      have Tr := mul_le_mul_of_nonneg_right dd0 (sub_nonneg.mpr lt.le)
      change (1-r)*f empty+dd*(w j-w i)≤expect q f-r*expect p f at B
      change d*(w j-w i)≤expect q f-r*expect p f-(1-r)*f empty
      linarith only [B,Tr]
    · have equal : w i=w j := le_antisymm (hmin j hj) (not_lt.mp lt)
      rwa [equal,sub_self,mul_zero]
  have d_le : d≤a^2 := by
    refine (min_le_right _ _).trans ((div_le_iff₀ (sq_pos_of_pos s0)).mpr ?_)
    have h : t^2≤s^2 := by
      nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr ts.le),
        mul_nonneg s0.le (sub_nonneg.mpr ts.le)]
    have h' := mul_le_mul_of_nonneg_right h (sq_nonneg a)
    nlinarith only [h']
  have ub (l : I) (xl : 0<x l) : f (single l)≤w j :=
    hmax l (Finset.mem_filter.mpr ⟨Finset.mem_univ l,xl⟩)
  have pair {l b : I} (xl : 0<x l) (xb : 0<x b) (neq : l≠b) :
      d*(f (union (single l) (single b))-w i)≤E := by
    let v := f (union (single l) (single b))-w j
    have a_le : a^2≤x l*x b := by
      rw [pow_two]
      exact mul_le_mul (ha l xl) (ha b xb) a0.le xl.le
    by_cases z : 0≤v
    · rcases eq_or_lt_of_le (hmin j hj) with e | lt
      · have B := sharp_witness_pair_excess_over_max x k ht hk hx ts s1 hp hf ub xl xb neq
        have T := (mul_le_mul_of_nonneg_right (d_le.trans a_le) z).trans B
        change d*(f (union (single l) (single b))-w i)≤E
        rw [e]
        exact T
      · let dd := min (t^2*x i/s) (t^2*(x j)^2/s^2)
        have dd0 : d≤dd := by
          refine min_le_min ?_ ?_
          · exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (ha i (x_K hi)) (sq_nonneg t)) s0.le
          · have H := ha j (x_K hj)
            have Hb : a^2≤(x j)^2 := by
              nlinarith only [mul_nonneg a0.le (sub_nonneg.mpr H),
                mul_nonneg (x_K hj).le (sub_nonneg.mpr H)]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Hb (sq_nonneg t)) (sq_nonneg _)
        have B := sharp_witness_two_bonuses x k ht hk hx ts s1 hp hf (x_K hi) (x_K hj) ub xl neq lt
        change dd*(w j-w i)+x l*x b*v≤E at B
        have B' := mul_le_mul_of_nonneg_right dd0 (sub_nonneg.mpr lt.le)
        have T := mul_le_mul_of_nonneg_right (d_le.trans a_le) z
        change d*(f (union (single l) (single b))-w i)≤E
        dsimp [v] at B T
        linarith only [B,B',T]
    · have HH : f (union (single l) (single b))≤w j := sub_nonpos.mp (not_le.mp z).le
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_right HH _) d0).trans delta
  refine ⟨w i,fun S inc ne => ?_⟩
  obtain ⟨l,hl⟩ := ne
  have inK {b : I} (bS : S b=true) : b∈K := by simpa [bits] using inc b bS
  have wl : w l≤f S := by
    apply hf.2.1 _ _
    intro b hb
    have e : b=l := by simpa [single] using hb
    rwa [e]
  have lK := inK hl
  refine ⟨(hmin l lK).trans wl,?_⟩
  let A := (carrier S).erase l
  have lS : l∈carrier S := by simp [carrier,hl]
  have lA : l∉A := Finset.notMem_erase l _
  have E1 := submodular_rooted_pair_bound hf l A lA
  have ins : bits (insert l A)=S := by
    unfold A
    rw [Finset.insert_erase lS,bits_carrier]
  rw [ins] at E1
  have case_singleton : A.card=0 → d*(f S-w i)≤E := by
    intro card0
    have y : A=∅ := Finset.card_eq_zero.mp card0
    have wi : f S≤w l := by simpa [y,w,sub_nonpos] using E1
    have B := (wi.trans (hmax l lK))
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right B _) d0).trans delta
  by_cases card0 : A.card=0
  · have cardA : A.card=(carrier S).card-1 := Finset.card_erase_of_mem lS
    have cardS : (carrier S).card-1=0 := cardA.symm.trans card0
    change d*(f S-w i)≤max 1 (↑((carrier S).card-1) : ℝ)*E
    rw [cardS,Nat.cast_zero,max_eq_left zero_le_one,one_mul]
    exact case_singleton card0
  · have pc : 1≤(A.card : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr card0
    have BL := mul_le_mul_of_nonneg_left E1 d0
    change d*(f S-w l)≤d*(∑ b∈A,(f (union (single l) (single b))-w l)) at BL
    have BB (b : I) (hb : b∈A) :
        d*(f (union (single l) (single b))-w l)≤E-d*(w l-w i) := by
      have bS : S b=true := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).2
      have b_ne := (Finset.mem_erase.mp hb).1
      have J := pair (x_K lK) (x_K (inK bS)) b_ne.symm
      linarith only [J]
    have hsum := Finset.sum_le_sum (s:=A) (fun b hb => BB b hb)
    rw [← Finset.mul_sum] at hsum
    simp only [Finset.sum_const,nsmul_eq_mul] at hsum
    have H := BL.trans hsum
    have Ln := mul_nonneg (sub_nonneg.mpr pc) (mul_nonneg d0 (sub_nonneg.mpr (hmin l lK)))
    have cardA : A.card=(carrier S).card-1 := Finset.card_erase_of_mem lS
    change d*(f S-w i)≤max 1 (↑((carrier S).card-1) : ℝ)*E
    rw [← cardA,max_eq_right pc]
    linarith only [H,Ln]

/-- The same estimate holds for the actual two optimized closure values,
not just for a chosen law. -/
theorem optimal_closure_sharper_quadratic_stability (x : I → ℝ) (k : I) {t a : ℝ}
    (ht : 0<t) (hk : x k=t) (hx : ∀ l,0≤x l ∧ x l≤t)
    (ts : t<total x) (s1 : total x≤1)
    (a0 : 0<a) (ha : ∀ l,0<x l → a≤x l)
    {f : Bundle I → ℝ} (hf : Admissible f) {u v : ℝ}
    (hu : ExactValue (fun p=>HasMarginals p x) f u)
    (hv : ExactValue (fun q=>IsPI q x) f v) :
    0≤v-retained (total x) t*u-(1-retained (total x) t)*f empty ∧
    ∃ m, ∀ S, included S (bits (active x)) → (∃ i,S i=true) →
      m≤f S ∧
      (min (t^2*a/total x) (t^2*a^2/(total x)^2))*(f S-m) ≤
      max 1 (↑((carrier S).card-1) : ℝ) *
        (v-retained (total x) t*u-(1-retained (total x) t)*f empty) := by
  obtain ⟨p,hp,ep⟩ := hu.1
  have hq := (fixed_marginal_uniform_witness x k ht hk hx (ht.trans ts) s1).1
  have Hq := hv.2 _ hq
  have E0 := normalized_witness_slack_nonneg x k ht hk hx ts s1 hp hf
  rw [ep] at E0
  refine ⟨?_,?_⟩
  · linarith only [E0,Hq]
  · obtain ⟨m,B⟩ := sharp_witness_sharper_quadratic_stability x k ht hk hx ts s1 a0 ha hp hf
    refine ⟨m,fun S inc ne => ?_⟩
    obtain ⟨lo,hi⟩ := B S inc ne
    rw [ep] at hi
    refine ⟨lo,hi.trans ?_⟩
    apply mul_le_mul_of_nonneg_left
    · linarith only [Hq]
    · positivity

/-- Exact printed form: at the actual minimum singleton and with
coefficient t²a²/s², no existential choice of baseline is needed. -/
theorem published_form_sharper_stability (x : I → ℝ) (k : I) {t a : ℝ}
    (ht : 0<t) (hk : x k=t) (hx : ∀ l,0≤x l ∧ x l≤t)
    (ts : t<total x) (s1 : total x≤1)
    (a0 : 0<a) (ha : ∀ l,0<x l → a≤x l)
    {f : Bundle I → ℝ} (hf : Admissible f) {u v : ℝ}
    (hu : ExactValue (fun p=>HasMarginals p x) f u)
    (hv : ExactValue (fun q=>IsPI q x) f v)
    {i : I} (xi : 0<x i)
    (hmin : ∀ j,0<x j → f (single i)≤f (single j)) :
    0≤v-retained (total x) t*u-(1-retained (total x) t)*f empty ∧
    ∀ S, included S (bits (active x)) → (∃ j,S j=true) →
      0≤f S-f (single i) ∧
      (t^2*a^2/(total x)^2)*(f S-f (single i)) ≤
      max 1 (↑((carrier S).card-1) : ℝ) *
        (v-retained (total x) t*u-(1-retained (total x) t)*f empty) := by
  obtain ⟨E0,m,H⟩ := optimal_closure_sharper_quadratic_stability x k ht hk hx ts s1 a0 ha hf hu hv
  have iK : i∈active x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,xi⟩
  have inc_i : included (single i) (bits (active x)) := by
    intro j hj
    have e : j=i := by simpa [single] using hj
    simp [e,iK,bits]
  have Hmi := (H (single i) inc_i ⟨i,by simp [single]⟩).1
  let s := total x
  have s0 : 0<s := ht.trans ts
  have ah : a≤s := by
    have h := Finset.single_le_sum (s:=Finset.univ) (f:=x) (fun j _=>(hx j).1) (Finset.mem_univ k)
    exact (ha k (hk.symm ▸ ht)).trans h
  have xeq : min (t^2*a/s) (t^2*a^2/s^2)=t^2*a^2/s^2 := by
    apply min_eq_right
    apply (div_le_iff₀ (sq_pos_of_pos s0)).mpr
    have h : t^2*a/s*s^2=t^2*a*s := by field_simp [s0.ne'] <;> ring
    rw [h]
    have M := mul_le_mul_of_nonneg_left ah (mul_nonneg (sq_nonneg t) a0.le)
    nlinarith only [M]
  refine ⟨E0,fun S inc ne => ⟨?_,?_⟩⟩
  · obtain ⟨j,hj⟩ := ne
    have jk : j∈active x := by simpa [bits] using inc j hj
    apply sub_nonneg.mpr
    refine (hmin j (Finset.mem_filter.mp jk).2).trans ?_
    apply hf.2.1 _ _
    intro l hl
    have e : l=j := by simpa [single] using hl
    rwa [e]
  · have T := (H S inc ne).2
    change min (t^2*a/s) (t^2*a^2/s^2)*_≤_ at T
    rw [xeq] at T
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left Hmi _) (div_nonneg
      (mul_nonneg (sq_nonneg t) (sq_nonneg a)) (sq_nonneg s))).trans T

#print axioms weighted_split_with_hit_bonus
#print axioms published_form_sharper_stability
#print axioms optimal_closure_sharper_quadratic_stability
#print axioms sharp_witness_sharper_quadratic_stability
#print axioms sharp_witness_two_bonuses
end
end MathProofs.CorrelationGapFinite
