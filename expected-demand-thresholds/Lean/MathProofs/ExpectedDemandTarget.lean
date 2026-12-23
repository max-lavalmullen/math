import MathProofs.ExpectedDemand
import Mathlib.Topology.Order.IntermediateValue

/-! Fixed-target optimization and the three-applicant example. -/

namespace ExpectedDemand
noncomputable section

theorem bernCount_le_one (f : ℕ → ℝ) (hf : ∀ j, f j ≤ 1)
    (p : List ℝ) (hp : ∀ x ∈ p, x ∈ Set.Icc (0 : ℝ) 1) :
    bernCount p f ≤ 1 := by
  have h := bernCount_mono p hp f (fun _ => 1) hf
  simpa only [bernCount_const] using h

/-- Total variation bound for a monotone change of Bernoulli probabilities.
This is a telescoping algebraic proof of the common-uniform union-bound step. -/
theorem bernCount_directed_diff_le {p q : List ℝ}
    (hpq : List.Forall₂ (· ≤ ·) p q)
    (hp : ∀ x ∈ p, x ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ x ∈ q, x ∈ Set.Icc (0 : ℝ) 1)
    (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) :
    bernCount p f - bernCount q f ≤ q.sum-p.sum := by
  induction hpq generalizing f with
  | nil => simp
  | @cons a b as bs hab habs ih =>
    have ha := hp a (by simp)
    have hb := hq b (by simp)
    have h_as : ∀ x ∈ as, x ∈ Set.Icc (0 : ℝ) 1 := fun x hx => hp x (by simp [hx])
    have h_bs : ∀ x ∈ bs, x ∈ Set.Icc (0 : ℝ) 1 := fun x hx => hq x (by simp [hx])
    have h1 := ih h_as h_bs f hf
    have h2 := ih h_as h_bs (fun j => f (j+1)) (fun j => hf (j+1))
    have h3 : bernCount bs f - bernCount bs (fun j => f (j+1)) ≤ 1 :=
      sub_le_self _ (bernCount_nonneg _ (fun j => (hf (j+1)).1) bs h_bs) |>.trans
        (bernCount_le_one _ (fun j => (hf j).2) bs h_bs)
    rw [bernCount_cons, bernCount_cons, List.sum_cons, List.sum_cons]
    have heq :
        ((1-a)*bernCount as f + a*bernCount as (fun j => f (j+1))) -
          ((1-b)*bernCount bs f + b*bernCount bs (fun j => f (j+1))) =
        (1-a)*(bernCount as f-bernCount bs f) +
          a*(bernCount as (fun j => f (j+1))-bernCount bs (fun j => f (j+1))) +
          (b-a)*(bernCount bs f-bernCount bs (fun j => f (j+1))) := by ring
    rw [heq]
    have h4 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ha.2)
    have h5 := mul_le_mul_of_nonneg_left h2 ha.1
    have h6 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hab)
    nlinarith only [h4,h5,h6]

private theorem sum_complement (p : List ℝ) :
    (p.map (fun x => 1-x)).sum = (p.length : ℝ)-p.sum := by
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,ih]
    ring

private theorem complement_Forall₂ {p q : List ℝ} (h : List.Forall₂ (· ≤ ·) p q) :
    List.Forall₂ (· ≤ ·) (q.map (fun x => 1-x)) (p.map (fun x => 1-x)) := by
  induction h with
  | nil => exact .nil
  | cons hab habs ih => exact .cons (by linarith) ih

theorem exists_lower_mean (p : List ℝ) (h : ∀ x ∈ p, x ∈ Set.Icc (0 : ℝ) 1)
    (s : ℝ) (hl : 0 ≤ s) (hu : s ≤ p.sum) :
    ∃ q, Feasible p.length s q ∧ List.Forall₂ (· ≤ ·) q p := by
  let c := p.map (fun x => 1-x)
  have hc (x : ℝ) (hx : x ∈ c) : x ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact ⟨by linarith [(h y hy).2], by linarith [(h y hy).1]⟩
  obtain ⟨r,hr,hcr⟩ := exists_raise_mean c hc ((p.length : ℝ)-s)
    (by dsimp only [c]; rw [sum_complement]; linarith) (by simp [c,hl])
  let q := r.map (fun x => 1-x)
  have hlen : r.length = p.length := by simpa [c] using hr.1
  have hmap : List.Forall₂ (· ≤ ·) q (c.map (fun x => 1-x)) := by
    exact complement_Forall₂ hcr
  rw [show c.map (fun x => 1-x) = p by simp [c,List.map_map,Function.comp_def]] at hmap
  refine ⟨q,⟨by simp [q,hlen], ?_, ?_⟩,hmap⟩
  · dsimp only [q]
    rw [sum_complement,hlen,hr.2.1]
    ring
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact ⟨by linarith [(hr.2.2 y hy).2], by linarith [(hr.2.2 y hy).1]⟩

private theorem admission_range (k j : ℕ) :
    0 ≤ admission k j ∧ admission k j ≤ 1 :=
  ⟨le_min zero_le_one (div_nonneg (Nat.cast_nonneg _) (by positivity)), min_le_left _ _⟩

theorem admissionFloor_anti_diff (m k : ℕ) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ m) :
    admissionFloor m k v ≤ admissionFloor m k u ∧
    admissionFloor m k u - admissionFloor m k v ≤ v-u := by
  have huM := huv.trans hv
  have hv0 := hu.trans huv
  obtain ⟨p,hp⟩ := exists_minimizer m u (admission k) (exists_feasible m u hu huM)
  obtain ⟨q,hq⟩ := exists_minimizer m v (admission k) (exists_feasible m v hv0 hv)
  obtain ⟨P,hP,hpP⟩ := exists_raise_mean p hp.1.2.2 v
    (by rw [hp.1.2.1]; exact huv) (by rwa [hp.1.1])
  obtain ⟨Q,hQ,hQq⟩ := exists_lower_mean q hq.1.2.2 u hu
    (by rw [hq.1.2.1]; exact huv)
  have hP' : Feasible m v P := by simpa [hp.1.1] using hP
  have hQ' : Feasible m u Q := by simpa [hq.1.1] using hQ
  rw [admissionFloor_eq_at_min hp,admissionFloor_eq_at_min hq]
  refine ⟨(hq.2 P hP').trans (bernCount_antitone_params _ _ hp.1.2.2 hP.2.2 hpP _
    (admission_decreasing k)),?_⟩
  have hd := bernCount_directed_diff_le hQq hQ.2.2 hq.1.2.2 _
    (admission_range k)
  rw [hq.1.2.1,hQ.2.1] at hd
  exact (sub_le_sub_right (hp.2 Q hQ') _).trans hd

theorem admissionFloor_lipschitz (m k : ℕ) :
    LipschitzOnWith 1 (admissionFloor m k) (Set.Icc (0 : ℝ) m) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simp only [NNReal.coe_one,one_mul,Real.dist_eq]
  rcases le_total x y with h | h
  · obtain ⟨h₁,h₂⟩ := admissionFloor_anti_diff m k hx.1 h hy.2
    rwa [abs_of_nonneg (sub_nonneg.mpr h₁),abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
  · obtain ⟨h₁,h₂⟩ := admissionFloor_anti_diff m k hy.1 h hx.2
    rwa [abs_of_nonpos (sub_nonpos.mpr h₁),neg_sub,abs_of_nonneg (sub_nonneg.mpr h)]

private theorem bernCount_neg (p : List ℝ) (f : ℕ → ℝ) :
    bernCount p (fun i => -f i) = -bernCount p f := by
  induction p generalizing f with
  | nil => rfl
  | cons a p ih => simp only [bernCount_cons,ih]; ring

private theorem bernCount_monotone_params {p q : List ℝ}
    (hp : ∀ x ∈ p, x ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ x ∈ q, x ∈ Set.Icc (0 : ℝ) 1)
    (hpq : List.Forall₂ (· ≤ ·) p q) (f : ℕ → ℝ) (hf : ∀ i, f i ≤ f (i+1)) :
    bernCount p f ≤ bernCount q f := by
  have h := bernCount_antitone_params p q hp hq hpq (fun j => -f j)
    (fun j => neg_le_neg (hf j))
  simpa [bernCount_neg] using h

theorem utilizationFloor_monotoneOn (n k : ℕ) (hn : 0 < n) :
    MonotoneOn (utilizationFloor n k) (Set.Icc (0 : ℝ) n) := by
  intro x hx y hy h
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp : ∀ r ∈ List.replicate n (x / (n : ℝ)), r ∈ Set.Icc (0 : ℝ) 1 := by
    intro r hr
    rw [List.eq_of_mem_replicate hr]
    exact ⟨div_nonneg hx.1 hn'.le,(div_le_one hn').2 hx.2⟩
  have hq : ∀ r ∈ List.replicate n (y / (n : ℝ)), r ∈ Set.Icc (0 : ℝ) 1 := by
    intro r hr
    rw [List.eq_of_mem_replicate hr]
    exact ⟨div_nonneg hy.1 hn'.le,(div_le_one hn').2 hy.2⟩
  have hpro : List.Forall₂ (· ≤ ·) (List.replicate n (x/(n : ℝ))) (List.replicate n (y/(n : ℝ))) := by
    have hd := div_le_div_of_nonneg_right h hn'.le
    clear hp hq hn hn' hx hy
    induction n with
    | zero => exact .nil
    | succ n ih =>
      rw [List.replicate_succ,List.replicate_succ]
      -- Use the constant-pair statement with frozen probabilities.
      generalize hx0 : x / (↑(n+1) : ℝ) = a
      generalize hy0 : y / (↑(n+1) : ℝ) = b
      have hle : a ≤ b := by rw [← hx0,←hy0]; exact hd
      refine .cons hle ?_
      clear ih hd hx0 hy0
      induction n with
      | zero => exact .nil
      | succ n ih => exact .cons hle ih
  unfold utilizationFloor
  apply bernCount_monotone_params hp hq hpro
  intro j
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_min_right _ (Nat.le_succ j)))
    (Nat.cast_nonneg k)

theorem continuous_utilizationFloor (n k : ℕ) : Continuous (utilizationFloor n k) := by
  have hc (j : ℕ) (f : ℕ → ℝ) : Continuous (fun s : ℝ =>
      bernCount (List.replicate j (s / ((n : ℕ) : ℝ))) f) := by
    induction j generalizing f with
    | zero => simpa using (continuous_const : Continuous fun _ : ℝ => f 0)
    | succ j ih =>
      simp only [List.replicate_succ, bernCount_cons]
      exact ((continuous_const.sub (continuous_id.div_const _)).mul (ih f)).add
        ((continuous_id.div_const _).mul (ih _))
  exact hc n (utilization k)

theorem utilizationFloor_zero (n k : ℕ) : utilizationFloor n k 0 = 0 := by
  unfold utilizationFloor
  simp only [zero_div]
  have h := bernCount_append_zeros n [] (utilization k)
  simpa [utilization] using h

theorem utilizationFloor_top {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    utilizationFloor n k n = 1 := by
  have hN : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ((hk.trans_le hkn).ne')
  unfold utilizationFloor
  rw [div_self hN]
  have h := bernCount_append_ones n [] (utilization k)
  simp only [List.append_nil,bernCount_nil,zero_add] at h
  rw [h,utilization,min_eq_right hkn,div_self (Nat.cast_ne_zero.mpr hk.ne')]

#print axioms utilizationFloor_monotoneOn
#print axioms continuous_utilizationFloor
theorem admissionFloor_zero {m k : ℕ} (hk : 0 < k) :
    admissionFloor m k 0 = 1 := by
  obtain ⟨j,b,r,hjb,hr,hs,hL⟩ :=
    admissionFloor_shifted m k 0 le_rfl (Nat.cast_nonneg m)
  have hprod : 0 ≤ (b : ℝ)*r := mul_nonneg (Nat.cast_nonneg _) hr.1
  have hj : j = 0 := by
    have hj' : (j : ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    exact_mod_cast hj'
  subst j
  have hkr : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hA : admission k 0 = 1 := by simp [admission,min_eq_left hkr]
  have hbr : (b : ℝ)*r = 0 := by simpa using hs.symm
  rcases mul_eq_zero.mp hbr with hB | hR
  · have b0 : b = 0 := by exact_mod_cast hB
    simpa [b0,hA] using hL
  · have hz := bernCount_append_zeros b [] (fun d => admission k d)
    have hz' : bernCount (List.replicate b 0) (admission k) = admission k 0 := by
      simpa only [List.append_nil,bernCount_nil] using hz
    simp only [hR, Nat.add_zero, hz', hA] at hL
    exact hL

theorem admissionFloor_top (m k : ℕ) :
    admissionFloor m k m = admission k m := by
  obtain ⟨j,b,r,hjb,hr,hs,hL⟩ :=
    admissionFloor_shifted m k m (Nat.cast_nonneg m) le_rfl
  have hb : (b : ℝ)*r ≤ b :=
    (mul_le_mul_of_nonneg_left hr.2 (Nat.cast_nonneg _)).trans_eq (mul_one _)
  have hJ : (j : ℝ) + b ≤ m := by exact_mod_cast hjb
  have hm : j+b = m := by
    have h : (j : ℝ) + b = m := by linarith
    exact_mod_cast h
  have hbr : (b : ℝ)*(r-1) = 0 := by
    have h : (j : ℝ) + b = m := by exact_mod_cast hm
    nlinarith only [h,hs]
  rcases mul_eq_zero.mp hbr with hB | hR
  · have b0 : b = 0 := by exact_mod_cast hB
    have hj : j = m := by omega
    simpa [b0,hj] using hL
  · have hR' : r = 1 := sub_eq_zero.mp hR
    have hz := bernCount_append_ones b [] (fun d => admission k (d+j))
    have he : b+j = m := by omega
    have hz' : bernCount (List.replicate b 1) (fun d => admission k (d+j)) = admission k (b+j) := by
      simpa only [List.append_nil,bernCount_nil,zero_add] using hz
    rwa [hR',hz',he] at hL

theorem admission_ratio_antitoneOn (m k ell : ℕ) :
    AntitoneOn (fun s : ℝ => (ell : ℝ)/k * admissionFloor m k (min s m))
      (Set.Icc 0 (m+1 : ℝ)) := by
  intro x hx y hy hxy
  have hl := (admissionFloor_anti_diff m k
    (le_min hx.1 (Nat.cast_nonneg _)) (min_le_min_right _ hxy) (min_le_right _ _)).1
  exact mul_le_mul_of_nonneg_left hl (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem admission_ratio_continuousOn (m k ell : ℕ) :
    ContinuousOn (fun s : ℝ => (ell : ℝ)/k * admissionFloor m k (min s m))
      (Set.Icc 0 (m+1 : ℝ)) := by
  have hmin : Continuous (fun s : ℝ => min s (m : ℝ)) := continuous_id.min continuous_const
  refine continuousOn_const.mul ((admissionFloor_lipschitz m k).continuousOn.comp
    hmin.continuousOn ?_)
  intro x hx
  exact ⟨le_min hx.1 (Nat.cast_nonneg _),min_le_right _ _⟩

theorem best_target_at_crossing {n : ℝ} {U L : ℝ → ℝ}
    (hU : MonotoneOn U (Set.Icc 0 n)) (hL : AntitoneOn L (Set.Icc 0 n))
    {c : ℝ} (hc : c ∈ Set.Icc 0 n) (he : U c = L c) :
    ∀ s ∈ Set.Icc 0 n, min (U s) (L s) ≤ min (U c) (L c) := by
  intro s hs
  rw [he,min_self]
  rcases le_total s c with h | h
  · exact (min_le_left _ _).trans ((hU hs hc h).trans_eq he)
  · exact (min_le_right _ _).trans (hL hc hs h)

theorem exists_best_target (m k ell : ℕ) (hk : 0 < k)
    (hkm : k ≤ m+1) (he : ell ≤ m+1) :
    ∃ c ∈ Set.Icc (0 : ℝ) (m+1 : ℕ),
      utilizationFloor (m+1) k c = (ell : ℝ)/k * admissionFloor m k (min c m) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) (m+1 : ℕ),
        min (utilizationFloor (m+1) k s) ((ell : ℝ)/k * admissionFloor m k (min s m)) ≤
        min (utilizationFloor (m+1) k c) ((ell : ℝ)/k * admissionFloor m k (min c m)) := by
  let U := utilizationFloor (m+1) k
  let L : ℝ → ℝ := fun s => (ell : ℝ)/k * admissionFloor m k (min s m)
  let f : ℝ → ℝ := fun s => U s - L s
  have hc : ContinuousOn f (Set.Icc 0 (((m+1 : ℕ) : ℝ))) := by
    simpa [f,U,L,Nat.cast_add] using ((continuous_utilizationFloor (m+1) k).continuousOn.sub
      (admission_ratio_continuousOn m k ell))
  have hz : f 0 ≤ 0 := by
    dsimp [f,U,L]
    rw [utilizationFloor_zero,min_eq_left (Nat.cast_nonneg _),admissionFloor_zero hk]
    exact sub_nonpos.mpr (by positivity)
  have hm : 0 ≤ f (m+1 : ℕ) := by
    have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hmR : 0 < ((m+1 : ℕ) : ℝ) := by positivity
    have hlR : (ell : ℝ) ≤ ((m+1 : ℕ) : ℝ) := Nat.cast_le.mpr he
    dsimp [f,U,L]
    rw [utilizationFloor_top hk hkm,min_eq_right (by exact_mod_cast Nat.le_succ m),admissionFloor_top]
    have hA : admission k m = (k : ℝ)/((m+1 : ℕ) : ℝ) := by
      unfold admission
      push_cast
      rw [min_eq_right]
      exact (div_le_one (by positivity)).2 (by exact_mod_cast hkm)
    rw [hA]
    have hd : (ell : ℝ)/k*((k : ℝ)/((m+1 : ℕ) : ℝ)) = (ell : ℝ)/((m+1 : ℕ) : ℝ) := by
      field_simp [hkR.ne',hmR.ne'] <;> ring
    rw [hd]
    exact sub_nonneg.mpr ((div_le_one hmR).2 hlR)
  obtain ⟨c,hcI,hc0⟩ := intermediate_value_Icc (by positivity) hc ⟨hz,hm⟩
  have heq : U c = L c := sub_eq_zero.mp hc0
  have hU := utilizationFloor_monotoneOn (m+1) k (Nat.succ_pos _)
  have hL : AntitoneOn L (Set.Icc 0 (((m+1 : ℕ) : ℝ))) := by
    simpa [L,Nat.cast_add] using admission_ratio_antitoneOn m k ell
  exact ⟨c,hcI,heq,best_target_at_crossing hU hL hcI heq⟩

theorem example_U_3_2 (s : ℝ) : utilizationFloor 3 2 s = s/2 - s^3/54 := by
  norm_num [utilizationFloor,bernCount,utilization,List.replicate_succ]
  ring

private theorem admission_two_trials (p q : ℝ) :
    bernCount [p,q] (admission 2) = 1 - p*q/3 := by
  norm_num [bernCount,admission]
  ring

theorem example_L_2_2 {s : ℝ} (h0 : 0 ≤ s) (h2 : s ≤ 2) :
    admissionFloor 2 2 s = 1 - s^2/12 := by
  have hhalf : s/2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith,by linarith⟩
  have hp : Feasible 2 s [s/2,s/2] := by
    refine ⟨rfl,by simp,?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx
    simpa [hx] using hhalf
  have hmin : Minimizes 2 s (admission 2) [s/2,s/2] := by
    refine ⟨hp,?_⟩
    intro q hq
    cases q with
    | nil => simp [Feasible] at hq
    | cons a q =>
      cases q with
      | nil => simp [Feasible] at hq
      | cons b q =>
        have hlen := hq.1
        simp only [List.length_cons] at hlen
        have hz : q = [] := List.length_eq_zero_iff.mp (by omega)
        subst q
        have hs : a+b=s := by simpa using hq.2.1
        simp only [admission_two_trials]
        nlinarith [sq_nonneg (a-b),congrArg (fun x : ℝ => x^2) hs]
  rw [admissionFloor_eq_at_min hmin,admission_two_trials]
  ring

theorem example_natural_target :
    min (utilizationFloor 3 2 2) (((2 : ℕ) : ℝ)/2 * admissionFloor 2 2 (min 2 2)) = 2/3 := by
  rw [example_U_3_2,min_self,example_L_2_2 (by norm_num) (by norm_num)]
  norm_num

theorem expectedDemand_zero_target (m k ell : ℕ) (hk : 0 < k) :
    min (utilizationFloor (m+1) k 0) ((ell : ℝ)/k * admissionFloor m k (min 0 m)) = 0 := by
  rw [utilizationFloor_zero,min_eq_left (Nat.cast_nonneg _),admissionFloor_zero hk,mul_one]
  apply min_eq_left
  positivity

/-- A rational enclosure for the paper's illustrative optimum near 1.7002. -/
theorem example_crossing_enclosure : ∃ c ∈ Set.Icc (17001/10000 : ℝ) (17003/10000),
    utilizationFloor 3 2 c = admissionFloor 2 2 c ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 3,
      min (utilizationFloor 3 2 s) (admissionFloor 2 2 (min s 2)) ≤
        utilizationFloor 3 2 c := by
  let a : ℝ := 17001/10000
  let b : ℝ := 17003/10000
  let f : ℝ → ℝ := fun s => utilizationFloor 3 2 s - admissionFloor 2 2 s
  have hab : a ≤ b := by norm_num [a,b]
  have hc : ContinuousOn f (Set.Icc a b) := by
    apply (continuous_utilizationFloor 3 2).continuousOn.sub
    apply (admissionFloor_lipschitz 2 2).continuousOn.mono
    exact Set.Icc_subset_Icc (by norm_num [a]) (by norm_num [b])
  have hleft : f a ≤ 0 := by
    dsimp [f]
    rw [example_U_3_2,example_L_2_2 (by norm_num [a]) (by norm_num [a])]
    norm_num [a]
  have hright : 0 ≤ f b := by
    dsimp [f]
    rw [example_U_3_2,example_L_2_2 (by norm_num [b]) (by norm_num [b])]
    norm_num [b]
  obtain ⟨c,hcI,hce⟩ := intermediate_value_Icc hab hc ⟨hleft,hright⟩
  have heq : utilizationFloor 3 2 c = admissionFloor 2 2 c := sub_eq_zero.mp hce
  have hc3 : c ∈ Set.Icc (0 : ℝ) 3 :=
    Set.Icc_subset_Icc (by norm_num [a]) (by norm_num [b]) hcI
  have hc2 : c ≤ 2 := hcI.2.trans (by norm_num [b])
  refine ⟨c,hcI,heq,?_⟩
  intro s hs
  have hL : AntitoneOn (fun s : ℝ => admissionFloor 2 2 (min s 2)) (Set.Icc 0 3) := by
    simpa [show (2 : ℝ) + 1 = 3 by norm_num] using admission_ratio_antitoneOn 2 2 2
  have hin : utilizationFloor 3 2 c = admissionFloor 2 2 (min c 2) := by
    rwa [min_eq_left hc2]
  have hm := best_target_at_crossing (utilizationFloor_monotoneOn 3 2 (by decide)) hL hc3 hin s hs
  simpa [← hin] using hm

#print axioms example_crossing_enclosure
#print axioms example_U_3_2
#print axioms example_L_2_2
#print axioms example_natural_target
#print axioms exists_best_target
#print axioms admissionFloor_lipschitz
#print axioms bernCount_directed_diff_le
end
end ExpectedDemand
