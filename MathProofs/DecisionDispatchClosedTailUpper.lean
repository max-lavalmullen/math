import MathProofs.DecisionDispatchGeneralSupport
namespace DecisionDispatch
open Filter Finset Topology
noncomputable section
variable {L:Type} [Fintype L]
/-- Every realized vector of continuous localized payoffs is uniformly
approximable by a finite vector in the closed macroscopic budget region.
The same contracted weights work for all coordinates. -/
theorem general_operational_closed_tail_upper (s k:ℕ) (hs:0<s) (hk:2*s≤k)
    (f:L→ℝ→ℝ) (fc:∀ l,Continuous (f l)) (c ε:ℝ) (hc:0<c) (hc1:c≤1) (he:0<ε)
    (zero:∀ l t,t<c→f l t=0):
    ∀ᶠ n:ℕ in atTop,∀ (Ω:Type) [Fintype Ω] (μ:Ω→ℝ) (G:Ω→Fin n→Bool),
      (∀ i,0≤μ i)→(∑ i,μ i=1)→marginalUniform μ G k→
      ∃ w θ:Ω→ℝ,(∀ i,0≤w i)∧(∀ i,θ i∈Set.Icc c 1)∧
        (∑ i,w i*(θ i)^(2*s)≤(s.factorial:ℝ))∧
        ∀ l, |(n:ℝ)^s*(∑ i,μ i*f l (factMagnitude (G i)/(n:ℝ)))-(∑ i,w i*f l (θ i))|<ε:=by
  classical
  let B:ℝ:=s.factorial
  have Bp:0<B:=by unfold B;positivity
  have bound (l:L):∃ C:ℝ,0≤C∧∀ t:ℝ,0≤t→t≤1→|f l t|≤C*t^(2*s):=by
    obtain ⟨θ,hθ,C,hC,eq,h⟩:=localized_general_support_max s (fun t=>|f l t|) (fc l).abs c hc hc1 (fun t ht=>by change |f l t|=0;rw [zero l t ht,abs_zero])
    exact ⟨C,hC,h⟩
  choose C Cp Cb using bound
  let A:ℝ:=1+∑ l,C l
  have Ap:0<A:=by unfold A;have H:0≤∑ l,C l:=sum_nonneg fun l _=>Cp l;linarith
  let δ:ℝ:=ε/(2*A)
  have dp:0<δ:=by unfold δ;positivity
  let g(t:ℝ):ℝ:=if t<c then 0 else t^(2*s)
  have U:=tail_region_eventual_upper s k hk g c 1 δ hc (by norm_num) dp
    (fun t ht=>by simp [g,ht]) (fun t ht h1=>by unfold g;split_ifs <;> simp [pow_nonneg ht])
  filter_upwards [U,eventually_gt_atTop (0:ℕ)] with n u hn
  intro Ω _ μ G mn ms M
  have N:0<(n:ℝ):=by positivity
  let z(i:Ω):ℝ:=factMagnitude (G i)/(n:ℝ)
  have z0(i:Ω):0≤z i:=div_nonneg (fact_magnitude_bounds (G i)).1 N.le
  have z1(i:Ω):z i≤1:=(div_le_iff₀ N).mpr (by simpa using (fact_magnitude_bounds (G i)).2)
  let θ(i:Ω):ℝ:=max c (z i)
  let v(i:Ω):ℝ:=if z i<c then 0 else (n:ℝ)^s*μ i
  let a:ℝ:=∑ i,v i*(θ i)^(2*s)
  have vp(i:Ω):0≤v i:=by unfold v;split_ifs;exact le_rfl;exact mul_nonneg (pow_nonneg N.le _) (mn i)
  have th(i:Ω):θ i∈Set.Icc c 1:=⟨le_max_left _ _,max_le hc1 (z1 i)⟩
  have ap:0≤a:=sum_nonneg fun i _=>mul_nonneg (vp i) (pow_nonneg (hc.le.trans (th i).1) _)
  have E(i:Ω):v i*(θ i)^(2*s)=(n:ℝ)^s*(μ i*g (z i)):=by
    by_cases h:z i<c
    · simp [v,g,h]
    · simp [v,g,h,θ,max_eq_right (le_of_not_gt h),mul_assoc]
  have ae:a=(n:ℝ)^s*(∑ i,μ i*g (z i)):=by unfold a;simp_rw [E,←mul_sum]
  have ab:a≤B+δ:=by rw [ae];have H:=u Ω μ G mn ms M;simpa [B,z] using H
  let scale0:ℝ:=B/(B+δ)
  have lp:0≤scale0:=by unfold scale0;positivity
  have l1:scale0≤1:=(div_le_iff₀ (by positivity : 0<B+δ)).mpr (by linarith)
  let w(i:Ω):ℝ:=scale0*v i
  refine ⟨w,θ,fun i=>mul_nonneg lp (vp i),th,?_,?_⟩
  · change ∑ i,(scale0*v i)*(θ i)^(2*s)≤B
    simp_rw [mul_assoc,←mul_sum]
    calc
      _≤scale0*(B+δ):=mul_le_mul_of_nonneg_left ab lp
      _=B:=div_mul_cancel₀ _ (by positivity)
  · intro l
    have E1(i:Ω):v i*f l (θ i)=(n:ℝ)^s*(μ i*f l (z i)):=by
      by_cases h:z i<c
      · simp [v,h,zero l _ h]
      · simp [v,h,θ,max_eq_right (le_of_not_gt h),mul_assoc]
    have T:(∑ i,v i*f l (θ i))=(n:ℝ)^s*(∑ i,μ i*f l (z i)):=by simp_rw [E1,←mul_sum]
    have P:|(∑ i,v i*f l (θ i))|≤C l*a:=by
      calc
        _≤∑ i,|v i*f l (θ i)|:=abs_sum_le_sum_abs _ _
        _≤∑ i,v i*(C l*(θ i)^(2*s)):=sum_le_sum fun i _=>by rw [abs_mul,abs_of_nonneg (vp i)];exact mul_le_mul_of_nonneg_left (Cb l _ (hc.le.trans (th i).1) (th i).2) (vp i)
        _=_:=by unfold a;simp_rw [show ∀ i:Ω,v i*(C l*(θ i)^(2*s))=C l*(v i*(θ i)^(2*s)) by intro;ring,←mul_sum]
    have al: C l≤A:=by
      have H:C l≤∑ j,C j:=Finset.single_le_sum (f:=C) (fun j _=>Cp j) (mem_univ l)
      unfold A;linarith
    have D:(1-scale0)*(B+δ)=δ:=by unfold scale0;field_simp [show B+δ≠0 by positivity]
    have E2:δ*A=ε/2:=by unfold δ;field_simp [Ap.ne'];ring
    change |(n:ℝ)^s*(∑ i,μ i*f l (z i))-(∑ i,(scale0*v i)*f l (θ i))|<ε
    rw [←T]
    simp_rw [mul_assoc,←mul_sum]
    rw [show (∑ i,v i*f l (θ i))-scale0*(∑ i,v i*f l (θ i))=(1-scale0)*(∑ i,v i*f l (θ i)) by ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr l1)]
    calc
      _≤(1-scale0)*(C l*a):=mul_le_mul_of_nonneg_left P (sub_nonneg.mpr l1)
      _≤(1-scale0)*(C l*(B+δ)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ab (Cp l)) (sub_nonneg.mpr l1)
      _=C l*((1-scale0)*(B+δ)):=by ring
      _=C l*δ:=by rw [D]
      _≤A*δ:=mul_le_mul_of_nonneg_right al dp.le
      _<ε:=by rw [mul_comm,E2];linarith
#print axioms general_operational_closed_tail_upper
end
end DecisionDispatch
