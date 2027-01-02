import MathProofs.DecisionDispatchPublicManySharp
namespace DecisionDispatch
open Set Finset
noncomputable section
variable {P:Type} [Fintype P] [DecidableEq P]
def publicManyPacking (p B:ℝ) (odd:Bool) (w:(P→Bool)→ℝ):Prop:=
  (∑ z,w z)≤B ∧ (odd=true→∀ i b,publicManySlice i b w≤B*bernProb p b)
theorem public_many_weighted_packing (p B:ℝ) (odd:Bool) (C:(P→Bool)→ℝ):
    publicManyRegionClosed p B odd (fun z=>(0,C z))↔
      publicManyPacking p B odd (fun z=>publicManyProb p z*C z):=by
  cases odd <;> simp [publicManyRegionClosed,publicManyPacking,publicManySelectedEven,publicManySelectedOdd,and_comm]
theorem public_many_coordinate_total (w:(P→Bool)→ℝ) (i:P):
    publicManySlice i true w+publicManySlice i false w=∑ z,w z:=by
  unfold publicManySlice
  rw [←sum_add_distrib];apply sum_congr rfl;intro z _;cases h:z i <;> simp [h]
theorem public_many_slice_nonneg (w:(P→Bool)→ℝ) (wn:∀ z,0≤w z) (i:P) (b:Bool):
    0≤publicManySlice i b w:=by
  unfold publicManySlice;apply sum_nonneg;intro z _;split <;> simp [wn]
theorem public_many_fair_pack_iff [Nonempty P] (B:ℝ) (w:(P→Bool)→ℝ):
    publicManyPacking (1/2) B true w↔∀ i b,publicManySlice i b w≤B/2:=by
  have E(b:Bool):B*bernProb (1/2) b=B/2:=by cases b <;> norm_num [bernProb] <;> ring
  unfold publicManyPacking
  simp_rw [E]
  simp only [true_implies]
  refine ⟨fun h=>h.2,fun h=>⟨?_,h⟩⟩
  let i:P:=Classical.choice inferInstance
  linarith [public_many_coordinate_total w i,h i true,h i false]
def publicManyDistribution (S:Set (P→Bool)):Set ((P→Bool)→ℝ):=
  {w|(∀ z,0≤w z)∧(∀ z,z∉S→w z=0)∧(∑ z,w z)=1}
theorem public_many_distribution_compact (S:Set (P→Bool)):
    IsCompact (publicManyDistribution S):=by
  classical
  have E:publicManyDistribution S=
      Icc (fun _=>0) (fun _=>1) ∩ ({w:(P→Bool)→ℝ|∑ z,w z=1}∩ ⋂ z∈Sᶜ,{w:(P→Bool)→ℝ|w z=0}):=by
    ext w;constructor
    · intro h
      change (∀ z,0≤w z)∧(∀ z,z∉S→w z=0)∧(∑ z,w z)=1 at h
      refine ⟨⟨h.1,fun z=>?_⟩,h.2.2,?_⟩
      · rw [←h.2.2];exact single_le_sum (fun z _=>h.1 z) (mem_univ z)
      · simpa only [mem_iInter,mem_setOf_eq,mem_compl_iff] using h.2.1
    · rintro ⟨h1,h2,h3⟩
      exact ⟨h1.1,by simpa only [mem_iInter,mem_setOf_eq,mem_compl_iff] using h3,h2⟩
  rw [E];apply isCompact_Icc.inter_right
  exact (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_iInter fun z=>isClosed_iInter fun _=>isClosed_eq (by fun_prop) continuous_const)
theorem public_many_distribution_nonempty (S:Set (P→Bool)) (H:S.Nonempty):
    (publicManyDistribution S).Nonempty:=by
  classical
  obtain ⟨z,hz⟩:=H
  refine ⟨fun u=>if u=z then 1 else 0,?_,?_,?_⟩
  · intro u;dsimp;split <;> norm_num
  · intro u hu;have ne:u≠z:=fun h=>hu (h ▸ hz);simp [ne]
  · simp
def publicManyMarginalNorm (w:(P→Bool)→ℝ):ℝ:=‖fun u:P×Bool=>publicManySlice u.1 u.2 w‖
theorem public_many_marginal_norm_continuous :Continuous (publicManyMarginalNorm (P:=P)):=by
  unfold publicManyMarginalNorm
  apply Continuous.norm
  apply continuous_pi;intro u
  unfold publicManySlice
  apply continuous_finset_sum;intro z _
  split <;> fun_prop
theorem public_many_marginal_norm_iff (w:(P→Bool)→ℝ) (wn:∀ z,0≤w z) (B:ℝ) (Bn:0≤B):
    publicManyMarginalNorm w≤B↔∀ i b,publicManySlice i b w≤B:=by
  unfold publicManyMarginalNorm
  rw [pi_norm_le_iff_of_nonneg Bn]
  constructor
  · intro h i b;simpa [Real.norm_eq_abs,abs_of_nonneg (public_many_slice_nonneg w wn i b)] using h (i,b)
  · intro h u;simpa [Real.norm_eq_abs,abs_of_nonneg (public_many_slice_nonneg w wn u.1 u.2)] using h u.1 u.2
theorem public_many_marginal_norm_bounds [Nonempty P] (S:Set (P→Bool)) (w:(P→Bool)→ℝ)
    (hw:w∈publicManyDistribution S):1/2≤publicManyMarginalNorm w ∧ publicManyMarginalNorm w≤1:=by
  have hn:∀ z,0≤w z:=hw.1
  have H:= (public_many_marginal_norm_iff w hn _ (norm_nonneg _)).mp (le_refl _)
  change ∀ i b,publicManySlice i b w≤publicManyMarginalNorm w at H
  let i:P:=Classical.choice inferInstance
  refine ⟨?_,(public_many_marginal_norm_iff w hn 1 zero_le_one).mpr ?_⟩
  · linarith [public_many_coordinate_total w i,H i true,H i false,hw.2.2]
  · intro i b
    rw [←hw.2.2]
    unfold publicManySlice;apply sum_le_sum;intro z _;split <;> simp [hn]
theorem public_many_minimum_imbalance [Nonempty P] (S:Set (P→Bool)) (H:S.Nonempty):
    ∃ w∈publicManyDistribution S, (∀ v∈publicManyDistribution S,publicManyMarginalNorm w≤publicManyMarginalNorm v)∧
      1/2≤publicManyMarginalNorm w ∧ publicManyMarginalNorm w≤1:=by
  obtain ⟨w,hw,min⟩:=(public_many_distribution_compact S).exists_isMinOn (public_many_distribution_nonempty S H)
    (public_many_marginal_norm_continuous (P:=P)).continuousOn
  exact ⟨w,hw,min,public_many_marginal_norm_bounds S w hw⟩
#print axioms public_many_weighted_packing
#print axioms public_many_coordinate_total
#print axioms public_many_fair_pack_iff
#print axioms public_many_distribution_compact
#print axioms public_many_minimum_imbalance
end
end DecisionDispatch
