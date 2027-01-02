import MathProofs.DecisionDispatchPersuasionMomentSets
namespace DecisionDispatch
open Set Finset
noncomputable section
variable {J:Type} [Fintype J]
def persuasionPriceMap (d:ℝ):PersuasionMoment→ₗ[ℝ] (ℝ×ℝ) where
  toFun x:=(x.1,x.2.2+d*x.2.1)
  map_add' x y:=by ext <;> simp <;> ring
  map_smul' a x:=by ext <;> simp [smul_eq_mul] <;> ring

theorem persuasion_slice_support (p q:ℝ) (m:ℕ) (y d:ℝ) (hp:0≤p) (hq:0≤q)
    (z:ℝ×ℝ) (hz:z∈persuasionSlice p q m y)
    (minz:∀ x∈persuasionSlice p q m y,z.2+d*z.1≤x.2+d*x.1)
    (ε:ℝ) (ep:0 < ε):
    ∃ A D:ℝ,(∀ t∈Icc (-p) q,A*t+D≤t^m*(1+d*t)) ∧
      z.2+d*z.1-ε<A*y+D:=by
  let F:=persuasionPriceMap d
  let K:=F '' persuasionHull p q m
  obtain ⟨HK,HC⟩:=persuasion_hull_properties p q m hp hq
  have C:Continuous F:=by unfold F persuasionPriceMap;change Continuous (fun x:PersuasionMoment=>(x.1,x.2.2+d*x.2.1));fun_prop
  have Z:(y,z.2+d*z.1)∈K:=⟨(y,z),hz,rfl⟩
  have bad:(y,z.2+d*z.1-ε)∉K:=by
    rintro ⟨x,hx,E⟩
    have E1:x.1=y:=congrArg Prod.fst E
    have E2:x.2.2+d*x.2.1=z.2+d*z.1-ε:=congrArg Prod.snd E
    have H:x.2∈persuasionSlice p q m y:=by change (y,x.2)∈persuasionHull p q m;simpa [←E1] using hx
    linarith [minz x.2 H]
  obtain ⟨A,D,S,AD⟩:=persuasion_affine_separation K (HC.linear_image F) (HK.image C)
    y (z.2+d*z.1-ε) (z.2+d*z.1) Z (by linarith) bad
  refine ⟨A,D,?_,AD⟩
  intro t ht
  have H: F (persuasionCurve m t)∈K:=⟨_,subset_convexHull _ _ ⟨t,ht,rfl⟩,rfl⟩
  have R:=S _ H
  change A*t+D≤t^m+d*t^(m+1) at R
  rw [pow_succ] at R
  convert R using 1 <;> ring

/-- Exact finite posterior cost duality, in separation form.
Whenever no joint raw moment choice can meet the balanced budget,
one price d and one affine minorant per posterior strictly refute it. -/
theorem persuasion_joint_dual_certificate (p q B:ℝ) (m:ℕ) (hp:0 < p) (hq:0 < q)
    (b y:J→ℝ) (bn:∀ j,0≤b j) (yl:∀ j,-p≤y j) (yu:∀ j,y j≤q)
    (bad:Disjoint (persuasionWedge p q B) (persuasionJoint p q m b y)):
    ∃ d:ℝ,-1/q≤d ∧ d≤1/p ∧
      ∃ A D:J→ℝ,(∀ j t,-p≤t → t≤q → A j*t+D j≤t^m*(1+d*t)) ∧
        B<∑ j,b j*(A j*y j+D j):=by
  obtain ⟨KK,KC,KN⟩:=persuasion_joint_properties p q m b y hp.le hq.le yl yu
  obtain ⟨d,lo,hi,sep⟩:=persuasion_signed_price_separation p q B hp hq _ KC KK KN bad
  let g(x:ℝ×ℝ):ℝ:=x.2+d*x.1
  have P (j:J):=persuasion_slice_properties p q m (y j) hp.le hq.le (yl j) (yu j)
  have minexists (j:J):∃ z∈persuasionSlice p q m (y j),∀ x∈persuasionSlice p q m (y j),g z≤g x:=by
    exact (P j).1.exists_isMinOn (P j).2.2 (show Continuous g from by unfold g;fun_prop).continuousOn
  choose z hz zmin using minexists
  have E:(∑ j,b j • z j)∈persuasionJoint p q m b y:=⟨z,hz,rfl⟩
  have T:=sep _ E
  have R:g (∑ j,b j • z j)=∑ j,b j*g (z j):=by
    unfold g
    simp only [Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl;intro i _;ring
  change B<g (∑ j,b j • z j) at T
  rw [R] at T
  let Δ:ℝ:=(∑ j,b j*g (z j))-B
  have Δp:0 < Δ:=sub_pos.mpr T
  let M:ℝ:=∑ j,b j
  have MN:0≤M:=sum_nonneg fun i _=>bn i
  let ε:ℝ:=Δ/(M+1)
  have ep:0 < ε:=by unfold ε;positivity
  have D (j:J):∃ A D:ℝ,(∀ t∈Icc (-p) q,A*t+D≤t^m*(1+d*t)) ∧
      g (z j)-ε<A*y j+D:=
    persuasion_slice_support p q m (y j) d hp.le hq.le (z j) (hz j) (zmin j) ε ep
  choose A D dom lower using D
  refine ⟨d,lo,hi,A,D,fun j t tl tu=>dom j t ⟨tl,tu⟩,?_⟩
  have H:(∑ j,b j*(g (z j)-ε))≤∑ j,b j*(A j*y j+D j):=sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (lower j).le (bn j)
  have E1:(∑ j,b j*(g (z j)-ε))=(∑ j,b j*g (z j))-ε*M:=by
    unfold M;rw [mul_sum,←sum_sub_distrib];apply sum_congr rfl;intro i _;ring
  rw [E1] at H
  have E2:ε*(M+1)=Δ:=by unfold ε;field_simp [show M+1≠0 by positivity]
  unfold Δ at E2
  nlinarith
#print axioms persuasion_slice_support
#print axioms persuasion_joint_dual_certificate
end
end DecisionDispatch
