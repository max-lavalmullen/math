import MathProofs.DecisionDispatchPublicManyDual
import MathProofs.DecisionDispatchPublicBitSlicePrice
namespace DecisionDispatch
open Set Finset
noncomputable section
variable {P J:Type} [Fintype P] [DecidableEq P] [Fintype J]
theorem public_many_region_certificate (p B:ℝ) (hp:0<p) (hp1:p<1)
    (s:ℕ) (mass y:(P→Bool)→J→ℝ) (bn:∀ b j,0 ≤ mass b j)
    (yl:∀ b j,-p≤y b j) (yu:∀ b j,y b j≤1-p)
    (bad:¬∃ x:(P→Bool)→ℝ×ℝ,(∀ b,x b∈persuasionJoint p (1-p) (2*s) (mass b) (y b))∧
      publicManyRegionClosed p B true x):
    ∃ C D:ℝ,∃ γ:P×Bool→ℝ,(∀ b,0≤γ b)∧(∀ t,-p≤t→t≤1-p→0≤C+D*t)∧
      ∃ A L:(P→Bool)×J→ℝ,
      (∀ u t,-p≤t→t≤1-p→A u*t+L u≤(C+publicManyPrice γ u.1+D*t)*t^(2*s))∧
      (C+∑ u:P×Bool,bernProb p u.2*γ u)*B <
        ∑ u:(P→Bool)×J,publicManyProb p u.1*mass u.1 u.2*(A u*y u.1 u.2+L u):=by
  obtain ⟨C,D,γ,gn,H,sep⟩:=public_many_region_dual p B hp hp1 s mass y yl yu bad
  let g(b:P→Bool)(x:ℝ×ℝ):ℝ:=(C+publicManyPrice γ b)*x.2+D*x.1
  have Props(b:P→Bool)(j:J):=persuasion_slice_properties p (1-p) (2*s) (y b j) hp.le (sub_nonneg.mpr hp1.le) (yl b j) (yu b j)
  have minexists(u:(P→Bool)×J):∃ z∈persuasionSlice p (1-p) (2*s) (y u.1 u.2),
      ∀ x∈persuasionSlice p (1-p) (2*s) (y u.1 u.2),g u.1 z≤g u.1 x:=by
    exact (Props u.1 u.2).1.exists_isMinOn (Props u.1 u.2).2.2
      (show Continuous (g u.1) from by unfold g;fun_prop).continuousOn
  choose z hz zmin using minexists
  have E(b:P→Bool):(∑ j,mass b j • z (b,j))∈persuasionJoint p (1-p) (2*s) (mass b) (y b):=
    ⟨fun j=>z (b,j),fun j=>hz (b,j),rfl⟩
  have T:=sep _ E
  have R(b:P→Bool):g b (∑ j,mass b j • z (b,j))=∑ j,mass b j*g b (z (b,j)):=by
    unfold g
    simp only [Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl;intro j _;ring
  let K:ℝ:=(C+∑ u:P×Bool,bernProb p u.2*γ u)*B
  change K<∑ b:P→Bool,publicManyProb p b*g b (∑ j,mass b j • z (b,j)) at T
  simp_rw [R,mul_sum] at T
  let W(u:(P→Bool)×J):ℝ:=publicManyProb p u.1*mass u.1 u.2
  have Wn(u:(P→Bool)×J):0≤W u:=by
    unfold W;apply mul_nonneg _ (bn _ _)
    exact (public_many_prob_pos p hp hp1 u.1).le
  have T':K<∑ u:(P→Bool)×J,W u*g u.1 (z u):=by
    rw [Fintype.sum_prod_type]; convert T using 1
    apply sum_congr rfl;intro b _;apply sum_congr rfl;intro j _;unfold W;ring
  let Δ:ℝ:=(∑ u:(P→Bool)×J,W u*g u.1 (z u))-K
  have Δp:0<Δ:=sub_pos.mpr T'
  let M:ℝ:=∑ u:(P→Bool)×J,W u
  have MN:0≤M:=sum_nonneg fun u _=>Wn u
  let ε:=Δ/(M+1)
  have ep:0<ε:=by unfold ε;positivity
  have Q(u:(P→Bool)×J):∃ A L:ℝ,(∀ t∈Icc (-p) (1-p),A*t+L≤(C+publicManyPrice γ u.1+D*t)*t^(2*s))∧
      g u.1 (z u)-ε<A*y u.1 u.2+L:=
    public_bit_slice_price p (1-p) (C+publicManyPrice γ u.1) D (2*s) (y u.1 u.2) hp (sub_pos.mpr hp1)
      (fun t ht=>by linarith [H t ht.1 ht.2,(show 0≤publicManyPrice γ u.1 from sum_nonneg fun i _=>gn (i,u.1 i))]) (z u) (hz u) (zmin u) ε ep
  choose A L dom low using Q
  refine ⟨C,D,γ,gn,H,A,L,fun u t tl tu=>dom u t ⟨tl,tu⟩,?_⟩
  have U:(∑ u:(P→Bool)×J,W u*(g u.1 (z u)-ε))≤∑ u:(P→Bool)×J,W u*(A u*y u.1 u.2+L u):=
    sum_le_sum fun u _=>mul_le_mul_of_nonneg_left (low u).le (Wn u)
  have E1:(∑ u:(P→Bool)×J,W u*(g u.1 (z u)-ε))=(∑ u:(P→Bool)×J,W u*g u.1 (z u))-ε*M:=by
    unfold M;rw [mul_sum,←sum_sub_distrib];apply sum_congr rfl;intro u _;ring
  rw [E1] at U
  have E2:ε*(M+1)=Δ:=by unfold ε;field_simp [show M+1≠0 by positivity]
  unfold Δ at E2
  change K<∑ u:(P→Bool)×J,W u*(A u*y u.1 u.2+L u)
  nlinarith
#print axioms public_many_region_certificate
end
end DecisionDispatch
