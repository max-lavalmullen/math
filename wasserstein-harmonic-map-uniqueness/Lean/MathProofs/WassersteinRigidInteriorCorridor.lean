import MathProofs.WassersteinRationalSurfaceCaps
import MathProofs.WassersteinRigidCollarGeometry
import MathProofs.WassersteinEpigraphPolygon
import MathProofs.WassersteinHarnackChainCombinator

/-! Interior paths for poles near the same boundary chart. The path
length bound and the positive distance from the exterior both scale
with the distance parameter. No boundary comparison is used. -/
open Set Metric
open scoped NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "Z" => (Fin d → ℝ)

def InteriorThreeLegChain (Ω : Set E) (x z : E) (w L : ℝ) : Prop :=
  ∃ (a b c : ℝ → E) (K : ℝ≥0), (K:ℝ) ≤ L ∧
    a 0 = x ∧ a 1 = b 0 ∧ b 1 = c 0 ∧ c 1 = z ∧
    ∀ f ∈ ({a,b,c} : Set (ℝ → E)), LipschitzWith K f ∧
      ∀ t ∈ Icc (0:ℝ) 1, closedBall (f t) w ⊆ Ω

theorem InteriorThreeLegChain.mono {Ω : Set E} {x z : E} {w L w' L' : ℝ}
    (h : InteriorThreeLegChain Ω x z w L) (hw : w' ≤ w) (hL : L ≤ L') :
    InteriorThreeLegChain Ω x z w' L' := by
  obtain ⟨a,b,c,K,hK,a0,ab,bc,c1,p⟩ := h
  exact ⟨a,b,c,K,hK.trans hL,a0,ab,bc,c1,fun f hf ↦
    ⟨(p f hf).1,fun t ht ↦ (closedBall_subset_closedBall hw).trans ((p f hf).2 t ht)⟩⟩

set_option maxHeartbeats 2200000 in
theorem local_rigid_interior_three_leg_chain {Ω : Set E} (oΩ : IsOpen Ω)
    (ch : HasRigidLipschitzBoundaryCharts Ω) {η : ℝ} (η0 : 0 < η)
    {y₀ : E} (hy₀ : y₀ ∈ frontier Ω) :
    ∃ V : Set E, IsOpen V ∧ y₀ ∈ V ∧ ∃ τ > (0:ℝ), ∃ Λ > (0:ℝ), ∃ r₀ > (0:ℝ),
      ∀ y ∈ frontier Ω ∩ V, ∀ r ∈ Ioo 0 r₀, ∀ x ∈ Ω, ∀ z ∈ Ω,
        dist x y ≤ r → dist z y ≤ r →
        η*r ≤ infDist x Ωᶜ → η*r ≤ infDist z Ωᶜ →
        InteriorThreeLegChain Ω x z (τ*r) (Λ*r) := by
  have hy' : y₀ ∈ closure Ω \ Ω := by simpa [frontier,oΩ.interior_eq] using hy₀
  obtain ⟨W,i,R,c,g,G,yW,oW,lg,eq⟩ := ch y₀ hy'.1 hy'.2
  let A := sobRigidChart i R c
  let P (u : Z) := A (u,g u)
  let J (u : E) := (A.symm u).1
  let h (u : Z×ℝ) := u.2-g u.1
  obtain ⟨L,K,lA,lAi⟩ := sobRigidChart_lip i R c
  have lJ : LipschitzWith K J := by
    simpa using (LipschitzWith.prod_fst.comp lAi)
  have lP : LipschitzWith (L*(1+G)) P := by
    refine lA.comp (((LipschitzWith.id : LipschitzWith 1 (id : Z → Z)).prodMk lg).weaken ?_)
    exact max_le (le_add_of_nonneg_right (zero_le G)) (le_add_of_nonneg_left zero_le_one)
  obtain ⟨s,s0,sW⟩ := Metric.isOpen_iff.mp oW y₀ yW
  let B := (K:ℝ)*(1+(G:ℝ))
  let D := (L:ℝ)*(1+(G:ℝ))*(K:ℝ)
  let T := (L:ℝ)+1
  let τ := η/(2*T*(B+1))
  let r₀ := s/(2*(6*D+τ+2))
  have B0 : 0 ≤ B := by dsimp [B]; positivity
  have D0 : 0 ≤ D := by dsimp [D]; positivity
  have T0 : 0 < T := by dsimp [T]; positivity
  have τ0 : 0 < τ := by dsimp [τ]; positivity
  have Λ0 : 0 < 2*D+1 := by positivity
  have r₀0 : 0 < r₀ := by dsimp [r₀]; positivity
  refine ⟨ball y₀ (s/2),isOpen_ball,mem_ball_self (half_pos s0),
    τ,τ0,2*D+1,Λ0,r₀,r₀0,?_⟩
  intro y hy r hr x hx z hz xy zy xd zd
  have yD : dist y y₀ < s/2 := hy.2
  have rn : (6*D+τ+2)*r < s/2 := by
    have e := (lt_div_iff₀ (show 0 < 2*(6*D+τ+2) by positivity)).mp hr.2
    linarith only [e]
  have near (u : E) (hu : dist u y ≤ (6*D+τ+2)*r) : u ∈ W :=
    sW (show dist u y₀ < s by linarith [dist_triangle u y y₀])
  have rt : r ≤ (6*D+τ+2)*r := by nlinarith [mul_nonneg D0 hr.1.le,mul_nonneg τ0.le hr.1.le]
  have yW' : y ∈ W := near y (by simpa only [dist_self] using hr.1.le.trans rt)
  have yp : P (J y) = y := by
    have eqy := rigid_boundary_graph_value oΩ oW i R c lg.continuous eq hy.1 yW'
    change (A.symm y).2 = g (A.symm y).1 at eqy
    change A ((A.symm y).1,g (A.symm y).1) = y
    rw [← eqy]
    exact A.apply_symm_apply y
  let S := η*r/T
  have S0 : 0 < S := div_pos (mul_pos η0 hr.1) T0
  have liftHeight (u : E) (uΩ : u ∈ Ω) (uy : dist u y ≤ r)
      (ud : η*r ≤ infDist u Ωᶜ) : S ≤ h (A.symm u) := by
    have uW := near u (uy.trans rt)
    have uG : u ∈ sobRigidEpigraph i R c g ∩ W := eq ▸ ⟨uΩ,uW⟩
    have h0 : 0 < h (A.symm u) := sub_pos.mpr uG.1
    have gdist : dist (P (J u)) y ≤ D*r := by
      have pd := lP.dist_le_mul (J u) (J y)
      rw [yp] at pd
      have jd := (lJ.dist_le_mul u y).trans (mul_le_mul_of_nonneg_left uy K.coe_nonneg)
      calc
        _ ≤ ((L:ℝ)*(1+(G:ℝ))) * dist (J u) (J y) := pd
        _ ≤ ((L:ℝ)*(1+(G:ℝ))) * ((K:ℝ)*r) := mul_le_mul_of_nonneg_left jd (by positivity)
        _ = _ := by dsimp [D]; ring
    have PgW : P (J u) ∈ W := near _ (gdist.trans (by
      nlinarith [mul_nonneg D0 hr.1.le,mul_nonneg τ0.le hr.1.le]))
    have gOut : P (J u) ∉ Ω := by
      intro hg'
      have hh : P (J u) ∈ sobRigidEpigraph i R c g ∩ W := eq ▸ ⟨hg',PgW⟩
      have hh' : A.symm (A (J u,g (J u))) ∈ graphEpigraph g := hh.1
      rw [A.symm_apply_apply] at hh'
      change g (J u) < g (J u) at hh'
      exact (lt_irrefl _) hh'
    have hdist : dist u (P (J u)) ≤ (L:ℝ)*h (A.symm u) := by
      have di : dist (A.symm u) ((A.symm u).1,g (A.symm u).1) = h (A.symm u) := by
        rw [Prod.dist_eq,dist_self,Real.dist_eq]
        change max 0 |h (A.symm u)| = h (A.symm u)
        rw [abs_of_pos h0,max_eq_right h0.le]
      have e := lA.dist_le_mul (A.symm u) ((A.symm u).1,g (A.symm u).1)
      rw [A.apply_symm_apply,di] at e
      exact e
    have lo := ud.trans ((infDist_le_dist_of_mem (s:=Ωᶜ) gOut).trans hdist)
    change η*r/T ≤ h (A.symm u)
    apply (div_le_iff₀ T0).mpr
    linarith [h0]
  obtain ⟨a,b,c',N,Ne,a0,ab,bc,c1,H⟩ := epigraph_three_leg_corridor lg
    (liftHeight x hx xy xd) (liftHeight z hz zy zd)
  have dA : dist (A.symm x) (A.symm z) ≤ (K:ℝ)*(2*r) := by
    refine (lAi.dist_le_mul x z).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    linarith [dist_triangle x y z,dist_comm y z]
  have KL : (L:ℝ)*(N:ℝ) ≤ 2*D*r := by
    rw [Ne]
    calc
      _ = ((L:ℝ)*(1+(G:ℝ)))*dist (A.symm x) (A.symm z) := by ring
      _ ≤ ((L:ℝ)*(1+(G:ℝ)))*((K:ℝ)*(2*r)) := mul_le_mul_of_nonneg_left dA (by positivity)
      _ = _ := by dsimp [D]; ring
  have comp (f : ℝ → Z×ℝ) (hf : f ∈ ({a,b,c'} : Set (ℝ → Z×ℝ))) :
      LipschitzWith (L*N) (A ∘ f) ∧
        ∀ t ∈ Icc (0:ℝ) 1, closedBall ((A ∘ f) t) (τ*r) ⊆ Ω := by
    refine ⟨lA.comp (H f hf).1,?_⟩
    intro t ht v hv
    obtain ⟨hp,dd⟩ := (H f hf).2 t ht
    have xx := lA.dist_le_mul (f t) (A.symm x)
    have pxt : dist (A (f t)) x ≤ 6*D*r := by
      rw [A.apply_symm_apply] at xx
      have m := mul_le_mul_of_nonneg_left dd L.coe_nonneg
      linarith only [xx,m,KL]
    have vv : dist v (A (f t)) ≤ τ*r := hv
    have vW : v ∈ W := near v (by
      linarith [dist_triangle v (A (f t)) x,dist_triangle v x y,hr.1])
    have u := graph_height_dist_le lAi lg (A (f t)) v
    change |h (A.symm (A (f t)))-h (A.symm v)| ≤ B*dist (A (f t)) v at u
    rw [A.symm_apply_apply,dist_comm (A (f t)) v] at u
    have ts : B*τ ≤ η/(2*T) := by
      have et : τ * (2*T*(B+1)) = η := div_mul_cancel₀ _ (by positivity)
      have qt : 0 ≤ τ*(2*T) := by positivity
      apply (le_div_iff₀ (by positivity : 0 < 2*T)).mpr
      nlinarith only [et,qt]
    have half : B*(τ*r) ≤ S/2 := by
      calc
        _ = (B*τ)*r := by ring
        _ ≤ (η/(2*T))*r := mul_le_mul_of_nonneg_right ts hr.1.le
        _ = _ := by dsimp [S]; ring
    have e := (le_abs_self _).trans (u.trans ((mul_le_mul_of_nonneg_left vv B0).trans half))
    have pos : 0 < h (A.symm v) := by linarith [hp,S0]
    have mem : v ∈ sobRigidEpigraph i R c g := sub_pos.mp pos
    exact (show v ∈ Ω ∩ W from eq.symm ▸ ⟨mem,vW⟩).1
  refine ⟨A ∘ a,A ∘ b,A ∘ c',L*N,?_,?_,?_,?_,?_,?_⟩
  · change (L:ℝ)*(N:ℝ) ≤ (2*D+1)*r
    linarith [KL,hr.1]
  · simp [a0]
  · exact congrArg A ab
  · exact congrArg A bc
  · simp [c1]
  · intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · exact comp a (by simp)
    · exact comp b (by simp)
    · exact comp c' (by simp)

set_option maxHeartbeats 1100000 in
theorem bounded_rigid_interior_three_leg_chains {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {η : ℝ} (η0 : 0 < η) :
    ∃ τ > (0:ℝ), ∃ Λ > (0:ℝ), ∃ r₀ > (0:ℝ), ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀,
      ∀ x ∈ Ω, ∀ z ∈ Ω, dist x y ≤ r → dist z y ≤ r →
      η*r ≤ infDist x Ωᶜ → η*r ≤ infDist z Ωᶜ →
      InteriorThreeLegChain Ω x z (τ*r) (Λ*r) := by
  classical
  have cmp : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier (bΩ.closure.subset frontier_subset_closure)
  choose V oV memV τ τ0 Λ _ r₀ r0 h using
    fun y : frontier Ω ↦ local_rigid_interior_three_leg_chain oΩ ch η0 y.property
  have sub : frontier Ω ⊆ ⋃ y : frontier Ω, V y :=
    fun y hy ↦ mem_iUnion.mpr ⟨⟨y,hy⟩,memV ⟨y,hy⟩⟩
  obtain ⟨s,hs⟩ := cmp.elim_finite_subcover V oV sub
  obtain ⟨t,t0,ht⟩ := finite_positive_lower_surface s τ (fun x _ ↦ τ0 x)
  obtain ⟨L,L0,hL⟩ := finite_positive_upper_surface s Λ
  obtain ⟨r,rp,hr⟩ := finite_positive_lower_surface s r₀ (fun x _ ↦ r0 x)
  refine ⟨t,t0,L,L0,r,rp,?_⟩
  intro y hy a ha x hx z hz xy zy xd zd
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hs hy)
  obtain ⟨js,jV⟩ := mem_iUnion.mp hj
  exact (h j y ⟨hy,jV⟩ a ⟨ha.1,ha.2.trans_le (hr j js)⟩ x hx z hz xy zy xd zd).mono
    (mul_le_mul_of_nonneg_right (ht j js) ha.1.le) (mul_le_mul_of_nonneg_right (hL j js) ha.1.le)

theorem uniform_comparison_from_interior_three_leg_chains {Ω : Set E}
    {τ Λ C : ℝ} (τ0 : 0 < τ) :
    ∃ N > (0:ℝ),
    ∀ {r : ℝ} (r0 : 0 < r) {x z : E} (h : InteriorThreeLegChain Ω x z (τ*r) (Λ*r))
      {u : E → ℝ} (step : ∀ x ∈ Ω, ∀ z ∈ Ω, dist x z ≤ τ*r/5 →
        closedBall z (τ*r) ⊆ Ω → u x ≤ (max 1 C)*u z), u x ≤ N*u z := by
  let A := 5*Λ/τ
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 A)
  have np : (0:ℝ) < n := zero_lt_one.trans ((le_max_left _ _).trans_lt hn)
  have n0 : 0 < n := by exact_mod_cast np
  let C' := max 1 C
  have C'0 : 0 < C' := zero_lt_one.trans_le (le_max_left _ _)
  let N := (C'^n)^3
  have N0 : 0 < N := by dsimp [N]; positivity
  refine ⟨N,N0,?_⟩
  intro r r0 x z h u step
  obtain ⟨a,b,c,K,hK,a0,ab,bc,c1,H⟩ := h
  let s := τ*r/5
  have s0 : 0 < s := by dsimp [s]; positivity
  have len : (K:ℝ) ≤ (n:ℝ)*s := by
    have nt : 5*Λ < (n:ℝ)*τ := (div_lt_iff₀ τ0).mp ((le_max_right _ _).trans_lt hn)
    have l := mul_le_mul_of_nonneg_right nt.le r0.le
    dsimp [s]
    linarith only [l,hK]
  have st : 5*s = τ*r := by dsimp [s]; ring
  have cmp (f : ℝ → E) (hf : f ∈ ({a,b,c} : Set (ℝ → E))) :
      u (f 0) ≤ C'^n*u (f 1) :=
    harnack_lipschitz_path_bound C'0.le s0
      (fun a ha b hb dab bb ↦ step a ha b hb dab (by simpa only [st] using bb))
      f (H f hf).1.lipschitzOnWith
      (fun t ht ↦ by rw [st]; exact (H f hf).2 t ht) n0 len
  have A0 := cmp a (by simp)
  have B0 := cmp b (by simp)
  have C0' := cmp c (by simp)
  rw [a0,ab] at A0
  rw [bc] at B0
  rw [c1] at C0'
  calc
    _ ≤ C'^n*u (b 0) := A0
    _ ≤ C'^n*(C'^n*u (c 0)) := mul_le_mul_of_nonneg_left B0 (pow_nonneg C'0.le _)
    _ ≤ C'^n*(C'^n*(C'^n*u z)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left C0' (pow_nonneg C'0.le _))
        (pow_nonneg C'0.le _)
    _ = _ := by dsimp [N]; ring

#print axioms local_rigid_interior_three_leg_chain
#print axioms bounded_rigid_interior_three_leg_chains
#print axioms uniform_comparison_from_interior_three_leg_chains
end
end WassersteinHarmonicMapUniqueness
