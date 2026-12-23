import MathProofs.WassersteinLipschitzSurfaceFinite

/-! Ahlfors-scale bounds for the actual Hausdorff surface measure in a
bounded rigid Lipschitz source, proved by two Lipschitz images of balls
in the graph coordinates. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "Z" => (Fin d → ℝ)

theorem baseHausdorff_closedBall (a : Z) {r : ℝ} (h : 0 ≤ r) :
    (μH[(d:ℝ)] : Measure Z) (closedBall a r) = ENNReal.ofReal ((2*r)^d) := by
  have e : (μH[(d:ℝ)] : Measure Z) = volume := by
    simpa only [Fintype.card_fin] using (hausdorffMeasure_pi_real (ι:=Fin d))
  rw [e,Real.volume_pi_closedBall _ h,Fintype.card_fin]

theorem rigid_graph_point_frontier {Ω W : Set E} (oΩ : IsOpen Ω) (oW : IsOpen W)
    (i : Fin (d+1)) (R : E ≃ₗᵢ[ℝ] E) (c : E) (g : Z → ℝ)
    (eq : Ω ∩ W = sobRigidEpigraph i R c g ∩ W) (z : Z)
    (hz : sobRigidChart i R c (z,g z) ∈ W) :
    sobRigidChart i R c (z,g z) ∈ frontier Ω := by
  let A := sobRigidChart i R c
  let y := A (z,g z)
  have y0 : A.symm y = (z,g z) := A.symm_apply_apply _
  have yout : y ∉ Ω := by
    intro hin
    have hg : y ∈ sobRigidEpigraph i R c g ∩ W := eq ▸ ⟨hin,hz⟩
    have h : g (A.symm y).1 < (A.symm y).2 := hg.1
    rw [y0] at h
    exact (lt_irrefl _) h
  have ycl : y ∈ closure Ω := by
    obtain ⟨L,_,lA,_⟩ := sobRigidChart_lip i R c
    obtain ⟨δ,δ0,sub⟩ := Metric.isOpen_iff.mp oW y hz
    apply Metric.mem_closure_iff.mpr
    intro ε ε0
    let t := min δ ε/(2*((L:ℝ)+1))
    have t0 : 0 < t := by dsimp [t]; positivity
    let w := A (z,t+g z)
    have D : dist w y ≤ (L:ℝ)*t := by
      have ds : dist ((z,t+g z):Z×ℝ) (z,g z) = t := by
        rw [Prod.dist_eq,dist_self,Real.dist_eq,add_sub_cancel_right,abs_of_pos t0,
          max_eq_right t0.le]
      simpa only [w,y,ds] using lA.dist_le_mul (z,t+g z) (z,g z)
    have hmin : (L:ℝ)*t ≤ min δ ε/2 := by
      have et : t*(2*((L:ℝ)+1)) = min δ ε := div_mul_cancel₀ _ (by positivity)
      nlinarith
    have hδ : dist w y < δ := by linarith [min_le_left δ ε]
    have hε : dist y w < ε := by rw [dist_comm]; linarith [min_le_right δ ε]
    have wG : w ∈ sobRigidEpigraph i R c g := by
      change A.symm (A (z,t+g z)) ∈ graphEpigraph g
      rw [A.symm_apply_apply]
      change g z < t+g z
      linarith
    have WΩ : w ∈ Ω ∩ W := eq.symm ▸ ⟨wG,sub hδ⟩
    exact ⟨w,WΩ.1,hε⟩
  rw [frontier,oΩ.interior_eq]
  exact ⟨ycl,yout⟩

set_option maxHeartbeats 1000000 in
theorem local_rigid_surface_cap_coordinates {Ω : Set E} (oΩ : IsOpen Ω)
    (charts : HasRigidLipschitzBoundaryCharts Ω) {y₀ : E} (hy₀ : y₀ ∈ frontier Ω) :
    ∃ (V : Set E) (P : Z → E) (J : E → Z) (L K : ℝ≥0) (r₀ : ℝ),
      IsOpen V ∧ y₀ ∈ V ∧ 1 ≤ L ∧ 1 ≤ K ∧ LipschitzWith L P ∧ LipschitzWith K J ∧
      (∀ x, J (P x) = x) ∧ 0 < r₀ ∧
      ∀ y ∈ frontier Ω ∩ V, ∀ r ∈ Ioo 0 r₀,
        P '' closedBall (J y) (r/L) ⊆ frontier Ω ∩ closedBall y r ∧
        frontier Ω ∩ closedBall y r ⊆ P '' closedBall (J y) ((K:ℝ)*r) := by
  have hy' : y₀ ∈ closure Ω \ Ω := by simpa [frontier,oΩ.interior_eq] using hy₀
  obtain ⟨W,i,R,c,g,G,yW,oW,lg,eq⟩ := charts y₀ hy'.1 hy'.2
  let A := sobRigidChart i R c
  let P (z : Z) := A (z,g z)
  let J (y : E) := (A.symm y).1
  obtain ⟨La,Ja,la,lja⟩ := sobRigidChart_lip i R c
  let L : ℝ≥0 := max 1 (La*max 1 G)
  let K : ℝ≥0 := max 1 (1*Ja)
  have lP : LipschitzWith L P :=
    (la.comp ((LipschitzWith.id : LipschitzWith 1 (id : Z → Z)).prodMk lg)).weaken (le_max_right _ _)
  have lJ : LipschitzWith K J := (LipschitzWith.prod_fst.comp lja).weaken (le_max_right _ _)
  have jP (z : Z) : J (P z) = z := by simp [J,P]
  obtain ⟨s,hs,sub⟩ := Metric.isOpen_iff.mp oW y₀ yW
  let V := ball y₀ (s/2)
  have L0 : 0 < (L:ℝ) := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (by exact_mod_cast le_max_left 1 (La*max 1 G))
  refine ⟨V,P,J,L,K,s/2,isOpen_ball,mem_ball_self (half_pos hs),
    le_max_left ..,le_max_left ..,lP,lJ,jP,half_pos hs,?_⟩
  intro y hy r hr
  have yD : dist y y₀ < s/2 := hy.2
  have near (x : E) (hx : dist x y ≤ r) : x ∈ W :=
    sub (show dist x y₀ < s by linarith [dist_triangle x y y₀,hr.2])
  have atGraph (x : E) (hx : x ∈ frontier Ω) (hw : x ∈ W) : P (J x) = x := by
    have val := rigid_boundary_graph_value oΩ oW i R c lg.continuous eq hx hw
    change (A.symm x).2 = g (A.symm x).1 at val
    change A ((A.symm x).1,g (A.symm x).1) = x
    rw [← val]
    exact A.apply_symm_apply x
  have yp : P (J y) = y := atGraph y hy.1 (near y (by simp [hr.1.le]))
  constructor
  · rintro x ⟨z,hz,rfl⟩
    have zd : dist z (J y) ≤ r/L := hz
    have xp := lP.dist_le_mul z (J y)
    rw [yp] at xp
    have bound : dist (P z) y ≤ r := by
      refine xp.trans ((mul_le_mul_of_nonneg_left zd L.coe_nonneg).trans_eq ?_)
      field_simp
    exact ⟨rigid_graph_point_frontier oΩ oW i R c g eq z (near (P z) bound),bound⟩
  · intro x hx
    have xd : dist x y ≤ r := hx.2
    refine ⟨J x,?_,atGraph x hx.1 (near x xd)⟩
    exact (lJ.dist_le_mul x y).trans (mul_le_mul_of_nonneg_left xd K.coe_nonneg)

set_option maxHeartbeats 1600000 in
theorem sourceSurface_cap_from_coordinate_bounds {Ω : Set E} {P : Z → E} {J : E → Z}
    {L K : ℝ≥0} (lp : LipschitzWith L P) (lj : LipschitzWith K J)
    (hL : 1 ≤ L) (hK : 1 ≤ K) (pr : ∀ x, J (P x) = x)
    {r : ℝ} (hr : 0 < r) (y : E)
    (lower : P '' closedBall (J y) (r/L) ⊆ frontier Ω ∩ closedBall y r)
    (upper : frontier Ω ∩ closedBall y r ⊆ P '' closedBall (J y) ((K:ℝ)*r)) :
    ((2/(L:ℝ))^d/(K:ℝ)^d)*r^d ≤ (sourceSurface Ω).real (closedBall y r) ∧
    (sourceSurface Ω).real (closedBall y r) ≤ (L:ℝ)^d*(2*(K:ℝ))^d*r^d := by
  let U := frontier Ω ∩ closedBall y r
  let μ := (μH[(d:ℝ)] : Measure E)
  let ν := (μH[(d:ℝ)] : Measure Z)
  have L0 : 0 < (L:ℝ) := by
    have h : (1:ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have K0 : 0 < (K:ℝ) := by
    have h : (1:ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have d0 : 0 ≤ (d:ℝ) := by positivity
  have ul := (measure_mono (μ:=μ) upper).trans (lp.hausdorffMeasure_image_le d0 (closedBall (J y) ((K:ℝ)*r)))
  change μ U ≤ (L : ℝ≥0∞) ^ (d:ℝ) * ν (closedBall (J y) ((K:ℝ)*r)) at ul
  rw [baseHausdorff_closedBall _ (mul_nonneg K0.le hr.le), ENNReal.rpow_natCast] at ul
  have ft : (L : ℝ≥0∞)^d * ENNReal.ofReal ((2*((K:ℝ)*r))^d) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) ENNReal.ofReal_lt_top
  have mfin := ul.trans_lt ft
  have lo : closedBall (J y) (r/L) ⊆ J '' U := by
    intro z hz
    exact ⟨P z,lower ⟨z,hz,rfl⟩,pr z⟩
  have ll := (measure_mono (μ:=ν) lo).trans (lj.hausdorffMeasure_image_le d0 U)
  change ν (closedBall (J y) (r/L)) ≤ (K : ℝ≥0∞)^(d:ℝ)*μ U at ll
  rw [baseHausdorff_closedBall _ (div_nonneg hr.le L0.le),ENNReal.rpow_natCast] at ll
  have lf : (K : ℝ≥0∞)^d*μ U ≠ ⊤ :=
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) mfin).ne
  have LL := ENNReal.toReal_mono lf ll
  rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.coe_toReal] at LL
  have UL := ENNReal.toReal_mono ft.ne ul
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.coe_toReal,ENNReal.toReal_ofReal (by positivity)] at UL
  have sr : (sourceSurface Ω).real (closedBall y r) = (μ U).toReal := by
    unfold Measure.real sourceSurface
    rw [Measure.restrict_apply isClosed_closedBall.measurableSet,inter_comm]
  rw [sr]
  constructor
  · rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (pow_pos K0 _)).mpr
    rw [← mul_pow]
    convert LL using 1 <;> ring
  · refine UL.trans_eq ?_
    rw [mul_assoc,← mul_pow]
    ring

theorem local_rigid_surface_cap_bounds {Ω : Set E} (oΩ : IsOpen Ω)
    (charts : HasRigidLipschitzBoundaryCharts Ω) {y₀ : E} (hy₀ : y₀ ∈ frontier Ω) :
    ∃ V : Set E, IsOpen V ∧ y₀ ∈ V ∧
      ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ r₀ > (0:ℝ),
        ∀ y ∈ frontier Ω ∩ V, ∀ r ∈ Ioo 0 r₀,
          c*r^d ≤ (sourceSurface Ω).real (closedBall y r) ∧
          (sourceSurface Ω).real (closedBall y r) ≤ C*r^d := by
  obtain ⟨V,P,J,L,K,r₀,vO,v0,L1,K1,lp,lj,pr,rp,h⟩ :=
    local_rigid_surface_cap_coordinates oΩ charts hy₀
  have L0 : 0 < (L:ℝ) := by
    have h : (1:ℝ) ≤ L := by exact_mod_cast L1
    linarith
  have K0 : 0 < (K:ℝ) := by
    have h : (1:ℝ) ≤ K := by exact_mod_cast K1
    linarith
  refine ⟨V,vO,v0,(2/(L:ℝ))^d/(K:ℝ)^d,by positivity,
    (L:ℝ)^d*(2*(K:ℝ))^d,by positivity,r₀,rp,?_⟩
  intro y hy r hr
  obtain ⟨l,u⟩ := h y hy r hr
  exact sourceSurface_cap_from_coordinate_bounds lp lj L1 K1 pr hr.1 y l u

theorem finite_positive_lower_surface {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 < f x) : ∃ t > 0, ∀ x ∈ s, t ≤ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨t,ht,ts⟩ := ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
    refine ⟨min t (f a),lt_min ht (hf a (Finset.mem_insert_self _ _)),?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (ts x hx)

theorem finite_positive_upper_surface {α : Type*} (s : Finset α) (f : α → ℝ) :
    ∃ t > 0, ∀ x ∈ s, f x ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨t,ht,ts⟩ := ih
    refine ⟨max t (f a),ht.trans_le (le_max_left _ _),?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact le_max_right _ _
    · exact (ts x hx).trans (le_max_left _ _)

theorem bounded_rigid_sourceSurface_cap_scale {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (charts : HasRigidLipschitzBoundaryCharts Ω) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ r₀ > (0:ℝ),
      ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀,
        c*r^d ≤ (sourceSurface Ω).real (closedBall y r) ∧
        (sourceSurface Ω).real (closedBall y r) ≤ C*r^d := by
  classical
  have cmp : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier (bΩ.closure.subset frontier_subset_closure)
  choose V oV memV c c0 C C0 r₀ r0 h using
    fun y : frontier Ω ↦ local_rigid_surface_cap_bounds oΩ charts y.property
  have sub : frontier Ω ⊆ ⋃ y : frontier Ω, V y :=
    fun y hy ↦ mem_iUnion.mpr ⟨⟨y,hy⟩,memV ⟨y,hy⟩⟩
  obtain ⟨s,hs⟩ := cmp.elim_finite_subcover V oV sub
  obtain ⟨a,a0,ha⟩ := finite_positive_lower_surface s c (fun x _ ↦ c0 x)
  obtain ⟨A,A0,hA⟩ := finite_positive_upper_surface s C
  obtain ⟨r,rp,hr⟩ := finite_positive_lower_surface s r₀ (fun x _ ↦ r0 x)
  refine ⟨a,a0,A,A0,r,rp,?_⟩
  intro y hy t ht
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hs hy)
  obtain ⟨js,jV⟩ := mem_iUnion.mp hj
  obtain ⟨lo,up⟩ := h j y ⟨hy,jV⟩ t ⟨ht.1,ht.2.trans_le (hr j js)⟩
  exact ⟨(mul_le_mul_of_nonneg_right (ha j js) (pow_nonneg ht.1.le _)).trans lo,
    up.trans (mul_le_mul_of_nonneg_right (hA j js) (pow_nonneg ht.1.le _))⟩

theorem bounded_rigid_sourceSurface_cap_doubling {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (charts : HasRigidLipschitzBoundaryCharts Ω) :
    ∃ D > (0:ℝ), ∃ r₀ > (0:ℝ), ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀,
      0 < (sourceSurface Ω).real (closedBall y r) ∧
      ∀ A > (0:ℝ), A*r < r₀ →
        (sourceSurface Ω).real (closedBall y (A*r)) ≤
          D*A^d*(sourceSurface Ω).real (closedBall y r) := by
  obtain ⟨c,c0,C,C0,R,R0,h⟩ := bounded_rigid_sourceSurface_cap_scale oΩ bΩ charts
  refine ⟨C/c,div_pos C0 c0,R,R0,?_⟩
  intro y hy r hr
  obtain ⟨lo,_⟩ := h y hy r hr
  refine ⟨(mul_pos c0 (pow_pos hr.1 _)).trans_le lo,?_⟩
  intro A A0 hA
  have upper := (h y hy (A*r) ⟨mul_pos A0 hr.1,hA⟩).2
  calc
    _ ≤ C*(A*r)^d := upper
    _ = (C/c)*A^d*(c*r^d) := by rw [mul_pow]; field_simp [c0.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lo (by positivity)

#print axioms baseHausdorff_closedBall
#print axioms rigid_graph_point_frontier
#print axioms local_rigid_surface_cap_coordinates
#print axioms sourceSurface_cap_from_coordinate_bounds
#print axioms bounded_rigid_sourceSurface_cap_scale
#print axioms bounded_rigid_sourceSurface_cap_doubling
end
end WassersteinHarmonicMapUniqueness
