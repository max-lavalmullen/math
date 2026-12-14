import MathProofs.WassersteinRigidBoundaryAtlas

/-! Rigid graph plaques with real strips on both sides of the boundary.
The positive strip lies inside and the reflected strip outside. -/
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 900000
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => (Fin d → ℝ)

theorem local_two_sided_boundary_plaque {Ω : Set E} (oΩ : IsOpen Ω)
    (charts : HasRigidLipschitzBoundaryCharts Ω) {y : E} (hy : y ∈ frontier Ω) :
    ∃ (p : InwardBoundaryPlaque Ω) (V : Set E), IsOpen V ∧ y ∈ V ∧ frontier Ω ∩ V ⊆ p.patch ∧
      ∀ x ∈ p.B, ∀ t ∈ Ioc 0 p.T, p.A (x,p.g x - t) ∉ Ω := by
  have hy' : y ∈ closure Ω \ Ω := by simpa [frontier,oΩ.interior_eq] using hy
  obtain ⟨W,i,R,c,g,K,yW,oW,lg,eq⟩ := charts y hy'.1 hy'.2
  let A := sobRigidChart i R c
  let P (x : X) := A (x,g x)
  obtain ⟨L,_,lA,_⟩ := sobRigidChart_lip i R c
  have lP' : LipschitzWith (L * max 1 K) P := lA.comp
    ((LipschitzWith.id : LipschitzWith 1 (id : X → X)).prodMk lg)
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp oW y yW
  let V := Metric.ball y (r/2)
  let B := P ⁻¹' V
  let T := r/(4*((L:ℝ)+1))
  have T0 : 0 < T := by dsimp [T]; positivity
  have mB : MeasurableSet B := (Metric.isOpen_ball.measurableSet.preimage lP'.continuous.measurable)
  have nearW (x : X) (hx : x ∈ B) (t : ℝ) (ht : |t| ≤ T) :
      A (x,t+g x) ∈ W := by
    have hD : dist (A (x,t+g x)) (P x) ≤ (L:ℝ)*|t| := by
      have hdist : dist ((x,t+g x) : X × ℝ) (x,g x) = |t| := by
        rw [Prod.dist_eq,dist_self,Real.dist_eq,add_sub_cancel_right,
          max_eq_right (abs_nonneg t)]
      simpa only [P,hdist] using lA.dist_le_mul (x,t+g x) (x,g x)
    have hL : (L:ℝ)*|t| ≤ r/4 := by
      have h := mul_le_mul_of_nonneg_left ht (show 0 ≤ (L:ℝ) by positivity)
      have eT : T*(4*((L:ℝ)+1)) = r := div_mul_cancel₀ _ (by positivity)
      nlinarith [mul_nonneg (show 0 ≤ T from T0.le) (show 0 ≤ (L:ℝ) by positivity)]
    have yD : dist (P x) y < r/2 := hx
    apply sub
    change dist (A (x,t+g x)) y < r
    linarith [dist_triangle (A (x,t+g x)) (P x) y]
  let p : InwardBoundaryPlaque Ω :=
    ⟨A,g,R (euclideanVerticalLinearEquiv i (0,1)),sobRigidChart_vertical_line i R c,
      sobRigidChart_preserving i R c,B,mB,lg.continuous.measurable,_,lP',T,T0, by
        intro x hx t ht
        have hW := nearW x hx t (by simpa only [abs_of_pos ht.1] using ht.2)
        have inG : A (x,t+g x) ∈ sobRigidEpigraph i R c g := by
          change A.symm (A (x,t+g x)) ∈ graphEpigraph g
          rw [A.symm_apply_apply]
          change g x < t+g x
          linarith [ht.1]
        exact (show A (x,t+g x) ∈ Ω ∩ W from eq.symm ▸ ⟨inG,hW⟩).1⟩
  refine ⟨p,V,Metric.isOpen_ball,Metric.mem_ball_self (by positivity),?_,?_⟩
  · intro z hz
    let v := A.symm z
    have zW : z ∈ W := sub (show dist z y < r from (show dist z y < r/2 from hz.2).trans (by linarith))
    have h := rigid_boundary_graph_value oΩ oW i R c lg.continuous eq hz.1 zW
    change v.2 = g v.1 at h
    have pp : P v.1 = z := by
      change A (v.1,g v.1) = z
      rw [← h]
      exact A.apply_symm_apply z
    exact ⟨v.1,show P v.1 ∈ V from pp.symm ▸ hz.2,pp⟩
  · intro x hx t ht inside
    change A (x,g x-t) ∈ Ω at inside
    have hW := nearW x hx (-t) (by simpa only [abs_neg,abs_of_pos ht.1] using ht.2)
    rw [show -t+g x = g x-t by ring] at hW
    have inG := (show A (x,g x-t) ∈ Ω ∩ W from ⟨inside,hW⟩)
    rw [eq] at inG
    have bad := inG.1
    change A.symm (A (x,g x-t)) ∈ graphEpigraph g at bad
    rw [A.symm_apply_apply] at bad
    change g x < g x-t at bad
    linarith [ht.1]

theorem finite_two_sided_boundary_plaque_cover {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (charts : HasRigidLipschitzBoundaryCharts Ω) :
    ∃ (p : frontier Ω → InwardBoundaryPlaque Ω) (s : Finset (frontier Ω)),
      frontier Ω ⊆ ⋃ j ∈ (s : Set (frontier Ω)), (p j).patch ∧
      ∀ j, ∀ x ∈ (p j).B, ∀ t ∈ Ioc 0 (p j).T, (p j).A (x,(p j).g x-t) ∉ Ω := by
  classical
  have C : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier (bΩ.closure.subset frontier_subset_closure)
  choose p V oV memV subV out using fun y : frontier Ω ↦ local_two_sided_boundary_plaque oΩ charts y.property
  have S : frontier Ω ⊆ ⋃ y : frontier Ω, V y := fun y hy ↦ mem_iUnion.mpr ⟨⟨y,hy⟩,memV ⟨y,hy⟩⟩
  obtain ⟨s,hs⟩ := C.elim_finite_subcover V oV S
  refine ⟨p,s,?_,out⟩
  intro y hy
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hs hy)
  obtain ⟨js,jV⟩ := mem_iUnion.mp hj
  exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨js,subV j ⟨hy,jV⟩⟩⟩

theorem two_sided_boundary_plaque_patch_subset_frontier {Ω : Set E} (p : InwardBoundaryPlaque Ω)
    (out : ∀ x ∈ p.B, ∀ t ∈ Ioc 0 p.T, p.A (x,p.g x-t) ∉ Ω) :
    p.patch ⊆ frontier Ω := by
  rintro y ⟨x,hx,rfl⟩
  rw [frontier_eq_closure_inter_closure]
  haveI : NeBot (𝓝[Ioc 0 p.T] (0:ℝ)) := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_Ioc p.Tpos.ne]
    exact ⟨le_rfl,p.Tpos.le⟩
  have cp : Continuous (fun t : ℝ ↦ p.A (x,t+p.g x)) := by
    rw [show (fun t : ℝ ↦ p.A (x,t+p.g x)) =
      (fun t : ℝ ↦ p.A (x,0)+(t+p.g x) • p.e) from funext (fun t ↦ p.line x (t+p.g x))]
    fun_prop
  have cm : Continuous (fun t : ℝ ↦ p.A (x,p.g x-t)) := by
    rw [show (fun t : ℝ ↦ p.A (x,p.g x-t)) =
      (fun t : ℝ ↦ p.A (x,0)+(p.g x-t) • p.e) from funext (fun t ↦ p.line x (p.g x-t))]
    fun_prop
  constructor
  · apply mem_closure_of_tendsto (f:=fun t : ℝ ↦ p.A (x,t+p.g x))
      (b:=𝓝[Ioc 0 p.T] (0:ℝ))
    · have L : ContinuousWithinAt (fun t : ℝ ↦ p.A (x,t+p.g x)) (Ioc 0 p.T) 0 :=
        cp.continuousAt.continuousWithinAt
      simpa only [zero_add] using L.tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact p.inside x hx t ht
  · apply mem_closure_of_tendsto (f:=fun t : ℝ ↦ p.A (x,p.g x-t))
      (b:=𝓝[Ioc 0 p.T] (0:ℝ))
    · have L : ContinuousWithinAt (fun t : ℝ ↦ p.A (x,p.g x-t)) (Ioc 0 p.T) 0 :=
        cm.continuousAt.continuousWithinAt
      simpa only [sub_zero] using L.tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact out x hx t ht

theorem finite_two_sided_boundary_plaque_cover_exact {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (charts : HasRigidLipschitzBoundaryCharts Ω) :
    ∃ (p : frontier Ω → InwardBoundaryPlaque Ω) (s : Finset (frontier Ω)),
      frontier Ω = ⋃ j ∈ (s : Set (frontier Ω)), (p j).patch ∧
      ∀ j, ∀ x ∈ (p j).B, ∀ t ∈ Ioc 0 (p j).T, (p j).A (x,(p j).g x-t) ∉ Ω := by
  obtain ⟨p,s,C,O⟩ := finite_two_sided_boundary_plaque_cover oΩ bΩ charts
  exact ⟨p,s,Subset.antisymm C (iUnion_subset fun j ↦ iUnion_subset fun _ ↦
    two_sided_boundary_plaque_patch_subset_frontier (p j) (O j)),O⟩

#print axioms local_two_sided_boundary_plaque
#print axioms finite_two_sided_boundary_plaque_cover
#print axioms two_sided_boundary_plaque_patch_subset_frontier
#print axioms finite_two_sided_boundary_plaque_cover_exact
end
end WassersteinHarmonicMapUniqueness
