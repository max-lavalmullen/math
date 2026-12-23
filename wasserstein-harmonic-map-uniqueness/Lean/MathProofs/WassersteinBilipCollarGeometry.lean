import MathProofs.WassersteinRigidCollarGeometry
import MathProofs.WassersteinTwoSidedBoundaryAtlas
import MathProofs.WassersteinGraphHausdorff
/-! Physical distance to the complement selects a nearby boundary point.
In graph coordinates, height above the graph is bounded by this distance
times the Lipschitz constants of the chart and the graph. -/
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 900000
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => (Fin d → ℝ)

def HasLipschitzFaceProjection {Ω : Set E} (p : InwardBoundaryPlaque Ω) : Prop :=
  ∃ L : ℝ≥0, LipschitzWith L (fun y : E ↦ (p.A.symm y).1)

theorem surface_ae_eq_on_bilip_plaque {Ω : Set E} (p : InwardBoundaryPlaque Ω)
    (pr : HasLipschitzFaceProjection p)
    (out : ∀ x ∈ p.B, ∀ t ∈ Ioc 0 p.T, p.A (x,p.g x-t) ∉ Ω)
    {V : Type*} {a b : E → V}
    (h : a =ᵐ[(μH[(d:ℝ)] : Measure E).restrict (frontier Ω)] b) :
    ∀ᵐ x ∂(volume : Measure X).restrict p.B, a (p.A (x,p.g x)) = b (p.A (x,p.g x)) := by
  obtain ⟨L,lP⟩ := pr
  let F (x : X) := p.A (x,p.g x)
  let S := {x ∈ p.B | a (F x) ≠ b (F x)}
  have bad : (μH[(d:ℝ)] : Measure E) ({z | a z ≠ b z} ∩ frontier Ω) = 0 := by
    have H := ae_iff.mp h
    rwa [Measure.restrict_apply₀' (isClosed_frontier.measurableSet.nullMeasurableSet)] at H
  have im : F '' S ⊆ {z | a z ≠ b z} ∩ frontier Ω := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨hx.2,two_sided_boundary_plaque_patch_subset_frontier p out
      (show F x ∈ p.patch from ⟨x,hx.1,rfl⟩)⟩
  have dX : Module.finrank ℝ X = d := by simp
  have N : μH[(Module.finrank ℝ X : ℝ)] (F '' S) = 0 := by
    rw [dX]
    exact measure_mono_null im bad
  have vS : volume S = 0 := (vertical_bilip_surface_null_iff p.lip lP
    (S:=S) (fun x _ ↦ by rw [p.A.symm_apply_apply])).1 N
  apply ae_iff.mpr
  rw [Measure.restrict_apply₀' p.mB.nullMeasurableSet]
  simpa only [S,F,inter_comm] using vS

theorem local_rigid_bilip_collar_plaque {Ω : Set E} (oΩ : IsOpen Ω)
    (charts : HasRigidLipschitzBoundaryCharts Ω) {y : E} (hy : y ∈ frontier Ω) :
    ∃ (p : InwardBoundaryPlaque Ω) (V : Set E) (ε C : ℝ),
      IsOpen V ∧ y ∈ V ∧ 0 < ε ∧ 0 < C ∧ HasLipschitzFaceProjection p ∧
      (∀ x ∈ p.B, ∀ t ∈ Ioc 0 p.T, p.A (x,p.g x-t) ∉ Ω) ∧
      (frontier Ω ∩ V ⊆ p.patch) ∧
      ∀ ξ ∈ frontier Ω ∩ V, ∀ z ∈ Ω, dist z ξ < ε →
        z ∈ inwardPlaqueStrip p (C*dist z ξ) := by
  have hy' : y ∈ closure Ω \ Ω := by simpa [frontier,oΩ.interior_eq] using hy
  obtain ⟨W,i,R,c,g,K,yW,oW,lg,eq⟩ := charts y hy'.1 hy'.2
  let A := sobRigidChart i R c
  let P (x : X) := A (x,g x)
  obtain ⟨L,Li,lA,lAi⟩ := sobRigidChart_lip i R c
  have lP' : LipschitzWith (L * max 1 K) P := lA.comp
    ((LipschitzWith.id : LipschitzWith 1 (id : X → X)).prodMk lg)
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp oW y yW
  let V := Metric.ball y (r/4)
  let B := P ⁻¹' Metric.ball y (r/2)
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
  let J := ((L * max 1 K : ℝ≥0) : ℝ) * (Li:ℝ)
  let ε := r/(4*(J+1))
  let C := (Li:ℝ)*(1+(K:ℝ))+1
  have J0 : 0 ≤ J := by dsimp [J]; positivity
  have ε0 : 0 < ε := by dsimp [ε]; positivity
  have C0 : 0 < C := by dsimp [C]; positivity
  have eε : ε * (4*(J+1)) = r := div_mul_cancel₀ _ (by positivity)
  have εr : ε ≤ r/4 := by nlinarith [mul_nonneg ε0.le J0]
  have Jε : J*ε ≤ r/4 := by nlinarith
  refine ⟨p,V,ε,C,Metric.isOpen_ball,Metric.mem_ball_self (by positivity),ε0,C0,⟨1*Li,LipschitzWith.prod_fst.comp lAi⟩,?_,?_,?_⟩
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
  · intro ξ hξ
    let v := A.symm ξ
    have ξd : dist ξ y < r/4 := hξ.2
    have ξW : ξ ∈ W := sub (show dist ξ y < r by linarith)
    have v0 := rigid_boundary_graph_value oΩ oW i R c lg.continuous eq hξ.1 ξW
    change v.2 = g v.1 at v0
    have eP : P v.1 = ξ := by
      change A (v.1,g v.1) = ξ
      rw [← v0]
      exact A.apply_symm_apply ξ
    refine ⟨v.1,?_,eP⟩
    change dist (P v.1) y < r/2
    rw [eP]
    linarith
  · intro ξ hξ z hz hdist
    let u := A.symm z
    let v := A.symm ξ
    have ξd : dist ξ y < r/4 := hξ.2
    have ξW : ξ ∈ W := sub (show dist ξ y < r by linarith)
    have zW : z ∈ W := sub (show dist z y < r by linarith [dist_triangle z ξ y])
    have v0 := rigid_boundary_graph_value oΩ oW i R c lg.continuous eq hξ.1 ξW
    change v.2 = g v.1 at v0
    have eP : P v.1 = ξ := by
      change A (v.1,g v.1) = ξ
      rw [← v0]
      exact A.apply_symm_apply ξ
    have pD : dist (P u.1) ξ ≤ J*dist z ξ := by
      conv_lhs => rw [← eP]
      have fD : dist u.1 v.1 ≤ dist u v := by rw [Prod.dist_eq]; exact le_max_left _ _
      have aD : dist u v ≤ (Li:ℝ)*dist z ξ := lAi.dist_le_mul z ξ
      have pp := (lP'.dist_le_mul u.1 v.1).trans
        (mul_le_mul_of_nonneg_left (fD.trans aD) (NNReal.coe_nonneg _))
      simpa only [J,mul_assoc] using pp
    have Bz : u.1 ∈ B := by
      change dist (P u.1) y < r/2
      have zR := (mul_le_mul_of_nonneg_left hdist.le J0).trans Jε
      linarith [dist_triangle (P u.1) ξ y]
    have zin : z ∈ sobRigidEpigraph i R c g ∩ W := eq ▸ ⟨hz,zW⟩
    have zd : g u.1 < u.2 := zin.1
    let t := u.2-g u.1
    have tp : 0 < t := sub_pos.mpr zd
    have H := rigid_graph_height_le_of_frontier oΩ oW i R c lg lAi eq hξ.1 ξW z
    change |t| ≤ ((Li:ℝ)*(1+(K:ℝ)))*dist z ξ at H
    have tC : t ≤ C*dist z ξ := by
      rw [abs_of_pos tp] at H
      apply H.trans
      exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) dist_nonneg
    refine ⟨(u.1,t),⟨Bz,⟨tp,tC⟩⟩,?_⟩
    change A (u.1,t+g u.1) = z
    rw [show t+g u.1 = u.2 by simp [t]]
    exact A.apply_symm_apply z

theorem finite_rigid_bilip_collar_cover {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (nΩ : Ωᶜ.Nonempty)
    (charts : HasRigidLipschitzBoundaryCharts Ω) :
    ∃ (p : frontier Ω → InwardBoundaryPlaque Ω) (S : Finset (frontier Ω))
      (ε C : frontier Ω → ℝ),
      (∀ j, 0 < ε j ∧ 0 < C j) ∧
      (∀ j, HasLipschitzFaceProjection (p j)) ∧
      (∀ j, ∀ x ∈ (p j).B, ∀ t ∈ Ioc 0 (p j).T, (p j).A (x,(p j).g x-t) ∉ Ω) ∧
      (frontier Ω ⊆ ⋃ j ∈ (S : Set (frontier Ω)), (p j).patch) ∧
      ∀ r > 0, (∀ j ∈ S, r ≤ ε j) →
        Ω ∩ {x | infDist x Ωᶜ < r} ⊆
          ⋃ j ∈ (S : Set (frontier Ω)), inwardPlaqueStrip (p j) (C j * r) := by
  classical
  have comp : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier (bΩ.closure.subset frontier_subset_closure)
  choose p V ε C oV memV epos cpos proj ext coversFace cover using
    fun y : frontier Ω ↦ local_rigid_bilip_collar_plaque oΩ charts y.property
  have sub : frontier Ω ⊆ ⋃ y : frontier Ω, V y :=
    fun z hz ↦ mem_iUnion.mpr ⟨⟨z,hz⟩,memV ⟨z,hz⟩⟩
  obtain ⟨S,hS⟩ := comp.elim_finite_subcover V oV sub
  refine ⟨p,S,ε,C,fun j ↦ ⟨epos j,cpos j⟩,proj,ext,?_,?_⟩
  · intro z hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hS hz)
    obtain ⟨js,jV⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨js,coversFace j ⟨hz,jV⟩⟩⟩
  · intro r r0 rε z hz
    obtain ⟨ξ,hξ,dξ⟩ := frontier_witness_of_infDist_compl_lt oΩ nΩ hz.1 r0 hz.2
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hS hξ)
    obtain ⟨js,jV⟩ := mem_iUnion.mp hj
    have dr : dist z ξ < r := dξ
    have pr := cover j ξ ⟨hξ,jV⟩ z hz.1 (dr.trans_le (rε j js))
    obtain ⟨⟨x,t⟩,ht,hzt⟩ := pr
    refine mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨js,⟨(x,t),⟨ht.1,⟨ht.2.1,?_⟩⟩,hzt⟩⟩⟩
    exact ht.2.2.trans (mul_le_mul_of_nonneg_left (by simpa only [dist_comm] using dξ.le) (cpos j).le)

#print axioms surface_ae_eq_on_bilip_plaque
#print axioms local_rigid_bilip_collar_plaque
#print axioms finite_rigid_bilip_collar_cover
end
end WassersteinHarmonicMapUniqueness
