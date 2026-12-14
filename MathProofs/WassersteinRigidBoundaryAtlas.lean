import MathProofs.WassersteinBoundedLipschitzExtension

/-! A bounded Lipschitz source has a genuine finite cover by inward
rigid graph plaques of positive strip depth. -/
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => (Fin d → ℝ)

structure InwardBoundaryPlaque (Ω : Set E) where
  A : (X × ℝ) ≃ᵐ E
  g : X → ℝ
  e : E
  line : ∀ x t, A (x,t) = A (x,0)+t • e
  preserving : MeasurePreserving A ((volume : Measure X).prod volume) volume
  B : Set X
  mB : MeasurableSet B
  mg : Measurable g
  K : ℝ≥0
  lip : LipschitzWith K (fun x ↦ A (x,g x))
  T : ℝ
  Tpos : 0 < T
  inside : ∀ x ∈ B, ∀ t ∈ Ioc 0 T, A (x,t+g x) ∈ Ω

def InwardBoundaryPlaque.patch {Ω : Set E} (p : InwardBoundaryPlaque Ω) : Set E :=
  (fun x ↦ p.A (x,p.g x)) '' p.B

theorem sobRigidChart_vertical_line (i : Fin (d+1)) (R : E ≃ₗᵢ[ℝ] E) (c : E)
    (x : X) (t : ℝ) :
    sobRigidChart i R c (x,t) = sobRigidChart i R c (x,0) +
      t • R (euclideanVerticalLinearEquiv i (0,1)) := by
  let L := euclideanVerticalLinearEquiv i
  change R (L (x,t)) + c = R (L (x,0)) + c + t • R (L (0,1))
  have h : (x,t) = (x,(0:ℝ)) + t • ((0:X),(1:ℝ)) := by ext <;> simp
  conv_lhs => rw [h, map_add, map_smul, map_add, map_smul]
  abel

theorem rigid_boundary_graph_value {Ω W : Set E} (oΩ : IsOpen Ω) (oW : IsOpen W)
    (i : Fin (d+1)) (R : E ≃ₗᵢ[ℝ] E) (c : E) {g : X → ℝ} (hg : Continuous g)
    (eq : Ω ∩ W = sobRigidEpigraph i R c g ∩ W)
    {y : E} (hy : y ∈ frontier Ω) (yW : y ∈ W) :
    ((sobRigidChart i R c).symm y).2 = g ((sobRigidChart i R c).symm y).1 := by
  let A := sobRigidChart i R c
  have hy' : y ∈ closure Ω \ Ω := by simpa [frontier,oΩ.interior_eq] using hy
  have notG : ¬ g (A.symm y).1 < (A.symm y).2 := by
    intro h
    exact hy'.2 (show y ∈ Ω ∩ W from eq.symm ▸ ⟨h,yW⟩).1
  apply le_antisymm (le_of_not_gt notG)
  by_contra! h
  obtain ⟨_,_,_,K⟩ := sobRigidChart_lip i R c
  let V := W ∩ {z | (A.symm z).2 < g (A.symm z).1}
  have oV : IsOpen V := oW.inter
    (isOpen_lt (continuous_snd.comp K.continuous) (hg.comp (continuous_fst.comp K.continuous)))
  obtain ⟨z,hz,hΩ⟩ := mem_closure_iff_nhds.mp hy'.1 V (oV.mem_nhds ⟨yW,h⟩)
  have zG : z ∈ sobRigidEpigraph i R c g ∩ W := by
    rw [← eq]
    exact ⟨hΩ,hz.1⟩
  have zg : g (A.symm z).1 < (A.symm z).2 := zG.1
  exact (not_lt_of_ge hz.2.le) zg

theorem local_inward_boundary_plaque {Ω : Set E} (oΩ : IsOpen Ω)
    (charts : HasRigidLipschitzBoundaryCharts Ω) {y : E} (hy : y ∈ frontier Ω) :
    ∃ (p : InwardBoundaryPlaque Ω) (V : Set E), IsOpen V ∧ y ∈ V ∧ frontier Ω ∩ V ⊆ p.patch := by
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
  let p : InwardBoundaryPlaque Ω :=
    ⟨A,g,R (euclideanVerticalLinearEquiv i (0,1)),sobRigidChart_vertical_line i R c,
      sobRigidChart_preserving i R c,B,mB,lg.continuous.measurable,_,lP',T,T0, by
        intro x hx t ht
        have hD : dist (A (x,t+g x)) (P x) ≤ (L:ℝ)*t := by
          have hdist : dist ((x,t+g x) : X × ℝ) (x,g x) = t := by
            rw [Prod.dist_eq,dist_self,Real.dist_eq,add_sub_cancel_right,
              abs_of_nonneg ht.1.le,max_eq_right ht.1.le]
          simpa only [P,hdist] using lA.dist_le_mul (x,t+g x) (x,g x)
        have hL : (L:ℝ)*t ≤ r/4 := by
          have h := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ (L:ℝ) by positivity)
          have eT : T*(4*((L:ℝ)+1)) = r :=
            div_mul_cancel₀ _ (by positivity)
          nlinarith [mul_nonneg (show 0 ≤ T from T0.le) (show 0 ≤ (L:ℝ) by positivity)]
        have yD : dist (P x) y < r/2 := hx
        have hW : A (x,t+g x) ∈ W := sub (show dist (A (x,t+g x)) y < r by
          linarith [dist_triangle (A (x,t+g x)) (P x) y])
        have inG : A (x,t+g x) ∈ sobRigidEpigraph i R c g := by
          change A.symm (A (x,t+g x)) ∈ graphEpigraph g
          rw [A.symm_apply_apply]
          change g x < t+g x
          linarith [ht.1]
        exact (show A (x,t+g x) ∈ Ω ∩ W from eq.symm ▸ ⟨inG,hW⟩).1⟩
  refine ⟨p,V,Metric.isOpen_ball,Metric.mem_ball_self (by positivity),?_⟩
  intro z hz
  let v := A.symm z
  have zW : z ∈ W := sub (show dist z y < r from (show dist z y < r/2 from hz.2).trans (by linarith))
  have h := rigid_boundary_graph_value oΩ oW i R c lg.continuous eq hz.1 zW
  change v.2 = g v.1 at h
  have pp : P v.1 = z := by
    change A (v.1,g v.1) = z
    rw [← h]
    exact A.apply_symm_apply z
  exact ⟨v.1,show P v.1 ∈ V from pp.symm ▸ hz.2,pp⟩

theorem finite_inward_boundary_plaque_cover {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (charts : HasRigidLipschitzBoundaryCharts Ω) :
    ∃ (p : frontier Ω → InwardBoundaryPlaque Ω) (s : Finset (frontier Ω)),
      frontier Ω ⊆ ⋃ j ∈ (s : Set (frontier Ω)), (p j).patch := by
  classical
  have C : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier (bΩ.closure.subset frontier_subset_closure)
  choose p V oV memV subV using fun y : frontier Ω ↦ local_inward_boundary_plaque oΩ charts y.property
  have S : frontier Ω ⊆ ⋃ y : frontier Ω, V y := fun y hy ↦ mem_iUnion.mpr ⟨⟨y,hy⟩,memV ⟨y,hy⟩⟩
  obtain ⟨s,hs⟩ := C.elim_finite_subcover V oV S
  refine ⟨p,s,?_⟩
  intro y hy
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hs hy)
  obtain ⟨js,jV⟩ := mem_iUnion.mp hj
  exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨js,subV j ⟨hy,jV⟩⟩⟩

#print axioms sobRigidChart_vertical_line
#print axioms rigid_boundary_graph_value
#print axioms local_inward_boundary_plaque
#print axioms finite_inward_boundary_plaque_cover
end
end WassersteinHarmonicMapUniqueness
