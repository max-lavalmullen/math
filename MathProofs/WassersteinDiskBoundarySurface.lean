import MathProofs.WassersteinDiskCollarCharts
import MathProofs.WassersteinSphereCapGeometry
import MathProofs.WassersteinGraphHausdorff
import MathProofs.WassersteinRigidEpigraph

/-! The four actual disk plaques carry exactly the surface null sets.
Their inward vertical paths are quantitatively nontangential. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology InnerProductSpace NNReal ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
local notation "E" => SourceEuclidean 2
local notation "Ω" => (Metric.ball (0:E) 1)
local notation "X" => (Fin 1 → ℝ)
local notation "B" => diskCollarBase

def diskPlaque (k : Fin 2 × Bool) (x : X) : E :=
  diskCollarChart k.1 k.2 (x,diskCollarEdge x)

def diskPlaqueProjection (k : Fin 2 × Bool) (y : E) : X :=
  (sobRigidChart k.1 (diskCollarIsometry k.2) 0).symm y |>.1

def diskBoundaryMeasure : Measure E := (μH[1] : Measure E).restrict (frontier Ω)

theorem diskPlaque_frontier (k : Fin 2 × Bool) {x : X} (hx : x ∈ B) :
    diskPlaque k x ∈ frontier Ω := by
  rw [frontier_ball _ (by norm_num)]
  exact diskCollarChart_boundary k.1 k.2 hx

theorem diskChart_eq_rigid (k : Fin 2 × Bool) (z : X × ℝ) :
    diskCollarChart k.1 k.2 z = sobRigidChart k.1 (diskCollarIsometry k.2) 0 z := by
  change _ = diskCollarChart k.1 k.2 z + 0
  simp only [add_zero]

theorem diskPlaqueProjection_left_inverse (k : Fin 2 × Bool) (x : X) :
    diskPlaqueProjection k (diskPlaque k x) = x := by
  unfold diskPlaqueProjection diskPlaque
  rw [diskChart_eq_rigid k]
  simp

theorem diskPlaqueProjection_lipschitz (k : Fin 2 × Bool) :
    ∃ L : ℝ≥0, LipschitzWith L (diskPlaqueProjection k) := by
  obtain ⟨_,L,_,hl⟩ := sobRigidChart_lip k.1 (diskCollarIsometry k.2) (0:E)
  exact ⟨1*L, LipschitzWith.prod_fst.comp hl⟩

theorem diskCollarEdge_continuous : Continuous diskCollarEdge :=
  (Real.continuous_sqrt.comp (continuous_const.sub ((continuous_apply 0).pow 2))).neg

theorem diskCollarEdge_lipschitzOn : LipschitzOnWith 2 diskCollarEdge B := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  let a := Real.sqrt (1-(x 0)^2)
  let b := Real.sqrt (1-(y 0)^2)
  have xx : (x 0)^2 < (3:ℝ)/4 := hx
  have yy : (y 0)^2 < (3:ℝ)/4 := hy
  have aa : (1:ℝ)/2 ≤ a := Real.le_sqrt_of_sq_le (by linarith)
  have bb : (1:ℝ)/2 ≤ b := Real.le_sqrt_of_sq_le (by linarith)
  have A : a^2 = (1:ℝ)^2-|x 0|^2 := by
    rw [sq_abs,one_pow]
    exact Real.sq_sqrt (by linarith)
  have B₀ : b^2 = (1:ℝ)^2-|y 0|^2 := by
    rw [sq_abs,one_pow]
    exact Real.sq_sqrt (by linarith)
  have nx : |x 0| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have ny : |y 0| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have L := sphere_cap_height_lipschitz (by norm_num : (0:ℝ) < 1) aa bb
    (abs_nonneg (x 0)) (abs_nonneg (y 0)) nx ny A B₀
  rw [Real.dist_eq]
  change |-a - -b| ≤ (2:ℝ) * dist x y
  rw [show -a - -b = b-a by ring,abs_sub_comm b a]
  exact L.trans (mul_le_mul_of_nonneg_left
    ((abs_abs_sub_abs_le_abs_sub _ _).trans (by
      rw [← Real.dist_eq]; exact dist_le_pi_dist x y (0:Fin 1))) (by norm_num))

theorem diskPlaque_lipschitzOn (k : Fin 2 × Bool) :
    ∃ K : ℝ≥0, LipschitzOnWith K (diskPlaque k) B := by
  obtain ⟨K,_,hl,_⟩ := sobRigidChart_lip k.1 (diskCollarIsometry k.2) (0:E)
  have J : LipschitzOnWith (max 1 2) (fun x : X ↦ (x,diskCollarEdge x)) B :=
    (LipschitzWith.id : LipschitzWith 1 (id : X → X)).lipschitzOnWith.prodMk diskCollarEdge_lipschitzOn
  refine ⟨K*max 1 2,?_⟩
  convert hl.comp_lipschitzOnWith J using 1
  funext x
  exact diskChart_eq_rigid k (x,diskCollarEdge x)

theorem diskPlaque_measurable (k : Fin 2 × Bool) : Measurable (diskPlaque k) := by
  have h : diskPlaque k = sobRigidChart k.1 (diskCollarIsometry k.2) 0 ∘
      (fun x : X ↦ (x,diskCollarEdge x)) := funext fun x ↦ diskChart_eq_rigid k _
  rw [h]
  exact (sobRigidChart k.1 (diskCollarIsometry k.2) (0:E)).measurable.comp
    (measurable_id.prodMk diskCollarEdge_measurable)

theorem diskPlaque_surface_null_iff (k : Fin 2 × Bool) {S : Set X} (hS : S ⊆ B) :
    diskBoundaryMeasure (diskPlaque k '' S) = 0 ↔ volume S = 0 := by
  have R : (Module.finrank ℝ X : ℝ) = 1 := by
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Nat.cast_one]
  have N (A : Set X) : (μH[1] : Measure X) A = 0 ↔ (volume : Measure X) A = 0 := by
    have h := vertical_hausdorff_volume_zero_iff A
    rwa [R] at h
  have sub : diskPlaque k '' S ⊆ frontier Ω := by
    rintro y ⟨x,h,eq⟩
    rw [← eq]
    exact diskPlaque_frontier k (hS h)
  rw [diskBoundaryMeasure,Measure.restrict_eq_self _ sub]
  obtain ⟨K,hK⟩ := diskPlaque_lipschitzOn k
  obtain ⟨L,hL⟩ := diskPlaqueProjection_lipschitz k
  constructor
  · intro h
    have b := hL.hausdorffMeasure_image_le (show 0 ≤ (1:ℝ) by norm_num) (diskPlaque k '' S)
    rw [h,mul_zero] at b
    apply (N S).mp
    exact le_antisymm ((measure_mono (show S ⊆ diskPlaqueProjection k '' (diskPlaque k '' S)
      from fun x hx ↦ ⟨diskPlaque k x,mem_image_of_mem _ hx,diskPlaqueProjection_left_inverse k x⟩)).trans b) (zero_le _)
  · intro h
    have b := (hK.mono hS).hausdorffMeasure_image_le (show 0 ≤ (1:ℝ) by norm_num)
    rw [(N S).mpr h,mul_zero] at b
    exact le_antisymm b (zero_le _)

theorem diskPlaque_map_absolutelyContinuous (k : Fin 2 × Bool) :
    ((volume : Measure X).restrict B).map (diskPlaque k) ≪ diskBoundaryMeasure := by
  apply Measure.AbsolutelyContinuous.mk
  intro S mS h
  rw [Measure.map_apply (diskPlaque_measurable k) mS,
    Measure.restrict_apply ((diskPlaque_measurable k) mS)]
  apply (diskPlaque_surface_null_iff k inter_subset_right).mp
  have I : diskPlaque k '' (diskPlaque k ⁻¹' S ∩ B) ⊆ S := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx.1
  exact le_antisymm ((measure_mono I).trans_eq h) (zero_le _)

theorem diskPlaque_ae_of_surface_ae (k : Fin 2 × Bool) {P : E → Prop}
    (h : ∀ᵐ y ∂diskBoundaryMeasure, P y) : ∀ᵐ x ∂(volume : Measure X).restrict B, P (diskPlaque k x) :=
  ae_of_ae_map (diskPlaque_measurable k).aemeasurable ((diskPlaque_map_absolutelyContinuous k).ae_le h)

theorem diskPlaque_cover {p : E} (hp : p ∈ frontier Ω) :
    ∃ k : Fin 2 × Bool, ∃ x ∈ B, p = diskPlaque k x := by
  have p1 : ‖p‖ = 1 := by
    rw [frontier_ball _ (by norm_num),Metric.mem_sphere,dist_zero_right] at hp
    exact hp
  have psq : (p 0)^2+(p 1)^2 = 1 := by
    have J := EuclideanSpace.norm_sq_eq p
    rw [p1,Fin.sum_univ_two] at J
    simpa [Real.norm_eq_abs,sq_abs,eq_comm] using J
  have aux (i j : Fin 2) (ij : i.succAbove (0:Fin 1) = j)
      (hi : (1:ℝ)/2 < |p i|) (hs : (p i)^2+(p j)^2 = 1) :
      ∃ b : Bool, ∃ x ∈ B, p = diskPlaque (i,b) x := by
    have A : (p j)^2 < (3:ℝ)/4 := by
      have Q := pow_lt_pow_left₀ hi (by norm_num : 0 ≤ (1:ℝ)/2) (by decide : (2:ℕ) ≠ 0)
      rw [sq_abs] at Q
      linarith
    have root : Real.sqrt (1-(p j)^2) = |p i| := by
      rw [show 1-(p j)^2 = (p i)^2 by linarith, Real.sqrt_sq_eq_abs]
    by_cases nz : p i ≤ 0
    · let x : X := fun _ ↦ p j
      refine ⟨false,x,A,?_⟩
      have ev : diskCollarEdge x = p i := by
        change -Real.sqrt (1-(p j)^2) = p i
        rw [root,abs_of_nonpos nz,neg_neg]
      unfold diskPlaque
      rw [ev]
      change p = vertical_coord i (x,p i)
      ext k
      by_cases hk : k = i
      · subst k; simp [vertical_coord]
      · obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hk
        have ea : a = 0 := Subsingleton.elim _ _
        subst a
        change p (i.succAbove 0) = i.insertNth (α:=fun _ ↦ ℝ) (p i) x (i.succAbove 0)
        rw [Fin.insertNth_apply_succAbove]
        exact congrArg (fun j : Fin 2 ↦ p j) ij
    · let x : X := fun _ ↦ -p j
      have xB : x ∈ B := by simpa [diskCollarBase,x] using A
      refine ⟨true,x,xB,?_⟩
      have ev : diskCollarEdge x = -p i := by
        change -Real.sqrt (1-(-p j)^2) = -p i
        rw [neg_sq,root,abs_of_pos (lt_of_not_ge nz)]
      unfold diskPlaque
      rw [ev]
      change p = -vertical_coord i (x,-p i)
      ext k
      by_cases hk : k = i
      · subst k; simp [vertical_coord]
      · obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hk
        have ea : a = 0 := Subsingleton.elim _ _
        subst a
        change p (i.succAbove 0) = -(i.insertNth (α:=fun _ ↦ ℝ) (-p i) x (i.succAbove 0))
        rw [Fin.insertNth_apply_succAbove]
        simpa only [x,neg_neg] using congrArg (fun j : Fin 2 ↦ p j) ij
  by_cases hy : (1:ℝ)/2 < |p 1|
  · obtain ⟨b,x,hx,eq⟩ := aux 1 0 (by decide) hy (by linarith)
    exact ⟨(1,b),x,hx,eq⟩
  · have hx : (1:ℝ)/2 < |p 0| := by
      by_contra! nx
      have X₀ := pow_le_pow_left₀ (abs_nonneg (p 0)) nx 2
      have Y₀ := pow_le_pow_left₀ (abs_nonneg (p 1)) (le_of_not_gt hy) 2
      rw [sq_abs] at X₀ Y₀
      nlinarith
    obtain ⟨b,x,hx,eq⟩ := aux 0 1 (by decide) hx psq
    exact ⟨(0,b),x,hx,eq⟩

theorem diskSurface_ae_iff_plaques {P : E → Prop} :
    (∀ᵐ y ∂diskBoundaryMeasure, P y) ↔
      ∀ k : Fin 2 × Bool, ∀ᵐ x ∂(volume : Measure X).restrict B, P (diskPlaque k x) := by
  refine ⟨fun h k ↦ diskPlaque_ae_of_surface_ae k h,?_⟩
  intro h
  rw [ae_iff]
  let S (k : Fin 2 × Bool) := {x | ¬P (diskPlaque k x)} ∩ B
  have N (k : Fin 2 × Bool) : (volume : Measure X) (S k) = 0 := by
    have hk := h k
    simpa only [ae_iff,Measure.restrict_apply' diskCollarBase_measurable] using hk
  have nu : diskBoundaryMeasure (⋃ k, diskPlaque k '' S k) = 0 :=
    measure_iUnion_null (fun k ↦ (diskPlaque_surface_null_iff k inter_subset_right).2 (N k))
  have NN : diskBoundaryMeasure ({y | ¬P y} ∩ frontier Ω) = 0 := by
    have sub : ({y | ¬P y} ∩ frontier Ω) ⊆ ⋃ k, diskPlaque k '' S k := by
      intro y hy
      obtain ⟨k,x,hx,ey⟩ := diskPlaque_cover hy.2
      exact mem_iUnion.mpr ⟨k,x,⟨fun p ↦ hy.1 (ey.symm ▸ p),hx⟩,ey.symm⟩
    exact le_antisymm ((measure_mono sub).trans_eq nu) (zero_le _)
  have eq : diskBoundaryMeasure {y | ¬P y} = diskBoundaryMeasure ({y | ¬P y} ∩ frontier Ω) := by
    unfold diskBoundaryMeasure
    simp only [Measure.restrict_apply' isClosed_frontier.measurableSet,inter_assoc,inter_self]
  exact eq.trans NN

theorem diskPlaque_nontangential (k : Fin 2 × Bool) {x : X} (hx : x ∈ B)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) (1/4)) :
    let y := diskCollarChart k.1 k.2 (x,t+diskCollarEdge x)
    dist y (diskPlaque k x) = t ∧
      ∀ z ∈ frontier Ω, t ≤ 3 * dist y z := by
  intro y
  have hY : y ∈ Ω := diskCollarChart_inward k.1 k.2 hx ht
  have yN : ‖y‖ ≤ 1 := (by simpa only [Metric.mem_ball,dist_zero_right] using hY : ‖y‖ < (1:ℝ)).le
  let q := Real.sqrt (1-(x 0)^2)
  have bx : (x 0)^2 < (3:ℝ)/4 := hx
  have qs : q^2 = 1-(x 0)^2 := Real.sq_sqrt (by linarith)
  have ql : (1:ℝ)/2 ≤ q := Real.le_sqrt_of_sq_le (by linarith)
  have yn := diskCollarChart_norm k.1 k.2 x (t+diskCollarEdge x)
  change ‖y‖^2 = (x 0)^2+(t + -q)^2 at yn
  have depth : (3:ℝ)/4*t ≤ 1-‖y‖^2 := by
    nlinarith [mul_nonneg ht.1.le (show 0 ≤ 2*q-t-3/4 by linarith [ht.2])]
  have D : y - diskPlaque k x = t • (diskCollarIsometry k.2 (EuclideanSpace.single k.1 1)) := by
    change diskCollarChart k.1 k.2 (x,t+diskCollarEdge x) -
      diskCollarChart k.1 k.2 (x,diskCollarEdge x) = _
    rw [diskCollarChart_line k.1 k.2 x (t+diskCollarEdge x),
      diskCollarChart_line k.1 k.2 x (diskCollarEdge x),add_smul]
    abel
  refine ⟨?_,?_⟩
  · rw [dist_eq_norm,D,norm_smul,(diskCollarIsometry k.2).norm_map,
      EuclideanSpace.norm_single,Real.norm_of_nonneg ht.1.le]
    norm_num
  · intro z hz
    have zn : ‖z‖ = 1 := by
      rw [frontier_ball _ (by norm_num),Metric.mem_sphere,dist_zero_right] at hz
      exact hz
    have ndz := norm_sub_norm_le z y
    rw [zn,← dist_eq_norm,dist_comm z y] at ndz
    have dd : 1-‖y‖^2 ≤ 2*(1-‖y‖) := by
      nlinarith [sq_nonneg (1-‖y‖)]
    linarith [dist_nonneg (x:=y) (y:=z)]

def diskPlaqueWindow (k : Fin 2 × Bool) : Set E :=
  (sobRigidChart k.1 (diskCollarIsometry k.2) 0).symm ⁻¹' (B ×ˢ Iio (0:ℝ))

theorem diskPlaqueWindow_open (k : Fin 2 × Bool) : IsOpen (diskPlaqueWindow k) := by
  obtain ⟨_,_,_,J⟩ := sobRigidChart_lip k.1 (diskCollarIsometry k.2) (0:E)
  have hB : IsOpen B := isOpen_lt ((continuous_apply (0:Fin 1)).pow 2) continuous_const
  exact (hB.prod isOpen_Iio).preimage J.continuous

theorem diskPlaqueWindow_graph (k : Fin 2 × Bool) :
    Ω ∩ diskPlaqueWindow k =
      sobRigidEpigraph k.1 (diskCollarIsometry k.2) 0 diskCollarEdge ∩ diskPlaqueWindow k := by
  ext y
  let A := sobRigidChart k.1 (diskCollarIsometry k.2) (0:E)
  let x := (A.symm y).1
  let t := (A.symm y).2
  have ey : y = diskCollarChart k.1 k.2 (x,t) := by
    rw [diskChart_eq_rigid k]
    exact (A.apply_symm_apply y).symm
  have yy : ‖y‖^2 = (x 0)^2+t^2 := by
    nth_rw 1 [ey]
    exact diskCollarChart_norm k.1 k.2 x t
  apply and_congr_left
  intro h
  have hx : x ∈ B := h.1
  have ht : t < 0 := h.2
  let q := Real.sqrt (1-(x 0)^2)
  have bx : (x 0)^2 < (3:ℝ)/4 := hx
  have qq : q^2 = 1-(x 0)^2 := Real.sq_sqrt (by linarith)
  have q₀ : 0 ≤ q := Real.sqrt_nonneg _
  change dist y 0 < 1 ↔ -q < t
  rw [dist_zero_right]
  constructor
  · intro HH
    have S := pow_lt_pow_left₀ HH (norm_nonneg y) (by decide : (2:ℕ) ≠ 0)
    rw [yy] at S
    by_contra! O
    have K := pow_le_pow_left₀ q₀ (show q ≤ -t by linarith) 2
    nlinarith
  · intro HH
    have S := pow_lt_pow_left₀ (show -t < q by linarith) (by linarith : 0 ≤ -t)
      (by decide : (2:ℕ) ≠ 0)
    by_contra! O
    have K := pow_le_pow_left₀ (by norm_num : 0 ≤ (1:ℝ)) O 2
    nlinarith

theorem diskPlaque_mem_window (k : Fin 2 × Bool) {x : X} (hx : x ∈ B) :
    diskPlaque k x ∈ diskPlaqueWindow k := by
  unfold diskPlaqueWindow diskPlaque
  rw [diskChart_eq_rigid k,mem_preimage,MeasurableEquiv.symm_apply_apply]
  refine ⟨hx,?_⟩
  change -Real.sqrt (1-(x 0)^2) < 0
  have bx : (x 0)^2 < (3:ℝ)/4 := hx
  exact neg_neg_of_pos (Real.sqrt_pos_of_pos (by linarith))

theorem diskPlaqueWindows_cover : frontier Ω ⊆ ⋃ k, diskPlaqueWindow k := by
  intro y hy
  obtain ⟨k,x,hx,eq⟩ := diskPlaque_cover hy
  exact mem_iUnion.mpr ⟨k,eq.symm ▸ diskPlaque_mem_window k hx⟩

#print axioms diskPlaqueWindow_open
#print axioms diskPlaqueWindow_graph
#print axioms diskPlaqueWindows_cover
#print axioms diskPlaque_frontier
#print axioms diskPlaque_surface_null_iff
#print axioms diskPlaque_map_absolutelyContinuous
#print axioms diskPlaque_ae_of_surface_ae
#print axioms diskPlaque_cover
#print axioms diskSurface_ae_iff_plaques
#print axioms diskPlaque_nontangential
end
end WassersteinHarmonicMapUniqueness
