import MathProofs.SequentialSharpWeightCurvatureW54
import MathProofs.SequentialMiddleCurvatureReplayW48

open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox

def curvatureChunkBoxSumW55 : List DyadicBox → DyadicBox
  | [] => integer 0
  | x :: xs => x.add (curvatureChunkBoxSumW55 xs)

def curvatureChunkObsMassBoxW55 {ny : ℕ} (C : QNode ny → ShiftObsCachedW40)
    (s : List (QNode ny)) : DyadicBox :=
  curvatureChunkBoxSumW55 (s.map (fun q ↦ curvatureObsBoxW51 (C q)))

def curvatureAnalyticChunkBoxW55 {nx : ℕ} (p : QNode nx) (mass : DyadicBox) : DyadicBox :=
  let U := ratBox (quadNodeQ 0 1 nx p)
  (((ratio 4424 3375).mul U.squareBox.squareBox).mul mass).neg

def curvatureMixedChunkRowBoxW55 {nx ny : ℕ} (p : QNode nx) (L : Fin ny → DyadicBox) :
    DyadicBox :=
  (ratBox (quadWeightQ 0 1 nx p)).mul
    (curvatureChunkBoxSumW55 ((List.finRange ny).map fun j ↦ point (L j).lo))

def curvatureChunkObsPanelW55 {n : ℕ} (j : Fin n) : List (QNode n) :=
  [j].product ((List.finRange 10).product [false,true])

noncomputable section
set_option maxHeartbeats 6000000

private theorem curvatureChunkBoxSum_holds_w55 {T : Type*} (B : T → DyadicBox)
    (f : T → ℝ) (s : List T) (h : ∀ x ∈ s, (B x).Holds (f x)) :
    (curvatureChunkBoxSumW55 (s.map B)).Holds ((s.map f).sum) := by
  induction s with
  | nil =>
      simpa only [List.map_nil,List.sum_nil,curvatureChunkBoxSumW55,Int.cast_zero] using holds_integer 0
  | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,curvatureChunkBoxSumW55]
      exact holds_add (h x (by simp)) (ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy)))

private theorem curvatureChunkList_le_w55 {T : Type*} (s : List T) (f g : T → ℝ)
    (h : ∀ q ∈ s, f q ≤ g q) : (s.map f).sum ≤ (s.map g).sum := by
  induction s with
  | nil => simp
  | cons q qs ih =>
      simp only [List.map_cons,List.sum_cons]
      exact add_le_add (h q (by simp)) (ih (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)))

private theorem curvatureChunkScalarSum_w55 {T : Type*} (s : List T) (f : T → ℝ) (c : ℝ) :
    (s.map fun q ↦ c * f q).sum = c * (s.map f).sum := by
  induction s with
  | nil => simp
  | cons q qs ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]

/-- Replace just one observation block by its sharp envelope, leaving the other blocks exact. -/
theorem curvature_chunk_analytic_lower_w55 {nx ny : ℕ} {d a b w : ℝ}
    (hd : 0 ≤ d) (hb : b ∈ Icc (0:ℝ) (2212/1000))
    (hw : w ∈ Ioo 0 1) (hhalf : w ≤ 1/2)
    (C : QNode ny → ShiftObsCachedW40) (p : QNode nx) (s : List (QNode ny))
    (hC : ∀ q ∈ s, (curvatureObsBoxW51 (C q)).Holds
      (compositeWeight 0 d ny q * (compositeNode 0 d ny q * phi (compositeNode 0 d ny q)))) :
    (curvatureAnalyticChunkBoxW55 p (curvatureChunkObsMassBoxW55 C s)).lower ≤
      (s.map fun q ↦ compositeWeight 0 d ny q *
        shiftedFixedStateFirstW39 a b w (compositeNode 0 1 nx p) (compositeNode 0 d ny q)).sum := by
  let u := compositeNode 0 1 nx p
  let M (q : QNode ny) := compositeWeight 0 d ny q *
    (compositeNode 0 d ny q * phi (compositeNode 0 d ny q))
  let G (q : QNode ny) := compositeWeight 0 d ny q *
    shiftedFixedStateFirstW39 a b w u (compositeNode 0 d ny q)
  have hu : 0 ≤ u := positive_compositeNode_w51 (by norm_num) p
  have hU : (ratBox (quadNodeQ 0 1 nx p)).Holds u := by
    simpa [u,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 1 nx p)
  have hM : (curvatureChunkObsMassBoxW55 C s).Holds ((s.map M).sum) :=
    curvatureChunkBoxSum_holds_w55 (fun q ↦ curvatureObsBoxW51 (C q)) M s hC
  have hA := (holds_neg (holds_mul (holds_mul (holds_ratio 4424 3375 (by decide))
    (holds_squareBox (holds_squareBox hU))) hM)).1
  have hc : (16/27:ℝ)*b ≤ (4424:ℝ)/3375 := by linarith only [hb.2]
  have hPoint (q : QNode ny) : (-((4424:ℝ)/3375*u^4))*M q ≤ G q := by
    let z := compositeNode 0 d ny q
    let v := compositeWeight 0 d ny q
    have hz : 0 ≤ z := positive_compositeNode_w51 hd q
    have hv : 0 ≤ v := nonnegative_compositeWeight_w51 hd q
    have hMu : 0 ≤ u^4*M q := by dsimp [M]; exact mul_nonneg (pow_nonneg hu _) (mul_nonneg hv (mul_nonneg hz (phi_pos z).le))
    have hcoef := neg_le_neg (mul_le_mul_of_nonneg_right hc hMu)
    have hTerm := mul_le_mul_of_nonneg_left
      (shiftedFixedFirst_sharp_time_weight_w54 (a:=a) hb.1 hu hz hw hhalf) hv
    calc
      _ = -((4424:ℝ)/3375*(u^4*M q)) := by ring
      _ ≤ -((16/27:ℝ)*b*(u^4*M q)) := hcoef
      _ = v * -((16/27:ℝ)*b*u^4*(z*phi z)) := by dsimp only [M,v,z]; ring
      _ ≤ G q := hTerm
  calc
    _ ≤ -((4424:ℝ)/3375*((u^2)^2)*(s.map M).sum) := hA
    _ = (-((4424:ℝ)/3375*u^4))*(s.map M).sum := by ring
    _ = (s.map fun q ↦ (-((4424:ℝ)/3375*u^4))*M q).sum :=
      (curvatureChunkScalarSum_w55 s M _).symm
    _ ≤ (s.map G).sum := curvatureChunkList_le_w55 s _ G (fun q _ ↦ hPoint q)

theorem curvatureChunkObsSum_w55 {ny : ℕ} (g : QNode ny → ℝ) :
    ((List.finRange ny).map fun j ↦ ((curvatureChunkObsPanelW55 j).map g).sum).sum =
      ∑ q, g q := by
  rw [←quadNodes_sum]
  unfold quadNodes
  generalize List.finRange ny = t
  induction t with
  | nil => rfl
  | cons j t ih =>
    change _ = (List.map g ((((List.finRange 10).product [false,true]).map
      (Prod.mk j)) ++ t.product ((List.finRange 10).product [false,true]))).sum
    rw [List.map_cons,List.sum_cons,List.map_append,List.sum_append,←ih]
    simp [curvatureChunkObsPanelW55,List.product]

/-- Combine lower-only observation certificates and the positive time quadrature weight. -/
theorem curvature_join_chunks_w55 {nx ny : ℕ} (p : QNode nx)
    (L : Fin ny → DyadicBox) (g : QNode ny → ℝ)
    (h : ∀ j, (L j).lower ≤ ((curvatureChunkObsPanelW55 j).map g).sum) :
    (curvatureMixedChunkRowBoxW55 p L).lower ≤ compositeWeight 0 1 nx p * ∑ q, g q := by
  let v := compositeWeight 0 1 nx p
  have hv : 0 ≤ v := nonnegative_compositeWeight_w51 (by norm_num) p
  have hV : (ratBox (quadWeightQ 0 1 nx p)).Holds v := by
    simpa [v,quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 1 nx p)
  have hL := curvatureChunkBoxSum_holds_w55
    (fun j : Fin ny ↦ point (L j).lo) (fun j ↦ (L j).lower) (List.finRange ny)
    (fun j _ ↦ holds_point (L j).lo)
  have hs := curvatureChunkList_le_w55 (List.finRange ny) (fun j ↦ (L j).lower)
    (fun j ↦ ((curvatureChunkObsPanelW55 j).map g).sum) (fun j _ ↦ h j)
  rw [curvatureChunkObsSum_w55] at hs
  exact (holds_mul hV hL).1.trans (mul_le_mul_of_nonneg_left hs hv)

theorem curvature_middle_chunk_cache_w55 (C : MiddleCurvObsW48 → ShiftObsCachedW40)
    (hC : ∀ q, middleObsCachedAtW48 5 q = some (C q)) (q : MiddleCurvObsW48) :
    (curvatureObsBoxW51 (C q)).Holds
      (compositeWeight 0 4 5 q * (compositeNode 0 4 5 q * phi (compositeNode 0 4 5 q))) := by
  obtain ⟨hz,hw,hg⟩ := middleObsCachedAt_parts_w48 (hC q)
  have hZ : (C q).z.Holds (compositeNode 0 4 5 q) := by
    rw [hz]
    simpa [quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 4 5 q)
  have hW : (C q).weight.Holds (compositeWeight 0 4 5 q) := by
    rw [hw]
    simpa [quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 4 5 q)
  exact holds_mul hW (holds_mul hZ (fastPhi_sound fineExp_sound_w38 hZ hg))

theorem curvature_middle_chunk_detailed_w55 {A B W K D : DyadicBox} {a b w : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hw0 : w ∈ Ioo 0 1)
    (p : MiddleCurvTimeW48) (C : MiddleCurvObsW48 → ShiftObsCachedW40) (choose : MiddleCurvObsW48 → Bool)
    (hC : ∀ q, middleObsCachedAtW48 5 q = some (C q))
    (hk : middleCurvCoeffW48 B W p = some K) (j : Fin 5)
    (h : middleCurvHybridChunkW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      C choose j = some D) :
    D.Holds (((curvatureChunkObsPanelW55 j).map fun q ↦ compositeWeight 0 4 5 q *
      shiftedFixedStateFirstW39 a b w (compositeNode 0 1 11 p) (compositeNode 0 4 5 q)).sum) := by
  have hu : (middleCurvTimeBoxW48 p).Holds (compositeNode 0 1 11 p) := by
    simpa [middleCurvTimeBoxW48,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 1 11 p)
  exact sumBoxes_sound _ _ _ (fun q _ Z hz ↦
    middleCurvHybrid_node_sound_w48 ha hb hw hw0 hu hk q (C q) (hC q) (choose q) hz) h

#print axioms curvature_chunk_analytic_lower_w55
#print axioms curvature_join_chunks_w55
#print axioms curvature_middle_chunk_cache_w55
#print axioms curvature_middle_chunk_detailed_w55
end
end MathProofs.SequentialRobustLearning
