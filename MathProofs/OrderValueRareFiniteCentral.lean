import MathProofs.OrderValueRareCompactCentral
import MathProofs.OrderValueRareExactBox
import MathProofs.OrderValueExactTransfer

namespace OrderValue
noncomputable section

lemma stage_triplet_box {F G Z : ℝ → ℝ}
    (jF : ∀ t, 0≤t → 0≤F t ∧ F t≤t+1)
    (jG : ∀ t, 0≤t → 0≤G t ∧ G t≤t+1)
    (jZ : ∀ t, 0≤t → 0≤Z t ∧ Z t≤t+1) :
    0≤hF F G Z ∧ hF F G Z≤3 ∧ 0≤rF F G Z ∧ rF F G Z≤3 := by
  have pair {A B : ℝ → ℝ} (jA : ∀ t, 0≤t → 0≤A t ∧ A t≤t+1)
      (jB : ∀ t, 0≤t → 0≤B t ∧ B t≤t+1) : 0≤pairF A B ∧ pairF A B≤2 := by
    obtain ⟨b0,b1⟩ := jB 0 le_rfl
    obtain ⟨a0,a1⟩ := jA (B 0) b0
    exact ⟨a0,by unfold pairF; linarith only [b1,a1]⟩
  have avg {A B : ℝ → ℝ} (jA : ∀ t, 0≤t → 0≤A t ∧ A t≤t+1)
      (jB : ∀ t, 0≤t → 0≤B t ∧ B t≤t+1) : 0≤avgF A B ∧ avgF A B≤2 := by
    obtain ⟨v0,v1⟩ := pair jA jB
    obtain ⟨w0,w1⟩ := pair jB jA
    unfold avgF
    constructor <;> linarith only [v0,v1,w0,w1]
  have app {A : ℝ → ℝ} (jA : ∀ t, 0≤t → 0≤A t ∧ A t≤t+1)
      {t : ℝ} (ht : 0≤t ∧ t≤2) : 0≤A t ∧ A t≤3 := by
    obtain ⟨l,u⟩ := jA t ht.1
    exact ⟨l,by linarith only [u,ht.2]⟩
  obtain ⟨h1,h2⟩ := app jF (avg jG jZ)
  obtain ⟨h3,h4⟩ := app jG (avg jZ jF)
  obtain ⟨h5,h6⟩ := app jZ (avg jF jG)
  obtain ⟨r1,r2⟩ := app jF (pair jG jZ)
  obtain ⟨r3,r4⟩ := app jF (pair jZ jG)
  obtain ⟨r5,r6⟩ := app jG (pair jZ jF)
  obtain ⟨r7,r8⟩ := app jG (pair jF jZ)
  obtain ⟨r9,r10⟩ := app jZ (pair jF jG)
  obtain ⟨r11,r12⟩ := app jZ (pair jG jF)
  unfold hF rF
  exact ⟨by linarith only [h1,h3,h5],by linarith only [h2,h4,h6],
    by linarith only [r1,r3,r5,r7,r9,r11],by linarith only [r2,r4,r6,r8,r10,r12]⟩

lemma finite_affine_central_tuple {n : ℕ} (Y : Law n) {a : ℝ}
    (a0 : 0<a) (a1 : a≤1) (b1 : mu Y≤1)
    (inside : stop Y a≤1) (above : 1≤a+mu Y) :
    let b := mu Y
    let H := hF (fun t=>t+a) (stop Y) (fun t=>max 1 t)
    let R := rF (fun t=>t+a) (stop Y) (fun t=>max 1 t)
    let v : CentralVector := ![a,2*tailTent Y a/a,b,stop Y a,tailGain Y,H,R]
    (∀ i, v i ∈ Set.Icc 0 3) ∧ v∈centralConstraints := by
  dsimp only
  let q := tailWeight Y
  let f := tailGain Y
  let d := tailTent Y a
  let b := mu Y
  let w := stop Y a
  let x := a+b
  let p := 2*d/a
  let u := |x+w-2|
  let H := hF (fun t=>t+a) (stop Y) (fun t=>max 1 t)
  let R := rF (fun t=>t+a) (stop Y) (fun t=>max 1 t)
  let D := 6*(R-H)
  obtain ⟨q0,q1,d0,df,dq,qf,wf⟩ := tail_summary Y a a0.le a1
  change d≤f at df
  change d≤q*a/2 at dq
  change (1-q)*a+q+f≤w at wf
  have wa : w≤x := by simpa only [x,add_comm] using stop_le_mean_plus Y a a0.le
  have wb : b≤w := stop_ge_mu Y a
  have b0 : stop Y 0=b := stop_zero_eq Y
  have hb : b≤1 := b1
  have p0 : 0≤p := div_nonneg (by linarith only [d0]) a0.le
  have pq : p≤q := (div_le_iff₀ a0).mpr (by linarith only [dq])
  have pa : p*a=2*d := div_mul_cancel₀ _ a0.ne'
  have Yj : stop Y 1+stop Y (1+a)-2*stop Y ((1+(1+a))/2)=d :=
    shoulder_mixture_tent Y a0.le
  have Zj := peak_jensen (c:=1) (x:=x) (y:=w) wa
  change w≤1 at inside
  change 1≤x at above
  rw [max_eq_right (sub_nonneg.mpr above),max_eq_right (sub_nonneg.mpr inside)] at Zj
  have Fy : stop Y 1=1+f := stop_one_tail Y
  have G := stop_ge_level Y ((1+(1+a))/2)
  have Z := le_max_left (1:ℝ) ((x+w)/2)
  have HH : 3+3*a/2+f/2≤3*H := by
    unfold H hF avgF pairF
    simp only [zero_add,max_eq_left (zero_le_one : (0:ℝ)≤1),b0,max_eq_left a1,max_eq_left hb,Fy]
    rw [show b+a=x by dsimp [x]; ring]
    dsimp [w] at Z
    linarith only [Z,G]
  have DD : D=d+min (x-1) (1-w) := by
    unfold D H R hF rF avgF pairF
    simp only [zero_add,max_eq_left (zero_le_one : (0:ℝ)≤1),b0,max_eq_left a1,max_eq_left hb]
    rw [show b+a=x by dsimp [x]; ring]
    dsimp [w] at Zj
    linarith only [Yj,Zj]
  have exactMin : 2*min (x-1) (1-w)=x-w-u := by
    by_cases j : x+w≤2
    · rw [min_eq_left (by linarith only [j]),show u= -(x+w-2) from abs_of_nonpos (by linarith only [j])]
      ring
    · have j' : 2≤x+w := le_of_lt (lt_of_not_ge j)
      rw [min_eq_right (by linarith only [j']),show u=x+w-2 from abs_of_nonneg (sub_nonneg.mpr j')]
      ring
  have D2 : D≤(1-p)*(1-a) := by
    rw [DD]
    have m := min_le_right (x-1) (1-w)
    have t := mul_le_mul_of_nonneg_right (sub_le_sub_left pq 1) (sub_nonneg.mpr a1)
    nlinarith only [m,t,wf,df]
  have f0 : 0≤f := d0.trans df
  have f1 : f≤1 := by change q+f≤b at qf; linarith only [qf,q0,b1]
  have b0' : 0≤b := by rw [←b0]; exact stop_ge_level Y 0
  have w0 : 0≤w := b0'.trans wb
  obtain ⟨H0,H3,R0,R3⟩ := stage_triplet_box
    (F:=fun t=>t+a) (G:=stop Y) (Z:=fun t=>max 1 t)
    (fun t ht => ⟨add_nonneg ht a0.le,by linarith only [a1]⟩)
    (fun t ht => ⟨ht.trans (stop_ge_level Y t),by
      have t1 := stop_le_mean_plus Y t ht
      linarith only [t1,b1]⟩)
    (fun t ht => ⟨zero_le_one.trans (le_max_left _ _),
      max_le (by linarith only [ht]) (by linarith)⟩)
  have gap0 : 0≤H-optRetain*R := by
    have m := rare_limit_arbitrary_integrable_shoulder
      (atomicMeasure Y) nonnegId (measurable_id.max measurable_const)
      (integrable_atomic Y nonnegId) (fun t=>le_max_right t 0)
    rw [atomic_nonnegId_stage,stop_zero_eq] at m
    exact sub_nonneg.mpr (m b1 a0.le a1)
  have DX : D=(p*a+a+b-w-u)/2 := by
    rw [DD]
    dsimp only [x] at exactMin
    linarith only [exactMin,pa]
  let v : CentralVector := ![a,p,b,w,f,H,R]
  change (∀ i, v i∈Set.Icc 0 3) ∧ v∈centralConstraints
  constructor
  · intro i
    fin_cases i <;> simp only [v,Matrix.cons_val_zero,Matrix.cons_val_succ,Set.mem_Icc]
    · exact ⟨a0.le,a1.trans (by norm_num)⟩
    · exact ⟨p0,(pq.trans q1).trans (by norm_num)⟩
    · exact ⟨b0',hb.trans (by norm_num)⟩
    · exact ⟨w0,inside.trans (by norm_num)⟩
    · exact ⟨f0,f1.trans (by norm_num)⟩
    · exact ⟨H0,H3⟩
    · exact ⟨R0,R3⟩
  · simp only [centralConstraints,centralGap,Set.mem_inter_iff,Set.mem_setOf_eq,
      v,Matrix.cons_val_zero,Matrix.cons_val_succ]
    exact ⟨⟨⟨⟨⟨⟨⟨p0,pq.trans q1⟩,wb⟩,show p*a/2≤f by linarith only [df,pa]⟩,HH⟩,DX⟩,D2⟩,gap0⟩

#print axioms stage_triplet_box
#print axioms finite_affine_central_tuple
end
end OrderValue
