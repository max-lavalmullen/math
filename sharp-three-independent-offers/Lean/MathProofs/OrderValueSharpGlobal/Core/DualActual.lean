import MathProofs.OrderValueSharpGlobal.Core.SharpModel
import MathProofs.OrderValueSharpGlobal.Core.DualDyadic
namespace SharpIntervals
open OrderValue

def dualLeaf (C : CapsRegion) : Bool :=
  let I := rInputs C
  rGuards I && decide (0 < (add I.gap I.t3).lo) &&
    decide ((dualBand I (capBoxes C).Z rationalK).hi ≤ 0)

set_option maxHeartbeats 9000000 in
theorem dualLeaf_law {C : CapsRegion} {r : Raw} {n m l : ℕ}
    {X : Law n} {Y : Law m} {Z : Law l}
    (T : Contains C r) (U : RawUnit r) (M : Represents r X Y Z) (ok : dualLeaf C = true) :
    (4/(4+exactK))*R3 X Y Z ≤ H3 X Y Z := by
  let a := r.a
  let b := r.b
  let k : ℝ := 1769950275/10000000000
  have ka0 : 0 ≤ a := model_a_nonneg U
  have kk0 : 0 ≤ k := by norm_num [k]
  have Hb : 0 ≤ b := U.b.1
  simp only [dualLeaf,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨G,g3⟩,nb⟩ := ok
  have ins := rInputs_sound T.b T.ka T.kx T.ky T.kz T.kp T.ku T.kv ka0 U.kz.1 U.kz.2 G
  dsimp only at ins
  change Inside (rInputs C).A a ∧ Inside (rInputs C).b b ∧ Inside (rInputs C).p r.p ∧
    Inside (rInputs C).E (b-r.u) ∧ Inside (rInputs C).V (b-r.v) ∧
    Inside (rInputs C).s ((r.p-r.x)/(1-b)) ∧
    Inside (rInputs C).S2 ((r.u-r.y)/(1-a)) ∧
    Inside (rInputs C).S3 ((r.v-r.z)/(b-a)) ∧
    Inside (rInputs C).t2 (a-(r.p+r.z)/2) ∧ Inside (rInputs C).t3 (a-(r.x+r.y)/2) ∧
    Inside (rInputs C).d2 (r.z-r.p) ∧ Inside (rInputs C).d3 (r.y-r.x) ∧
    Inside (rInputs C).dom (b-r.y) ∧ Inside (rInputs C).q (1-a) ∧
    Inside (rInputs C).loss (1-r.v) ∧ Inside (rInputs C).gap (b-a) ∧ Inside (rInputs C).cb (1-b) at ins
  obtain ⟨ha,hb,hp,e,v,s,s2,s3,t2,t3,d2,d3,B,q,L,ab,cb⟩ := ins
  have hZB := (capBoxes_sound T.b T.ka T.kx T.ky T.kz T.kp T.ku T.kv).2.2.2.2.2.2.2.2.2.1
  change Inside (capBoxes C).Z (a-r.z) at hZB
  simp only [rGuards,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at G
  obtain ⟨g0,c0,q0,d20,d30,t20,t30,D0⟩ := G
  have Hab := sub_pos.mp (inside_positive ab g0)
  have Hb1 := sub_pos.mp (inside_positive cb c0)
  have Ha1 := sub_pos.mp (inside_positive q q0)
  have hrx : cap X b = r.x := M.hx
  have hry : cap Y a = r.y := M.hy
  have hrz : cap Z a = r.z := M.hz
  have hrv : cap Z b = r.v := M.hv
  have hXa : mu X = a := M.hX
  have hYb : mu Y = b := M.hY
  have xle : r.x ≤ a := by
    rw [← hrx,← hXa]
    exact (cap_bounds X b Hb).2.1
  have yle : r.y ≤ a := by rw [←hry]; exact (cap_bounds Y a ka0).2.2
  have zle : r.z ≤ a := by rw [←hrz]; exact (cap_bounds Z a ka0).2.2
  have ple : r.p ≤ a := by rw [←M.hp,←hXa]; exact (cap_bounds X 1 zero_le_one).2.1
  have ule : r.u ≤ b := by rw [←M.hu,←hYb]; exact (cap_bounds Y 1 zero_le_one).2.1
  have vle : r.v ≤ b := by rw [←hrv]; exact (cap_bounds Z b Hb).2.2
  have E0 := sub_nonneg.mpr ule
  have V0 := sub_nonneg.mpr vle
  have EB : b-r.u ≤ b-r.y := by
    rw [←M.hu,←hry]
    exact sub_le_sub_left (cap_steps Y a 1 Ha1.le).1 b
  have hAbs : |r.u-r.v|=|(b-r.u)-(b-r.v)| := by
    rw [show b-r.u-(b-r.v) = -(r.u-r.v) by ring, abs_neg]
  have S₁ := sharp_row_stats X Hb1 zero_le_one ule vle
  have S₂ := sharp_row_stats Y Ha1 zero_le_one ple zle
  have S₃ := sharp_row_stats Z Hab Hb xle yle
  dsimp only at S₁ S₂ S₃
  rw [hrx,M.hp,hAbs,M.hX] at S₁
  rw [hry,M.hu,M.hY] at S₂
  rw [hrz,hrv,M.hZ] at S₃
  have abs₂ : |r.p-r.z|=r.z-r.p := by
    rw [abs_of_nonpos (by linarith only [inside_nonneg d2 d20]), neg_sub]
  have abs₃ : |r.x-r.y|=r.y-r.x := by
    rw [abs_of_nonpos (by linarith only [inside_nonneg d3 d30]), neg_sub]
  rw [abs₂] at S₂
  rw [abs₃] at S₃
  let J1 := sharpRowTent X 1 b r.u r.v
  let J2 := sharpRowTent Y 1 a r.p r.z
  let J3 := sharpRowTent Z b a r.x r.y
  let H1 := sharpRowStop X 1 b r.u r.v
  let H2 := sharpRowStop Y 1 a r.p r.z
  let H3 := sharpRowStop Z b a r.x r.y
  have hJ1 : J1 ≤ ((r.p-r.x)/(1-b))*|(b-r.u)-(b-r.v)| := by
    simpa only [mul_comm] using S₁.2.1
  have hJ2 : J2 ≤ (r.z-r.p)*((b-r.u)/(a-(r.p+r.z)/2)) := by
    rw [←mul_div_assoc]
    exact (le_div_iff₀ (inside_positive t2 t20)).mpr (by rw [mul_comm]; exact S₂.2.2.1)
  have hJ3 : J3 ≤ (r.y-r.x)*((1-r.v)/(a-(r.x+r.y)/2)) := by
    rw [←mul_div_assoc]
    exact (le_div_iff₀ (inside_positive t3 t30)).mpr (by rw [mul_comm]; exact S₃.2.2.1)
  have hH1 : 1+a-r.p+(1-(r.p-r.x)/(1-b))*((b-r.u)+(b-r.v))/2 ≤ H1 := by
    convert S₁.2.2.2.2.1 using 1 <;> ring
  have WV : 0 ≤ 1-b+(b-r.v) := by
    linarith only [vle,U.b.2]
  have ZV : r.z ≤ r.v := by
    rw [←hrz,←hrv]
    exact (cap_steps Z a b Hab.le).1
  have WZ : 1-b+(b-r.v) ≤ 1-b+(b-a)+(a-r.z) := by
    linarith only [ZV]
  have e2 : (b-r.y-(b-r.u))/(1-a) = (r.u-r.y)/(1-a) := by congr 1 <;> ring
  have e3 : (1-b+(b-a)+(a-r.z)-(1-b+(b-r.v)))/(b-a) = (r.v-r.z)/(b-a) := by congr 1 <;> ring
  have J2q : J2 ≤ (r.z-r.p)*((b-r.y-(b-r.u))/(1-a)) := by
    rw [e2]
    exact S₂.2.1
  have J3q : J3 ≤ (r.y-r.x)*((1-b+(b-a)+(a-r.z)-(1-b+(b-r.v)))/(b-a)) := by
    rw [e3]
    exact S₃.2.1
  have J3t : J3 ≤ (r.y-r.x)*((1-b+(b-r.v))/(a-(r.x+r.y)/2)) := by
    convert hJ3 using 3 <;> ring
  have H2' : 1+(a-(r.p+r.z)/2)+max 0 (b-r.u-((b-r.y-(b-r.u))/(1-a))*(a-(r.p+r.z)/2)) ≤ H2 := by
    rw [e2,add_max]
    apply max_le <;> linarith only [S₂.2.2.2.1,S₂.2.2.2.2.1]
  have H3' : b+(a-(r.x+r.y)/2)+max 0 (1-b+(b-r.v)-((1-b+(b-a)+(a-r.z)-(1-b+(b-r.v)))/(b-a))*(a-(r.x+r.y)/2)) ≤ H3 := by
    rw [e3,add_max]
    apply max_le <;> linarith only [S₃.2.2.2.1,S₃.2.2.2.2.1]
  have A := dual_rows_bound (inside_positive t2 t20) (inside_positive t3 t30) (sub_pos.mpr Ha1) (sub_pos.mpr Hab)
    kk0 E0 EB WV WZ hJ1 J2q hJ2 J3q J3t hH1 H2' S₃.2.2.2.2.2 H3'
  have B := dualBand_sound ha hb hp s B hZB cb t2 t3 q ab d2 d3
    (contains_rat 1769950275 10000000000 (by decide)) D0 g3 (B₃:=1-b+(b-a)+(a-r.z)) rfl
  have NS : J1+J2+J3-k*(H1+H2+H3) ≤ 0 :=
    A.trans (B.2.trans (by simpa only [val_0] using val_mon nb))
  have rr := sharp_rows_identification X Y Z M.hX M.hY M.hZ
  dsimp only at rr
  rw [hrx,hry,hrz,M.hp,M.hu,hrv] at rr
  have Hr := mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (h3_nonneg X Y Z)
  apply retention_from_difference exactK_nonneg
  apply lift_rationalK Hr
  rw [rr.1,rr.2]
  exact NS

#print axioms dualLeaf_law
end SharpIntervals
