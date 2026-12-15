import MathProofs.ThreeWiseSharp.OddTVFiveTwo
import MathProofs.ThreeWiseSharp.OddTVFiveSigns

namespace OddTVFive
noncomputable section

def uq (l : ℝ) := 25*l^2+45*l+39
def vq (l : ℝ) := 625*l^4+250*l^3+350*l^2+1940*l+1636
def posA (l : ℝ) := 180*vq l*uq l

def q3 (l d : ℝ) : ℝ :=
  (500*l+300)*d^2+(500*l+800)*d-(5*l-2)^2*(5*l+3)

theorem q3_mono (l : ℝ) (hl : 0≤l) : StrictMonoOn (q3 l) (Set.Ici 0) := by
  intro d hd e he h
  have A := pow_le_pow_left₀ (show 0≤d from hd) h.le 2
  have B := mul_nonneg (show 0≤500*l+300 by linarith) (sub_nonneg.mpr A)
  have C := mul_pos (show 0<500*l+800 by linarith) (sub_pos.mpr h)
  unfold q3
  nlinarith only [B,C]

theorem val3_at_root (l d e : ℝ) (hl : 0≤l) (hd : 0≤d) (he : 0≤e)
    (hq : q3 l d=0) : v31 3 l d≤v31 3 l e := by
  have E : v31 3 l e-v31 3 l d=
    (e-d)*q3 l d/2250+(e-d)^2*((500*l+300)*(e+2*d)+(3/2:ℝ)*(500*l+800))/6750 := by
    unfold v31 q3
    norm_num
    ring
  rw [hq,mul_zero,zero_div,zero_add] at E
  apply sub_nonneg.mp
  rw [E]
  positivity

theorem root_three (l : ℝ) (hl : 1/50≤l) (hL : l≤2/5) :
    ∃ d∈Set.Icc (0:ℝ) l, q3 l d=0 ∧
      ∀ e∈Set.Icc (0:ℝ) l,v31 3 l d≤v31 3 l e := by
  have H0 : 0≤l := by linarith
  have hC : Continuous (q3 l) := by unfold q3; fun_prop
  have hA : q3 l 0≤0 := by
    unfold q3
    simp
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have hB : 0≤q3 l l := by
    unfold q3
    have E : 0≤375*l^3+825*l^2+840*l-12 := by nlinarith only [hl,sq_nonneg l,pow_nonneg H0 3]
    nlinarith only [E]
  obtain ⟨d,hd,hq⟩ := intermediate_value_Icc H0 hC.continuousOn
    (show 0∈Set.Icc (q3 l 0) (q3 l l) from ⟨hA,hB⟩)
  exact ⟨d,hd,hq,fun e he=>val3_at_root l d e H0 hd.1 he.1 hq⟩

theorem signed_threshold (l : ℝ) (hl : 0≤l) :
    q3 l (polyB l/posA l)*(posA l)^2=100*(5*l+3)*poly23 l := by
  have hA : 0<posA l := by unfold posA uq vq; positivity
  unfold q3 polyB posA uq vq poly23
  have H : 180*(625*l^4+250*l^3+350*l^2+1940*l+1636)*(25*l^2+45*l+39)≠0 := hA.ne'
  field_simp [H]
  <;> ring

theorem remainder_three_two (l d : ℝ) (hl : 0≤l) (hdq : q3 l d=0) :
    (607500*(5*l+3)*uq l)*(v31 3 l d-val2 l (root2 l))=polyB l-posA l*d := by
  have hD : 0<uq l := by unfold uq; positivity
  have dEq : denom2 l=uq l/75 := by unfold denom2 lo2 uq; ring
  have hEq :
    (607500*(5*l+3)*uq l)*(v31 3 l d-val2 l (root2 l))=
      polyB l-posA l*d+45*uq l*(10*d*l+6*d+5*l+8)*q3 l d := by
    unfold root2
    rw [dEq]
    unfold v31 val2 w2 u2 lo2 polyB posA vq q3
    norm_num [OddTVBranch.levelScore]
    have N : 25*l^2+45*l+39≠0 := hD.ne'
    unfold uq
    field_simp [N]
    <;> ring
  rw [hEq,hdq,mul_zero,add_zero]

theorem difference_eq_sign (l d : ℝ) (hl : 0≤l) (hd : 0≤d)
    (hq : q3 l d=0) :
    (0≤polyB l → 0≤poly23 l → val2 l (root2 l)≤v31 3 l d) ∧
    (poly23 l≤0 → v31 3 l d≤val2 l (root2 l)) := by
  have A : 0<posA l := by unfold posA uq vq; positivity
  let D : ℝ := 607500*(5*l+3)*uq l
  have hD : 0<D := by unfold D uq; positivity
  have K := signed_threshold l hl
  have E := remainder_three_two l d hl hq
  change D*(v31 3 l d-val2 l (root2 l))=polyB l-posA l*d at E
  have qmono := q3_mono l hl
  let t := polyB l/posA l
  have At : posA l*t=polyB l := by dsimp [t]; rw [←mul_div_assoc,mul_div_cancel_left₀ _ A.ne']
  constructor
  · intro hB hP
    have ht : 0≤t := div_nonneg hB A.le
    have hT : 0≤q3 l t := by
      have H : 0≤100*(5*l+3)*poly23 l := by positivity
      rw [←K] at H
      exact nonneg_of_mul_nonneg_left H (sq_pos_of_pos A)
    have hdt : d≤t := by
      by_contra! N
      have H := qmono (show t∈Set.Ici 0 from ht) (show d∈Set.Ici 0 from hd) N
      rw [hq] at H
      linarith
    have H := mul_le_mul_of_nonneg_left hdt A.le
    have G : 0≤D*(v31 3 l d-val2 l (root2 l)) := by nlinarith only [E,At,H]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right G hD)
  · intro hP
    by_cases hB : 0≤polyB l
    · have ht : 0≤t := div_nonneg hB A.le
      have hT : q3 l t≤0 := by
        have H : 100*(5*l+3)*poly23 l≤0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hP
        rw [←K] at H
        exact nonpos_of_mul_nonpos_left H (sq_pos_of_pos A)
      have hdt : t≤d := by
        by_contra! N
        have H := qmono (show d∈Set.Ici 0 from hd) (show t∈Set.Ici 0 from ht) N
        rw [hq] at H
        linarith
      have H := mul_le_mul_of_nonneg_left hdt A.le
      have G : D*(v31 3 l d-val2 l (root2 l))≤0 := by nlinarith only [E,At,H]
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_right G hD)
    · have G : D*(v31 3 l d-val2 l (root2 l))≤0 := by
        nlinarith only [E,le_of_not_ge hB,mul_nonneg A.le hd]
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_right G hD)

#print axioms root_three
#print axioms difference_eq_sign
end
end OddTVFive
