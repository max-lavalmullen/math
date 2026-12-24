import MathProofs.OrderValueFourAllPanelError
import MathProofs.OrderValueScaledStageTransfer
namespace OrderValue
open Filter Set Topology
noncomputable section

/-- A common bounded continuation panel and three o(e) changes imply
o(e) changes in both stopping values. The fourth stage is unchanged. -/
theorem scaled_four_value_transfer (e:ℕ→ℝ)(K:ℝ)
    (F0 F1 F2 G0 G1 G2 D:ℕ→ℝ→ℝ)
    (ep:∀ᶠ n in atTop,0≤e n)
    (h0:ScaledClose e K F0 G0)(h1:ScaledClose e K F1 G1)(h2:ScaledClose e K F2 G2)
    (lip:∀ᶠ n in atTop,StageLip (G0 n) ∧ StageLip (G1 n) ∧ StageLip (G2 n) ∧ StageLip (D n))
    (panel:∀ᶠ n in atTop,∀ i:Fin 19,
       fourPanel (F1 n) (F2 n) (D n) i∈Icc (0:ℝ) K ∧
       fourPanel (F0 n) (F2 n) (D n) i∈Icc (0:ℝ) K ∧
       fourPanel (F0 n) (F1 n) (D n) i∈Icc (0:ℝ) K)
    (Kp:0≤K):
    ∀ δ>0,∀ᶠ n in atTop,
        |h4F (G0 n) (G1 n) (G2 n) (D n)-h4F (F0 n) (F1 n) (F2 n) (D n)|≤e n*δ ∧
        |r4F (G0 n) (G1 n) (G2 n) (D n)-r4F (F0 n) (F1 n) (F2 n) (D n)|≤e n*δ:=by
  intro δ hp
  filter_upwards [ep,h0 (δ/3) (by positivity),h1 (δ/3) (by positivity),h2 (δ/3) (by positivity),lip,panel] with n he a0 a1 a2 l p
  have z:(0:ℝ)∈Icc 0 K:=⟨by norm_num,Kp⟩
  have z0:|G0 n 0-F0 n 0|≤e n*(δ/3):=by rw [abs_sub_comm];exact a0 0 z
  have z1:|G1 n 0-F1 n 0|≤e n*(δ/3):=by rw [abs_sub_comm];exact a1 0 z
  have z2:|G2 n 0-F2 n 0|≤e n*(δ/3):=by rw [abs_sub_comm];exact a2 0 z
  have p0:∀ i,|G0 n (fourPanel (F1 n) (F2 n) (D n) i)-F0 n (fourPanel (F1 n) (F2 n) (D n) i)|≤e n*(δ/3):=by
    intro i;rw [abs_sub_comm];exact a0 _ (p i).1
  have p1:∀ i,|G1 n (fourPanel (F0 n) (F2 n) (D n) i)-F1 n (fourPanel (F0 n) (F2 n) (D n) i)|≤e n*(δ/3):=by
    intro i;rw [abs_sub_comm];exact a1 _ (p i).2.1
  have p2:∀ i,|G2 n (fourPanel (F0 n) (F1 n) (D n) i)-F2 n (fourPanel (F0 n) (F1 n) (D n) i)|≤e n*(δ/3):=by
    intro i;rw [abs_sub_comm];exact a2 _ (p i).2.2
  obtain ⟨H,R⟩:=four_value_panel_error (F0 n) (F1 n) (F2 n) (D n) (G0 n) (G1 n) (G2 n) (D n)
    (e n*(δ/3)) (e n*(δ/3)) (e n*(δ/3)) 0 l.1 z0 p0 l.2.1 z1 p1 l.2.2.1 z2 p2 l.2.2.2 (by simp) (by intro i;simp)
  exact ⟨by linarith only [H],by linarith only [R]⟩

/-- The uniform first-order gap survives these value perturbations. -/
theorem scaled_gap_transfer (e:ℕ→ℝ)(ρ γ:ℝ)(H R H' R':ℕ→ℝ)
    (ep:∀ᶠ n in atTop,0<e n)
    (close:∀ δ>0,∀ᶠ n in atTop,|H' n-H n|≤e n*δ ∧ |R' n-R n|≤e n*δ)
    (base:∀ η>0,∀ᶠ n in atTop,γ-η≤(H' n-ρ*R' n)/e n):
    ∀ η>0,∀ᶠ n in atTop,γ-η≤(H n-ρ*R n)/e n:=by
  intro η ηp
  let δ:=η/(2*(1+|ρ|))
  have δp:0<δ:=by dsimp [δ];positivity
  have E:δ*(1+|ρ|)=η/2:=by dsimp [δ];field_simp <;> ring
  filter_upwards [ep,close δ δp,base (η/2) (by positivity)] with n en h b
  have X:|(H' n-ρ*R' n)-(H n-ρ*R n)|≤e n*δ*(1+|ρ|):=by
    have Q:(H' n-ρ*R' n)-(H n-ρ*R n)=(H' n-H n)+(-ρ)*(R' n-R n):=by ring
    rw [Q]
    calc
      _≤|H' n-H n|+|(-ρ)*(R' n-R n)|:=abs_add_le _ _
      _≤_:=by rw [abs_mul,abs_neg];nlinarith only [h.1,mul_le_mul_of_nonneg_left h.2 (abs_nonneg ρ)]
  have X':|(H' n-ρ*R' n)-(H n-ρ*R n)|≤e n*(η/2):=by
    convert X using 1
    calc
      e n*(η/2)=e n*(δ*(1+|ρ|)):=by rw [E]
      _=e n*δ*(1+|ρ|):=by ring
  have Hb: (γ-η/2)*e n≤H' n-ρ*R' n:=(le_div_iff₀ en).mp b
  apply (le_div_iff₀ en).mpr
  linarith only [Hb,(abs_le.mp X').2]

theorem scaled_revealed_transfer (e:ℕ→ℝ)(R R':ℕ→ℝ)(r:ℝ)(et:Tendsto e atTop (𝓝 0))
    (close:∀ δ>0,∀ᶠ n in atTop,|R' n-R n|≤e n*δ)
    (rv:Tendsto R' atTop (𝓝 r)):Tendsto R atTop (𝓝 r):=by
  apply Metric.tendsto_nhds.mpr
  intro δ dp
  filter_upwards [close 1 (by norm_num),et.eventually_lt_const (show 0<δ/2 by positivity),
    Metric.tendsto_nhds.mp rv (δ/2) (by positivity)] with n h he hr
  rw [Real.dist_eq] at hr ⊢
  have H:=abs_sub_le (R n) (R' n) r
  rw [abs_sub_comm (R n) (R' n)] at H
  linarith only [H,h,he,hr]

theorem ratio_from_sequence_gap (e H R:ℕ→ℝ)(ρ γ r:ℝ)(rp:0<r)
    (ep:∀ᶠ n in atTop,0<e n)
    (h:∀ η>0,∀ᶠ n in atTop,γ-η≤(H n-ρ*R n)/e n)
    (rv:Tendsto R atTop (𝓝 r)):
    ∀ η>0,∀ᶠ n in atTop,0<R n ∧ γ/r-η≤(H n/R n-ρ)/e n:=by
  intro η ηp
  let L:=γ/r-η
  let δ:=min (r/2) (η*r/(2*(1+|L|)))
  have d0:0<δ:=lt_min (by positivity) (by positivity)
  have D:δ*(1+|L|)≤η*r/2:=by
    have B:δ≤η*r/(2*(1+|L|)):=min_le_right _ _
    have P:0<2*(1+|L|):=by positivity
    have Q:δ*(2*(1+|L|))≤η*r:=(le_div_iff₀ P).mp B
    nlinarith only [Q]
  filter_upwards [h δ d0,Metric.tendsto_nhds.mp rv δ d0,ep] with n hG hR en
  rw [Real.dist_eq] at hR
  have rpos:0<R n:=by linarith only [(abs_lt.mp hR).1,show δ≤r/2 from min_le_left _ _,rp]
  have J:L*(R n-r)≤|L| * δ:=by
    calc
      L*(R n-r)≤|L*(R n-r)|:=le_abs_self _
      _=|L| * |R n-r|:=abs_mul _ _
      _≤|L| * δ:=mul_le_mul_of_nonneg_left hR.le (abs_nonneg L)
  have Lr:L*r=γ-η*r:=by dsimp [L];field_simp <;> ring
  have LR:L*R n≤γ-δ:=by nlinarith only [J,D,Lr,mul_pos ηp rp]
  refine ⟨rpos,?_⟩
  change L≤(H n/R n-ρ)/e n
  apply (le_div_iff₀ en).mpr
  have G: (γ-δ)*e n≤H n-ρ*R n:=(le_div_iff₀ en).mp hG
  have W:=mul_le_mul_of_nonneg_right LR en.le
  have F:L*e n+ρ≤H n/R n:=(le_div_iff₀ rpos).mpr (by nlinarith only [G,W])
  linarith only [F]

#print axioms scaled_four_value_transfer
#print axioms scaled_gap_transfer
#print axioms scaled_revealed_transfer
#print axioms ratio_from_sequence_gap
end
end OrderValue
