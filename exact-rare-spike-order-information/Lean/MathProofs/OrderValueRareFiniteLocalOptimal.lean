import MathProofs.OrderValueRareFinitePeakMax
import MathProofs.OrderValueRareActualEnvelope

namespace OrderValue
noncomputable section

lemma finite_peak_base_pos {a p e : ℝ} (a0 : 0≤a) (p0 : 0≤p) (p1 : p≤1)
    (e0 : 0≤e) (e1 : e≤1/100) : 0<finitePeakBase a p e := by
  have M := mul_le_mul_of_nonneg_right p1 e0
  have N := mul_le_mul_of_nonneg_left (show 1-e≤1 by linarith only [e0]) (mul_nonneg e0 p0)
  have T := mul_nonneg (sub_nonneg.mpr (show e≤1 by linarith only [e1])) p0
  rw [(finite_peak_linear_forms a p e).1]
  have A := mul_nonneg (show 0≤3/2+(1-e)*p/4 by linarith only [T]) a0
  nlinarith only [M,N,A,e1]

lemma shifted_balance_values {p e : ℝ} (nz : shiftDiv p e≠0) :
    3*shiftHidden p e=finitePeakBase (shiftMean p e) p e ∧
    6*(shiftRevealed p e-shiftHidden p e)=finitePeakRight (shiftMean p e) p := by
  obtain ⟨_,h⟩ := shifted_balance_plane p e nz
  unfold shiftRevealed shiftHidden finitePeakBase finitePeakRight shiftShoulderHigh at *
  constructor <;> linarith only [h]

/-- Comparison with the explicit two-point candidate at the law's own
finite tent weight, under the central sure-offer conditions. -/
theorem rare_finite_local_optimal {n : ℕ} (Y : Law n) {a e : ℝ}
    (a0 : 0≤a) (a1 : a≤1) (e0 : 0<e) (e1 : e≤1/100)
    (hs : 2*e≤a) (b1 : mu Y≤1) (w1 : stop Y a≤1)
    (xb : 1≤a+(1-e)*mu Y)
    (pl : 1/4≤finiteSpikeTentWeight Y a e) (pu : finiteSpikeTentWeight Y a e≤13/50)
    (R0 : 0<rF (stop (rare a e a0 e0 (by linarith only [e1]))) (stop Y) (fun t=>max 1 t)) :
    let p := finiteSpikeTentWeight Y a e
    shiftHidden p e/shiftRevealed p e ≤
      hF (stop (rare a e a0 e0 (by linarith only [e1]))) (stop Y) (fun t=>max 1 t) /
      rF (stop (rare a e a0 e0 (by linarith only [e1]))) (stop Y) (fun t=>max 1 t) := by
  dsimp only
  let ec : e≤1 := by linarith only [e1]
  let F := stop (rare a e a0 e0 ec)
  let G := stop Y
  let Z := fun t : ℝ=>max 1 t
  let H := hF F G Z
  let R := rF F G Z
  let p := finiteSpikeTentWeight Y a e
  let A := shiftMean p e
  let B := finitePeakBase a p e
  let BA := finitePeakBase A p e
  let DA := finitePeakRight A p
  let HA := shiftHidden p e
  let RA := shiftRevealed p e
  let D := 6*(R-H)
  change HA/RA≤H/R
  change 0<R at R0
  obtain ⟨P,L,V⟩ := rare_actual_finite_envelope Y a0 a1 e0 ec hs b1 w1 xb
  change B≤3*H at P
  change D≤finitePeakLeft a p e at L
  change D≤finitePeakRight a p at V
  obtain ⟨dp,ae,A1,_,_⟩ := shifted_balance_admissible pl pu e0.le e1
  have p0 : 0≤p := by change 1/4≤p at pl; linarith only [pl]
  have p1 : p≤1 := by change p≤13/50 at pu; linarith only [pu]
  have A0 : 0≤A := by change 2*e≤A at ae; linarith only [e0,ae]
  have B0 : 0<B := finite_peak_base_pos a0 p0 p1 e0.le e1
  have BA0 : 0<BA := finite_peak_base_pos A0 p0 p1 e0.le e1
  have DA0 : 0≤DA := mul_nonneg (sub_nonneg.mpr p1) (sub_nonneg.mpr A1)
  obtain ⟨HAB,DAR⟩ := shifted_balance_values dp.ne'
  change 3*HA=BA at HAB
  change 6*(RA-HA)=DA at DAR
  have RA0 : 0<RA := by linarith only [HAB,DAR,DA0,BA0]
  have M := finite_peak_max a0 pl pu e0.le e1
  change min (finitePeakLeft a p e) (finitePeakRight a p)/B≤DA/BA at M
  have Q : D/B≤DA/BA :=
    (div_le_div_of_nonneg_right (le_min L V) B0.le).trans M
  have Q' := (div_le_div_iff₀ B0 BA0).mp Q
  have U := mul_le_mul_of_nonneg_left P DA0
  have V1 : D*BA≤DA*(3*H) := Q'.trans U
  rw [←HAB,←DAR] at V1
  apply (div_le_div_iff₀ RA0 R0).mpr
  dsimp only [D] at V1
  nlinarith only [V1]

#print axioms finite_peak_base_pos
#print axioms shifted_balance_values
#print axioms rare_finite_local_optimal
end
end OrderValue
