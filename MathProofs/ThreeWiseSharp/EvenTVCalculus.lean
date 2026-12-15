import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace EvenTVBalance
open Set
noncomputable section

def logShape (t : ℝ) : ℝ := Real.log (1+t)-t/(1+t)

theorem deriv_logShape (t : ℝ) (h : 1+t≠0) :
    HasDerivAt logShape (t/(1+t)^2) t := by
  have H : HasDerivAt (fun z : ℝ=>1+z) 1 t := (hasDerivAt_id t).const_add 1
  have hl := (Real.hasDerivAt_log h).comp t H
  have hv := (hasDerivAt_id t).div H h
  unfold logShape
  convert hl.sub hv using 1 <;> field_simp [h] <;> ring

theorem logShape_pos_upper (t : ℝ) (ht : 0≤t) : logShape t≤t^2/2 := by
  let F := fun z : ℝ=>z^2/2-logShape z
  have H (z : ℝ) (hz : z∈Icc 0 t) : HasDerivAt F (z-z/(1+z)^2) z := by
    have h : 1+z≠0 := ne_of_gt (by linarith [hz.1])
    have hp := ((hasDerivAt_id z).pow 2).div_const 2
    simp only [id_eq] at hp
    have hd := deriv_logShape z h
    unfold F
    convert hp.sub hd using 1 <;> ring
  have hm : MonotoneOn F (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun z hz=>(H z hz).continuousAt.continuousWithinAt
    · exact fun z hz=>(H z (interior_subset hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      have hz0 : 0≤z := (interior_subset hz).1
      rw [(H z (interior_subset hz)).deriv]
      apply sub_nonneg.mpr
      have hz1 : 1≤(1+z)^2 := by nlinarith only [hz0,sq_nonneg z]
      exact div_le_self hz0 hz1
  have Z := hm (show 0∈Icc 0 t from ⟨le_rfl,ht⟩) (show t∈Icc 0 t from ⟨ht,le_rfl⟩) ht
  dsimp [F] at Z
  simp [logShape] at Z
  unfold logShape
  linarith only [Z]

theorem logShape_neg_lower (t : ℝ) (ht : 0≤t) (h1 : t<1) : t^2/2≤logShape (-t) := by
  let F := fun z : ℝ=>logShape (-z)-z^2/2
  have H (z : ℝ) (hz : z∈Icc 0 t) : HasDerivAt F (z/(1-z)^2-z) z := by
    have h : 1+(-z)≠0 := ne_of_gt (by linarith [hz.2])
    have hp := ((hasDerivAt_id z).pow 2).div_const 2
    simp only [id_eq] at hp
    have hd := (deriv_logShape (-z) h).comp z (hasDerivAt_id z).neg
    unfold F
    convert hd.sub hp using 1 <;> ring
  have hm : MonotoneOn F (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun z hz=>(H z hz).continuousAt.continuousWithinAt
    · exact fun z hz=>(H z (interior_subset hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      have hz0 : 0≤z := (interior_subset hz).1
      have hz1 : z<1 := (interior_subset hz).2.trans_lt h1
      rw [(H z (interior_subset hz)).deriv]
      apply sub_nonneg.mpr
      have hq : 0<(1-z)^2 := sq_pos_of_pos (by linarith)
      have hq' : (1-z)^2≤1 := by
        nlinarith only [mul_nonneg hz0 (show 0≤2-z by linarith)]
      exact (le_div_iff₀ hq).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hq' hz0])
  have Z := hm (show 0∈Icc 0 t from ⟨le_rfl,ht⟩) (show t∈Icc 0 t from ⟨ht,le_rfl⟩) ht
  dsimp [F] at Z
  simp [logShape] at Z
  unfold logShape
  linarith only [Z]


def scaledLog (v k : ℝ) : ℝ := k*Real.log (1+v/k)

theorem scaledLog_deriv (v k : ℝ) (hk : k≠0) (h : 1+v/k≠0) :
    HasDerivAt (scaledLog v) (logShape (v/k)) k := by
  have H := (hasDerivAt_const k v).div (hasDerivAt_id k) hk
  have Hc := H.const_add 1
  have HL := (Real.hasDerivAt_log h).comp k Hc
  have M := (hasDerivAt_id k).mul HL
  have hmul : k*(-v/k^2)=-(v/k) := by field_simp [hk]; ring
  have hterm : k*((1+v/k)⁻¹*(-v/k^2))= -(v/k)/(1+v/k) := by
    rw [mul_left_comm k (1+v/k)⁻¹,hmul]
    simp only [div_eq_mul_inv]
    ring
  simp only [id_eq,Function.comp_apply,Pi.div_apply,one_mul,zero_mul,mul_one,zero_sub] at M
  rw [hterm] at M
  unfold logShape
  simpa [scaledLog,sub_eq_add_neg,neg_div] using M

def logA (n u k : ℝ) : ℝ := scaledLog (-u) k+scaledLog u (n-k)
def logB (n v k : ℝ) : ℝ := scaledLog v k+scaledLog (-v) (n-k)

theorem logA_deriv (n u k : ℝ) (hk : 0<k) (hr : k<n) (hu : 0≤u) (h : u<k) :
    HasDerivAt (logA n u) (logShape (-u/k)-logShape (u/(n-k))) k := by
  have h₁ : 1+(-u)/k≠0 := by
    have H := (div_lt_one hk).mpr h
    rw [neg_div]; linarith
  have h₂ : 1+u/(n-k)≠0 := ne_of_gt (by linarith [div_nonneg hu (sub_nonneg.mpr hr.le)])
  have a := scaledLog_deriv (-u) k hk.ne' h₁
  have b := (scaledLog_deriv u (n-k) (sub_pos.mpr hr).ne' h₂).comp k
    ((hasDerivAt_const k n).sub (hasDerivAt_id k))
  unfold logA
  convert a.add b using 1 <;> ring

theorem logB_deriv (n v k : ℝ) (hk : 0<k) (hr : k<n) (hv : 0≤v) (h : v<n-k) :
    HasDerivAt (logB n v) (logShape (v/k)-logShape (-v/(n-k))) k := by
  have h₁ : 1+v/k≠0 := ne_of_gt (by linarith [div_nonneg hv hk.le])
  have h₂ : 1+(-v)/(n-k)≠0 := by
    have H := (div_lt_one (sub_pos.mpr hr)).mpr h
    rw [neg_div]; linarith
  have a := scaledLog_deriv v k hk.ne' h₁
  have b := (scaledLog_deriv (-v) (n-k) (sub_pos.mpr hr).ne' h₂).comp k
    ((hasDerivAt_const k n).sub (hasDerivAt_id k))
  unfold logB
  convert a.add b using 1 <;> ring

theorem logA_derivative_lower (n k u : ℝ) (hk : 0<k) (hr : k<n)
    (hu : 0≤u) (h : u<k) :
    ((u/k)^2-(u/(n-k))^2)/2≤deriv (logA n u) k := by
  rw [(logA_deriv n u k hk hr hu h).deriv,neg_div]
  have h₁ := logShape_neg_lower (u/k) (div_nonneg hu hk.le) ((div_lt_one hk).mpr h)
  have h₂ := logShape_pos_upper (u/(n-k)) (div_nonneg hu (sub_nonneg.mpr hr.le))
  linarith only [h₁,h₂]

theorem logB_derivative_upper (n k v : ℝ) (hk : 0<k) (hr : k<n)
    (hv : 0≤v) (h : v<n-k) :
    deriv (logB n v) k≤((v/k)^2-(v/(n-k))^2)/2 := by
  rw [(logB_deriv n v k hk hr hv h).deriv,neg_div]
  have h₁ := logShape_pos_upper (v/k) (div_nonneg hv hk.le)
  have h₂ := logShape_neg_lower (v/(n-k)) (div_nonneg hv (sub_nonneg.mpr hr.le))
    ((div_lt_one (sub_pos.mpr hr)).mpr h)
  linarith only [h₁,h₂]


theorem logA_param_deriv (n k u : ℝ) (hk : 0<k) (hr : k<n)
    (h₁ : -k < -u) (h₂ : -(n-k)<u) :
    HasDerivAt (fun z=>logA n z k) (-(n*u)/((k-u)*(n-k+u))) u := by
  have hk0 : k≠0 := hk.ne'
  have hr0 : n-k≠0 := (sub_pos.mpr hr).ne'
  have hp : 1+(-u)/k≠0 := by
    have h : (-1:ℝ)<(-u)/k := (lt_div_iff₀ hk).mpr (by simpa using h₁)
    linarith
  have hq : 1+u/(n-k)≠0 := by
    have h : (-1:ℝ)<u/(n-k) := (lt_div_iff₀ (sub_pos.mpr hr)).mpr (by simpa using h₂)
    linarith
  have c : HasDerivAt (fun z : ℝ=>1+(-z)/k) (-1/k) u :=
    ((hasDerivAt_id u).neg.div_const k).const_add 1
  have d : HasDerivAt (fun z : ℝ=>1+z/(n-k)) (1/(n-k)) u :=
    ((hasDerivAt_id u).div_const (n-k)).const_add 1
  have C := ((Real.hasDerivAt_log hp).comp u c).const_mul k
  have D := ((Real.hasDerivAt_log hq).comp u d).const_mul (n-k)
  have p0 : k-u≠0 := by apply ne_of_gt; linarith
  have q0 : n-k+u≠0 := by apply ne_of_gt; linarith
  have hc : k*((1+(-u)/k)⁻¹*(-1/k))= -k/(k-u) := by
    rw [show 1+(-u)/k=(k-u)/k by field_simp [hk0]; ring,inv_div]
    field_simp [hk0,p0] <;> ring
  have hd : (n-k)*((1+u/(n-k))⁻¹*(1/(n-k)))=(n-k)/(n-k+u) := by
    rw [show 1+u/(n-k)=(n-k+u)/(n-k) by field_simp [hr0] <;> ring,inv_div]
    field_simp [hr0,q0] <;> ring
  rw [hc] at C
  rw [hd] at D
  unfold logA scaledLog
  convert C.add D using 1 <;> field_simp [p0,q0] <;> ring

theorem logA_balanced_advantage (m d U : ℝ) (hm : 2≤m) (hd₀ : 1≤d) (hd₁ : d≤m-1)
    (hu₀ : 0≤U) (hu₁ : U≤1/2) :
    d^2*U^2/(3*m^3) ≤ logA (2*m) U m-logA (2*m) U (m+d) := by
  let E := fun z : ℝ => logA (2*m) z m-logA (2*m) z (m+d)-
    (d^2*z^2-(4/3:ℝ)*d*z^3)/m^3
  let e := fun z : ℝ => (2*m*z)/((m+d-z)*(m-d+z))-
    (2*m*z)/((m-z)*(m+z))-(2*z*(d^2-2*d*z))/m^3
  have derivE (z : ℝ) (hz : z∈Icc 0 U) : HasDerivAt E (e z) z := by
    have h₀ := logA_param_deriv (2*m) m z (by linarith) (by linarith)
      (by linarith [hz.2]) (by linarith [hz.1])
    have h₁ := logA_param_deriv (2*m) (m+d) z (by linarith) (by linarith)
      (by linarith [hz.2]) (by linarith [hz.1])
    have h2 := ((hasDerivAt_id z).pow 2).const_mul (d^2)
    have h3 := ((hasDerivAt_id z).pow 3).const_mul ((4/3:ℝ)*d)
    have hP := (h2.sub h3).div_const (m^3)
    unfold E e
    simp only [id_eq] at hP
    convert (h₀.sub h₁).sub hP using 1 <;> ring
  have enonneg (z : ℝ) (hz : z∈Icc 0 U) : 0≤e z := by
    have hm0 : 0<m := by linarith
    let A := (m+d-z)*(m-d+z)
    let B := (m-z)*(m+z)
    have hA : 0 < A := mul_pos (by linarith [hz.2]) (by linarith [hz.1])
    have hB : 0 < B := mul_pos (by linarith [hz.2]) (by linarith [hz.1])
    have hAm : A≤m^2 := by dsimp [A]; nlinarith only [sq_nonneg (d-z)]
    have hBm : B≤m^2 := by dsimp [B]; nlinarith only [sq_nonneg z]
    have hAB : A*B≤m^4 := by
      nlinarith only [mul_le_mul hAm hBm hB.le (sq_nonneg m)]
    have hδ : 0≤d^2-2*d*z := by
      nlinarith only [mul_nonneg (show 0≤d by linarith) (show 0≤d-2*z by linarith [hz.2])]
    have hN : 0≤2*m*z*(d^2-2*d*z) :=
      mul_nonneg (mul_nonneg (by positivity) hz.1) hδ
    have H := div_le_div_of_nonneg_left hN (mul_pos hA hB) hAB
    have ha : (2*m*z)/A-(2*m*z)/B=2*m*z*(d^2-2*d*z)/(A*B) := by
      field_simp [hA.ne',hB.ne']
      dsimp [A,B]
      ring
    have hb : 2*m*z*(d^2-2*d*z)/m^4=2*z*(d^2-2*d*z)/m^3 := by
      field_simp [hm0.ne']; ring
    rw [hb,←ha] at H
    exact sub_nonneg.mpr H
  have mono : MonotoneOn E (Icc 0 U) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun z hz=>(derivE z hz).continuousAt.continuousWithinAt
    · exact fun z hz=>(derivE z (interior_subset hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [(derivE z (interior_subset hz)).deriv]
      exact enonneg z (interior_subset hz)
  have hz : E 0=0 := by simp [E,logA,scaledLog]
  have H := mono (show 0∈Icc 0 U from ⟨le_rfl,hu₀⟩)
    (show U∈Icc 0 U from ⟨hu₀,le_rfl⟩) hu₀
  rw [hz] at H
  have hp : d^2*U^2/(3*m^3)≤(d^2*U^2-(4/3:ℝ)*d*U^3)/m^3 := by
    have p : 0< m^3 := by positivity
    rw [div_le_div_iff₀ (by positivity : 0<3*m^3) p]
    have H := mul_nonneg (mul_nonneg (by linarith : 0≤d) (by linarith : 0≤d-2*U)) (sq_nonneg U)
    nlinarith only [mul_nonneg H p.le]
  dsimp [E] at H
  linarith only [H,hp]


def logOdds (z : ℝ) : ℝ := Real.log z-Real.log (1-z)

theorem logOdds_deriv (z : ℝ) (h₀ : 0<z) (h₁ : z<1) :
    HasDerivAt logOdds (1/(z*(1-z))) z := by
  have H : HasDerivAt (fun t : ℝ=>1-t) (-1) z := by
    convert (hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id z) using 1 <;> norm_num
  have L := (Real.hasDerivAt_log (sub_pos.mpr h₁).ne').comp z H
  unfold logOdds
  convert (Real.hasDerivAt_log h₀.ne').sub L using 1 <;> field_simp [h₀.ne',(sub_pos.mpr h₁).ne'] <;> ring

def weightedOdds (a k r l : ℝ) : ℝ :=
  k*logOdds (a+l/k)+r*logOdds (a-l/r)

theorem weightedOdds_le_uniform (a k r L : ℝ) (hk : 1≤k) (hr : 1≤r)
    (ha : 0<a) (hs : (k+r)*a=1) (hL₀ : 0≤L) (hL₁ : L<r*a) :
    weightedOdds a k r L≤weightedOdds a k r 0 := by
  have hk0 : 0<k := by linarith
  have hr0 : 0<r := by linarith
  let x (l : ℝ) := a+l/k
  let y (l : ℝ) := a-l/r
  have hmass (l : ℝ) : k*x l+r*y l=1 := by
    dsimp [x,y]
    have hK := div_mul_cancel₀ l hk0.ne'
    have hR := div_mul_cancel₀ l hr0.ne'
    nlinarith only [hK,hR,hs]
  have hx0 (l : ℝ) (hl : l∈Icc 0 L) : 0<x l := ha.trans_le
    (by dsimp [x]; linarith only [div_nonneg hl.1 hk0.le])
  have hy0 (l : ℝ) (hl : l∈Icc 0 L) : 0<y l :=
    sub_pos.mpr ((div_lt_iff₀ hr0).mpr (hl.2.trans_lt (by simpa [mul_comm] using hL₁)))
  have hadd (l : ℝ) (hl : l∈Icc 0 L) : x l+y l≤1 := by
    nlinarith only [hmass l,mul_nonneg (sub_nonneg.mpr hk) (hx0 l hl).le,
      mul_nonneg (sub_nonneg.mpr hr) (hy0 l hl).le]
  have hdx (l : ℝ) (hl : l∈Icc 0 L) : 0<x l*(1-x l) :=
    mul_pos (hx0 l hl) (by linarith only [hadd l hl,hy0 l hl])
  have hdy (l : ℝ) (hl : l∈Icc 0 L) : 0<y l*(1-y l) :=
    mul_pos (hy0 l hl) (by linarith only [hadd l hl,hx0 l hl])
  have hprod (l : ℝ) (hl : l∈Icc 0 L) : y l*(1-y l)≤x l*(1-x l) := by
    have H : y l≤x l := by
      dsimp [x,y]
      linarith only [div_nonneg hl.1 hk0.le,div_nonneg hl.1 hr0.le]
    nlinarith only [mul_nonneg (sub_nonneg.mpr H) (show 0≤1-x l-y l by linarith only [hadd l hl])]
  let F := fun l : ℝ => -weightedOdds a k r l
  have H (l : ℝ) (hl : l∈Icc 0 L) :
      HasDerivAt F (1/(y l*(1-y l))-1/(x l*(1-x l))) l := by
    have X : HasDerivAt x (1/k) l :=
      ((hasDerivAt_id l).div_const k).const_add a
    have Y : HasDerivAt y (-(1/r)) l := by
      unfold y
      convert (hasDerivAt_const l a).sub ((hasDerivAt_id l).div_const r) using 1 <;> ring
    have Hx := ((logOdds_deriv (x l) (hx0 l hl) (by linarith only [hadd l hl,hy0 l hl])).comp l X).const_mul k
    have Hy := ((logOdds_deriv (y l) (hy0 l hl) (by linarith only [hadd l hl,hx0 l hl])).comp l Y).const_mul r
    have hsimp₁ : k*(1/(x l*(1-x l))*(1/k))=1/(x l*(1-x l)) := by
      rw [mul_left_comm k,←mul_div_assoc,mul_one,div_self hk0.ne',mul_one]
    have hsimp₂ : r*(1/(y l*(1-y l))*(-(1/r)))= -(1/(y l*(1-y l))) := by
      rw [←neg_mul_eq_mul_neg,mul_neg]
      -- Reordering the multiplication isolates r/r.
      rw [mul_left_comm r,←mul_div_assoc,mul_one,div_self hr0.ne',mul_one]
    rw [hsimp₁] at Hx
    rw [hsimp₂] at Hy
    unfold F weightedOdds
    convert (Hx.add Hy).neg using 1 <;> ring
  have mono : MonotoneOn F (Icc 0 L) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun l hl=>(H l hl).continuousAt.continuousWithinAt
    · exact fun l hl=>(H l (interior_subset hl)).differentiableAt.differentiableWithinAt
    · intro l hl
      have hu := interior_subset hl
      rw [(H l hu).deriv]
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one (hdy l hu) (hprod l hu))
  have R := mono (show 0∈Icc 0 L from ⟨le_rfl,hL₀⟩)
    (show L∈Icc 0 L from ⟨hL₀,le_rfl⟩) hL₀
  exact neg_le_neg_iff.mp R

#print axioms logShape_pos_upper
#print axioms logShape_neg_lower
#print axioms logA_derivative_lower
#print axioms logB_derivative_upper
#print axioms logA_balanced_advantage
#print axioms weightedOdds_le_uniform
end
end EvenTVBalance
