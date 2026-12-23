import MathProofs.OrderValueManySure.ManySureWitness
import MathProofs.OrderValueManySure.ManySureOptimalScalar
import MathProofs.OrderValueManySure.ManySureLaw
namespace ManySure
open OrderValue Filter Topology Set
noncomputable section

def lossEnv (m : ℕ) (x y ka kb : ℝ) :=
  ((m:ℝ)+1)*(1-hidden m (env x ka) (env y kb) x y/revealed m (env x ka) (env y kb) x y)

theorem lossEnv_limit (x y ka kb : ℝ) (hx : 0≤x) (hy : 0≤y)
    (hx' : x≤1) (hy' : y≤1) (ka0 : 0≤ka) (kb0 : 0≤kb)
    (ha : raw x y<ka) (hb : raw y x<kb) :
    Tendsto (fun m=>lossEnv m x y ka kb) atTop
      (𝓝 (2*(x+y-ka-kb)/(2+x+y+ka+kb))) := by
  obtain ⟨J,E,hJ⟩:=asymptotic_exact_formula x y ka kb hx hy hx' hy' ha hb
  let D := 2+x+y
  let C := 2+x+y+ka+kb
  let L := x+y-ka-kb
  have hD : 0<D := by dsimp [D]; positivity
  have hC : 0<C := by dsimp [C]; positivity
  have T : Tendsto (fun m:ℕ=>(m:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have H : Tendsto (fun m:ℕ=>L-E*(m:ℝ)⁻¹) atTop (𝓝 L) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul T : Tendsto (fun m:ℕ=>E*(m:ℝ)⁻¹) atTop (𝓝 (E*0)))
  have R : Tendsto (fun m:ℕ=>C/2+D*(m:ℝ)⁻¹) atTop (𝓝 (C/2)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul T : Tendsto (fun m:ℕ=>D*(m:ℝ)⁻¹) atTop (𝓝 (D*0)))
  have Q : L/(C/2)=2*(x+y-ka-kb)/(2+x+y+ka+kb) := by rw [div_div_eq_mul_div]; unfold L C; ring
  have TT := H.div R (show C/2≠0 by positivity)
  rw [Q] at TT
  apply TT.congr'
  filter_upwards [eventually_ge_atTop (max J 1)] with m hm
  have hmp : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hh := hJ m ((le_max_left _ _).trans hm)
  have hr : rn m (env x ka) (env y kb) x y=D+(m:ℝ)/2*C := by
    unfold rn D C
    rw [env_last x y ka ha.le,env_last y x kb hb.le]
    ring
  have hrp : 0<rn m (env x ka) (env y kb) x y := by rw [hr]; positivity
  have he : lossEnv m x y ka kb=
      (((m:ℝ)+1)*rn m (env x ka) (env y kb) x y-hn m (env x ka) (env y kb) x y)/
        rn m (env x ka) (env y kb) x y := by
    unfold lossEnv hidden revealed
    have H : (m:ℝ)+1≠0 := by positivity
    have J : (m:ℝ)+2≠0 := by positivity
    field_simp [H,J,hrp.ne']
    <;> ring
  rw [he,hh,hr]
  have hrp' : D+(m:ℝ)/2*C≠0 := by positivity
  have hrp'' : C/2+D*(m:ℝ)⁻¹≠0 := by positivity
  unfold L
  field_simp [hrp',hrp'',hmp.ne']
  <;> ring

def losses (m : ℕ) : Set ℝ := {r | ∃ (n p : ℕ) (X : Law n) (Y : Law p),
  mu X=1 ∧ mu Y=1 ∧ r=((m:ℝ)+1)*(1-hidden m (stop X) (stop Y) (stop X 1-1) (stop Y 1-1)/
      revealed m (stop X) (stop Y) (stop X 1-1) (stop Y 1-1))}

def lossSup (m : ℕ) : ℝ := sSup (losses m)

theorem losses_bdd (m : ℕ) : BddAbove (losses m) := by
  refine ⟨c,?_⟩
  rintro r ⟨n,p,X,Y,mx,my,rfl⟩
  exact finite_rate X Y mx my

theorem losses_nonempty (m : ℕ) : (losses m).Nonempty := by
  let X := envLaw 0 0 (by norm_num) (by norm_num) (by norm_num) 0
  refine ⟨_,3,3,X,X,?_,?_,rfl⟩ <;> exact envLaw_mean 0 0 _ _ _ 0

theorem sup_upper (m : ℕ) : lossSup m≤c := by
  apply csSup_le (losses_nonempty m)
  rintro r ⟨n,p,X,Y,mx,my,rfl⟩
  exact finite_rate X Y mx my

theorem sup_ge_env (m : ℕ) (x y ka kb : ℝ)
    (hx : x<1) (hy : y<1) (ka0 : 0≤ka) (kb0 : 0≤kb) (kax : ka≤x) (kby : kb≤y)
    (ha : raw x y≤ka) (hb : raw y x≤kb) :
    lossEnv m x y ka kb≤lossSup m := by
  have T := envLaw_ratio_limit m x y ka kb hx hy ka0 kb0 kax kby ha hb
  have H := (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(m:ℝ)+1) atTop (𝓝 ((m:ℝ)+1))).mul (tendsto_const_nhds.sub T :
    Tendsto (fun n=>1-hidden m (stop (envLaw x ka hx ka0 kax n)) (stop (envLaw y kb hy kb0 kby n))
      (stop (envLaw x ka hx ka0 kax n) 1-1) (stop (envLaw y kb hy kb0 kby n) 1-1) /
    revealed m (stop (envLaw x ka hx ka0 kax n)) (stop (envLaw y kb hy kb0 kby n))
      (stop (envLaw x ka hx ka0 kax n) 1-1) (stop (envLaw y kb hy kb0 kby n) 1-1))
      atTop (𝓝 (1-hidden m (env x ka) (env y kb) x y/revealed m (env x ka) (env y kb) x y)))
  apply le_of_tendsto (show Tendsto _ atTop (𝓝 (lossEnv m x y ka kb)) from H)
  filter_upwards with n
  exact le_csSup (losses_bdd m) ⟨3,3,envLaw x ka hx ka0 kax n,envLaw y kb hy kb0 kby n,
    envLaw_mean x ka hx ka0 kax n,envLaw_mean y kb hy kb0 kby n,rfl⟩

theorem lossSup_limit : Tendsto lossSup atTop (𝓝 c) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    let d := min (xstar/2) (min ((ystar-kstar)/2) ((c-a)/(2*(c+2))))
    have hd : 0<d := by
      unfold d
      have h1 : 0<xstar/2 := by linarith [xstar_bounds.1]
      have h2 : 0<(ystar-kstar)/2 := by linarith [kstar_bounds.2]
      have h3 : 0<(c-a)/(2*(c+2)) := div_pos (sub_pos.mpr ha) (by linarith [c_properties.1])
      exact lt_min h1 (lt_min h2 h3)
    have d1 : d≤xstar/2 := min_le_left _ _
    have d2 : d≤(ystar-kstar)/2 := (min_le_right _ _).trans (min_le_left _ _)
    have d3 : d≤(c-a)/(2*(c+2)) := (min_le_right _ _).trans (min_le_right _ _)
    have hx : 0≤xstar := xstar_bounds.1.le
    have hy : 0≤ystar := ystar_bounds.1.le
    have hxl : xstar<1 := xstar_bounds.2.trans ystar_bounds.2
    have hyl : ystar<1 := ystar_bounds.2
    have hk : 0≤kstar := kstar_bounds.1.le
    have hax : d≤xstar := by linarith
    have hby : kstar+d≤ystar := by linarith [kstar_bounds.2]
    have hrawA : raw xstar ystar<d := by rw [xstar_raw]; exact hd
    have hrawB : raw ystar xstar<kstar+d := by change kstar<kstar+d; linarith
    let C := 2+xstar+ystar+kstar
    have hC : 2≤C := by dsimp [C]; linarith
    have hCp : 0<C+2*d := by linarith
    have hEq : 2*(xstar+ystar-kstar)=c*C := by
      have H := opt_gap_exact
      unfold gap at H; unfold C; linarith
    have hcoef : a<2*(xstar+ystar-d-(kstar+d))/(2+xstar+ystar+d+(kstar+d)) := by
      have hden : 2+xstar+ystar+d+(kstar+d)=C+2*d := by unfold C; ring
      rw [hden,lt_div_iff₀ hCp]
      have hbig := (le_div_iff₀ (show 0<2*(c+2) by linarith [c_properties.1])).1 d3
      have hmargin := mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr ha.le)
      have hdmargin := mul_nonneg hd.le (sub_nonneg.mpr ha.le)
      nlinarith
    have H := lossEnv_limit xstar ystar d (kstar+d) hx hy hxl.le hyl.le hd.le (by linarith) hrawA hrawB
    filter_upwards [(tendsto_order.1 H).1 a hcoef] with m hm
    exact hm.trans_le (sup_ge_env m xstar ystar d (kstar+d) hxl hyl hd.le (by linarith) hax hby hrawA.le hrawB.le)
  · intro a ha
    exact Eventually.of_forall (fun m=>(sup_upper m).trans_lt ha)

#print axioms lossSup_limit
#print axioms lossEnv_limit
#print axioms sup_ge_env
end
end ManySure
