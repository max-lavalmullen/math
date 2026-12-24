import MathProofs.OrderValueUniformFourth
import MathProofs.OrderValueFourthPanelError
import MathProofs.OrderValueJointJetStage
namespace OrderValue
open Set Filter Topology
noncomputable section

/-- Uniformization of any fixed-profile directional lower bound. No uniformity
in that bound was assumed. The fourth profile may change arbitrarily with e. -/
theorem fourth_uniform_margin (A B C:ℝ→ℝ→ℝ)(rho m:ℝ)
    (lip:∀ᶠ e in 𝓝[>] (0:ℝ), (∀ x y,|A e x-A e y|≤|x-y|) ∧
      (∀ x y,|B e x-B e y|≤|x-y|) ∧ (∀ x y,|C e x-C e y|≤|x-y|))
    (t:Fin 19→ℝ)(tp:∀ i,0<t i)
    (tc:∀ i,Tendsto (fun e=>fourPanel (A e) (B e) (C e) i) (𝓝[>] (0:ℝ)) (𝓝 (t i)))
    (fixed:∀ g,FourthProfile g→∀ η>0,∀ᶠ e in 𝓝[>] (0:ℝ),
      m-η≤(h4F (A e) (B e) (C e) (jointStageD g e)-rho*r4F (A e) (B e) (C e) (jointStageD g e))/e):
    ∀ η>0,∀ᶠ e in 𝓝[>] (0:ℝ),∀ g,FourthProfile g→
       m-η≤(h4F (A e) (B e) (C e) (jointStageD g e)-rho*r4F (A e) (B e) (C e) (jointStageD g e))/e := by
  intro η ηp
  let δ:=η/(8*(1+|rho|))
  have δp:0<δ:=by dsimp [δ];positivity
  have Kδ:δ*(1+|rho|)=η/8:=by dsimp [δ];field_simp;ring
  obtain ⟨S,hS,hnet⟩:=fourth_profile_finite_net t (fun i=>(tp i).le) δ δp
  have hfix:∀ᶠ e in 𝓝[>] (0:ℝ),∀ f∈S,
      m-η/2≤(h4F (A e) (B e) (C e) (jointStageD f e)-rho*r4F (A e) (B e) (C e) (jointStageD f e))/e:=
    (eventually_all_finset S).mpr fun f hf=>fixed f (hS f hf) (η/2) (by positivity)
  have hc:∀ᶠ e in 𝓝[>] (0:ℝ),∀ i,
      |fourPanel (A e) (B e) (C e) i-t i|<min (t i/2) (δ*(t i/2)):=by
    apply eventually_all.mpr
    intro i
    have hpos:0<t i/2:=by linarith only [tp i]
    have H:=Metric.tendsto_nhds.mp (tc i) (min (t i/2) (δ*(t i/2))) (lt_min hpos (mul_pos δp hpos))
    simpa only [Real.dist_eq] using H
  filter_upwards [hfix,hc,lip,self_mem_nhdsWithin] with e he hclose hl ep
  have epos:0<e:=ep
  intro g hg
  obtain ⟨f,hf,hgf⟩:=hnet g hg
  have hf':FourthProfile f:=hS f hf
  have panel:∀ i,|jointStageD g e (fourPanel (A e) (B e) (C e) i)-
      jointStageD f e (fourPanel (A e) (B e) (C e) i)|≤3*δ*e:=by
    intro i
    let x:=fourPanel (A e) (B e) (C e) i
    have H:=hclose i
    change |x-t i|<min (t i/2) (δ*(t i/2)) at H
    have H1:|x-t i|<t i/2:=lt_of_lt_of_le H (min_le_left _ _)
    have H2:|x-t i|<δ*(t i/2):=lt_of_lt_of_le H (min_le_right _ _)
    have a0:0<t i/2:=by linarith only [tp i]
    have ax:t i/2≤x:=by linarith only [(abs_lt.mp H1).1]
    have atp:t i/2≤t i:=by linarith only [tp i]
    have Lg:=fourth_profile_lipschitz_positive g hg a0 ax atp
    have Lf:=fourth_profile_lipschitz_positive f hf' a0 ax atp
    have D:|x-t i|/(t i/2)<δ:=(div_lt_iff₀ a0).mpr H2
    have ag:|g x-g (t i)|≤δ:=Lg.trans D.le
    have af:|f x-f (t i)|≤δ:=Lf.trans D.le
    have Q:|g x-f x|≤3*δ:=by
      calc
        |g x-f x|=|(g x-g (t i))+(g (t i)-f (t i))+(f (t i)-f x)|:=by congr 1;ring
        _≤|(g x-g (t i))+(g (t i)-f (t i))|+|f (t i)-f x|:=abs_add_le _ _
        _≤|g x-g (t i)|+|g (t i)-f (t i)|+|f (t i)-f x|:=add_le_add_right (abs_add_le _ _) _
        _≤3*δ:=by rw [abs_sub_comm (f (t i))];linarith only [ag,af,hgf i]
    change |jointStageD g e x-jointStageD f e x|≤3*δ*e
    have Eq:jointStageD g e x-jointStageD f e x=e*(g x-f x):=by unfold jointStageD;ring
    rw [Eq,abs_mul,abs_of_pos epos]
    nlinarith only [mul_le_mul_of_nonneg_left Q epos.le]
  have zero:|jointStageD g e 0-jointStageD f e 0|≤3*δ*e:=by
    simp [jointStageD,hg.2.1,hf'.2.1,show 0≤3*δ*e by positivity]
  obtain ⟨hH,hR⟩:=fourth_panel_error_bound (A e) (B e) (C e) (jointStageD g e) (jointStageD f e) (3*δ*e) (by positivity) hl.1 hl.2.1 hl.2.2 zero panel
  let Hg:=h4F (A e) (B e) (C e) (jointStageD g e)
  let Hf:=h4F (A e) (B e) (C e) (jointStageD f e)
  let Rg:=r4F (A e) (B e) (C e) (jointStageD g e)
  let Rf:=r4F (A e) (B e) (C e) (jointStageD f e)
  change |Hg-Hf|≤3*δ*e at hH
  change |Rg-Rf|≤3*δ*e at hR
  have hF:m-η/2≤(Hf-rho*Rf)/e:=he f hf
  have hDiff:|(Hg-rho*Rg)-(Hf-rho*Rf)|≤(3*δ*e)*(1+|rho|):=by
    calc
      |(Hg-rho*Rg)-(Hf-rho*Rf)|=|(Hg-Hf)+(-rho)*(Rg-Rf)|:=by congr 1;ring
      _≤|Hg-Hf|+|(-rho)*(Rg-Rf)|:=abs_add_le _ _
      _≤(3*δ*e)*(1+|rho|):=by rw [abs_mul,abs_neg];nlinarith only [hH,mul_le_mul_of_nonneg_left hR (abs_nonneg rho)]
  have hE:|(Hg-rho*Rg)-(Hf-rho*Rf)|≤3*η/8*e:=by
    convert hDiff using 1
    calc
      3*η/8*e=3*(η/8)*e:=by ring
      _=3*(δ*(1+|rho|))*e:=by rw [Kδ]
      _=3*δ*e*(1+|rho|):=by ring
  change m-η≤(Hg-rho*Rg)/e
  apply (le_div_iff₀ epos).mpr
  have hF' := (le_div_iff₀ epos).mp hF
  nlinarith only [hF',(abs_le.mp hE).1,mul_pos ηp epos]

#print axioms fourth_uniform_margin
end
end OrderValue
