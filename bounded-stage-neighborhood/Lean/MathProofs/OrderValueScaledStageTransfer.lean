import MathProofs.OrderValueUniformActual
namespace OrderValue
open Set Filter Topology
noncomputable section

/-- Uniform o(e) comparison of stages on a bounded continuation interval. -/
def ScaledClose (e:ℕ→ℝ)(K:ℝ)(F G:ℕ→ℝ→ℝ):Prop:=
  ∀ δ>0,∀ᶠ n in atTop,∀ t∈Icc (0:ℝ) K,|F n t-G n t|≤e n*δ

/-- Uniform unscaled o(1) on the same interval. -/
def UniformClose (K:ℝ)(F G:ℕ→ℝ→ℝ):Prop:=
  ∀ δ>0,∀ᶠ n in atTop,∀ t∈Icc (0:ℝ) K,|F n t-G n t|≤δ

def StageBounded (K L:ℝ)(F:ℕ→ℝ→ℝ):Prop:=
  ∀ᶠ n in atTop,∀ t∈Icc (0:ℝ) K,|F n t|≤L

theorem ScaledClose.refl (e:ℕ→ℝ)(K:ℝ)(F:ℕ→ℝ→ℝ)(ep:∀ᶠ n in atTop,0≤e n):
    ScaledClose e K F F:=by
  intro δ hp
  filter_upwards [ep] with n he t ht
  simp [mul_nonneg he hp.le]

theorem ScaledClose.add {e:ℕ→ℝ}{K:ℝ}{F G A B:ℕ→ℝ→ℝ}
    (h:ScaledClose e K F G)(h':ScaledClose e K A B):
    ScaledClose e K (fun n t=>F n t+A n t) (fun n t=>G n t+B n t):=by
  intro δ hp
  filter_upwards [h (δ/2) (by positivity),h' (δ/2) (by positivity)] with n hf hg t ht
  have E:F n t+A n t-(G n t+B n t)=(F n t-G n t)+(A n t-B n t):=by ring
  rw [E]
  linarith only [abs_add_le (F n t-G n t) (A n t-B n t),hf t ht,hg t ht]

theorem ScaledClose.trans {e:ℕ→ℝ}{K:ℝ}{F G A:ℕ→ℝ→ℝ}
    (h:ScaledClose e K F G)(h':ScaledClose e K G A):ScaledClose e K F A:=by
  intro δ hp
  filter_upwards [h (δ/2) (by positivity),h' (δ/2) (by positivity)] with n hf hg t ht
  linarith only [abs_sub_le (F n t) (G n t) (A n t),hf t ht,hg t ht]

theorem scaled_constant (e u:ℕ→ℝ)(K v:ℝ)(ep:∀ᶠ n in atTop,0≤e n)
    (hu:Tendsto u atTop (𝓝 v)):
    ScaledClose e K (fun n _=>e n*u n) (fun n _=>e n*v):=by
  intro δ hp
  filter_upwards [ep,Metric.tendsto_nhds.mp hu δ hp] with n he hn t ht
  rw [Real.dist_eq] at hn
  rw [←mul_sub,abs_mul,abs_of_nonneg he]
  exact mul_le_mul_of_nonneg_left hn.le he

theorem scaled_from_uniform (e:ℕ→ℝ)(K:ℝ)(F G:ℕ→ℝ→ℝ)(ep:∀ᶠ n in atTop,0≤e n)
    (h:UniformClose K F G):ScaledClose e K (fun n t=>e n*F n t) (fun n t=>e n*G n t):=by
  intro δ hp
  filter_upwards [ep,h δ hp] with n he hn t ht
  rw [←mul_sub,abs_mul,abs_of_nonneg he]
  exact mul_le_mul_of_nonneg_left (hn t ht) he

/-- A mixture weight q+e*d may vary in first-order direction d. -/
theorem scaled_varying_mix {e u:ℕ→ℝ}{K q v L:ℝ}{F G A B:ℕ→ℝ→ℝ}
    (ep:∀ᶠ n in atTop,0≤e n)(hu:Tendsto u atTop (𝓝 v))
    (w:∀ᶠ n in atTop,0≤q+e n*u n ∧ q+e n*u n≤1)
    (h:ScaledClose e K F G)(h':ScaledClose e K A B)
    (bg:StageBounded K L G)(bb:StageBounded K L B)(Lp:0≤L):
    ScaledClose e K (fun n t=>(1-(q+e n*u n))*F n t+(q+e n*u n)*A n t)
      (fun n t=>(1-(q+e n*v))*G n t+(q+e n*v)*B n t):=by
  intro δ hp
  let η:=δ/(4*(1+L))
  have ηp:0<η:=by dsimp [η];positivity
  have Eη:η*(4*(1+L))=δ:=by dsimp [η];field_simp <;> ring
  filter_upwards [ep,w,h η ηp,h' η ηp,bg,bb,Metric.tendsto_nhds.mp hu η ηp] with n he hw hf ha hg hb hu'
  intro t ht
  rw [Real.dist_eq] at hu'
  let a:=q+e n*u n
  let b:=q+e n*v
  have Eq:(1-a)*F n t+a*A n t-((1-b)*G n t+b*B n t)=
      (1-a)*(F n t-G n t)+a*(A n t-B n t)+(a-b)*(B n t-G n t):=by ring
  have Hab:|a-b|≤e n*η:=by
    have H:a-b=e n*(u n-v):=by dsimp [a,b];ring
    rw [H,abs_mul,abs_of_nonneg he]
    exact mul_le_mul_of_nonneg_left hu'.le he
  have bd:|B n t-G n t|≤2*L:=by
    have H:=abs_sub_le (B n t) 0 (G n t)
    simp only [sub_zero,zero_sub,abs_neg] at H
    linarith only [H,hg t ht,hb t ht]
  have H1:|(1-a)*(F n t-G n t)|≤(1-a)*(e n*η):=by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hw.2)]
    exact mul_le_mul_of_nonneg_left (hf t ht) (sub_nonneg.mpr hw.2)
  have H2:|a*(A n t-B n t)|≤a*(e n*η):=by
    rw [abs_mul,abs_of_nonneg hw.1]
    exact mul_le_mul_of_nonneg_left (ha t ht) hw.1
  have H3:|(a-b)*(B n t-G n t)|≤(e n*η)*(2*L):=by
    rw [abs_mul]
    exact mul_le_mul Hab bd (abs_nonneg _) (by positivity)
  change |(1-a)*F n t+a*A n t-((1-b)*G n t+b*B n t)|≤e n*δ
  rw [Eq]
  have T:=abs_add_le ((1-a)*(F n t-G n t)+a*(A n t-B n t)) ((a-b)*(B n t-G n t))
  have S:=abs_add_le ((1-a)*(F n t-G n t)) (a*(A n t-B n t))
  have C:η*(1+2*L)≤δ:=by nlinarith only [Eη,Lp,ηp,mul_nonneg ηp.le Lp]
  nlinarith only [T,S,H1,H2,H3,mul_le_mul_of_nonneg_left C he]

/-- First-order contamination with unnormalised off-cluster stage O.
The contamination mass rate may vary; its limit can be zero. -/
theorem scaled_varying_contamination {e u:ℕ→ℝ}{K v L:ℝ}{F G O P:ℕ→ℝ→ℝ}
    (ep:∀ᶠ n in atTop,0≤e n)(hu:Tendsto u atTop (𝓝 v))
    (w:∀ᶠ n in atTop,0≤e n*u n ∧ e n*u n≤1)
    (h:ScaledClose e K F G)(ho:UniformClose K O P)(bg:StageBounded K L G)(Lp:0≤L):
    ScaledClose e K (fun n t=>(1-e n*u n)*F n t+e n*O n t)
      (fun n t=>(1-e n*v)*G n t+e n*P n t):=by
  intro δ hp
  let η:=δ/(4*(1+L))
  have ηp:0<η:=by dsimp [η];positivity
  have Eη:η*(4*(1+L))=δ:=by dsimp [η];field_simp <;> ring
  filter_upwards [ep,w,h η ηp,ho η ηp,bg,Metric.tendsto_nhds.mp hu η ηp] with n he hw hf ho' hg hu'
  intro t ht
  rw [Real.dist_eq] at hu'
  let a:=e n*u n
  let b:=e n*v
  have Eq:(1-a)*F n t+e n*O n t-((1-b)*G n t+e n*P n t)=
    (1-a)*(F n t-G n t)+e n*(O n t-P n t)+(b-a)*G n t:=by ring
  have Hab:|b-a|≤e n*η:=by
    have H:b-a=e n*(v-u n):=by dsimp [a,b];ring
    rw [H,abs_mul,abs_of_nonneg he,abs_sub_comm v]
    exact mul_le_mul_of_nonneg_left hu'.le he
  have H1:|(1-a)*(F n t-G n t)|≤e n*η:=by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hw.2)]
    have H:=mul_le_mul_of_nonneg_left (hf t ht) (sub_nonneg.mpr hw.2)
    nlinarith only [H,mul_nonneg hw.1 (mul_nonneg he ηp.le)]
  have H2:|e n*(O n t-P n t)|≤e n*η:=by
    rw [abs_mul,abs_of_nonneg he]
    exact mul_le_mul_of_nonneg_left (ho' t ht) he
  have H3:|(b-a)*G n t|≤(e n*η)*L:=by
    rw [abs_mul]
    exact mul_le_mul Hab (hg t ht) (abs_nonneg _) (by positivity)
  change |(1-a)*F n t+e n*O n t-((1-b)*G n t+e n*P n t)|≤e n*δ
  rw [Eq]
  have T:=abs_add_le ((1-a)*(F n t-G n t)+e n*(O n t-P n t)) ((b-a)*G n t)
  have S:=abs_add_le ((1-a)*(F n t-G n t)) (e n*(O n t-P n t))
  have C:η*(2+L)≤δ:=by nlinarith only [Eη,Lp,ηp,mul_nonneg ηp.le Lp]
  nlinarith only [T,S,H1,H2,H3,mul_le_mul_of_nonneg_left C he]

#print axioms ScaledClose.add
#print axioms ScaledClose.trans
#print axioms scaled_constant
#print axioms scaled_from_uniform
#print axioms scaled_varying_mix
#print axioms scaled_varying_contamination
end
end OrderValue
