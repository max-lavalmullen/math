import MathProofs.OrderValueStrongAverage.StabilityPruned
namespace OrderValue
namespace HeterogeneousSure
open Finset MeasureTheory StrongAverage
noncomputable section
set_option maxHeartbeats 0

theorem normalize_abs_gap {a b R E K:ℝ}(rp:0<R)
    (h:|a-b*R|≤K*E):
    |a/R-b|≤K*(E/R):=by
  have E:(a-b*R)/R=a/R-b:=by field_simp <;> ring
  rw [←E,abs_div,abs_of_pos rp,←mul_div_assoc]
  exact div_le_div_of_nonneg_right h rp.le

/-- Dimensionless theorem: the profile converges and every fixed normalized
tail probability vanishes uniformly as the loss approaches the sharp bound. -/
theorem actual_integrable_42_normalized {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)
    {n:ℕ}(c:Fin n→NNReal)(x b:Fin n)(bx:b≠x)
    (bounds:∀ i,i≠x → (c i:ℝ)≤(c b:ℝ)):
    let F:=integralStage P X
    let B:ℝ:=c b
    let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
    let G:=oneRandomStages F c x
    let R:=revealedOrder G
    let ε:=hiddenOrder G/R-(45406349082953/45745262998392:ℝ)
    (activeSet F B c U).card=42 → 0<R →
    ε≤(314028/1537897:ℝ)/651258 →
    0≤ε ∧
    |B/R-(1186328/1537897:ℝ)|≤217086*ε ∧
    |F B/R-(1814384/1537897:ℝ)|≤217086*ε ∧
    |F 0/R-(628056/1537897:ℝ)|≤217086*ε ∧
    (∃ e:Fin 42↪Fin n,(univ:Finset (Fin 42)).map e=activeSet F B c U ∧ Antitone (c∘e) ∧
      ∀ i:Fin 42, |(c (e i):ℝ)/R-cStar42 i|≤651258*ε) ∧
    (∀ t:ℝ,0<t → P.real {w| t≤X w/R}≤2262*ε/min (314028/1537897:ℝ) t):=by
  dsimp only
  intro card pos near
  let F:=integralStage P X
  let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
  let G:=oneRandomStages F c x
  let R:=revealedOrder G
  let η:=hiddenOrder G-(45406349082953/45745262998392:ℝ)*R
  let ε:=hiddenOrder G/R-(45406349082953/45745262998392:ℝ)
  have eη:η/R=ε:=by
    dsimp [η,ε]
    rw [sub_div,mul_div_cancel_right₀ _ pos.ne']
  have nearη:η≤(314028/1537897:ℝ)*R/651258:=by
    have H:η/R≤(314028/1537897:ℝ)/651258:=by rw [eη];exact near
    have T:η≤((314028/1537897:ℝ)/651258)*R:=(div_le_iff₀ pos).mp H
    linarith only [T]
  obtain ⟨g,bb,cc,μ,⟨e,ev,sort,all⟩,tails⟩:=actual_integrable_42_stability P X hx ix px c x b bx bounds card pos nearη
  have gε:0≤ε:=by rw [←eη];exact div_nonneg g pos.le
  refine ⟨gε,?_,?_,?_,⟨e,ev,sort,?_⟩,?_⟩
  · change |(c b:ℝ)/R-(1186328/1537897:ℝ)|≤217086*ε
    rw [←eη];exact normalize_abs_gap pos bb
  · change |F (c b)/R-(1814384/1537897:ℝ)|≤217086*ε
    rw [←eη];exact normalize_abs_gap pos cc
  · change |F 0/R-(628056/1537897:ℝ)|≤217086*ε
    rw [←eη];exact normalize_abs_gap pos μ
  · intro i
    change |(c (e i):ℝ)/R-cStar42 i|≤651258*ε
    rw [←eη];exact normalize_abs_gap pos (all i)
  · intro t tp
    have T:=tails (t*R) (mul_nonneg tp.le pos.le)
    have E:{w|t≤X w/R}={w|t*R≤X w}:=by ext w;exact le_div_iff₀ pos
    change P.real {w| t≤X w/R}≤2262*ε/min (314028/1537897:ℝ) t
    rw [E]
    have mn:0<min (314028/1537897:ℝ) t:=lt_min (by norm_num) tp
    apply (le_div_iff₀ mn).mpr
    rw [←eη]
    have Q:min ((314028/1537897:ℝ)*R) (t*R)=min (314028/1537897:ℝ) t*R:=(min_mul_of_nonneg _ _ pos.le).symm
    change min ((314028/1537897:ℝ)*R) (t*R) * P.real {w|t*R≤X w}≤2262*η at T
    rw [Q] at T
    have L:= (le_div_iff₀ pos).mpr (show (P.real {w|t*R≤X w}*min (314028/1537897:ℝ) t)*R≤2262*η by linarith only [T])
    rw [mul_div_assoc] at L
    exact L

#print axioms normalize_abs_gap
#print axioms actual_integrable_42_normalized
end
end HeterogeneousSure
end OrderValue
