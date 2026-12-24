import MathProofs.OrderValueStrongAverage.StabilityActual
import MathProofs.OrderValueStrongAverage.StabilityTail
namespace OrderValue
namespace HeterogeneousSure
open Finset MeasureTheory StrongAverage
noncomputable section
set_option maxHeartbeats 0

/-- Rigidity applies to all active labels after pruning, even when additional
inactive labels are present. The error is measured using the original panel. -/
theorem active42_pruned_stability {α:Type*}[DecidableEq α]
    {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}
    (M:Recurrences F c B U)(hF:StageShape F)
    (bounds:∀ i∈U,(c i:ℝ)≤B)
    (S:Finset α)(hs:S⊆U)(card:(activeSet F B c S).card=42)
    (rpos:0<M.RB S)
    (near:M.HB S-(45406349082953/45745262998392:ℝ)*M.RB S≤
      (314028/1537897:ℝ)*M.RB S/651258):
    let R:=M.RB S
    let η:=M.HB S-(45406349082953/45745262998392:ℝ)*R
    0≤η ∧
    |B-(1186328/1537897:ℝ)*R|≤217086*η ∧
    |F B-(1814384/1537897:ℝ)*R|≤217086*η ∧
    |F 0-(628056/1537897:ℝ)*R|≤217086*η ∧
    ∃ e:Fin 42↪α, (univ:Finset (Fin 42)).map e=activeSet F B c S ∧ Antitone (c∘e) ∧
      F 0+(c (e 2):ℝ)-F (c (e 2))≤2262*η ∧
      ∀ i:Fin 42, |(c (e i):ℝ)-cStar42 i*R|≤651258*η ∧
        (314028/1537897:ℝ)*R≤(c (e i):ℝ) ∧
        0≤F 0+(c (e i):ℝ)-F (c (e i)) ∧ F 0+(c (e i):ℝ)-F (c (e i))≤651258*η:=by
  dsimp only
  let R:=M.RB S
  let η:=M.HB S-(45406349082953/45745262998392:ℝ)*R
  have μB:F 0≤B:=by
    by_contra! h
    have eq:=high_mean_full_eq M hF h.le bounds S hs
    linarith only [eq,near,rpos]
  let P:=activeSet F B c S
  have ps:P⊆U:=(active_subset S).trans hs
  have re:=rb_eq_prune M hF S hs
  have he:=hb_ge_prune M hF bounds S hs
  change M.RB S=M.RB P at re
  change M.HB P≤M.HB S at he
  obtain ⟨e,ev,sort⟩:=descending_enumeration c 42 P card
  have eu:(univ:Finset (Fin 42)).map e⊆U:=by rw [ev];exact ps
  let Q:=restrictRecurrences M e eu
  have eb:∀ i∈(univ:Finset (Fin 42)),((c∘e) i:ℝ)≤B:=by
    intro i hi;apply bounds (e i);apply ps;rw [←ev];exact mem_map.mpr ⟨i,hi,rfl⟩
  have ea:∀ i:Fin 42,B≤F ((c∘e) i):=by
    intro i
    have mem:e i∈P:=by rw [←ev];exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
    exact (active_mem S (e i)).mp mem |>.2
  have rr:Q.RB univ=R:=by
    change M.RB (univ.map e)=M.RB S;rw [ev,←re]
  have hh:Q.HB univ≤M.HB S:=by
    change M.HB (univ.map e)≤M.HB S;rw [ev];exact he
  have H:=active42_sorted_stability Q hF μB eb ea sort
  dsimp only at H
  rw [rr] at H
  have leη:Q.HB univ-(45406349082953/45745262998392:ℝ)*R≤η:=by
    dsimp [η,R] at *
    linarith only [hh]
  have tail:=selected_truncation_bound_simple Q hF μB eb ea sort
  dsimp only at tail
  rw [rr] at tail
  have tailη:=tail.trans (mul_le_mul_of_nonneg_left leη (by norm_num : (0:ℝ)≤2262))
  obtain ⟨ge,b,cc,u,all⟩:=H
  have g:0≤η:=ge.trans leη
  refine ⟨g,b.trans (mul_le_mul_of_nonneg_left leη (by norm_num)),cc.trans (mul_le_mul_of_nonneg_left leη (by norm_num)),
    u.trans (mul_le_mul_of_nonneg_left leη (by norm_num)),e,ev,sort,tailη,?_⟩
  intro i
  obtain ⟨_,_,ci,pz,sz⟩:=all i
  have cη:=ci.trans (mul_le_mul_of_nonneg_left leη (by norm_num : (0:ℝ)≤651258))
  have pη:=sz.trans (mul_le_mul_of_nonneg_left leη (by norm_num : (0:ℝ)≤651258))
  have cl:=mul_le_mul_of_nonneg_right (star_c_lower i) rpos.le
  have low: (314028/1537897:ℝ)*R≤(c (e i):ℝ):=by
    have A:-(651258*η)≤(c (e i):ℝ)-cStar42 i*R:=(abs_le.mp cη).1
    change η≤(314028/1537897:ℝ)*R/651258 at near
    linarith only [A,cl,near]
  exact ⟨cη,low,pz,pη⟩

/-- Actual law quantitative rigidity and tail concentration. -/
theorem actual_integrable_42_stability {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)
    {n:ℕ}(c:Fin n→NNReal)(x b:Fin n)(bx:b≠x)
    (bounds:∀ i,i≠x → (c i:ℝ)≤(c b:ℝ)):
    let F:=integralStage P X
    let B:ℝ:=c b
    let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
    let G:=oneRandomStages F c x
    let R:=revealedOrder G
    let η:=hiddenOrder G-(45406349082953/45745262998392:ℝ)*R
    (activeSet F B c U).card=42 → 0<R →
    η≤(314028/1537897:ℝ)*R/651258 →
    0≤η ∧
    |B-(1186328/1537897:ℝ)*R|≤217086*η ∧
    |F B-(1814384/1537897:ℝ)*R|≤217086*η ∧
    |F 0-(628056/1537897:ℝ)*R|≤217086*η ∧
    (∃ e:Fin 42↪Fin n,(univ:Finset (Fin 42)).map e=activeSet F B c U ∧ Antitone (c∘e) ∧
      ∀ i:Fin 42, |(c (e i):ℝ)-cStar42 i*R|≤651258*η) ∧
    (∀ t:ℝ,0≤t → min ((314028/1537897:ℝ)*R) t * P.real {w| t≤X w}≤2262*η):=by
  dsimp only
  intro card pos near
  let F:=integralStage P X
  let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
  let G:=oneRandomStages F c x
  let R:=revealedOrder G
  let η:=hiddenOrder G-(45406349082953/45745262998392:ℝ)*R
  have shape:=integrable_stage_shape P X hx ix px
  have xu:x∉U:=by simp [U]
  have bu:b∉U:=by simp [U]
  have ub:∀ i∈U,(c i:ℝ)≤(c b:ℝ):=by
    intro i hi
    exact bounds i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
  let Q:=actualRecurrences F shape c x b bx U xu bu ub
  have E:insert b (insert x U)=(Finset.univ:Finset (Fin n)):=by
    ext i; simp [U];tauto
  have rq:Q.RB U=R:=by
    change revTest G id (insert b (insert x U))=R
    rw [E]
    simp [revTest,revealedOrder,R]
  have hq:Q.HB U=hiddenOrder G:=by
    change hidSet G (insert b (insert x U))=hiddenOrder G
    rw [E]
    simp [hidSet,hiddenOrder]
  have H:=active42_pruned_stability Q shape ub U Subset.rfl card (by rw [rq];exact pos) (by rw [rq,hq];exact near)
  dsimp only at H
  rw [rq,hq] at H
  obtain ⟨g,bb,cc,μ,e,ev,sort,tailη,all⟩:=H
  refine ⟨g,bb,cc,μ,⟨e,ev,sort,fun i=>(all i).1⟩,?_⟩
  intro t t0
  obtain ⟨_,low,_,_⟩:=all 2
  have K:=tail_from_truncation P X ix px (c (e 2)) t (NNReal.coe_nonneg _) t0
  rw [←truncated_expectation_eq P X hx ix px] at K
  have A: min ((314028/1537897:ℝ)*R) t≤min (c (e 2):ℝ) t:=min_le_min low le_rfl
  have L:=mul_le_mul_of_nonneg_right A (measureReal_nonneg (μ:=P) (s:={w|t≤X w}))
  exact L.trans (K.trans tailη)

#print axioms active42_pruned_stability
#print axioms actual_integrable_42_stability
end
end HeterogeneousSure
end OrderValue
