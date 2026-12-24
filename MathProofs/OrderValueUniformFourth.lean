import MathProofs.OrderValueFourOfferCompression
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.MetricSpace.Bounded
namespace OrderValue
open Set Filter Topology
noncomputable section

def FourthProfile (g:ℝ→ℝ):Prop :=
  Continuous g ∧ g 0=1 ∧ Antitone g ∧ (∀ t,0≤t→0≤g t) ∧ ConvexOn ℝ (univ:Set ℝ) g

/-- All allowable profiles admit a finite net on any positive finite panel;
the centers may be selected from the actual profile class. -/
theorem fourth_profile_finite_net {ι:Type*}[Fintype ι]
    (t:ι→ℝ)(ht:∀ i,0≤t i)(δ:ℝ)(hd:0<δ):
    ∃ S:Finset (ℝ→ℝ), (∀ g∈S,FourthProfile g) ∧
      ∀ g,FourthProfile g→∃ f∈S,∀ i, |g (t i)-f (t i)|<δ := by
  classical
  let E:(ℝ→ℝ)→(ι→ℝ):=fun g i=>g (t i)
  let A:Set (ι→ℝ):=E '' {g | FourthProfile g}
  have sub:A⊆Icc (fun _=>0) (fun _=>1):=by
    rintro x ⟨g,hg,rfl⟩
    refine ⟨fun i=>hg.2.2.2.1 _ (ht i),fun i=>?_⟩
    change g (t i)≤1
    rw [←hg.2.1]
    exact hg.2.2.1 (ht i)
  have tb : TotallyBounded A := (totallyBounded_Icc _ _).subset sub
  obtain ⟨B,hBA,hB,hcover⟩:=Metric.finite_approx_of_totallyBounded tb δ hd
  have pick : ∀ b:B,∃ f:ℝ→ℝ, FourthProfile f ∧ E f=b.val:=by
    intro b
    obtain ⟨g,hg,h⟩:=hBA b.property
    exact ⟨g,hg,h⟩
  let f:B→(ℝ→ℝ):=fun b=>Classical.choose (pick b)
  have fp:∀ b,FourthProfile (f b) ∧ E (f b)=b.val:=fun b=>Classical.choose_spec (pick b)
  letI : Fintype B := hB.fintype
  let S:Finset (ℝ→ℝ):=Finset.univ.image f
  refine ⟨S,?_,?_⟩
  · intro g hg
    obtain ⟨b,_,rfl⟩:=Finset.mem_image.mp hg
    exact (fp b).1
  · intro g hg
    have H:E g∈A:=⟨g,hg,rfl⟩
    have H':E g∈⋃ y∈B,Metric.ball y δ:=hcover H
    simp only [mem_iUnion,Metric.mem_ball] at H'
    obtain ⟨b,hb,hD⟩:=H'
    let bb:B:=⟨b,hb⟩
    refine ⟨f bb,Finset.mem_image.mpr ⟨bb,Finset.mem_univ _,rfl⟩,?_⟩
    intro i
    have H:dist (E g) (E (f bb))<δ:=by rw [(fp bb).2];exact hD
    have Hi:dist (E g i) (E (f bb) i)<δ:=(dist_pi_lt_iff hd).mp H i
    simpa [E,Real.dist_eq] using Hi

/-- Uniform local Lipschitz bound, independent of the normalized fourth law. -/
theorem fourth_profile_lipschitz_positive (g:ℝ→ℝ)(hg:FourthProfile g)
    {a x y:ℝ}(ha:0<a)(hx:a≤x)(hy:a≤y):
    |g x-g y|≤|x-y|/a:=by
  wlog hxy:x≤y generalizing x y
  · rw [abs_sub_comm (g x),abs_sub_comm x]
    exact this hy hx (le_of_not_ge hxy)
  rcases eq_or_lt_of_le hxy with rfl|hxy'
  · simp
  have x0:0<x:=lt_of_lt_of_le ha hx
  have H:=hg.2.2.2.2.slope_mono_adjacent (mem_univ (0:ℝ)) (mem_univ y) x0 hxy'
  rw [hg.2.1,sub_zero] at H
  have d0:0≤g x-g y:=sub_nonneg.mpr (hg.2.2.1 hxy)
  have d1:g x≤1:=by rw [←hg.2.1];exact hg.2.2.1 x0.le
  have d2:0≤g x:=hg.2.2.2.1 x x0.le
  have I:(g x-1)*(y-x)≤(g y-g x)*x:=by
    exact (div_le_div_iff₀ x0 (sub_pos.mpr hxy')).mp H
  rw [abs_of_nonneg d0,abs_of_nonpos (sub_nonpos.mpr hxy),neg_sub,le_div_iff₀ ha]
  nlinarith only [I,mul_nonneg d0 (sub_nonneg.mpr hx),mul_nonneg d2 (sub_nonneg.mpr hxy)]
#print axioms fourth_profile_finite_net
#print axioms fourth_profile_lipschitz_positive
end
end OrderValue
