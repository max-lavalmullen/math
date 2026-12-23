import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
namespace OrderValue
open Filter Set Topology
noncomputable section

def RightJet (f:ℝ→ℝ) (x dx:ℝ):Prop :=
  Tendsto f (𝓝[>] (0:ℝ)) (𝓝 x) ∧
  Tendsto (fun e=>(f e-x)/e) (𝓝[>] (0:ℝ)) (𝓝 dx)

theorem rightJet_const (x:ℝ):RightJet (fun _=>x) x 0:=by
  constructor
  · exact tendsto_const_nhds
  · simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 0))

theorem rightJet_affine (x dx:ℝ):RightJet (fun e=>x+e*dx) x dx:=by
  constructor
  · simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℝ => x) (𝓝[>] (0:ℝ)) (𝓝 x)).add
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const dx))
  · apply (tendsto_const_nhds : Tendsto (fun _ : ℝ => dx) (𝓝[>] (0:ℝ)) (𝓝 dx)).congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    have H:0<e:=he
    field_simp [ne_of_gt H]
    <;> ring

theorem rightJet_add {f g:ℝ→ℝ}{x y dx dy:ℝ}
    (hf:RightJet f x dx)(hg:RightJet g y dy):RightJet (fun e=>f e+g e) (x+y) (dx+dy):=by
  refine ⟨hf.1.add hg.1,?_⟩
  apply (hf.2.add hg.2).congr'
  exact Eventually.of_forall (fun e=>by simp only; ring)

theorem rightJet_sub {f g:ℝ→ℝ}{x y dx dy:ℝ}
    (hf:RightJet f x dx)(hg:RightJet g y dy):RightJet (fun e=>f e-g e) (x-y) (dx-dy):=by
  refine ⟨hf.1.sub hg.1,?_⟩
  apply (hf.2.sub hg.2).congr'
  exact Eventually.of_forall (fun e=>by simp only; ring)

theorem rightJet_mul {f g:ℝ→ℝ}{x y dx dy:ℝ}
    (hf:RightJet f x dx)(hg:RightJet g y dy):RightJet (fun e=>f e*g e) (x*y) (dx*y+x*dy):=by
  refine ⟨hf.1.mul hg.1,?_⟩
  apply ((hf.2.mul hg.1).add (hg.2.const_mul x)).congr'
  exact Eventually.of_forall (fun e=>by simp only; ring)

theorem rightJet_mul_const {f:ℝ→ℝ}{x dx:ℝ}(hf:RightJet f x dx)(c:ℝ):
    RightJet (fun e=>f e*c) (x*c) (dx*c):=by
  simpa using rightJet_mul hf (rightJet_const c)

theorem rightJet_div_const {f:ℝ→ℝ}{x dx:ℝ}(hf:RightJet f x dx)(c:ℝ):
    RightJet (fun e=>f e/c) (x/c) (dx/c):=by
  simpa only [div_eq_mul_inv] using rightJet_mul_const hf c⁻¹

theorem rightJet_max_left {f g:ℝ→ℝ}{x y dx dy:ℝ}
    (hf:RightJet f x dx)(hg:RightJet g y dy)(h:y<x):
    RightJet (fun e=>max (f e) (g e)) x dx:=by
  have E:∀ᶠ e in 𝓝[>] (0:ℝ),g e<f e:=hg.1.eventually_lt hf.1 h
  refine ⟨hf.1.congr' ?_,hf.2.congr' ?_⟩
  · filter_upwards [E] with e he
    rw [max_eq_left he.le]
  · filter_upwards [E] with e he
    rw [max_eq_left he.le]

theorem rightJet_max_right {f g:ℝ→ℝ}{x y dx dy:ℝ}
    (hf:RightJet f x dx)(hg:RightJet g y dy)(h:x<y):
    RightJet (fun e=>max (f e) (g e)) y dy:=by
  have E:∀ᶠ e in 𝓝[>] (0:ℝ),f e<g e:=hf.1.eventually_lt hg.1 h
  refine ⟨hg.1.congr' ?_,hg.2.congr' ?_⟩
  · filter_upwards [E] with e he
    rw [max_eq_right he.le]
  · filter_upwards [E] with e he
    rw [max_eq_right he.le]

theorem rightJet_max_same {f g:ℝ→ℝ}{x dx dy:ℝ}
    (hf:RightJet f x dx)(hg:RightJet g x dy):
    RightJet (fun e=>max (f e) (g e)) x (max dx dy):=by
  have ht:=hf.1.max hg.1
  refine ⟨by simpa using ht,?_⟩
  apply (hf.2.max hg.2).congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  have hp:0<e:=he
  rcases le_total (f e) (g e) with h|h
  · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right (sub_le_sub_right h _) hp.le)]
  · rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right (sub_le_sub_right h _) hp.le)]

theorem rightJet_small_stage {f g:ℝ→ℝ}{x dx:ℝ}(hf:RightJet f x dx)
    (hg:Continuous g):RightJet (fun e=>f e+e*g (f e)) x (dx+g x):=by
  have gg:Tendsto (fun e=>g (f e)) (𝓝[>] (0:ℝ)) (𝓝 (g x)):=(hg.continuousAt.tendsto.comp hf.1)
  have ex:RightJet (fun e=>e*g (f e)) 0 (g x):=by
    constructor
    · simpa using ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id : Tendsto (fun e:ℝ=>e) (𝓝[>] (0:ℝ)) (𝓝 0)).mul gg)
    · apply gg.congr'
      filter_upwards [self_mem_nhdsWithin] with e he
      have hp:0<e:=he
      field_simp [ne_of_gt hp]
  simpa using rightJet_add hf ex

#print axioms rightJet_max_same
#print axioms rightJet_small_stage
end
end OrderValue
