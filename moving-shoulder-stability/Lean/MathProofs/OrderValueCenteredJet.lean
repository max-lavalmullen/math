import MathProofs.OrderValueDirectionSequenceMargin
namespace OrderValue
open Filter Topology
noncomputable section

/-- A first-order expansion centred at a varying baseline. The baseline
need not move at the small perturbation's scale. -/
structure CenteredJet (e b f:ℕ→ℝ)(v d:ℝ):Prop where
  base:Tendsto b atTop (𝓝 v)
  delta:Tendsto (fun k=>(f k-b k)/e k) atTop (𝓝 d)

theorem CenteredJet.actual {e b f:ℕ→ℝ}{v d:ℝ}(J:CenteredJet e b f v d)
    (ep:∀ᶠ k in atTop,0<e k)(et:Tendsto e atTop (𝓝 0)):
    Tendsto f atTop (𝓝 v):=by
  have H:=J.base.add (et.mul J.delta)
  have E:∀ᶠ k in atTop,b k+e k*((f k-b k)/e k)=f k:=by
    filter_upwards [ep] with k ek
    field_simp
    <;> ring
  simpa using H.congr' E

theorem CenteredJet.congr {e b f b' f':ℕ→ℝ}{v d:ℝ}(J:CenteredJet e b f v d)
    (hb:∀ᶠ k in atTop,b k=b' k)(hf:∀ᶠ k in atTop,f k=f' k):CenteredJet e b' f' v d:=by
  refine ⟨J.base.congr' hb,J.delta.congr' ?_⟩
  filter_upwards [hb,hf] with k hb hf
  rw [hb,hf]

theorem CenteredJet.fixed {e b:ℕ→ℝ}{v:ℝ}(hb:Tendsto b atTop (𝓝 v)):CenteredJet e b b v 0:=by
  exact ⟨hb,by simp⟩

theorem centeredJet_const (e:ℕ→ℝ)(v:ℝ):
    CenteredJet e (fun _=>v) (fun _=>v) v 0:=CenteredJet.fixed tendsto_const_nhds

theorem CenteredJet.affine {e b d:ℕ→ℝ}{v w:ℝ}
    (hb:Tendsto b atTop (𝓝 v))(hd:Tendsto d atTop (𝓝 w))(ep:∀ᶠ k in atTop,0<e k):
    CenteredJet e b (fun k=>b k+e k*d k) v w:=by
  refine ⟨hb,hd.congr' ?_⟩
  filter_upwards [ep] with k ek
  field_simp
  <;> ring

theorem CenteredJet.add {e b f c g:ℕ→ℝ}{v d w h:ℝ}(J:CenteredJet e b f v d)(K:CenteredJet e c g w h):
    CenteredJet e (fun k=>b k+c k) (fun k=>f k+g k) (v+w) (d+h):=by
  refine ⟨J.base.add K.base,(J.delta.add K.delta).congr' (Eventually.of_forall fun k=>?_ )⟩
  ring

theorem CenteredJet.neg {e b f:ℕ→ℝ}{v d:ℝ}(J:CenteredJet e b f v d):
    CenteredJet e (fun k=>-b k) (fun k=>-f k) (-v) (-d):=by
  refine ⟨J.base.neg,J.delta.neg.congr' (Eventually.of_forall fun k=>?_ )⟩
  ring

theorem CenteredJet.sub {e b f c g:ℕ→ℝ}{v d w h:ℝ}(J:CenteredJet e b f v d)(K:CenteredJet e c g w h):
    CenteredJet e (fun k=>b k-c k) (fun k=>f k-g k) (v-w) (d-h):=by
  simpa only [sub_eq_add_neg] using J.add K.neg

theorem CenteredJet.mul {e b f c g:ℕ→ℝ}{v d w h:ℝ}(J:CenteredJet e b f v d)(K:CenteredJet e c g w h)
    (ep:∀ᶠ k in atTop,0<e k)(et:Tendsto e atTop (𝓝 0)):
    CenteredJet e (fun k=>b k*c k) (fun k=>f k*g k) (v*w) (d*w+v*h):=by
  refine ⟨J.base.mul K.base,?_⟩
  have L: Tendsto (fun k=>(f k-b k)/e k*g k + b k*((g k-c k)/e k)) atTop (𝓝 (d*w+v*h)):=
    (J.delta.mul (K.actual ep et)).add (J.base.mul K.delta)
  refine L.congr' (Eventually.of_forall fun k=>?_ )
  ring

theorem CenteredJet.div_const {e b f:ℕ→ℝ}{v d:ℝ}(J:CenteredJet e b f v d)(c:ℝ):
    CenteredJet e (fun k=>b k/c) (fun k=>f k/c) (v/c) (d/c):=by
  refine ⟨J.base.div_const c,(J.delta.div_const c).congr' (Eventually.of_forall fun k=>?_ )⟩
  ring

theorem CenteredJet.max_left {e b f c g:ℕ→ℝ}{v d w h:ℝ}(J:CenteredJet e b f v d)(K:CenteredJet e c g w h)
    (ep:∀ᶠ k in atTop,0<e k)(et:Tendsto e atTop (𝓝 0))(hw:w<v):
    CenteredJet e (fun k=>max (b k) (c k)) (fun k=>max (f k) (g k)) v d:=by
  have b0:=K.base.eventually_lt J.base hw
  have f0:=(K.actual ep et).eventually_lt (J.actual ep et) hw
  refine J.congr ?_ ?_
  · filter_upwards [b0] with k h; exact (max_eq_left h.le).symm
  · filter_upwards [f0] with k h; exact (max_eq_left h.le).symm

theorem CenteredJet.max_right {e b f c g:ℕ→ℝ}{v d w h:ℝ}(J:CenteredJet e b f v d)(K:CenteredJet e c g w h)
    (ep:∀ᶠ k in atTop,0<e k)(et:Tendsto e atTop (𝓝 0))(hw:v<w):
    CenteredJet e (fun k=>max (b k) (c k)) (fun k=>max (f k) (g k)) w h:=by
  simpa only [max_comm] using K.max_left J ep et hw

/-- At a moving tie the exact equality of the two baseline paths, not
merely equality of their limits, permits the usual maximum jet. -/
theorem CenteredJet.max_tie {e b f c g:ℕ→ℝ}{v d h:ℝ}(J:CenteredJet e b f v d)(K:CenteredJet e c g v h)
    (ep:∀ᶠ k in atTop,0<e k)(eq:∀ᶠ k in atTop,b k=c k):
    CenteredJet e (fun k=>max (b k) (c k)) (fun k=>max (f k) (g k)) v (max d h):=by
  refine ⟨J.base.congr' (eq.mono fun k h=>by change b k=max (b k) (c k);simp [h]),?_⟩
  have L:=J.delta.max K.delta
  refine L.congr' ?_
  filter_upwards [ep,eq] with k ek eq
  rw [←eq,max_self]
  by_cases H:f k≤g k
  · rw [max_eq_right H,max_eq_right ((div_le_div_iff_of_pos_right ek).mpr (sub_le_sub_right H _))]
  · have H':g k≤f k:=le_of_lt (lt_of_not_ge H)
    rw [max_eq_left H',max_eq_left ((div_le_div_iff_of_pos_right ek).mpr (sub_le_sub_right H' _))]

#print axioms CenteredJet.actual
#print axioms CenteredJet.max_tie
#print axioms CenteredJet.mul
end
end OrderValue
