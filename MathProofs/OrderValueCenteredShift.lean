import MathProofs.OrderValueCenteredJet
namespace OrderValue
open Filter Topology Finset
noncomputable section

theorem CenteredJet.sum {ι:Type*}(s:Finset ι){e:ℕ→ℝ}
    {b f:ι→ℕ→ℝ}{v d:ι→ℝ}(J:∀ i∈s,CenteredJet e (b i) (f i) (v i) (d i)):
    CenteredJet e (fun k=>∑ i∈s,b i k) (fun k=>∑ i∈s,f i k) (∑ i∈s,v i) (∑ i∈s,d i):=by
  refine ⟨tendsto_finset_sum s (fun i hi=>(J i hi).base),?_⟩
  refine (tendsto_finset_sum s (fun i hi=>(J i hi).delta)).congr' (Eventually.of_forall fun k=>?_ )
  rw [←sum_div,Finset.sum_sub_distrib]

/-- Difference quotients in a shifted atom cluster, with baseline
location moving at an arbitrary rate. -/
def clusterJet {n:ℕ}(w u:Fin n→ℝ)(x v d:ℝ):ℝ:=
  ∑ j,w j*(if v<x then u j else if x<v then d else max (u j) d)

theorem centered_shifted_finite {n:ℕ}(w u:ℕ→Fin n→ℝ)(w0 u0:Fin n→ℝ)
    (e a b f:ℕ→ℝ)(x v d:ℝ)
    (ew:∀ j,Tendsto (fun k=>w k j) atTop (𝓝 (w0 j)))
    (eu:∀ j,Tendsto (fun k=>u k j) atTop (𝓝 (u0 j)))
    (wm:∀ᶠ k in atTop,∑ j,w k j=1)(wm0:∑ j,w0 j=1)
    (ha:Tendsto a atTop (𝓝 x))(J:CenteredJet e b f v d)
    (ep:∀ᶠ k in atTop,0<e k)(et:Tendsto e atTop (𝓝 0))
    (tie:v=x→∀ᶠ k in atTop,a k=b k):
    CenteredJet e (fun k=>max (a k) (b k))
      (fun k=>shiftedFinite (w k) (u k) (a k) (e k) (f k)) (max x v) (clusterJet w0 u0 x v d):=by
  have K(j:Fin n):CenteredJet e a (fun k=>a k+e k*u k j) x (u0 j):=CenteredJet.affine ha (eu j) ep
  have M (j:Fin n):CenteredJet e (fun k=>max (a k) (b k)) (fun k=>max (a k+e k*u k j) (f k))
      (max x v) (if v<x then u0 j else if x<v then d else max (u0 j) d):=by
    rcases lt_trichotomy v x with h|h|h
    · simpa only [if_pos h,max_eq_left h.le] using (K j).max_left J ep et h
    · subst v
      simpa only [lt_irrefl,if_false,max_self] using (K j).max_tie J ep (tie rfl)
    · simpa only [if_neg (not_lt_of_ge h.le),if_pos h,max_eq_right h.le] using (K j).max_right J ep et h
  have P(j:Fin n):CenteredJet e (fun k=>w k j*max (a k) (b k))
      (fun k=>w k j*max (a k+e k*u k j) (f k))
      (w0 j*max x v) (w0 j*(if v<x then u0 j else if x<v then d else max (u0 j) d)):=by
    simpa only [zero_mul,zero_add] using (CenteredJet.fixed (e:=e) (ew j)).mul (M j) ep et
  have S:=CenteredJet.sum Finset.univ (fun j _=>P j)
  have V:(∑ j,w0 j*max x v)=max x v:=by rw [←Finset.sum_mul,wm0,one_mul]
  rw [V] at S
  refine S.congr ?_ (Eventually.of_forall fun _=>rfl)
  filter_upwards [wm] with k hk
  change (∑ j,w k j*max (a k) (b k))=_
  rw [←Finset.sum_mul,hk,one_mul]

/-- Ordinary continuity of the off-cluster weighted stage. -/
theorem finite_off_tendsto {n:ℕ}(w x:ℕ→Fin n→ℝ)(w0 x0:Fin n→ℝ)
    (t:ℕ→ℝ)(v:ℝ)(hw:∀ j,Tendsto (fun k=>w k j) atTop (𝓝 (w0 j)))
    (hx:∀ j,Tendsto (fun k=>x k j) atTop (𝓝 (x0 j)))(ht:Tendsto t atTop (𝓝 v)):
    Tendsto (fun k=>offFinite (w k) (x k) (t k)) atTop (𝓝 (offFinite w0 x0 v)):=by
  unfold offFinite
  exact tendsto_finset_sum _ (fun j _=>(hw j).mul ((hx j).max ht))

#print axioms centered_shifted_finite
#print axioms finite_off_tendsto
end
end OrderValue
