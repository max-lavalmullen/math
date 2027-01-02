import MathProofs.DecisionDispatchPersuasionRegionLower
namespace DecisionDispatch
open Finset Filter Topology Set
noncomputable section
variable {J:Type} [Fintype J]
/-- Shift target means toward specified endpoints through a common convex
mixture, preserving target masses and keeping all moment constraints. -/
theorem persuasion_shift_means (p q:ℝ) (m:ℕ) (b y t:J→ℝ) (x:ℝ×ℝ)
    (hx:x∈persuasionJoint p q m b y) (tl:∀ j,-p≤t j) (tu:∀ j,t j≤q)
    (δ:ℝ) (dn:0≤δ) (du:δ≤1):
    (1-δ) • x+δ • (∑ j,b j • ((t j)^(m+1),(t j)^m))∈
      persuasionJoint p q m b (fun j=>(1-δ)*y j+δ*t j):=by
  obtain ⟨z,hz,rfl⟩:=hx
  let z'(j:J):ℝ×ℝ:=(1-δ) • z j+δ • ((t j)^(m+1),(t j)^m)
  refine ⟨z',?_,?_⟩
  · intro j
    have H:(t j,(t j)^(m+1),(t j)^m)∈persuasionHull p q m:=
      subset_convexHull _ _ ⟨t j,⟨tl j,tu j⟩,rfl⟩
    have K:Convex ℝ (persuasionHull p q m):=convex_convexHull _ _
    have Q:=K (hz j) H (sub_nonneg.mpr du) dn (by ring : 1-δ+δ=1)
    exact Q
  · unfold z'
    simp_rw [smul_add,Finset.sum_add_distrib,smul_comm (b _) (1-δ),smul_comm (b _) δ,←Finset.smul_sum]

/-- Every strictly feasible interior threshold vector may be made strictly
obedient on its designated side, at the same masses and still strict cost. -/
theorem persuasion_threshold_strict_perturb (p q B:ℝ) (hp:0 < p) (hq:0 < q)
    (m:ℕ) (b y:J→ℝ) (x:ℝ×ℝ) (hx:x∈persuasionJoint p q m b y)
    (yl:∀ j,-p<y j) (yu:∀ j,y j<q) (yn:∀ j,y j≠0)
    (pos:0 < x.2+persuasionResidual p q x.1)
    (cost:x.2+persuasionResidual p q x.1<B):
    ∃ y':J→ℝ,∃ x':ℝ×ℝ, x'∈persuasionJoint p q m b y' ∧
      (∀ j,0 < y j*(y' j-y j)) ∧
      0 < x'.2+persuasionResidual p q x'.1 ∧ x'.2+persuasionResidual p q x'.1<B:=by
  let t(j:J):ℝ:=if 0 < y j then q else -p
  let Y:ℝ×ℝ:=∑ j,b j • ((t j)^(m+1),(t j)^m)
  let z(δ:ℝ):ℝ×ℝ:=(1-δ) • x+δ • Y
  let f(δ:ℝ):ℝ:=(z δ).2+persuasionResidual p q (z δ).1
  have C:Continuous f:=by unfold f z persuasionResidual;fun_prop
  have F:f 0=x.2+persuasionResidual p q x.1:=by simp [f,z]
  have H:∀ᶠ δ:ℝ in 𝓝 (0:ℝ), 0 < f δ ∧ f δ<B:=
    (C.continuousAt.eventually (isOpen_Ioo.mem_nhds (by rw [F];exact ⟨pos,cost⟩))).mono fun _ a=>a
  have K:∀ᶠ δ:ℝ in 𝓝[Set.Ioi 0] (0:ℝ),0 < f δ ∧ f δ<B:=H.filter_mono nhdsWithin_le_nhds
  have L:∀ᶠ δ:ℝ in 𝓝[Set.Ioi 0] (0:ℝ),0 < δ ∧ δ<1:=
    (show ∀ᶠ δ:ℝ in 𝓝[Set.Ioi 0] (0:ℝ),0<δ from self_mem_nhdsWithin).and
      ((eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨δ,⟨H1,H2⟩,dp,du⟩:=(K.and L).exists
  have tl(j:J):-p≤t j:=by unfold t;split <;> linarith
  have tu(j:J):t j≤q:=by unfold t;split <;> linarith
  refine ⟨fun j=>(1-δ)*y j+δ*t j,z δ,
    persuasion_shift_means p q m b y t x hx tl tu δ dp.le du.le,?_,H1,H2⟩
  intro j
  have E:y j*((1-δ)*y j+δ*t j-y j)=δ*(y j*(t j-y j)):=by ring
  rw [E]
  apply mul_pos dp
  unfold t
  split
  next h=>exact mul_pos h (sub_pos.mpr (yu j))
  next h=>
    have N:y j<0:=lt_of_le_of_ne (le_of_not_gt h) (yn j)
    exact mul_pos_of_neg_of_neg N (sub_neg.mpr (yl j))
#print axioms persuasion_shift_means
#print axioms persuasion_threshold_strict_perturb
end
end DecisionDispatch
