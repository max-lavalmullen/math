import MathProofs.DecisionDispatchPersuasionAffineSeparation
namespace DecisionDispatch
open Set Finset
noncomputable section
abbrev PersuasionMoment:=ℝ×(ℝ×ℝ)
def persuasionCurve (m:ℕ) (t:ℝ):PersuasionMoment:=(t,t^(m+1),t^m)
def persuasionHull (p q:ℝ) (m:ℕ):Set PersuasionMoment:=
  convexHull ℝ (persuasionCurve m '' Icc (-p) q)
def persuasionSlice (p q:ℝ) (m:ℕ) (y:ℝ):Set (ℝ×ℝ):=
  {x | (y,x)∈persuasionHull p q m}
variable {J:Type} [Fintype J]
def persuasionJoint (p q:ℝ) (m:ℕ) (b y:J→ℝ):Set (ℝ×ℝ):=
  (fun z:J→ℝ×ℝ=>∑ j,b j • z j) '' {z |∀ j,z j∈persuasionSlice p q m (y j)}

theorem persuasion_hull_properties (p q:ℝ) (m:ℕ) (hp:0≤p) (hq:0≤q):
    IsCompact (persuasionHull p q m) ∧ Convex ℝ (persuasionHull p q m):=by
  unfold persuasionHull
  have F:Continuous (persuasionCurve m):=by unfold persuasionCurve;fun_prop
  exact ⟨persuasion_compact_convexHull _ (isCompact_Icc.image F)
    ⟨persuasionCurve m 0,0,⟨by linarith,hq⟩,rfl⟩,convex_convexHull _ _⟩

theorem persuasion_slice_properties (p q:ℝ) (m:ℕ) (y:ℝ) (hp:0≤p) (hq:0≤q)
    (yl:-p≤y) (yu:y≤q):
    IsCompact (persuasionSlice p q m y) ∧ Convex ℝ (persuasionSlice p q m y) ∧
    (persuasionSlice p q m y).Nonempty:=by
  obtain ⟨K,C⟩:=persuasion_hull_properties p q m hp hq
  have E:persuasionSlice p q m y=Prod.snd '' (persuasionHull p q m∩{z|z.1=y}):=by
    ext x;constructor
    · intro H;exact ⟨(y,x),⟨H,rfl⟩,rfl⟩
    · rintro ⟨z,⟨zK,zY⟩,rfl⟩;change z.1=y at zY;unfold persuasionSlice;simpa [←zY] using zK
  constructor
  · rw [E];exact (K.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd
  constructor
  · intro x hx z hz a b an bn ab
    have H:=C hx hz an bn ab
    change (a*y+b*y,a • x+b • z)∈persuasionHull p q m at H
    rwa [←add_mul,ab,one_mul] at H
  · exact ⟨(y^(m+1),y^m),subset_convexHull _ _ ⟨y,⟨yl,yu⟩,rfl⟩⟩

theorem persuasion_joint_properties (p q:ℝ) (m:ℕ) (b y:J→ℝ) (hp:0≤p) (hq:0≤q)
    (yl:∀ j,-p≤y j) (yu:∀ j,y j≤q):
    IsCompact (persuasionJoint p q m b y) ∧ Convex ℝ (persuasionJoint p q m b y) ∧
    (persuasionJoint p q m b y).Nonempty:=by
  have P(j:J):=persuasion_slice_properties p q m (y j) hp hq (yl j) (yu j)
  unfold persuasionJoint
  constructor
  · apply (isCompact_pi_infinite (fun j=>(P j).1)).image
    apply continuous_finset_sum
    intro j _;fun_prop
  constructor
  · intro x hx z hz a c an cn ac
    obtain ⟨u,hu,rfl⟩:=hx
    obtain ⟨v,hv,rfl⟩:=hz
    refine ⟨fun j=>a • u j+c • v j,fun j=>(P j).2.1 (hu j) (hv j) an cn ac,?_⟩
    simp_rw [smul_add,Finset.sum_add_distrib,smul_comm (b _) a,smul_comm (b _) c,←Finset.smul_sum]
  · choose z hz using fun j=>(P j).2.2
    exact ⟨_,z,hz,rfl⟩

/-- Any point of one posterior slice is a genuine finite raw-state
probability mixture with prescribed first, signed, and even moments. -/
theorem persuasion_slice_finite (p q:ℝ) (m:ℕ) (y:ℝ) (x:ℝ×ℝ)
    (hx:x∈persuasionSlice p q m y):
    ∃ (I:Type) (_:Fintype I) (w t:I→ℝ), (∀ i,0≤w i) ∧
      (∀ i,-p≤t i) ∧ (∀ i,t i≤q) ∧ (∑ i,w i=1) ∧
      (∑ i,w i*t i=y) ∧ (∑ i,w i*(t i)^(m+1)=x.1) ∧
      (∑ i,w i*(t i)^m=x.2):=by
  obtain ⟨I,inst,z,w,zs,_,wp,ws,E⟩:=eq_pos_convex_span_of_mem_convexHull (show (y,x)∈persuasionHull p q m from hx)
  letI:Fintype I:=inst
  have H(i:I):∃ t:ℝ,t∈Icc (-p) q ∧ persuasionCurve m t=z i:=zs ⟨i,rfl⟩
  choose t ht et using H
  refine ⟨I,inst,w,t,fun i=>(wp i).le,fun i=>(ht i).1,fun i=>(ht i).2,ws,?_,?_,?_⟩
  all_goals simp_rw [←et,persuasionCurve] at E
  · simpa [Prod.fst_sum,smul_eq_mul] using congrArg Prod.fst E
  · have H:=congrArg (fun z:PersuasionMoment=>z.2.1) E
    simpa [Prod.snd_sum,Prod.fst_sum,smul_eq_mul] using H
  · have H:=congrArg (fun z:PersuasionMoment=>z.2.2) E
    simpa [Prod.snd_sum,smul_eq_mul] using H
#print axioms persuasion_hull_properties
#print axioms persuasion_slice_properties
#print axioms persuasion_joint_properties
#print axioms persuasion_slice_finite
end
end DecisionDispatch
