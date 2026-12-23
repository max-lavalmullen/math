import MathProofs.OrderValueRareCenterInterior
import MathProofs.OrderValueCompactStability

namespace OrderValue
open Set
noncomputable section

abbrev CentralVector := Fin 7 → ℝ

-- Coordinates are a, p, b, w, f, H, R.
def centralGap (t : CentralVector) : ℝ := t 5-optRetain*t 6

def centralConstraints : Set CentralVector :=
  {t | 0≤t 1} ∩ {t | t 1≤1} ∩ {t | t 2≤t 3} ∩
  {t | t 1*t 0/2≤t 4} ∩ {t | 3+3*t 0/2+t 4/2≤3*t 5} ∩
  {t | 6*(t 6-t 5)=(t 1*t 0+t 0+t 2-t 3-|t 0+t 2+t 3-2|)/2} ∩
  {t | 6*(t 6-t 5)≤(1-t 1)*(1-t 0)} ∩ {t | 0≤centralGap t}

def centralWindow : Set CentralVector :=
  {t | 0<t 1} ∩ {t | t 1<1/3} ∩ {t | 2/5<t 0} ∩
  {t | 7/10<t 2} ∩ {t | t 2<1} ∩ {t | 1+t 4<11/10} ∩
  {t | t 3<1} ∩ {t | 6/5<t 0+t 2}

lemma continuous_centralGap : Continuous centralGap := by
  unfold centralGap
  exact (continuous_apply 5).sub (continuous_const.mul (continuous_apply 6))

lemma centralConstraints_closed : IsClosed centralConstraints := by
  unfold centralConstraints
  repeat' apply IsClosed.inter
  all_goals first
    | exact isClosed_le (by fun_prop) (by fun_prop)
    | exact isClosed_eq (by fun_prop) (by fun_prop)
    | exact isClosed_le continuous_const continuous_centralGap

lemma centralWindow_open : IsOpen centralWindow := by
  unfold centralWindow
  repeat' apply IsOpen.inter
  all_goals exact isOpen_lt (by fun_prop) (by fun_prop)

lemma centralGap_zero_mem_window {t : CentralVector} (h : t∈centralConstraints)
    (z : centralGap t=0) : t∈centralWindow := by
  simp only [centralConstraints,mem_inter_iff,mem_setOf_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨p0,p1⟩,bw⟩,df⟩,Hlow⟩,Dexact⟩,Dcap⟩,_⟩
  have eq : t 5≤optRetain*t 6 := by
    unfold centralGap at z
    linarith only [z]
  obtain ⟨pe,ae,be,we,fe⟩ := rare_central_saturation p0 p1 bw df Hlow Dexact Dcap eq
  obtain ⟨p0',p1',a0,b0,b1,f1,w1,ab⟩ := rare_center_is_interior pe ae be we fe
  exact ⟨⟨⟨⟨⟨⟨⟨p0',p1'⟩,a0⟩,b0⟩,b1⟩,f1⟩,w1⟩,ab⟩

/-- The limiting worst cases all lie in the fixed open region where the finite model
admits an exact inequality. The affine gap is uniformly separated from zero outside it. -/
theorem rare_central_compact_transfer {C : ℝ} (hC : 0≤C) :
    ∃ ε : ℝ, 0<ε ∧ ∀ (e : ℝ), e≤ε →
      ∀ t : CentralVector, (∀ i, t i ∈ Icc 0 3) → t∈centralConstraints →
      ∀ s : ℝ, centralGap t-C*e≤s → (t∈centralWindow → 0≤s) → 0≤s := by
  let Box : Set CentralVector := Set.pi Set.univ (fun _ => Icc 0 3)
  have hc : IsCompact Box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have K := hc.inter_right centralConstraints_closed
  have hn : ∀ t ∈ Box∩centralConstraints, 0≤centralGap t :=
    fun _ ht => ht.2.2
  have hz : ∀ t ∈ Box∩centralConstraints, centralGap t=0 → t∈centralWindow :=
    fun _ ht eq => centralGap_zero_mem_window ht.2 eq
  obtain ⟨ε,e0,T⟩ := compact_exact_after_small_perturbation K centralWindow_open
    continuous_centralGap.continuousOn hn hz hC
  refine ⟨ε,e0,?_⟩
  intro e ee t box h s err good
  exact T e ee t ⟨fun i _ => box i,h⟩ s err good

#print axioms rare_central_compact_transfer
end
end OrderValue
