import MathProofs.OrderValueHeterogeneousSure.Algebra
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
variable {α:Type*} [DecidableEq α]

def top (c:α→NNReal)(S:Finset α):ℝ := (S.sup c:NNReal)
def average (v:α→ℝ)(S:Finset α):ℝ := (∑ i∈S,v i)/(S.card:ℝ)

theorem top_nonneg (c:α→NNReal)(S:Finset α):0≤top c S:=NNReal.coe_nonneg _
theorem top_empty (c:α→NNReal):top c ∅=0:=by simp [top]
theorem top_singleton (c:α→NNReal)(i:α):top c {i}=c i:=by simp [top]
theorem le_top (c:α→NNReal){S:Finset α}{i:α}(hi:i∈S):(c i:ℝ)≤top c S:=by
  exact_mod_cast (Finset.le_sup (f:=c) hi)
theorem top_mono (c:α→NNReal){S T:Finset α}(h:S⊆T):top c S≤top c T:=by
  exact_mod_cast (Finset.sup_mono (f:=c) h)
theorem top_le (c:α→NNReal){S:Finset α}{B:ℝ}(B0:0≤B)(h:∀ i∈S,(c i:ℝ)≤B):
    top c S≤B:=by
  have E:S.sup c≤Real.toNNReal B:=Finset.sup_le_iff.mpr (fun i hi=>by
    exact_mod_cast (show (c i:ℝ)≤(Real.toNNReal B:ℝ) by rw [Real.coe_toNNReal B B0]; exact h i hi))
  have G:((S.sup c:NNReal):ℝ)≤(Real.toNNReal B:ℝ):=by exact_mod_cast E
  rw [Real.coe_toNNReal B B0] at G
  exact G

theorem average_nonneg (v:α→ℝ)(S:Finset α)(h:∀ i∈S,0≤v i):0≤average v S:=by
  exact div_nonneg (sum_nonneg h) (Nat.cast_nonneg _)
theorem average_le (v:α→ℝ)(S:Finset α)(hne:S.Nonempty)(z:ℝ)(h:∀ i∈S,v i≤z):
    average v S≤z:=by
  have p:0<(S.card:ℝ):=by exact_mod_cast card_pos.mpr hne
  apply (div_le_iff₀ p).mpr
  calc
    _≤∑ i∈S,z:=sum_le_sum h
    _=z*(S.card:ℝ):=by simp [mul_comm]
theorem average_singleton (v:α→ℝ)(i:α):average v {i}=v i:=by simp [average]

theorem sum_average_erase (v:α→ℝ)(S:Finset α)(hs:2≤S.card):
    (∑ i∈S,average v (S.erase i))=(S.card:ℝ)*average v S:=by
  have hcard:0<(S.card:ℝ):=by exact_mod_cast (show 0<S.card by omega)
  have he:0<((S.card:ℝ)-1):=by
    have E:(1:ℝ)<(S.card:ℝ):=by exact_mod_cast (show 1<S.card by omega)
    linarith
  have ce(i:α)(hi:i∈S): (S.erase i).card=S.card-1:=Finset.card_erase_of_mem hi
  have T:(∑ i∈S,average v (S.erase i))=
      (∑ i∈S,((∑ j∈S,v j)-v i))/((S.card:ℝ)-1):=by
    rw [Finset.sum_div]
    refine sum_congr rfl fun i hi=>?_
    unfold average
    rw [ce i hi,Nat.cast_sub (show 1≤S.card by omega),Nat.cast_one]
    rw [Finset.sum_erase_eq_sub hi]
  rw [T,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  unfold average
  field_simp [he.ne',hcard.ne']
  <;> ring

theorem sum_average_min_erase (v w:α→ℝ)(S:Finset α)(hs:2≤S.card):
    (∑ i∈S,min (average v (S.erase i)) (average w (S.erase i)))≤
      (S.card:ℝ)*min (average v S) (average w S):=by
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
  apply le_min
  · rw [←sum_average_erase v S hs]
    exact sum_le_sum fun i _=>min_le_left _ _
  · rw [←sum_average_erase w S hs]
    exact sum_le_sum fun i _=>min_le_right _ _

/-- Four actual backward-induction quantities, with one random offer and
a distinguished higher sure offer. R stores the average of max(B, suffix
value), and RB the full announced value. The equations are stated without
division to simplify later exact comparisons. -/
structure Recurrences (F:ℝ→ℝ)(c:α→NNReal)(B:ℝ)(U:Finset α) where
  H : Finset α→ℝ
  R : Finset α→ℝ
  HB : Finset α→ℝ
  RB : Finset α→ℝ
  h_rec : ∀ S⊆U, ((S.card:ℝ)+1)*H S =
    F (top c S)+∑ i∈S,max (c i:ℝ) (H (S.erase i))
  r_rec : ∀ S⊆U, ((S.card:ℝ)+1)*R S =
    max B (F (top c S))+∑ i∈S,R (S.erase i)
  hb_rec : ∀ S⊆U, ((S.card:ℝ)+2)*HB S =
    F B+max B (H S)+∑ i∈S,max (c i:ℝ) (HB (S.erase i))
  rb_rec : ∀ S⊆U, ((S.card:ℝ)+2)*RB S =
    F B+R S+∑ i∈S,RB (S.erase i)

variable {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

theorem h_empty (M:Recurrences F c B U):M.H ∅=F 0:=by
  simpa [top_empty] using M.h_rec ∅ (empty_subset U)
theorem r_empty (M:Recurrences F c B U):M.R ∅=max B (F 0):=by
  simpa [top_empty] using M.r_rec ∅ (empty_subset U)

theorem hb_ge (M:Recurrences F c B U)(hF:StageShape F) (S:Finset α)(hs:S⊆U):
    B≤M.HB S:=by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have eqn:=M.hb_rec S hs
    have H: (S.card:ℝ)*B≤∑ i∈S,max (c i:ℝ) (M.HB (S.erase i)):=by
      calc
        _=∑ i∈S,B:=by simp
        _≤_:=sum_le_sum fun i hi=>
          (ih (S.erase i) (erase_ssubset hi) ((erase_subset i S).trans hs)).trans (le_max_right _ _)
    have G:=hF.lower B
    have Q:=le_max_left B (M.H S)
    have p:0<(S.card:ℝ)+2:=by positivity
    by_contra! h
    nlinarith only [eqn,H,G,Q,mul_lt_mul_of_pos_left h p]

theorem r_ge (M:Recurrences F c B U) (S:Finset α)(hs:S⊆U):
    B≤M.R S:=by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have eqn:=M.r_rec S hs
    have H:(S.card:ℝ)*B≤∑ i∈S,M.R (S.erase i):=by
      calc
        _=∑ i∈S,B:=by simp
        _≤_:=sum_le_sum fun i hi=>ih (S.erase i) (erase_ssubset hi) ((erase_subset i S).trans hs)
    have Q:=le_max_left B (F (top c S))
    have p:0<(S.card:ℝ)+1:=by positivity
    by_contra! h
    nlinarith only [eqn,H,Q,mul_lt_mul_of_pos_left h p]

theorem hb_rec_simple (M:Recurrences F c B U)(hF:StageShape F)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U):
    ((S.card:ℝ)+2)*M.HB S =
      F B+max B (M.H S)+∑ i∈S,M.HB (S.erase i):=by
  rw [M.hb_rec S hs]
  congr 1
  apply sum_congr rfl
  intro i hi
  exact max_eq_right ((bounds i (hs hi)).trans (hb_ge M hF _ ((erase_subset i S).trans hs)))

#print axioms sum_average_erase
#print axioms hb_rec_simple
end
end HeterogeneousSure
end OrderValue
