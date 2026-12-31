import MathProofs.DecisionFeedbackCore
namespace DecisionNoisyFeedback
open Finset
noncomputable section
variable {X B Y M:Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype Y] [DecidableEq Y]
  [Fintype M] [DecidableEq M] [Nonempty M]

/-- The feedback channel output y is observed only by the encoder. The
decoder knows its intended feedback b and received forward symbol a. -/
structure Protocol (X B Y M:Type) where
  feedback : Finset X→B
  encoder : Y→X→M
  decoder : Finset X→B→M→X

def mass (Q:B→Y→ℝ) (e:Y→X→M) (b:B) (x:X) (a:M) : ℝ :=
  ∑ y,if e y x=a then Q b y else 0

def payoff (Q:B→Y→ℝ) (p:Protocol X B Y M) (H:Finset X) (x:X) : ℝ :=
  ∑ y,if p.decoder H (p.feedback H) (p.encoder y x)=x then Q (p.feedback H) y else 0

theorem mass_nonneg (Q:B→Y→ℝ) (N:∀ b y,0≤Q b y) (e:Y→X→M) (b:B) (x:X) (a:M) :
    0 ≤ mass Q e b x a := by
  apply sum_nonneg;intro y _;split_ifs
  · exact N b y
  · exact le_rfl

theorem mass_sum (Q:B→Y→ℝ) (S:∀ b,∑ y,Q b y=1) (e:Y→X→M) (b:B) (x:X) :
    (∑ a,mass Q e b x a)=1 := by
  unfold mass
  rw [sum_comm]
  simp [S]

theorem payoff_rearrange (Q:B→Y→ℝ) (p:Protocol X B Y M) (H:Finset X) (x:X) :
    payoff Q p H x=∑ a,if p.decoder H (p.feedback H) a=x then mass Q p.encoder (p.feedback H) x a else 0 := by
  classical
  unfold payoff mass
  calc
    _ = ∑ y:Y,∑ a:M,if p.encoder y x=a then
      (if p.decoder H (p.feedback H) a=x then Q (p.feedback H) y else 0) else 0 := by
      apply sum_congr rfl;intro y _
      rw [sum_eq_single (p.encoder y x)]
      · simp
      · intro a _ ha;simp [Ne.symm ha]
      · simp
    _ = ∑ a:M,∑ y:Y,if p.encoder y x=a then
      (if p.decoder H (p.feedback H) a=x then Q (p.feedback H) y else 0) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl;intro a _
      by_cases h:p.decoder H (p.feedback H) a=x <;> simp [h]

def peak (Q:B→Y→ℝ) (e:Y→X→M) (H:Finset X) (b:B) (a:M) : ℝ :=
  (insert 0 (H.image (fun x=>mass Q e b x a))).max' (by simp)

def branchScore (Q:B→Y→ℝ) (e:Y→X→M) (H:Finset X) (b:B) : ℝ :=
  ∑ a,peak Q e H b a

theorem peak_nonneg (Q:B→Y→ℝ) (e:Y→X→M) (H:Finset X) (b:B) (a:M) :
    0 ≤ peak Q e H b a := by
  unfold peak
  exact le_max' _ _ (mem_insert_self _ _)

theorem peak_bound (Q:B→Y→ℝ) (e:Y→X→M) (H:Finset X) (b:B) (a:M)
    (x:X) (HX:x∈H) : mass Q e b x a ≤ peak Q e H b a := by
  unfold peak
  exact le_max' (insert (0:ℝ) (H.image (fun v=>mass Q e b v a))) (mass Q e b x a) (mem_insert_of_mem (mem_image_of_mem (fun v=>mass Q e b v a) HX))

theorem context_total_upper (Q:B→Y→ℝ) (p:Protocol X B Y M) (H:Finset X) :
    (∑ x∈H,payoff Q p H x)≤branchScore Q p.encoder H (p.feedback H) := by
  simp_rw [payoff_rearrange]
  rw [sum_comm]
  unfold branchScore
  apply sum_le_sum;intro a _
  by_cases hx:p.decoder H (p.feedback H) a∈H
  · rw [sum_eq_single_of_mem (p.decoder H (p.feedback H) a) hx]
    · rw [if_pos rfl];exact peak_bound Q p.encoder H _ _ _ hx
    · intro x _ h;simp [Ne.symm h]
  · have H0 : (∑ x∈H,if p.decoder H (p.feedback H) a=x then
      mass Q p.encoder (p.feedback H) x a else 0)=0 := by
      apply sum_eq_zero;intro x Hx
      rw [if_neg];exact fun e=>hx (e.symm ▸ Hx)
    rw [H0]
    exact peak_nonneg Q p.encoder H _ _

def bestFeedback (Q:B→Y→ℝ) (e:Y→X→M) (H:Finset X) : B :=
  Classical.choose (exists_max_image univ (branchScore Q e H) univ_nonempty)

theorem bestFeedback_max (Q:B→Y→ℝ) (e:Y→X→M) (H:Finset X) (b:B) :
    branchScore Q e H b≤branchScore Q e H (bestFeedback Q e H) :=
  (Classical.choose_spec (exists_max_image univ (branchScore Q e H) univ_nonempty)).2 b (mem_univ _)

def bestDecoder (Q:B→Y→ℝ) (e:Y→X→M) (H:Finset X) (b:B) (a:M) : X :=
  if h:H.Nonempty then Classical.choose (exists_max_image H (fun x=>mass Q e b x a) h)
  else Classical.choice ‹Nonempty X›

theorem bestDecoder_peak (Q:B→Y→ℝ) (N:∀ b y,0≤Q b y) (e:Y→X→M) (H:Finset X)
    (HN:H.Nonempty) (b:B) (a:M) :
    bestDecoder Q e H b a∈H ∧ mass Q e b (bestDecoder Q e H b a) a=peak Q e H b a := by
  unfold bestDecoder
  rw [dif_pos HN]
  let x:=Classical.choose (exists_max_image H (fun x=>mass Q e b x a) HN)
  have hx := Classical.choose_spec (exists_max_image H (fun x=>mass Q e b x a) HN)
  refine ⟨hx.1,le_antisymm (peak_bound Q e H b a x hx.1) ?_⟩
  unfold peak
  apply max'_le
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · exact mass_nonneg Q N e b x a
  · obtain ⟨v,hv,rfl⟩:=mem_image.mp hz
    exact hx.2 v hv

def greedy (Q:B→Y→ℝ) (e:Y→X→M) : Protocol X B Y M where
  feedback := bestFeedback Q e
  encoder := e
  decoder := bestDecoder Q e

theorem context_total_attained (Q:B→Y→ℝ) (N:∀ b y,0≤Q b y) (e:Y→X→M)
    (H:Finset X) (HN:H.Nonempty) :
    (∑ x∈H,payoff Q (greedy Q e) H x)=branchScore Q e H (bestFeedback Q e H) := by
  simp_rw [payoff_rearrange]
  rw [sum_comm]
  unfold branchScore
  apply sum_congr rfl;intro a _
  obtain ⟨hx,he⟩:=bestDecoder_peak Q N e H HN (bestFeedback Q e H) a
  rw [sum_eq_single_of_mem _ hx]
  · simp only [greedy,if_pos rfl]
    exact he
  · intro x _ h
    simp [greedy,Ne.symm h]

theorem pair_peak_formula {a b:ℝ} (A:0≤a) (B:0≤b) :
    max a b=(a+b+|a-b|)/2 := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)];ring
  · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)];ring

theorem pair_peak (Q:B→Y→ℝ) (N:∀ b y,0≤Q b y) (e:Y→X→M)
    (x z:X) (b:B) (a:M) :
    peak Q e {x,z} b a = max (mass Q e b x a) (mass Q e b z a) := by
  apply le_antisymm
  · unfold peak
    apply max'_le
    intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact le_trans (mass_nonneg Q N e b x a) (le_max_left _ _)
    · obtain ⟨w,hw,rfl⟩:=mem_image.mp hv
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
  · exact max_le (peak_bound Q e {x,z} b a x (by simp))
      (peak_bound Q e {x,z} b a z (by simp))

theorem pair_branch_tv (Q:B→Y→ℝ) (N:∀ b y,0≤Q b y)
    (S:∀ b,∑ y,Q b y=1) (e:Y→X→M) (x z:X) (b:B) :
    branchScore Q e {x,z} b = 1+(∑ a,|mass Q e b x a-mass Q e b z a|)/2 := by
  unfold branchScore
  simp_rw [pair_peak Q N e x z b]
  have hp (a:M) := pair_peak_formula (mass_nonneg Q N e b x a) (mass_nonneg Q N e b z a)
  simp_rw [hp]
  rw [←sum_div, sum_add_distrib, sum_add_distrib, mass_sum Q S e b x, mass_sum Q S e b z]
  ring

#print axioms pair_peak
#print axioms pair_branch_tv
#print axioms mass_sum
#print axioms payoff_rearrange
#print axioms context_total_upper
#print axioms context_total_attained
#print axioms pair_peak_formula
end
end DecisionNoisyFeedback
