import MathProofs.OrderValueActiveCounts.AverageActiveRecurrences
import MathProofs.OrderValueStrongAverage.StrongBounds
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section

abbrev Coord (m : ℕ) := Fin 3 ⊕ (Fin m ⊕ (Fin m ⊕ Fin m))
def bcoord (m : ℕ) : Coord m := Sum.inl 0
def ccoord (m : ℕ) : Coord m := Sum.inl 1
def ucoord (m : ℕ) : Coord m := Sum.inl 2
def xcoord {m : ℕ} (i : Fin m) : Coord m := Sum.inr (Sum.inl i)
def ycoord {m : ℕ} (i : Fin m) : Coord m := Sum.inr (Sum.inr (Sum.inl i))
def gcoord {m : ℕ} (i : Fin m) : Coord m := Sum.inr (Sum.inr (Sum.inr i))

def unit {m : ℕ} (i j : Coord m) : ℚ := if i=j then 1 else 0
def dot {m : ℕ} (p : Coord m → ℚ) (v : Coord m → ℝ) : ℝ :=
  ∑ i, (p i : ℝ) * v i

theorem dot_unit {m : ℕ} (i : Coord m) (v : Coord m → ℝ) :
    dot (unit i) v = v i := by
  classical
  unfold dot
  rw [sum_eq_single i]
  · simp [unit]
  · intro j hj hji
    simp [unit,Ne.symm hji]
  · simp

theorem dot_add {m : ℕ} (p q : Coord m → ℚ) (v : Coord m → ℝ) :
    dot (fun i => p i+q i) v=dot p v+dot q v := by
  simp only [dot, Rat.cast_add,add_mul,sum_add_distrib]

theorem dot_smul {m : ℕ} (c : ℚ) (p : Coord m → ℚ) (v : Coord m → ℝ) :
    dot (fun i => c*p i) v=(c:ℝ)*dot p v := by
  simp only [dot,Rat.cast_mul,mul_assoc,mul_sum]

theorem dot_neg {m : ℕ} (p : Coord m → ℚ) (v : Coord m → ℝ) :
    dot (fun i => -p i) v= -dot p v := by simp [dot,neg_mul]

theorem dot_sum {m : ℕ} {ι:Type*} [Fintype ι] (p : ι→Coord m → ℚ) (v:Coord m→ℝ) :
    dot (fun i => ∑ j,p j i) v=∑ j,dot (p j) v := by
  simp only [dot,Rat.cast_sum,sum_mul]
  exact sum_comm

def weight (m r i : ℕ) : ℚ := ∑ t∈range r, (Nat.fast_choose (m-1-i) t:ℚ)/(Nat.fast_choose m (t+1):ℚ)

inductive Row (m:ℕ)
  | deficit (i:Fin m)
  | mean (i:Fin m)
  | pair (i:Fin m)
  | old (i:Fin m)
  | monotone (i:Fin m)
  | strong (i:Fin m)
  | orderedX (i j:Fin m)
  | orderedY (i j:Fin m)
  | gapX (r:Fin m)
  | gapY (r:Fin m)
  deriving DecidableEq

def rowCoeff {m:ℕ} (r:Row m) : Coord m→ℚ :=
  fun k => match r with
  | .deficit i => -unit (ucoord m) k+unit (xcoord i) k+unit (ycoord i) k
  | .mean i => -unit (bcoord m) k+unit (ucoord m) k+unit (xcoord i) k
  | .pair i => -unit (bcoord m) k+2*unit (xcoord i) k+unit (ycoord i) k
  | .old i => -unit (ccoord m) k+3*unit (xcoord i) k+2*unit (ycoord i) k
  | .monotone i => unit (bcoord m) k-unit (ccoord m) k+unit (ycoord i) k
  | .strong i => unit (bcoord m) k-unit (ucoord m) k-unit (ccoord m) k+2*unit (xcoord i) k+2*unit (ycoord i) k
  | .orderedX i j => unit (xcoord i) k-unit (xcoord j) k
  | .orderedY i j => unit (ycoord j) k-unit (ycoord i) k
  | .gapX r => unit (gcoord r) k-∑ i:Fin m,(1/(m:ℚ))*unit (xcoord i) k
  | .gapY r => unit (gcoord r) k-∑ i:Fin m,weight m (r.val+1) i.val*unit (ycoord i) k

def validRow {m:ℕ} (r:Row m) : Prop := match r with
  | .orderedX i j | .orderedY i j => i≤j
  | _ => True

instance {m:ℕ} (r:Row m) : Decidable (validRow r) := by cases r <;> unfold validRow <;> infer_instance

def value {m:ℕ} (B C μ:ℝ) (x y g:Fin m→ℝ) : Coord m→ℝ
  | Sum.inl i => if i=0 then B else if i=1 then C else μ
  | Sum.inr (Sum.inl i) => x i
  | Sum.inr (Sum.inr (Sum.inl i)) => y i
  | Sum.inr (Sum.inr (Sum.inr i)) => g i

def rowEval {m:ℕ} (r:Row m) (B C μ:ℝ) (x y g:Fin m→ℝ) : ℝ :=
  match r with
  | .deficit i => -μ+x i+y i
  | .mean i => -B+μ+x i
  | .pair i => -B+2*x i+y i
  | .old i => -C+3*x i+2*y i
  | .monotone i => B-C+y i
  | .strong i => B-μ-C+2*x i+2*y i
  | .orderedX i j => x i-x j
  | .orderedY i j => y j-y i
  | .gapX r => g r-∑ i:Fin m,(1/(m:ℝ))*x i
  | .gapY r => g r-∑ i:Fin m,(weight m (r.val+1) i.val:ℝ)*y i

theorem dot_sub {m:ℕ} (p q:Coord m→ℚ) (v:Coord m→ℝ):
    dot (fun i=>p i-q i) v=dot p v-dot q v:=by
  simp only [dot,Rat.cast_sub,sub_mul,sum_sub_distrib]

theorem row_eval {m:ℕ} (r:Row m) (B C μ:ℝ) (x y g:Fin m→ℝ) :
    dot (rowCoeff r) (value B C μ x y g)=rowEval r B C μ x y g:=by
  cases r <;> unfold rowCoeff rowEval <;>
    simp only [dot_add,dot_sub,dot_neg,dot_smul,dot_sum,dot_unit] <;>
    simp [value,bcoord,ccoord,ucoord,xcoord,ycoord,gcoord]

def horizonN (m:ℕ) : ℚ := ((m:ℚ)+1)*((m:ℚ)+2)
def target {m:ℕ} (loss:ℚ) : Coord m→ℚ :=
  fun k => (∑ i:Fin m,unit (gcoord i) k) -
    loss*(horizonN m/2*unit (bcoord m) k+horizonN m/2*unit (ccoord m) k+
      ∑ i:Fin m,(∑ j:Fin m,weight m (j.val+1) i.val)*unit (ycoord i) k)

/-- Compute the only dense row families using the requested coordinate directly. -/
def rowCoeffFast {m:ℕ}(r:Row m)(k:Coord m):ℚ:=
  match r with
  | .gapX a => match k with
    | Sum.inr (Sum.inl i) => -1/(m:ℚ)
    | Sum.inr (Sum.inr (Sum.inr i)) => if a=i then 1 else 0
    | _ => 0
  | .gapY a => match k with
    | Sum.inr (Sum.inr (Sum.inl i)) => -weight m (a.val+1) i.val
    | Sum.inr (Sum.inr (Sum.inr i)) => if a=i then 1 else 0
    | _ => 0
  | _ => rowCoeff r k

theorem rowCoeffFast_eq {m:ℕ}(r:Row m)(k:Coord m):rowCoeffFast r k=rowCoeff r k:=by
  classical
  cases r <;> try rfl
  all_goals
    rcases k with k|⟨k|⟨k|k⟩⟩ <;>
      simp [rowCoeffFast,rowCoeff,unit,bcoord,ccoord,ucoord,xcoord,ycoord,gcoord,eq_comm,neg_div]

def targetFast {m:ℕ}(loss:ℚ)(k:Coord m):ℚ:=
  match k with
  | Sum.inl i => if i=2 then 0 else -loss*(horizonN m/2)
  | Sum.inr (Sum.inr (Sum.inl i)) => -loss*(∑ j:Fin m,weight m (j.val+1) i.val)
  | Sum.inr (Sum.inr (Sum.inr i)) => 1
  | _ => 0

theorem targetFast_eq {m:ℕ}(loss:ℚ)(k:Coord m):targetFast loss k=target loss k:=by
  classical
  rcases k with k|⟨k|⟨k|k⟩⟩
  · fin_cases k <;> simp [targetFast,target,unit,bcoord,ccoord,gcoord,ycoord]
  · simp [targetFast,target,unit,bcoord,ccoord,gcoord,ycoord]
  · simp [targetFast,target,unit,bcoord,ccoord,gcoord,ycoord,eq_comm]
  · simp [targetFast,target,unit,bcoord,ccoord,gcoord,ycoord,eq_comm]

def certVectorFast {m:ℕ}(xs:List (Row m×ℚ))(k:Coord m):ℚ:=
  match xs with
  | [] => 0
  | p::ps => p.2*rowCoeffFast p.1 k+certVectorFast ps k

def certVector {m:ℕ} (xs:List (Row m × ℚ)) (k:Coord m) : ℚ :=
  match xs with
  | [] => 0
  | p::ps => p.2*rowCoeff p.1 k + certVector ps k

theorem certVectorFast_eq {m:ℕ}(xs:List (Row m×ℚ))(k:Coord m):
    certVectorFast xs k=certVector xs k:=by
  induction xs with
  | nil=>rfl
  | cons p ps ih=>simp [certVectorFast,certVector,rowCoeffFast_eq,ih]

def validCertificate {m:ℕ} (xs:List (Row m × ℚ)):Prop :=
  ∀ p∈xs,validRow p.1 ∧ 0≤p.2

theorem cert_valid_of_all {m:ℕ}(xs:List (Row m×ℚ))
    (h:xs.all (fun p=>decide (validRow p.1 ∧ 0≤p.2))=true):validCertificate xs:=by
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

theorem cert_valid_cons {m:ℕ} {p:Row m × ℚ}{ps:List (Row m × ℚ)}
    (hp:validRow p.1 ∧ 0≤p.2)(hs:validCertificate ps):validCertificate (p::ps):=by
  intro q hq
  rcases List.mem_cons.mp hq with h|h
  · simpa [h] using hp
  · exact hs q h

theorem dot_cert_le {m:ℕ} (xs:List (Row m × ℚ)) (B C μ:ℝ)(x y g:Fin m→ℝ)
    (hv:validCertificate xs)
    (hrow:∀ r:Row m,validRow r → rowEval r B C μ x y g≤0):
    dot (certVector xs) (value B C μ x y g)≤0:=by
  induction xs with
  | nil=>simp [certVector,dot]
  | cons p ps ih=>
    have h:=hv p (by simp)
    have ht:validCertificate ps:=fun q hq=>hv q (List.mem_cons_of_mem p hq)
    change dot (fun k=>p.2*rowCoeff p.1 k+certVector ps k) _≤0
    rw [dot_add,dot_smul,row_eval]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast h.2) (hrow _ h.1)) (ih ht)

theorem target_eval {m:ℕ} (loss:ℚ)(B C μ:ℝ)(x y g:Fin m→ℝ):
    dot (target loss) (value B C μ x y g)=
      (∑ i:Fin m,g i)-(loss:ℝ)*((horizonN m:ℝ)/2*B+(horizonN m:ℝ)/2*C+
        ∑ i:Fin m,∑ j:Fin m,(weight m (j.val+1) i.val:ℝ)*y i):=by
  unfold target
  simp only [dot_sub,dot_sum,dot_smul,dot_add,dot_unit]
  simp [value,bcoord,ccoord,gcoord,ycoord,Rat.cast_div, sum_mul]

theorem certificate_bound {m:ℕ}(loss:ℚ)(xs:List (Row m×ℚ))
    (hv:validCertificate xs)(eq:∀ k,certVector xs k=target loss k)
    (B C μ:ℝ)(x y g:Fin m→ℝ)
    (hrow:∀ r:Row m,validRow r → rowEval r B C μ x y g≤0):
    (∑ i:Fin m,g i)≤(loss:ℝ)*((horizonN m:ℝ)/2*B+(horizonN m:ℝ)/2*C+
      ∑ i:Fin m,∑ j:Fin m,(weight m (j.val+1) i.val:ℝ)*y i):=by
  have K:=dot_cert_le xs B C μ x y g hv hrow
  rw [show certVector xs=target loss from funext eq,target_eval] at K
  linarith only [K]

#print axioms certificate_bound

end
end StrongAverage
end HeterogeneousSure
end OrderValue
