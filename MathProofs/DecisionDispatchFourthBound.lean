import MathProofs.DecisionDispatchFourthLower
namespace DecisionDispatch
open Finset
noncomputable section
def sliceExcess (n r d k:ℝ):ℝ:=(n-k)*max (r*k-d) 0/n
theorem slice_excess_nonneg (n r d k:ℝ) (hn:0<n) (hk:k≤n):0≤sliceExcess n r d k:=by
  unfold sliceExcess
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hk) (le_max_right _ _)) hn.le
theorem four_atom_score_lower (p:Fin 4→ℝ) (a b c t n r d e:ℝ)
    (pn:∀ i,0≤p i) (ps:∑ i,p i=1) (pe:p 3=e)
    (p2:(∑ i,p i*(![a,b,c,t] i)^2)=n)
    (hn:0<n) (hr:0≤r) (hd:0≤d) (mass:d+n*r=1)
    (hk:∀ i,0≤(![a,b,c,t] i)∧(![a,b,c,t] i)≤n):
    d+r+e*sliceExcess n r d t≤∑ i,p i*sliceScore n r d (![a,b,c,t] i):=by
  let K:Fin 4→ℝ:=![a,b,c,t]
  have H(i:Fin 4):sliceScore n r d (K i)=d+r*(K i)^2/n+sliceExcess n r d (K i):=
    slice_excess n r d _ hn hr hd (hk i).1 (hk i).2 mass
  have S:(∑ i,p i*(d+r*(K i)^2/n))=d+r:=by
    have E(i:Fin 4):p i*(d+r*(K i)^2/n)=p i*d+(r/n)*(p i*(K i)^2):=by ring
    change (∑ i,p i*(K i)^2)=n at p2
    simp_rw [E,sum_add_distrib,←sum_mul,←mul_sum]
    rw [ps,p2]
    field_simp [hn.ne']
  change _≤∑ i,p i*sliceScore n r d (K i)
  have W(i:Fin 4):p i*sliceScore n r d (K i)=p i*(d+r*(K i)^2/n)+p i*sliceExcess n r d (K i):=by rw [H,mul_add]
  simp_rw [W,sum_add_distrib]
  rw [S]
  apply add_le_add_left
  have V:=single_le_sum (f:=fun i:Fin 4=>p i*sliceExcess n r d (K i)) (fun i _=>mul_nonneg (pn i) (slice_excess_nonneg n r d _ hn (hk i).2)) (mem_univ (3:Fin 4))
  simpa [pe,K] using V
theorem fourth_normalized_moment (n:ℕ) (hn:0<n):
    ((n:ℝ)^2+4*(Nat.choose n 2:ℝ))/(n:ℝ)^2=3-2/(n:ℝ):=by
  rw [Nat.cast_choose_two]
  have N:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
  field_simp
  <;> ring
#print axioms slice_excess_nonneg
#print axioms four_atom_score_lower
#print axioms fourth_normalized_moment
end
end DecisionDispatch
