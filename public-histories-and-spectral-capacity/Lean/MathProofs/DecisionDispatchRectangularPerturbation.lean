import MathProofs.DecisionDispatchVandermondePerturbation
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {I:Type} [Fintype I] [DecidableEq I]
/-- Stability requires only a positive spanning subset, not that every
node be distinct. Perturb those weights and leave the other weights
unchanged. -/
theorem positive_spanning_moment_perturbation {m:ℕ} (e:Fin m↪I)
    (x:ℕ→I→ℝ) (x0:I→ℝ) (q:ℕ→Fin m→ℝ) (q0:Fin m→ℝ) (w0:I→ℝ)
    (hx:∀ i,Tendsto (fun n=>x n i) atTop (𝓝 (x0 i)))
    (hxi:Function.Injective (x0 ∘ e))
    (hq:∀ j,Tendsto (fun n=>q n j) atTop (𝓝 (q0 j)))
    (hw:∀ i,0<w0 i) (he:∀ j:Fin m,∑ i,w0 i*(x0 i)^(j:ℕ)=q0 j):
    ∃ w:ℕ→I→ℝ,(∀ i,Tendsto (fun n=>w n i) atTop (𝓝 (w0 i))) ∧
      ∀ᶠ n:ℕ in atTop,(∀ i,0<w n i)∧(∀ j:Fin m,∑ i,w n i*(x n i)^(j:ℕ)=q n j):=by
  let q'(n:ℕ)(j:Fin m):ℝ:=q n j-(∑ i,w0 i*(x n i)^(j:ℕ))+
    ∑ i:Fin m,w0 (e i)*(x n (e i))^(j:ℕ)
  let q0'(j:Fin m):ℝ:=∑ i:Fin m,w0 (e i)*(x0 (e i))^(j:ℕ)
  have Q(j:Fin m):Tendsto (fun n=>q' n j) atTop (𝓝 (q0' j)):=by
    have A:=tendsto_finset_sum (univ:Finset I) (fun i _=>((hx i).pow (j:ℕ)).const_mul (w0 i))
    have B:=tendsto_finset_sum (univ:Finset (Fin m)) (fun i _=>((hx (e i)).pow (j:ℕ)).const_mul (w0 (e i)))
    have H:=((hq j).sub A).add B
    rw [he j,sub_self,zero_add] at H
    exact H
  obtain ⟨v,V,T⟩:=positive_vandermonde_perturbation (fun n i=>x n (e i)) (x0 ∘ e) q' q0'
    (fun i=>w0 (e i)) (fun i=>hx (e i)) hxi Q (fun i=>hw (e i)) (fun _=>rfl)
  let w(n:ℕ)(i:I):ℝ:=w0 i+∑ j:Fin m,if e j=i then v n j-w0 (e j) else 0
  have W(i:I):Tendsto (fun n=>w n i) atTop (𝓝 (w0 i)):=by
    have Z(j:Fin m):Tendsto (fun n=>if e j=i then v n j-w0 (e j) else 0) atTop (𝓝 0):=by
      by_cases H:e j=i
      · simpa only [if_pos H,sub_self] using (V j).sub (tendsto_const_nhds (x:=w0 (e j)))
      · simp [H,tendsto_const_nhds]
    have H:=tendsto_finset_sum (univ:Finset (Fin m)) (fun j _=>Z j)
    simp only [sum_const_zero] at H
    simpa only [add_zero] using H.const_add (w0 i)
  have pos:∀ᶠ n:ℕ in atTop,∀ i,0<w n i:=
    Filter.eventually_all.mpr fun i=>(tendsto_const_nhds (x:=(0:ℝ))).eventually_lt (W i) (hw i)
  refine ⟨w,W,?_⟩
  filter_upwards [T,pos] with n t pn
  refine ⟨pn,?_⟩
  intro j
  have C:∑ i:I,(∑ k:Fin m,if e k=i then v n k-w0 (e k) else 0)*(x n i)^(j:ℕ)=
      ∑ k:Fin m,(v n k-w0 (e k))*(x n (e k))^(j:ℕ):=by
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl;intro k _
    simp_rw [ite_mul,zero_mul]
    simp
  unfold w
  simp only [add_mul,sum_add_distrib,C,sub_mul,sum_sub_distrib]
  rw [t.2 j]
  unfold q'
  ring
#print axioms positive_spanning_moment_perturbation
end
end DecisionDispatch
