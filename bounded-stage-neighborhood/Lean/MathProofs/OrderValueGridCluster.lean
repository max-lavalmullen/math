import MathProofs.OrderValueClusterMass
import MathProofs.OrderValueLabelledKnot
namespace OrderValue
open Set Finset
noncomputable section

def movingGrid (panel:Fin 19→ℝ)(guard:Fin 8→ℝ):Fin (19+8)→ℝ:=Fin.append panel guard

theorem grid_panel (panel:Fin 19→ℝ)(guard:Fin 8→ℝ)(i:Fin 19):
    movingGrid panel guard (Fin.castAdd 8 i)=panel i:=by simp [movingGrid]

theorem grid_guard (panel:Fin 19→ℝ)(guard:Fin 8→ℝ)(i:Fin 8):
    movingGrid panel guard (Fin.natAdd 19 i)=guard i:=by simp [movingGrid]

theorem grid_bounds (panel:Fin 19→ℝ)(guard:Fin 8→ℝ)(K:ℝ)
    (hp:∀ i,0≤panel i ∧ panel i≤K)(hg:∀ i,0≤guard i ∧ guard i≤K):
    ∀ j,0≤movingGrid panel guard j ∧ movingGrid panel guard j≤K:=by
  intro j
  induction j using Fin.addCases with
  | left i=>simpa only [grid_panel] using hp i
  | right i=>simpa only [grid_guard] using hg i

/-- Fixed labels of the grid identify the limiting clusters. No sorting
of the moving cutoffs is needed for either bound. -/
theorem grid_near_far (panel base:Fin 19→ℝ)(guard:Fin 8→ℝ)(c d r:ℝ)
    (dp:0≤d)(rp:0<r)(dr:d≤r)
    (pclose:∀ i,|panel i-base i| ≤ d)(psep:∀ i,base i=c ∨ 2*r≤ |base i-c|)
    (gsep:∀ i,guard i=c ∨ r≤ |guard i-c|):
    (∀ j,movingGrid base guard j=c → |movingGrid panel guard j-c| ≤ d) ∧
    (∀ j,movingGrid base guard j≠c → r ≤ |movingGrid panel guard j-c|):=by
  constructor
  · intro j h
    induction j using Fin.addCases with
    | left i=>
      rw [grid_panel] at h ⊢
      simpa only [h] using pclose i
    | right i=>
      rw [grid_guard] at h ⊢
      simp [h,dp]
  · intro j h
    induction j using Fin.addCases with
    | left i=>
      rw [grid_panel] at h ⊢
      have sep:2*r≤ |base i-c|:=(psep i).resolve_left h
      have H:=abs_sub_le (base i) (panel i) c
      rw [abs_sub_comm (base i) (panel i)] at H
      linarith only [sep,H,pclose i,dr]
    | right i=>
      rw [grid_guard] at h ⊢
      exact (gsep i).resolve_left h

/-- Three matched tent evaluations with error at most E each give
first-order cluster error (d+4E)/r. -/
theorem grid_tent_cluster_error {n:ℕ}(w x:Fin n→ℝ)(label:Fin n→Bool)
    (z c r d E b:ℝ)(F:ℝ→ℝ)(rp:0<r)(dp:0≤d)(Ep:0≤E)
    (wp:∀ i,0≤w i)(wm:∑ i,w i=1)
    (near:∀ i,label i=true → |x i-c| ≤ d)(far:∀ i,label i=false → r≤ |x i-c|)
    (hL:|clusterStage w x z (c-r)-F (c-r)| ≤ E)
    (hC:|clusterStage w x z c-F c| ≤ E)
    (hR:|clusterStage w x z (c+r)-F (c+r)| ≤ E)
    (hbase:F (c-r)-2*F c+F (c+r)=r*b):
    |(∑ i,if label i then w i else 0)-b| ≤ (d+4*E)/r:=by
  apply tent_cluster_mass_bound w x label z c r d (4*E) b rp dp (by positivity) wp wm near far
  rw [←hbase]
  have Eq:clusterStage w x z (c-r)-2*clusterStage w x z c+clusterStage w x z (c+r)-
      (F (c-r)-2*F c+F (c+r))=
    (clusterStage w x z (c-r)-F (c-r))+(-2)*(clusterStage w x z c-F c)+
      (clusterStage w x z (c+r)-F (c+r)):=by ring
  rw [Eq]
  have A:=abs_add_le (clusterStage w x z (c-r)-F (c-r)) ((-2)*(clusterStage w x z c-F c))
  have B:=abs_add_le ((clusterStage w x z (c-r)-F (c-r))+(-2)*(clusterStage w x z c-F c)) (clusterStage w x z (c+r)-F (c+r))
  rw [abs_mul,abs_of_nonpos (show (-2:ℝ)≤0 by norm_num)] at A
  linarith only [A,B,hL,hC,hR]

theorem clusterStage_nonpos {n:ℕ}(w x:Fin n→ℝ)(z t:ℝ)(xp:∀ i,0≤x i)(ht:t≤0):
    clusterStage w x z t=clusterStage w x z 0:=by
  unfold clusterStage
  congr 1
  apply sum_congr rfl
  intro i _
  rw [max_eq_left (ht.trans (xp i)),max_eq_left (xp i)]

#print axioms grid_bounds
#print axioms grid_near_far
#print axioms grid_tent_cluster_error
#print axioms clusterStage_nonpos
end
end OrderValue
