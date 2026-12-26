import MathProofs.CorrelationGapBlockThreeExactBounded
import MathProofs.CorrelationGapBlockThreeExactEdge
namespace MathProofs.CorrelationGapBlockThreeExactDual
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapBlockThreeSharp
open MathProofs.CorrelationGapBlockThreeLattice
open Filter Topology Set
noncomputable section
set_option maxHeartbeats 1500000

theorem dual_small_eventual (r:Fin 3)(δ:ℝ)(t:ℕ→ℝ)(T:Tendsto t atTop (𝓝 0)):
    ∀ᶠ n in atTop,|k r (t n) δ|≤1 ∧ |s r (t n) δ|≤1 ∧
      |g r (t n) δ|≤1 ∧ |h r (t n) δ|≤1:=by
  obtain ⟨K,S,G,H,_⟩:=dual_tendsto_zero r δ t T
  have K0:|residueIntercept r.val|<1:=by fin_cases r <;> simp [residueIntercept] <;> apply abs_lt.mpr <;> constructor <;> norm_num
  have S0:|residueSlope r.val|<1:=by fin_cases r <;> simp [residueSlope] <;> apply abs_lt.mpr <;> constructor <;> norm_num
  have G0:|-(7*residueSlope r.val)/24|<1:=by fin_cases r <;> simp [residueSlope] <;> apply abs_lt.mpr <;> constructor <;> norm_num
  have H0:|-(29*residueSlope r.val)/24|<1:=by fin_cases r <;> simp [residueSlope] <;> apply abs_lt.mpr <;> constructor <;> norm_num
  filter_upwards [K.abs.eventually (eventually_lt_nhds K0),S.abs.eventually (eventually_lt_nhds S0),
    G.abs.eventually (eventually_lt_nhds G0),H.abs.eventually (eventually_lt_nhds H0)] with n a b c d
  exact ⟨a.le,b.le,c.le,d.le⟩

theorem residual_swap (r:Fin 3)(t δ x y z:ℝ):
    residual r t δ ![y,x,z]=residual r t δ ![x,y,z]:=by
  rw [residual_vec,residual_vec]
  unfold P dualPoly
  ring

theorem residual_rotate (r:Fin 3)(t δ x y z:ℝ):
    residual r t δ ![z,x,y]=residual r t δ ![x,y,z]:=by
  rw [residual_vec,residual_vec]
  unfold P dualPoly
  ring

theorem active_grid_local (r:Fin 3)(t δ:ℝ)(ht:0≤t)(ht1:t≤1/100)
    (hs:|s r t δ|≤1)(hg:|g r t δ|≤1)(hh:|h r t δ|≤1)
    (edge:∀m:ℤ,0≤residual r t δ ![a t δ+t*(m:ℝ)-1/3,-1/3,-1/3])
    (m:ℤ)(y z:ℝ)
    (nx:|a t δ+t*(m:ℝ)-1/3-11/21|≤1/100)
    (ny:|y-(-(1/3))|≤1/100)(nz:|z-(-(1/3))|≤1/100)(y0:-(1/3:ℝ)≤y)(z0:-(1/3:ℝ)≤z):
    0≤residual r t δ ![a t δ+t*(m:ℝ)-1/3,y,z]:=by
  let x:=a t δ+t*(m:ℝ)-1/3
  have H:=near_active_residual r t δ (x-11/21) (y-(-(1/3))) (z-(-(1/3))) ht ht1 hs hg hh
    (abs_le.mp nx).1 (abs_le.mp nx).2 (by linarith) (abs_le.mp ny).2 (by linarith) (abs_le.mp nz).2
  have E:residual r t δ ![x,-1/3,-1/3]≤residual r t δ ![x,y,z]:=by
    rw [show 11/21+(x-11/21)=x by ring,
      show -(1/3)+(y-(-(1/3)))=y by ring,
      show -(1/3)+(z-(-(1/3)))=z by ring,
      show -(1/3:ℝ)= -1/3 by ring] at H
    exact H
  exact (edge m).trans E

theorem full_grid_local (r:Fin 3)(t δ x y z:ℝ)(ht:0≤t)(ht1:t≤1/100)
    (hs:|s r t δ|≤1)(hg:|g r t δ|≤1)(hh:|h r t δ|≤1)
    (hd:determinant r t δ≠0)(x1:x≤2/3)(y1:y≤2/3)(z1:z≤2/3)
    (nx:|x-2/3|≤1/100)(ny:|y-2/3|≤1/100)(nz:|z-2/3|≤1/100):
    0≤residual r t δ ![x,y,z]:=by
  have H:=near_full_residual r t δ (2/3-x) (2/3-y) (2/3-z) ht ht1 hs hg hh
    (by linarith) (by linarith only [(abs_le.mp nx).1]) (by linarith)
    (by linarith only [(abs_le.mp ny).1]) (by linarith) (by linarith only [(abs_le.mp nz).1])
  have E:residual r t δ ![2/3,2/3,2/3]≤residual r t δ ![x,y,z]:=by
    rw [show 2/3-(2/3-x)=x by ring,show 2/3-(2/3-y)=y by ring,show 2/3-(2/3-z)=z by ring] at H
    exact H
  rwa [full_contact_zero r t δ hd] at E

theorem away_residual (r:Fin 3)(t δ x y z η:ℝ)(ht:0≤t)(ht1:t≤1)(small:16*t≤η)
    (hs:|s r t δ|≤1)(hg:|g r t δ|≤1)(hh:|h r t δ|≤1)(hk:|k r t δ|≤1)
    (hx:|x|≤1)(hy:|y|≤1)(hz:|z|≤1)(H:η≤P x y z):
    0≤residual r t δ ![x,y,z]:=by
  have L:=dualPoly_lipschitz _ _ _ x y z 0 0 0 hs hg hh hx hy hz
    (by norm_num) (by norm_num) (by norm_num)
  have D:dualPoly (s r t δ) (g r t δ) (h r t δ) x y z≤15:=by
    simp [dualPoly] at L
    have H:=le_abs_self (dualPoly (s r t δ) (g r t δ) (h r t δ) x y z)
    unfold dualPoly at H ⊢
    linarith
  have E:=mul_le_mul_of_nonneg_left D ht
  have B:=mul_le_mul_of_nonneg_left ((le_abs_self _).trans hk) (sq_nonneg t)
  have C:=mul_nonneg ht (show 0≤1-t by linarith)
  rw [residual_vec]
  nlinarith only [H,E,B,C,small]

theorem lattice_index_bounded (r:Fin 3)(t:ℝ)(ht:0<t)(m:ℤ)
    (H:|t*((m:ℝ)-(r.val:ℝ)/3)|≤200*t):m∈Finset.Icc (-201:ℤ) 201:=by
  rw [abs_mul,abs_of_pos ht] at H
  have A:|(m:ℝ)-(r.val:ℝ)/3|≤200:=(mul_le_mul_left ht).mp (by simpa [mul_comm] using H)
  have R:0≤(r.val:ℝ) ∧ (r.val:ℝ)≤2:=⟨by positivity,by exact_mod_cast (show r.val≤2 by omega)⟩
  have B:-(201:ℝ)≤(m:ℝ) ∧ (m:ℝ)≤201:=by
    have A':=abs_le.mp A
    constructor <;> linarith only [A'.1,A'.2,R.1,R.2]
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast B.1,by exact_mod_cast B.2⟩

/-- Eventual global dual on the complete shifted occupancy lattice.
The active contact is assumed grid-aligned, as proved for the 21 periods. -/
theorem global_grid_eventual (r:Fin 3)(δ:ℝ)(t:ℕ→ℝ)(T:Tendsto t atTop (𝓝 0))
    (near:|(49/162)*δ-(3/2)*residueSlope r.val|<49/324):
    ∀ᶠ n in atTop,0<t n→
      (∃j:ℤ,a (t n) δ-1/3=t n*((j:ℝ)-(r.val:ℝ)/3))→
      ∀i j k:ℤ, (∀u:Fin 3,-(1/3:ℝ)≤t n*latticePoint r i j k u ∧ t n*latticePoint r i j k u≤2/3)→
        0≤residual r (t n) δ (fun u=>t n*latticePoint r i j k u):=by
  obtain ⟨η,ηp,away⟩:=away_positive
  have C:=bounded_grid_eventual r δ t T 201
  have D:=dual_small_eventual r δ t T
  have E:=edge_grid_eventual r δ t T near
  have J:=determinant_eventual r δ t T
  filter_upwards [C,D,E,J,T.eventually (eventually_lt_nhds (show (0:ℝ)<1/100 by norm_num)),
    T.eventually (eventually_lt_nhds (show 0<η/16 by positivity))] with n smallGrid hcoef edge hd ts te
  intro ht aligned i j k H
  obtain ⟨hk,hs,hg,hh⟩:=hcoef
  obtain ⟨m,hm⟩:=aligned
  let x:ℝ:=t n*((i:ℝ)-(r.val:ℝ)/3)
  let y:ℝ:=t n*((j:ℝ)-(r.val:ℝ)/3)
  let z:ℝ:=t n*((k:ℝ)-(r.val:ℝ)/3)
  have Hx:-(1/3:ℝ)≤x ∧ x≤2/3:=H 0
  have Hy:-(1/3:ℝ)≤y ∧ y≤2/3:=H 1
  have Hz:-(1/3:ℝ)≤z ∧ z≤2/3:=H 2
  have X:=cube_abs x Hx.1 Hx.2
  have Y:=cube_abs y Hy.1 Hy.2
  have Z:=cube_abs z Hz.1 Hz.2
  have Eq:(fun u=>t n*latticePoint r i j k u)=![x,y,z]:=by
    funext u;fin_cases u <;> rfl
  rw [Eq]
  let p:Point:=(x,y,z)
  have pc:p∈cube:=⟨Hx,⟨Hy,Hz⟩⟩
  by_cases P:p∈nearSet
  · simp only [p,nearSet,mem_union,or_assoc,Metric.mem_ball,Prod.dist_eq,Real.dist_eq,max_lt_iff] at P
    rcases P with P|P|P|P|P
    · by_cases large:200*t n≤max |x| (max |y| |z|)
      · exact large_origin_residual r (t n) δ x y z ht.le hs hg hh hk X Y Z (by simpa using P.2.2.le) large
      · have maxB:max |x| (max |y| |z|)≤200*t n:=le_of_lt (lt_of_not_ge large)
        have Xi:|x|≤200*t n:=(le_max_left _ _).trans maxB
        have Yj:|y|≤200*t n:=((le_max_left _ _).trans (le_max_right _ _)).trans maxB
        have Zk:|z|≤200*t n:=((le_max_right _ _).trans (le_max_right _ _)).trans maxB
        rw [←Eq]
        exact smallGrid i (lattice_index_bounded r _ ht i Xi) j (lattice_index_bounded r _ ht j Yj) k (lattice_index_bounded r _ ht k Zk)
    · exact full_grid_local r (t n) δ x y z ht.le ts.le hs hg hh hd Hx.2 Hy.2 Hz.2 P.1.le P.2.1.le P.2.2.le
    · have Xeq:x=a (t n) δ+t n*((i-m:ℤ):ℝ)-1/3:=by
        unfold x
        push_cast
        nlinarith only [hm]
      rw [Xeq] at P ⊢
      exact active_grid_local r (t n) δ ht.le ts.le hs hg hh edge (i-m) y z P.1.le P.2.1.le P.2.2.le Hy.1 Hz.1
    · have Yeq:y=a (t n) δ+t n*((j-m:ℤ):ℝ)-1/3:=by
        unfold y
        push_cast
        nlinarith only [hm]
      rw [←residual_swap r (t n) δ x y z,Yeq] at ⊢
      rw [Yeq] at P
      exact active_grid_local r (t n) δ ht.le ts.le hs hg hh edge (j-m) x z P.2.1.le P.1.le P.2.2.le Hx.1 Hz.1
    · have Zeq:z=a (t n) δ+t n*((k-m:ℤ):ℝ)-1/3:=by
        unfold z
        push_cast
        nlinarith only [hm]
      rw [←residual_rotate r (t n) δ x y z,Zeq] at ⊢
      rw [Zeq] at P
      exact active_grid_local r (t n) δ ht.le ts.le hs hg hh edge (k-m) x y P.2.2.le P.1.le P.2.1.le Hx.1 Hy.1
  · exact away_residual r (t n) δ x y z η ht.le (by linarith) (by linarith) hs hg hh hk X Y Z (away p ⟨pc,P⟩)

#print axioms global_grid_eventual
end
end MathProofs.CorrelationGapBlockThreeExactDual
