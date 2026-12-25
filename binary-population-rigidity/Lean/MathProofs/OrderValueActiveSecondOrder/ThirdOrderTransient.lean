import MathProofs.OrderValueActiveSecondOrder.ThirdOrderProductBound
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {α:Type*}[DecidableEq α]

/-- The expected max above a common baseline is controlled by the
product bound uniformly over all early ranks up to K. -/
theorem averaged_transient_bound (U:Finset α)(hne:U.Nonempty)(F:ℝ→ℝ)(c Y:α→NNReal)(B d b0 M p:ℝ)
    (dp:0<d)(Mp:0<M)(hF:Monotone F)
    (cap:∀ i∈U,(Y i:ℝ)≤M)(high:∀ i∈U,(F (c i)-B)/d≤b0+(Y i:ℝ))
    (K:ℕ)(Km:K<U.card)(p0:0≤p)
    (hp:p=1-average (fun i=>(Y i:ℝ)) U/M-(K:ℝ)/((U.card:ℝ)-(K:ℝ))):
    ∀ j:ℕ,1≤j→j≤K→
      subsetAvg U j (fun T=>(F (top c T)-B)/d)≤b0+M*(1-p^j):=by
  let z (i:α):ℝ:=1-(Y i:ℝ)/M
  have z0:∀ i∈U,0≤z i:=by intro i hi;dsimp [z];exact sub_nonneg.mpr ((div_le_one Mp).mpr (cap i hi))
  have z1:∀ i∈U,z i≤1:=by intro i hi;dsimp [z];apply sub_le_self;positivity
  have mp:0<(U.card:ℝ):=by exact_mod_cast card_pos.mpr hne
  have E:average z U=1-average (fun i=>(Y i:ℝ)) U/M:=by
    unfold average z
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,←sum_div]
    simp only [mul_one]
    field_simp [mp.ne',Mp.ne'] <;> ring <;> simp
  have P:=subset_product_lower U z K Km z0 z1 p p0 (by rw [E];exact hp)
  intro j j1 jK
  have jm:j≤U.card:=by omega
  have L:=subsetAvg_mono U j (fun T=>(F (top c T)-B)/d)
    (fun T=>b0+M*(1-subsetProduct z T)) (by
      intro T hT
      obtain ⟨sub,card⟩:=mem_powersetCard.mp hT
      have ne:T.Nonempty:=card_pos.mp (by omega)
      obtain ⟨i,hi,hmax⟩:=Finset.exists_max_image T c ne
      have eq:top c T=(c i:ℝ):=le_antisymm (top_le c (by positivity) (fun a ha=>by exact_mod_cast hmax a ha)) (le_top c hi)
      change (F (top c T)-B)/d≤b0+M*(1-subsetProduct z T)
      rw [eq]
      have G:=high i (sub hi)
      have V:=le_top Y hi
      have W:=top_le_product_bound U T Y M Mp sub cap
      linarith only [G,V,W])
  rw [subsetAvg_add,subsetAvg_const U j jm,subsetAvg_mul,subsetAvg_sub,subsetAvg_const U j jm] at L
  have R:=mul_le_mul_of_nonneg_left (sub_le_sub_left (P j jK) 1) Mp.le
  linarith only [L,R]

/-- A finite high-surplus cap exists as the maximum of the centered
surplus, and is the full-rank maximum minus the baseline when positive. -/
theorem high_surplus_cap (U:Finset α)(hne:U.Nonempty)(F:ℝ→ℝ)(c:α→NNReal)(B d b0:ℝ)(dp:0<d)
    (hF:Monotone F):
    let y (i:α):NNReal:=Real.toNNReal ((F (c i)-B)/d-b0)
    let M:=top y U
    M=max 0 ((F (top c U)-B)/d-b0) ∧ ∀ i∈U,(y i:ℝ)≤M:=by
  dsimp only
  let y (i:α):NNReal:=Real.toNNReal ((F (c i)-B)/d-b0)
  let M:=top y U
  obtain ⟨i,hi,hmax⟩:=Finset.exists_max_image U c hne
  have eq:top c U=(c i:ℝ):=le_antisymm (top_le c (by positivity) (fun a ha=>by exact_mod_cast hmax a ha)) (le_top c hi)
  have ym:∀ j∈U,(y j:ℝ)≤(y i:ℝ):=by
    intro j hj
    have H:=hF (show (c j:ℝ)≤c i by exact_mod_cast hmax j hj)
    dsimp [y]
    exact max_le_max_right 0 (sub_le_sub_right (div_le_div_of_nonneg_right (sub_le_sub_right H B) dp.le) b0)
  have E: M=(y i:ℝ):=le_antisymm (top_le y (by positivity) ym) (le_top y hi)
  refine ⟨?_,fun j hj=>le_top y hj⟩
  change M=max 0 ((F (top c U)-B)/d-b0)
  rw [E,eq]
  simp [y,max_comm]

#print axioms averaged_transient_bound
#print axioms high_surplus_cap
end
end HeterogeneousSure
end OrderValue
