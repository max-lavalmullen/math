import Mathlib
namespace MathProofs.FiniteMomentCompression
open Finset
noncomputable section
set_option maxHeartbeats 600000
variable {α : Type*} [Fintype α] [DecidableEq α]

def posSupport (p:α → ℝ):Finset α:=univ.filter (fun i=> 0 < p i)

lemma mem_posSupport (p:α → ℝ)(i:α):i∈posSupport p ↔ 0 < p i:=by simp [posSupport]

/-- A nonzero zero-sum direction must have a negative coordinate. -/
theorem negative_coordinate (d:α → ℝ)(h:∑i,d i=0)(nz:∃i,d i ≠ 0):∃i,d i < 0:=by
  by_contra H
  push_neg at H
  obtain ⟨i,I⟩:=nz
  have P:d i ≤ ∑j,d j:=single_le_sum (fun j _=> H j) (mem_univ i)
  rw [h] at P
  exact I (le_antisymm P (H i))

/-- Push a feasible mass along an improving zero-moment direction until the
first positive weight becomes zero. No new support can enter. -/
theorem reduce_step {k:ℕ}(φ:α → Fin (k+1) → ℝ)(r p d:α → ℝ)
    (pn:∀i,0 ≤ p i)(constant:∀i,φ i 0=1)
    (off:∀i,¬0 < p i → d i=0)(nz:∃i,d i ≠ 0)
    (mom:∀j,∑i,d i*φ i j=0)(improve:0 ≤ ∑i,d i*r i):
    ∃q:α → ℝ,(∀i,0 ≤ q i)∧posSupport q ⊂ posSupport p∧
      (∀j,∑i,q i*φ i j=∑i,p i*φ i j)∧(∑i,p i*r i) ≤ ∑i,q i*r i:=by
  have D:∑i,d i=0:=by simpa only [constant,mul_one] using mom 0
  obtain ⟨j,J⟩:=negative_coordinate d D nz
  let S:=univ.filter (fun i=> d i < 0)
  have SN:S.Nonempty:=⟨j,by simp [S,J]⟩
  obtain ⟨i,hi,hmin⟩:=exists_min_image S (fun j=> p j/(-d j)) SN
  have di:d i < 0:=by simpa [S] using hi
  have pi:0 < p i:=by
    by_contra N
    have H:=off i N
    linarith
  let t:=p i/(-d i)
  have t0:0 < t:=div_pos pi (neg_pos.mpr di)
  let q:=fun j=> p j+t*d j
  have qn (j:α):0 ≤ q j:=by
    by_cases H:d j < 0
    · have T:t ≤ p j/(-d j):=hmin j (by simp [S,H])
      have L: t*(-d j) ≤ p j:=(le_div_iff₀ (neg_pos.mpr H)).mp T
      dsimp [q]
      linarith only [L]
    · exact add_nonneg (pn j) (mul_nonneg t0.le (le_of_not_gt H))
  have qi:q i=0:=by
    dsimp [q,t]
    field_simp [show d i ≠ 0 by linarith] <;> ring
  have sub:posSupport q ⊆ posSupport p:=by
    intro j h
    rw [mem_posSupport] at h ⊢
    by_contra N
    have Z:p j=0:=le_antisymm (le_of_not_gt N) (pn j)
    simp [q,Z,off j N] at h
  have strict:posSupport q ⊂ posSupport p:=by
    apply ssubset_iff_subset_ne.mpr
    refine ⟨sub,?_⟩
    intro E
    have M:i∈posSupport p:=(mem_posSupport p i).mpr pi
    rw [←E,mem_posSupport,qi] at M
    exact (lt_irrefl 0) M
  refine ⟨q,qn,strict,?_,?_⟩
  · intro j
    simp_rw [q,add_mul,mul_assoc,sum_add_distrib,←mul_sum,mom j,mul_zero,add_zero]
  · have H:∑i,q i*r i=(∑i,p i*r i)+t*(∑i,d i*r i):=by
      simp_rw [q,add_mul,mul_assoc,sum_add_distrib,←mul_sum]
    rw [H]
    exact le_add_of_nonneg_right (mul_nonneg t0.le improve)

/-- A finite feasible law can be compressed to independent positive moment
columns while never decreasing a specified linear score. -/
theorem score_compress {k:ℕ}(φ:α → Fin (k+1) → ℝ)(constant:∀i,φ i 0=1)(r p:α → ℝ)(pn:∀i,0 ≤ p i):
    ∃q:α → ℝ,(∀i,0 ≤ q i)∧posSupport q ⊆ posSupport p∧
      (∀j,∑i,q i*φ i j=∑i,p i*φ i j)∧(∑i,p i*r i) ≤ ∑i,q i*r i∧
      LinearIndepOn ℝ φ (↑(posSupport q):Set α):=by
  classical
  have main (n:ℕ):∀p:α → ℝ,(∀i,0 ≤ p i) → (posSupport p).card=n → ∃q:α → ℝ,(∀i,0 ≤ q i)∧posSupport q ⊆ posSupport p∧
        (∀j,∑i,q i*φ i j=∑i,p i*φ i j)∧(∑i,p i*r i) ≤ ∑i,q i*r i∧
        LinearIndepOn ℝ φ (↑(posSupport q):Set α):=by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p pn hp
      by_cases I:LinearIndepOn ℝ φ (↑(posSupport p):Set α)
      · exact ⟨p,pn,Subset.refl _,fun _=> rfl,le_refl _,I⟩
      · obtain ⟨d,Z,idx,idxS,idxNZ⟩:=not_linearIndepOn_finset_iff.mp I
        let e:=fun i=> if i∈posSupport p then d i else 0
        have en:∃i,e i ≠ 0:=⟨idx,by simp [e,idxS,idxNZ]⟩
        have eo (i:α)(H:¬0 < p i):e i=0:=by simp [e,mem_posSupport,H]
        have em (j:Fin (k+1)):∑i,e i*φ i j=0:=by
          have F:=congrFun Z j
          simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at F
          rw [←F]
          simp [e,Finset.sum_filter,ite_mul]
        let d':α → ℝ:=if 0 ≤ ∑i,e i*r i then e else fun i=> -e i
        have dn:∃i,d' i ≠ 0:=by
          obtain ⟨i,I⟩:=en
          refine ⟨i,?_⟩
          dsimp [d']
          split_ifs <;> simp [I]
        have doff (i:α)(H:¬0 < p i):d' i=0:=by
          dsimp [d']
          split_ifs <;> simp [eo i H]
        have dm (j:Fin (k+1)):∑i,d' i*φ i j=0:=by
          unfold d'
          split_ifs
          · exact em j
          · simp_rw [neg_mul,sum_neg_distrib,em j,neg_zero]
        have di:0 ≤ ∑i,d' i*r i:=by
          unfold d'
          split_ifs with H
          · exact H
          · simp_rw [neg_mul,sum_neg_distrib]
            linarith only [le_of_not_ge H]
        obtain ⟨q,qn,qs,qm,qr⟩:=reduce_step φ r p d' pn constant doff dn dm di
        have qcard:(posSupport q).card < n:=by rw [←hp];exact card_lt_card qs
        obtain ⟨v,vn,vs,vm,vr,vi⟩:=ih _ qcard q qn rfl
        exact ⟨v,vn,vs.trans qs.1,fun j=> (vm j).trans (qm j),qr.trans vr,vi⟩
  exact main _ p pn rfl

#print axioms negative_coordinate
#print axioms reduce_step
#print axioms score_compress
end
end MathProofs.FiniteMomentCompression
