import MathProofs.CorrelationGapBlockMixture
import MathProofs.CorrelationGapBlockPadding
namespace MathProofs.CorrelationGapBlock
open Finset hiding expect
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 1500000

theorem orbit_feature_same {m l:ℕ}(S:Bundle (Ground m l))(j k:Fin m→Fin l):
    expect (orbitLaw S) (featureHit j)=expect (orbitLaw S) (featureHit k):=by
  let τ:Relabel m l:=fun i=>Equiv.swap (j i) (k i)
  have H:=orbit_invariant_expect S τ (featureHit j)
  have F:(fun T=>featureHit j (relabel T τ))=featureHit k:=by
    funext T
    simp [featureHit,relabel,τ]
  rw [F] at H
  exact H.symm

theorem orbit_feature {m l:ℕ}(hl:0<l)(S:Bundle (Ground m l))(j:Fin m→Fin l):
    expect (orbitLaw S) (featureHit j)=coverage S:=by
  have H:=orbit_coverage S
  rw [show coverage (m:=m) (l:=l)=(fun T=>(∑ k:Fin m→Fin l,featureHit k T)/(l:ℝ)^m) by
      funext T;exact coverage_eq_feature_average hl T] at H
  simp_rw [div_eq_mul_inv,mul_comm _ ((l:ℝ)^m)⁻¹] at H
  rw [expect_fn_scale,expect_fn_sum] at H
  simp_rw [fun k:Fin m→Fin l=>orbit_feature_same S k j] at H
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at H
  have L:0<(l:ℝ):=by exact_mod_cast hl
  have P:(l:ℝ)^m≠0:=pow_ne_zero _ L.ne'
  field_simp [P] at H
  rw [coverage_eq_feature_average hl]
  exact (eq_div_iff P).2 H

variable {R:Type*}[Fintype R]

theorem mixture_feature {m l:ℕ}(hl:0<l)(w:R→ℝ)(seed:R→Bundle (Ground m l))
    (j:Fin m→Fin l):
    expect (orbitMixture w seed) (featureHit j)=expect (orbitMixture w seed) coverage:=by
  rw [mixture_expect,mixture_coverage]
  simp_rw [orbit_feature hl]

def restrictBlock (m l L:ℕ)(h:l≤L):Ground m l↪Ground m L where
  toFun a:=(a.1,Fin.castLE h a.2)
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ H
    have I:i=j:=congrArg Prod.fst H
    have J:Fin.castLE h a=Fin.castLE h b:=congrArg Prod.snd H
    have V:a.val=b.val:=congrArg (fun x:Fin L=>x.val) J
    exact Prod.ext I (Fin.ext V)

theorem restrictBlock_feature {m l L:ℕ}(h:l≤L)(j:Fin m→Fin l)(T:Bundle (Ground m L)):
    featureHit j (restrictBundle (restrictBlock m l L h) T)=
      featureHit (fun i=>Fin.castLE h (j i)) T:=by
  rfl

theorem mixture_restriction_coverage {m l L:ℕ}(hl:0<l)(h:l≤L)
    (w:R→ℝ)(seed:R→Bundle (Ground m L)):
    expect (pullLaw (restrictBlock m l L h) (orbitMixture w seed)) coverage=
      expect (orbitMixture w seed) coverage:=by
  let q:=orbitMixture w seed
  rw [expect_pullLaw]
  simp_rw [coverage_eq_feature_average hl,restrictBlock_feature h,
    div_eq_mul_inv,mul_comm _ ((l:ℝ)^m)⁻¹]
  rw [expect_fn_scale,expect_fn_sum]
  change ((l:ℝ)^m)⁻¹*(∑j:Fin m→Fin l,expect q (featureHit (fun i=>Fin.castLE h (j i))))=expect q coverage
  simp_rw [show ∀j:Fin m→Fin l,expect q (featureHit (fun i=>Fin.castLE h (j i)))=
      expect q coverage from fun j=>mixture_feature (by omega) w seed _]
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  have Lp:0<(l:ℝ):=by exact_mod_cast hl
  field_simp [pow_ne_zero _ Lp.ne']

#print axioms orbit_feature
#print axioms mixture_restriction_coverage
end
end MathProofs.CorrelationGapBlock
