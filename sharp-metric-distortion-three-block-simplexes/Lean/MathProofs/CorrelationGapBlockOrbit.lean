import MathProofs.CorrelationGapBlockMoments
import Mathlib.GroupTheory.Perm.Finite
namespace MathProofs.CorrelationGapBlock
open Finset hiding expect
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 1500000

abbrev Relabel (m l:ℕ):=Fin m→Equiv.Perm (Fin l)
def relabel {m l:ℕ}(S:Bundle (Ground m l))(σ:Relabel m l):Bundle (Ground m l):=
  fun a=>S (a.1,σ a.1 a.2)

def orbitLaw {m l:ℕ}(S:Bundle (Ground m l)):Law (Ground m l):=
  fun T=>∑ σ:Relabel m l,(1/(Fintype.card (Relabel m l):ℝ))*dirac (relabel S σ) T

theorem orbit_expect {m l:ℕ}(S:Bundle (Ground m l))(f:Bundle (Ground m l)→ℝ):
    expect (orbitLaw S) f=(1/(Fintype.card (Relabel m l):ℝ))*
        ∑ σ:Relabel m l,f (relabel S σ):=by
  unfold expect orbitLaw
  simp_rw [sum_mul]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro σ _
  rw [←expect_dirac (relabel S σ) f]
  unfold expect
  rw [mul_sum]
  apply sum_congr rfl
  intro T _
  ring

theorem orbit_nonneg {m l:ℕ}(S T:Bundle (Ground m l)):0≤orbitLaw S T:=by
  unfold orbitLaw
  exact sum_nonneg (fun σ _=>mul_nonneg (by positivity) (dirac_nonneg _ _))

theorem orbit_mass {m l:ℕ}(S:Bundle (Ground m l)):∑ T,orbitLaw S T=1:=by
  have P:0<(Fintype.card (Relabel m l):ℝ):=by
    letI : Nonempty (Relabel m l):=⟨fun _=>Equiv.refl _⟩
    exact_mod_cast Fintype.card_pos
  rw [←expect_const_one,orbit_expect]
  simp

def precompose {m l:ℕ}(τ:Relabel m l):Relabel m l≃Relabel m l where
  toFun σ:=fun i=>(τ i).trans (σ i)
  invFun σ:=fun i=>(τ i).symm.trans (σ i)
  left_inv σ:=by funext i;ext a;simp
  right_inv σ:=by funext i;ext a;simp

theorem orbit_invariant_expect {m l:ℕ}(S:Bundle (Ground m l))(τ:Relabel m l)
    (f:Bundle (Ground m l)→ℝ):
    expect (orbitLaw S) (fun T=>f (relabel T τ))=expect (orbitLaw S) f:=by
  rw [orbit_expect,orbit_expect]
  congr 1
  apply Fintype.sum_equiv (precompose τ)
  intro σ
  rfl

theorem occupancy_relabel {m l:ℕ}(S:Bundle (Ground m l))(σ:Relabel m l)(i:Fin m):
    occupancy (relabel S σ) i=occupancy S i:=by
  unfold occupancy relabel
  congr 1
  exact Fintype.sum_equiv (σ i) _ _ (fun j=>rfl)

theorem coverage_relabel {m l:ℕ}(S:Bundle (Ground m l))(σ:Relabel m l):
    coverage (relabel S σ)=coverage S:=by
  unfold coverage
  simp_rw [occupancy_relabel]

theorem orbit_expect_const {m l:ℕ}(S:Bundle (Ground m l))
    (f:Bundle (Ground m l)→ℝ)(h:∀σ:Relabel m l,f (relabel S σ)=f S):
    expect (orbitLaw S) f=f S:=by
  rw [orbit_expect]
  simp_rw [h]
  rw [sum_const,nsmul_eq_mul,card_univ]
  have P:0<(Fintype.card (Relabel m l):ℝ):=by
    letI : Nonempty (Relabel m l):=⟨fun _=>Equiv.refl _⟩
    exact_mod_cast Fintype.card_pos
  field_simp [P.ne']

theorem orbit_coverage {m l:ℕ}(S:Bundle (Ground m l)):
    expect (orbitLaw S) coverage=coverage S:=
  orbit_expect_const S coverage (coverage_relabel S)

theorem orbit_marginal_same {m l:ℕ}(S:Bundle (Ground m l))(i:Fin m)(a b:Fin l):
    marginal (orbitLaw S) (i,a)=marginal (orbitLaw S) (i,b):=by
  let τ:Relabel m l:=fun _=>Equiv.swap a b
  have H:=orbit_invariant_expect S τ (fun T=>bit (T (i,a)))
  simpa [marginal,relabel,τ] using H.symm

theorem orbit_marginal {m l:ℕ}(hl:0<l)(S:Bundle (Ground m l))(i:Fin m)(a:Fin l):
    marginal (orbitLaw S) (i,a)=occupancy S i:=by
  have H:=orbit_expect_const S (fun T=>occupancy T i) (fun σ=>occupancy_relabel S σ i)
  have E:expect (orbitLaw S) (fun T=>occupancy T i)=marginal (orbitLaw S) (i,a):=by
    unfold occupancy
    simp_rw [div_eq_mul_inv,mul_comm _ (l:ℝ)⁻¹]
    rw [expect_fn_scale,expect_fn_sum]
    change (l:ℝ)⁻¹*(∑ j:Fin l,marginal (orbitLaw S) (i,j))=_
    simp_rw [fun j:Fin l=>orbit_marginal_same S i j a]
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    have L:0<(l:ℝ):=by exact_mod_cast hl
    field_simp [L.ne']
  linarith only [H,E]

#print axioms orbit_invariant_expect
#print axioms orbit_marginal
#print axioms orbit_coverage
end
end MathProofs.CorrelationGapBlock
