import MathProofs.CorrelationGapBlockMinimumThreeDiameterGrid
import MathProofs.CorrelationGapBlockAffineTarget
import MathProofs.CorrelationGapBlockRationalScore
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid
open Finset
open MathProofs.FiniteMomentCompression MathProofs.DiametralMixtures
noncomputable section
set_option maxHeartbeats 600000

def lawAffine (a b:Fin 20→ℚ)(g:ℝ):Fin 20→ℝ:=affineLaw (fun i=>(a i:ℝ)) (fun i=>(b i:ℝ)) g

theorem affine_moments (a b:Fin 20→ℚ)(g:ℝ)
    (A:∀j,∑i,a i*feature i j=slopeTarget j)
    (B:∀j,∑i,b i*feature i j=interceptTarget j):
    ∀j,∑i,lawAffine a b g i*feat i j=target g j:=by
  intro j
  have E:(∑i,(a i:ℝ)*feat i j)=(slopeTarget j:ℝ):=by unfold feat;exact_mod_cast A j
  have F:(∑i,(b i:ℝ)*feat i j)=(interceptTarget j:ℝ):=by unfold feat;exact_mod_cast B j
  unfold lawAffine affineLaw
  simp_rw [add_mul,show ∀i,((a i:ℝ)*g)*feat i j=((a i:ℝ)*feat i j)*g by intro i;ring,
    sum_add_distrib,←sum_mul,E,F]
  fin_cases j <;> norm_num [slopeTarget,interceptTarget,target] <;> ring

theorem affine_nonnegative (a b:Fin 20→ℚ)(l h:ℚ)(g:ℝ)
    (L:∀i,0≤a i*l+b i)(H:∀i,0≤a i*h+b i)(gl:(l:ℝ)≤g)(gh:g≤(h:ℝ)):
    ∀i,0≤lawAffine a b g i:=by
  intro i
  have Z:0≤(a i:ℝ)*(l:ℝ)+(b i:ℝ):=by exact_mod_cast L i
  have W:0≤(a i:ℝ)*(h:ℝ)+(b i:ℝ):=by exact_mod_cast H i
  have Q:=affine_line_bound 0 0 (a i:ℝ) (b i:ℝ) (l:ℝ) (h:ℝ) g
    (by simpa using Z) (by simpa using W) gl gh
  simpa [lawAffine,affineLaw] using Q

theorem affine_supported (a b:Fin 20→ℚ)(g:ℝ)(S:Finset (Fin 20))
    (O:∀i,i∉S→a i=0∧b i=0):posSupport (lawAffine a b g) ⊆ S:=by
  intro i H
  by_contra NOT
  obtain ⟨A,B⟩:=O i NOT
  rw [mem_posSupport] at H
  simp [lawAffine,affineLaw,A,B] at H

theorem signed_pair_exact (a b c d:Fin 20→ℚ)(s:Fin 20→Bool)(m k l h:ℚ)(g:ℝ)
    (L:rationalTV (fun x=>a x*l+b x) (fun x=>c x*l+d x) ≤ m *l+k)
    (H:rationalTV (fun x=>a x*h+b x) (fun x=>c x*h+d x) ≤ m *h+k)
    (SL:rationalScore s (fun x=>a x*l+b x) (fun x=>c x*l+d x)=m*l+k)
    (SH:rationalScore s (fun x=>a x*h+b x) (fun x=>c x*h+d x)=m*h+k)
    (gl:(l:ℝ)≤g)(gh:g≤(h:ℝ)):
    MathProofs.DiametralMixtures.tv (lawAffine a b g) (lawAffine c d g)=(m:ℝ)*g+(k:ℝ):=by
  apply affine_tv_exact _ _ _ _ s _ _ (l:ℝ) (h:ℝ) g
    (rational_endpoint_bound _ _ _ _ m k l L)
    (rational_endpoint_bound _ _ _ _ m k h H) _ _ gl gh
  · have E:((rationalScore s (fun x=>a x*l+b x) (fun x=>c x*l+d x):ℚ):ℝ)=((m*l+k:ℚ):ℝ):=by exact_mod_cast SL
    rw [rational_score_cast] at E
    simpa [affineLaw] using E
  · have E:((rationalScore s (fun x=>a x*h+b x) (fun x=>c x*h+d x):ℚ):ℝ)=((m*h+k:ℚ):ℝ):=by exact_mod_cast SH
    rw [rational_score_cast] at E
    simpa [affineLaw] using E

#print axioms affine_moments
#print axioms affine_nonnegative
#print axioms affine_supported
#print axioms signed_pair_exact
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid
