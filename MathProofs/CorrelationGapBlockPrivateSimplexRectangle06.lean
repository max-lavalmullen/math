import MathProofs.CorrelationGapBlockPrivateSimplexDiameter06
import MathProofs.CorrelationGapBlockAffineDiameterContact
import MathProofs.CorrelationGapBlockRationalScore
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex06.Rectangle
open Finset MathProofs.DiametralMixtures
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def A:Finset (Fin 11):={1}
def B:Finset (Fin 11):={2}
def s:Fin 20→Bool:=![true,false,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]
theorem strictQ:∀i j:Fin 11,¬((i∈A∧j∈B)∨(i∈B∧j∈A))→
    rationalTV (fun x=>a (ids i) x*(23/21:ℚ)+b (ids i) x) (fun x=>a (ids j) x*(23/21:ℚ)+b (ids j) x) < (-293/108:ℚ)*(23/21:ℚ)+(1021/324:ℚ)∨
    rationalTV (fun x=>a (ids i) x*(23/21:ℚ)+b (ids i) x) (fun x=>a (ids j) x*(23/21:ℚ)+b (ids j) x) < (-293/108:ℚ)*(23/21:ℚ)+(1021/324:ℚ):=by decide +kernel
theorem signedL:∀i∈A,∀j∈B,rationalScore s (fun x=>a (ids i) x*(23/21:ℚ)+b (ids i) x) (fun x=>a (ids j) x*(23/21:ℚ)+b (ids j) x)=(-293/108:ℚ)*(23/21:ℚ)+(1021/324:ℚ):=by decide +kernel
theorem signedR:∀i∈A,∀j∈B,rationalScore s (fun x=>a (ids i) x*(23/21:ℚ)+b (ids i) x) (fun x=>a (ids j) x*(23/21:ℚ)+b (ids j) x)=(-293/108:ℚ)*(23/21:ℚ)+(1021/324:ℚ):=by decide +kernel
theorem signed  (i:Fin 11)(hi:i∈A)(j:Fin 11)(hj:j∈B):
    score s (lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) (lawAffine (a (ids j)) (b (ids j)) ((23/21:ℚ):ℝ))=((-293/108:ℚ):ℝ)*((23/21:ℚ):ℝ)+((1021/324:ℚ):ℝ):=by
  have E:((rationalScore s (fun x=>a (ids i) x*(23/21:ℚ)+b (ids i) x) (fun x=>a (ids j) x*(23/21:ℚ)+b (ids j) x):ℚ):ℝ)=(((-293/108:ℚ)*(23/21:ℚ)+(1021/324:ℚ):ℚ):ℝ):=by exact_mod_cast signedL i hi j hj
  rw [rational_score_cast] at E
  unfold lawAffine MathProofs.DiametralMixtures.affineLaw; simpa using E
theorem bound (i j:Fin 11):MathProofs.DiametralMixtures.tv (lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) (lawAffine (a (ids j)) (b (ids j)) ((23/21:ℚ):ℝ)) ≤ ((-293/108:ℚ):ℝ)*((23/21:ℚ):ℝ)+((1021/324:ℚ):ℝ):=by
  exact affine_tv_upper _ _ _ _ ((-293/108:ℚ):ℝ) ((1021/324:ℚ):ℝ) ((23/21:ℚ):ℝ) ((23/21:ℚ):ℝ) ((23/21:ℚ):ℝ)
    (rational_endpoint_bound _ _ _ _ (-293/108:ℚ) (1021/324:ℚ) (23/21:ℚ) (Diameter.pairsL i j))
    (rational_endpoint_bound _ _ _ _ (-293/108:ℚ) (1021/324:ℚ) (23/21:ℚ) (Diameter.pairsR i j)) (by norm_num:((23/21:ℚ):ℝ) ≤ ((23/21:ℚ):ℝ)) (by norm_num:((23/21:ℚ):ℝ) ≤ ((23/21:ℚ):ℝ))
theorem edges (i j:Fin 11):
    MathProofs.DiametralMixtures.tv (lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) (lawAffine (a (ids j)) (b (ids j)) ((23/21:ℚ):ℝ))=((-293/108:ℚ):ℝ)*((23/21:ℚ):ℝ)+((1021/324:ℚ):ℝ)↔(i∈A∧j∈B)∨(i∈B∧j∈A):=by
  constructor
  · intro E
    by_contra N
    have Z:=(strictQ i j N).elim id id
    have H:=show ((rationalTV (fun x=>a (ids i) x*(23/21:ℚ)+b (ids i) x) (fun x=>a (ids j) x*(23/21:ℚ)+b (ids j) x)):ℝ) < (((-293/108:ℚ)*(23/21:ℚ)+(1021/324:ℚ):ℚ):ℝ) from by exact_mod_cast Z
    rw [rational_tv_cast] at H
    have F:=show MathProofs.DiametralMixtures.tv (lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) (lawAffine (a (ids j)) (b (ids j)) ((23/21:ℚ):ℝ)) < ((-293/108:ℚ):ℝ)*((23/21:ℚ):ℝ)+((1021/324:ℚ):ℝ) from by unfold lawAffine MathProofs.DiametralMixtures.affineLaw; simpa using H
    exact (ne_of_lt F) E
  · rintro (⟨ia,jb⟩|⟨ib,ja⟩)
    · exact le_antisymm (bound i j) ((signed i ia j jb) ▸ score_bound _ _ _)
    · have S:=signed j ja i ib
      have T:=score_bound (fun x=> !(s x)) (lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) (lawAffine (a (ids j)) (b (ids j)) ((23/21:ℚ):ℝ))
      rw [score_flip,S] at T
      exact le_antisymm (bound i j) T
theorem classify (a0 b0:Fin 11→ℝ)(an:∀i,0 ≤ a0 i)(bn:∀i,0 ≤ b0 i)(asum:∑i,a0 i=1)(bsum:∑i,b0 i=1):
    MathProofs.DiametralMixtures.tv (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) a0) (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) b0)=((-293/108:ℚ):ℝ)*((23/21:ℚ):ℝ)+((1021/324:ℚ):ℝ)↔
    ((∀i,0 < a0 i→i∈A)∧(∀j,0 < b0 j→j∈B))∨((∀i,0 < a0 i→i∈B)∧(∀j,0 < b0 j→j∈A)):=by
  exact single_rectangle_mixture_iff _ a0 b0 an bn asum bsum _ A B (by decide +kernel) bound edges s signed
#print axioms classify
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex06.Rectangle
