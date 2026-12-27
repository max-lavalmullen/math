import MathProofs.CorrelationGapBlockPrivateSimplexDiameter03
import MathProofs.CorrelationGapBlockAffineDiameterContact
import MathProofs.CorrelationGapBlockRationalScore
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex03.Rectangle
open Finset MathProofs.DiametralMixtures
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def A:Finset (Fin 11):={5}
def B:Finset (Fin 11):={6,10}
def s:Fin 20→Bool:=![true,false,false,true,true,true,false,true,false,true,true,false,true,true,true,true,true,true,true,true]
theorem strictQ:∀i j:Fin 11,¬((i∈A∧j∈B)∨(i∈B∧j∈A))→
    rationalTV (fun x=>a (ids i) x*(7/15:ℚ)+b (ids i) x) (fun x=>a (ids j) x*(7/15:ℚ)+b (ids j) x) < (15/4:ℚ)*(7/15:ℚ)+(-7/4:ℚ)∨
    rationalTV (fun x=>a (ids i) x*(2/3:ℚ)+b (ids i) x) (fun x=>a (ids j) x*(2/3:ℚ)+b (ids j) x) < (15/4:ℚ)*(2/3:ℚ)+(-7/4:ℚ):=by decide +kernel
theorem signedL:∀i∈A,∀j∈B,rationalScore s (fun x=>a (ids i) x*(7/15:ℚ)+b (ids i) x) (fun x=>a (ids j) x*(7/15:ℚ)+b (ids j) x)=(15/4:ℚ)*(7/15:ℚ)+(-7/4:ℚ):=by decide +kernel
theorem signedR:∀i∈A,∀j∈B,rationalScore s (fun x=>a (ids i) x*(2/3:ℚ)+b (ids i) x) (fun x=>a (ids j) x*(2/3:ℚ)+b (ids j) x)=(15/4:ℚ)*(2/3:ℚ)+(-7/4:ℚ):=by decide +kernel
theorem signed (g:ℝ)(gl:((7/15:ℚ):ℝ)<g)(gh:g < ((2/3:ℚ):ℝ)) (i:Fin 11)(hi:i∈A)(j:Fin 11)(hj:j∈B):
    score s (lawAffine (a (ids i)) (b (ids i)) g) (lawAffine (a (ids j)) (b (ids j)) g)=((15/4:ℚ):ℝ)*g+((-7/4:ℚ):ℝ):=by
  have X:score s (lawAffine (a (ids i)) (b (ids i)) ((7/15:ℚ):ℝ)) (lawAffine (a (ids j)) (b (ids j)) ((7/15:ℚ):ℝ))=((15/4:ℚ):ℝ)*((7/15:ℚ):ℝ)+((-7/4:ℚ):ℝ):=by
    have E:((rationalScore s (fun x=>a (ids i) x*(7/15:ℚ)+b (ids i) x) (fun x=>a (ids j) x*(7/15:ℚ)+b (ids j) x):ℚ):ℝ)=(((15/4:ℚ)*(7/15:ℚ)+(-7/4:ℚ):ℚ):ℝ):=by exact_mod_cast signedL i hi j hj
    rw [rational_score_cast] at E
    unfold lawAffine MathProofs.DiametralMixtures.affineLaw; simpa using E
  have Y:score s (lawAffine (a (ids i)) (b (ids i)) ((2/3:ℚ):ℝ)) (lawAffine (a (ids j)) (b (ids j)) ((2/3:ℚ):ℝ))=((15/4:ℚ):ℝ)*((2/3:ℚ):ℝ)+((-7/4:ℚ):ℝ):=by
    have E:((rationalScore s (fun x=>a (ids i) x*(2/3:ℚ)+b (ids i) x) (fun x=>a (ids j) x*(2/3:ℚ)+b (ids j) x):ℚ):ℝ)=(((15/4:ℚ)*(2/3:ℚ)+(-7/4:ℚ):ℚ):ℝ):=by exact_mod_cast signedR i hi j hj
    rw [rational_score_cast] at E
    unfold lawAffine MathProofs.DiametralMixtures.affineLaw; simpa using E
  simp only [lawAffine,affine_score] at X Y ⊢
  apply le_antisymm
  · exact affine_line_bound _ _ _ _ _ _ _ X.le Y.le gl.le gh.le
  · exact affine_line_bound _ _ _ _ _ _ _ X.ge Y.ge gl.le gh.le
theorem bound (g:ℝ)(gl:((7/15:ℚ):ℝ)<g)(gh:g < ((2/3:ℚ):ℝ))(i j:Fin 11):MathProofs.DiametralMixtures.tv (lawAffine (a (ids i)) (b (ids i)) g) (lawAffine (a (ids j)) (b (ids j)) g) ≤ ((15/4:ℚ):ℝ)*g+((-7/4:ℚ):ℝ):=by
  exact affine_tv_upper _ _ _ _ ((15/4:ℚ):ℝ) ((-7/4:ℚ):ℝ) ((7/15:ℚ):ℝ) ((2/3:ℚ):ℝ) g
    (rational_endpoint_bound _ _ _ _ (15/4:ℚ) (-7/4:ℚ) (7/15:ℚ) (Diameter.pairsL i j))
    (rational_endpoint_bound _ _ _ _ (15/4:ℚ) (-7/4:ℚ) (2/3:ℚ) (Diameter.pairsR i j)) gl.le gh.le
theorem edges (g:ℝ)(gl:((7/15:ℚ):ℝ)<g)(gh:g < ((2/3:ℚ):ℝ))(i j:Fin 11):
    MathProofs.DiametralMixtures.tv (lawAffine (a (ids i)) (b (ids i)) g) (lawAffine (a (ids j)) (b (ids j)) g)=((15/4:ℚ):ℝ)*g+((-7/4:ℚ):ℝ)↔(i∈A∧j∈B)∨(i∈B∧j∈A):=by
  constructor
  · intro E
    by_contra N
    have Z:=strictQ i j N
    obtain ⟨u,_,_,EL,ER⟩:=affine_tv_contact _ _ _ _ ((15/4:ℚ):ℝ) ((-7/4:ℚ):ℝ) ((7/15:ℚ):ℝ) ((2/3:ℚ):ℝ) g
      (rational_endpoint_bound _ _ _ _ (15/4:ℚ) (-7/4:ℚ) (7/15:ℚ) (Diameter.pairsL i j))
      (rational_endpoint_bound _ _ _ _ (15/4:ℚ) (-7/4:ℚ) (2/3:ℚ) (Diameter.pairsR i j)) gl gh E
    rcases Z with Z|Z
    · have X:((rationalTV (fun x=>a (ids i) x*(7/15:ℚ)+b (ids i) x) (fun x=>a (ids j) x*(7/15:ℚ)+b (ids j) x)):ℝ) < (((15/4:ℚ)*(7/15:ℚ)+(-7/4:ℚ):ℚ):ℝ):=by exact_mod_cast Z
      rw [rational_tv_cast] at X
      exact (ne_of_lt (show MathProofs.DiametralMixtures.tv (lawAffine (a (ids i)) (b (ids i)) ((7/15:ℚ):ℝ)) (lawAffine (a (ids j)) (b (ids j)) ((7/15:ℚ):ℝ)) < ((15/4:ℚ):ℝ)*((7/15:ℚ):ℝ)+((-7/4:ℚ):ℝ) from by unfold lawAffine MathProofs.DiametralMixtures.affineLaw; simpa using X)) EL
    · have X:((rationalTV (fun x=>a (ids i) x*(2/3:ℚ)+b (ids i) x) (fun x=>a (ids j) x*(2/3:ℚ)+b (ids j) x)):ℝ) < (((15/4:ℚ)*(2/3:ℚ)+(-7/4:ℚ):ℚ):ℝ):=by exact_mod_cast Z
      rw [rational_tv_cast] at X
      exact (ne_of_lt (show MathProofs.DiametralMixtures.tv (lawAffine (a (ids i)) (b (ids i)) ((2/3:ℚ):ℝ)) (lawAffine (a (ids j)) (b (ids j)) ((2/3:ℚ):ℝ)) < ((15/4:ℚ):ℝ)*((2/3:ℚ):ℝ)+((-7/4:ℚ):ℝ) from by unfold lawAffine MathProofs.DiametralMixtures.affineLaw; simpa using X)) ER
  · rintro (⟨ia,jb⟩|⟨ib,ja⟩)
    · exact le_antisymm (bound g gl gh i j) ((signed g gl gh i ia j jb) ▸ score_bound _ _ _)
    · have S:=signed g gl gh j ja i ib
      have T:=score_bound (fun x=> !(s x)) (lawAffine (a (ids i)) (b (ids i)) g) (lawAffine (a (ids j)) (b (ids j)) g)
      rw [score_flip,S] at T
      exact le_antisymm (bound g gl gh i j) T
theorem classify (g:ℝ)(gl:((7/15:ℚ):ℝ)<g)(gh:g < ((2/3:ℚ):ℝ))(a0 b0:Fin 11→ℝ)(an:∀i,0 ≤ a0 i)(bn:∀i,0 ≤ b0 i)(asum:∑i,a0 i=1)(bsum:∑i,b0 i=1):
    MathProofs.DiametralMixtures.tv (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) g) a0) (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) g) b0)=((15/4:ℚ):ℝ)*g+((-7/4:ℚ):ℝ)↔
    ((∀i,0 < a0 i→i∈A)∧(∀j,0 < b0 j→j∈B))∨((∀i,0 < a0 i→i∈B)∧(∀j,0 < b0 j→j∈A)):=by
  exact single_rectangle_mixture_iff _ a0 b0 an bn asum bsum _ A B (by decide +kernel) (bound g gl gh) (edges g gl gh) s (signed g gl gh)
#print axioms classify
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex03.Rectangle
