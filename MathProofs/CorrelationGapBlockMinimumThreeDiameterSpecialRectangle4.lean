import MathProofs.CorrelationGapBlockDiametralSingleRectangle
import MathProofs.CorrelationGapBlockRationalScore
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.SpecialRectangle4
open Finset MathProofs.DiametralMixtures
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def V:Fin 11→Fin 20→ℚ:=![![(0:ℚ),(5/21:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(3/7:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(2/7:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1/21:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(3/8:ℚ),(0:ℚ),(0:ℚ),(1/24:ℚ),(0:ℚ),(0:ℚ),(5/16:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1/48:ℚ),(0:ℚ)],![(0:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(11/28:ℚ),(0:ℚ),(0:ℚ),(1/28:ℚ),(0:ℚ),(0:ℚ),(2/7:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1/28:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(5/12:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(1/12:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(3/7:ℚ),(0:ℚ),(0:ℚ),(1/28:ℚ),(0:ℚ),(0:ℚ),(3/14:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1/14:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(1/4:ℚ),(1/6:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1/12:ℚ),(0:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(20/79:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(28/79:ℚ),(0:ℚ),(0:ℚ),(4/79:ℚ),(0:ℚ),(0:ℚ),(26/79:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1/79:ℚ)],![(0:ℚ),(2/7:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(2/7:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(2/7:ℚ),(1/7:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(5/16:ℚ),(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ),(0:ℚ),(0:ℚ),(1/16:ℚ),(0:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)],![(0:ℚ),(1/3:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1/6:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]]
def A:Finset (Fin 11):={5}
def B:Finset (Fin 11):={6,10}
def s:Fin 20→Bool:=![true,false,false,true,true,true,false,true,false,true,true,false,true,true,true,true,true,true,true,true]
def P(i:Fin 11)(x:Fin 20):ℝ:=(V i x:ℝ)
theorem upperQ:∀i j:Fin 11,rationalTV (V i) (V j) ≤ (3/4:ℚ):=by decide +kernel
theorem edgesQ:∀i j:Fin 11,rationalTV (V i) (V j)=(3/4:ℚ)↔(i∈A∧j∈B)∨(i∈B∧j∈A):=by decide +kernel
theorem signedQ:∀i∈A,∀j∈B,rationalScore s (V i) (V j)=(3/4:ℚ):=by decide +kernel
theorem upper:∀i j,MathProofs.DiametralMixtures.tv (P i) (P j) ≤ ((3/4:ℚ):ℝ):=by
  intro i j
  unfold P
  rw [←rational_tv_cast]
  exact_mod_cast upperQ i j
theorem edges:∀i j,MathProofs.DiametralMixtures.tv (P i) (P j)=((3/4:ℚ):ℝ)↔(i∈A∧j∈B)∨(i∈B∧j∈A):=by
  intro i j
  unfold P
  rw [←rational_tv_cast]
  constructor
  · intro H;apply (edgesQ i j).mp;exact_mod_cast H
  · intro H;exact_mod_cast (edgesQ i j).mpr H
theorem signed:∀i∈A,∀j∈B,score s (P i) (P j)=((3/4:ℚ):ℝ):=by
  intro i hi j hj
  unfold P
  rw [←rational_score_cast]
  exact_mod_cast signedQ i hi j hj
theorem classify (a b:Fin 11→ℝ)(an:∀i,0 ≤ a i)(bn:∀i,0 ≤ b i)(asum:∑i,a i=1)(bsum:∑i,b i=1):
    MathProofs.DiametralMixtures.tv (MathProofs.DiametralMixtures.mix P a) (MathProofs.DiametralMixtures.mix P b)=((3/4:ℚ):ℝ) ↔
    ((∀i,0 < a i→i∈A)∧(∀j,0 < b j→j∈B))∨((∀i,0 < a i→i∈B)∧(∀j,0 < b j→j∈A)):=by
  exact single_rectangle_mixture_iff P a b an bn asum bsum ((3/4:ℚ):ℝ) A B (by decide +kernel) upper edges s signed
#print axioms classify
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.SpecialRectangle4
