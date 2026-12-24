import MathProofs.OrderValueStrongAverage.CountCut
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section

structure CutData (m:ℕ) where
  cut : Fin m
  threshold : List ℕ
  height : ℕ
  width : ℕ
  entries : List ℚ
  xleft : ℚ
  xright : ℚ
  ys : List ℚ

def leftBlock {m:ℕ}(d:CutData m):Finset (Fin m):=Iio d.cut
def rightBlock {m:ℕ}(d:CutData m):Finset (Fin m):=Ici d.cut
def chooseX {m:ℕ}(d:CutData m)(a b:ℕ):Bool:=decide (d.threshold.getD a 0≤b)
def beta {m:ℕ}(d:CutData m)(a b:ℕ):ℚ:=
  if a<d.height ∧ b<d.width then d.entries.getD (a*d.width+b) 0 else 0
def dataX {m:ℕ}(d:CutData m)(i:Fin m):ℚ:=if i<d.cut then d.xleft else d.xright
def dataY {m:ℕ}(d:CutData m)(i:Fin m):ℚ:=d.ys.getD i.val 0

def xLeftCheck (u v:ℕ)(choice:ℕ→ℕ→Bool):ℚ:=
  ∑ a∈range (u+1),∑ b∈range (v+1),wx u v choice a b*((a:ℚ)/u)/((a:ℚ)+b)
def xRightCheck (u v:ℕ)(choice:ℕ→ℕ→Bool):ℚ:=
  ∑ a∈range (u+1),∑ b∈range (v+1),wx u v choice a b*((b:ℚ)/v)/((a:ℚ)+b)

def yFastCheck {m:ℕ}(d:CutData m)(i:Fin m):ℚ:=
  ∑ a∈range (d.cut.val+1),∑ b∈range (m-d.cut.val+1),
     if beta d a b=0 then 0 else beta d a b*blockMaxCoeff (leftBlock d) (rightBlock d) a b i

theorem block_card_left {m:ℕ}(d:CutData m):(leftBlock d).card=d.cut.val:=Fin.card_Iio _
theorem block_card_right {m:ℕ}(d:CutData m):(rightBlock d).card=m-d.cut.val:=Fin.card_Ici _

theorem dataX_correct {m:ℕ}(d:CutData m)
    (hx1:d.xleft=xLeftCheck d.cut.val (m-d.cut.val) (chooseX d))
    (hx2:d.xright=xRightCheck d.cut.val (m-d.cut.val) (chooseX d))
    (i:Fin m):dataX d i=xCutCoeff (leftBlock d) (rightBlock d) (chooseX d) i:=by
  by_cases h:i<d.cut
  · rw [show dataX d i=d.xleft by simp [dataX,h],hx1]
    simp [xCutCoeff,xCellCoeff,leftBlock,rightBlock,Fin.card_Iio,Fin.card_Ici,h,not_le_of_gt h,xLeftCheck]
  · rw [show dataX d i=d.xright by simp [dataX,h],hx2]
    simp [xCutCoeff,xCellCoeff,leftBlock,rightBlock,Fin.card_Iio,Fin.card_Ici,h,le_of_not_gt h,xRightCheck]

theorem yFast_correct {m:ℕ}(d:CutData m)(i:Fin m):
    yFastCheck d i=yCutCoeff (leftBlock d) (rightBlock d) (beta d) i:=by
  simp only [yFastCheck,yCutCoeff,block_card_left,block_card_right]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  by_cases z:beta d a b=0 <;> simp [z]

def checkedFlow {m:ℕ}(d:CutData m):Prop:=
  ∀ a:Fin (d.cut.val+1),∀ b:Fin (m-d.cut.val+1), 0<a.val+b.val →
    beta d a.val b.val=wy d.cut.val (m-d.cut.val) (chooseX d) a.val b.val+
      incomingAQ d.cut.val (beta d) a.val b.val+incomingBQ (m-d.cut.val) (beta d) a.val b.val

def validCut {m:ℕ}(d:CutData m):Prop:=
  0<d.cut.val ∧ checkedFlow d ∧
  d.xleft=xLeftCheck d.cut.val (m-d.cut.val) (chooseX d) ∧
  d.xright=xRightCheck d.cut.val (m-d.cut.val) (chooseX d) ∧
  ∀ i:Fin m,dataY d i=yFastCheck d i

theorem validCut_bound {m:ℕ}{F:ℝ→ℝ}{c:Fin m→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (act:∀ i:Fin m,B≤F (c i))(sort:Antitone c)
    (d:CutData m)(valid:validCut d):
    (∑ r∈range m,subsetAvg univ (r+1) (subsetG M))≤
      (∑ i:Fin m,(dataX d i:ℝ)*deficit F B (c i))+
      (∑ i:Fin m,(dataY d i:ℝ)*surplus F B (c i)):=by
  obtain ⟨cp,hflow,hxL,hxR,hy⟩:=valid
  have dj:Disjoint (leftBlock d) (rightBlock d):=by
    apply disjoint_left.mpr
    intro i hi hj
    exact (not_le_of_gt (mem_Iio.mp hi)) (mem_Ici.mp hj)
  have cover:leftBlock d∪rightBlock d=univ:=by
    ext i
    simp [leftBlock,rightBlock,lt_or_ge i d.cut]
  have ane:(leftBlock d).Nonempty:=card_pos.mp (by simpa only [block_card_left] using cp)
  have cne:(rightBlock d).Nonempty:=card_pos.mp (by rw [block_card_right];exact Nat.sub_pos_of_lt d.cut.isLt)
  have order:∀ i∈leftBlock d,∀ j∈rightBlock d,j≥i:=fun i hi j hj=>(mem_Iio.mp hi).le.trans (mem_Ici.mp hj)
  have flow:∀ a≤(leftBlock d).card,∀ b≤(rightBlock d).card,0<a+b →
      beta d a b=wy (leftBlock d).card (rightBlock d).card (chooseX d) a b+
        incomingAQ (leftBlock d).card (beta d) a b+incomingBQ (rightBlock d).card (beta d) a b:=by
    simp only [block_card_left,block_card_right]
    intro a ha b hb hp
    exact hflow ⟨a,by omega⟩ ⟨b,by omega⟩ hp
  have H:=count_cut_bound M hF muB act sort (leftBlock d) (rightBlock d) dj cover ane cne order (chooseX d) (beta d) flow
  simp only [dataX_correct d hxL hxR,hy,yFast_correct] 
  exact H

#print axioms validCut_bound
end
end StrongAverage
end HeterogeneousSure
end OrderValue
