import MathProofs.CorrelationGapBlockAllCellFloorData
import MathProofs.CorrelationGapBlockMinimumThreeDiameterProfileData
import MathProofs.CorrelationGapBlockMinimumThreeGlobalGroup0
import MathProofs.CorrelationGapBlockMinimumThreeGlobalGroup1
import MathProofs.CorrelationGapBlockMinimumThreeGlobalGroup2
import MathProofs.CorrelationGapBlockMinimumThreeGlobalGroup3
import MathProofs.CorrelationGapBlockMinimumThreeGlobalGroup4
import MathProofs.CorrelationGapBlockMinimumThreeGlobalGroup5
import MathProofs.CorrelationGapBlockMinimumThreeGlobalGroup6
import MathProofs.CorrelationGapBlockMinimumThreeGlobalGroup7
import MathProofs.CorrelationGapBlockMinimumThreeGlobalGroup8
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.AllCells
open Finset MathProofs.FiniteMomentCompression MathProofs.DiametralMixtures
open MathProofs.CorrelationGapBlock MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 0

def cellS:Fin 9 → Finset (Fin 20):=![{0,4,5,7,9,10},{0,1,2,3,5,6,8,9,10,11,12,13,14,15,16,17,18,19},{0,1,4,5,7,8,9,10},{1,2,3,5,6,8,10,11,12,13,14,15,16,17,18,19},{1,5,8,10,11},{1,2,3,5,6,8,11,12,13,14,15,16,17,18,19},{1,2,10,11,19},{2,3,10,11,19},{1,2,3,5,6,8,10,11,12,13,14,15,16,17,18,19}]
def cellLo:Fin 9 → ℚ:=![(0:ℚ),(1/9:ℚ),(1/8:ℚ),(1/6:ℚ),(4/15:ℚ),(7/15:ℚ),(202/177:ℚ),(38/27:ℚ),(37/26:ℚ)]
def cellHi:Fin 9 → ℚ:=![(1/9:ℚ),(1/8:ℚ),(1/6:ℚ),(4/15:ℚ),(7/15:ℚ),(202/177:ℚ),(38/27:ℚ),(37/26:ℚ),(32/21:ℚ)]
def sharp(g:ℝ)(p:SortedGrid 3 → ℝ):Prop:=(∀x,0 ≤ p x) ∧ GridMoments p ∧ (∑x,p x*gridProd x)=1/3+g ∧
  ∀v:ℝ,0 ≤ v → v ≤ 1/6 → DiameterProfile.H g ≤ tvDistance p (massN pt (weight v))
theorem cert_support(k:Fin 16):(cert k).S=cellS (segment k):=by revert k;decide +kernel
theorem cert_bounds(k:Fin 16):cellLo (segment k) ≤ (cert k).lo ∧ (cert k).hi ≤ cellHi (segment k):=by revert k;decide +kernel
theorem face0(k:Fin 9)(K:k=0): (cellS k).image fullTypes=R0.S 0:=by subst k;decide +kernel
theorem support0(g:ℝ)(gl:((0:ℚ):ℝ)<g)(gh:g<((1/9:ℚ):ℝ))(p:SortedGrid 3 → ℝ)
    (pn:∀x,0 ≤ p x)(pm:GridMoments p)(pp:(∑x,p x*gridProd x)=1/3+g):
    sharp g p ↔ posSupport (weights p)⊆cellS 0:=by
  have L:((1/3:ℚ):ℝ)<(∑x,p x*gridProd x):=by rw [pp];push_cast at gl ⊢;linarith
  have H:(∑x,p x*gridProd x)<((4/9:ℚ):ℝ):=by rw [pp];push_cast at gh ⊢;linarith
  have E:=R0.unique_support p pn pm L H
  rw [←face0 0 rfl,DiameterGrid.support_iff p (cellS 0)] at E
  have gl':(0:ℝ)<g:=by push_cast at gl;exact gl
  have gh':g<(1/9:ℝ):=by push_cast at gh;exact gh
  have HH:=DiameterProfile.h0 g gl' gh'
  constructor
  · rintro ⟨_,_,_,P⟩
    apply E.mp
    intro v vl vh
    have Z:=P v vl vh
    rw [HH] at Z
    rw [pp]
    push_cast at Z ⊢
    linarith only [Z]
  · intro P
    refine ⟨pn,pm,pp,?_⟩
    intro v vl vh
    have Z:=(E.mpr P) v vl vh
    rw [pp] at Z
    rw [HH]
    push_cast at Z ⊢
    linarith only [Z]
theorem face1(k:Fin 9)(K:k=1): (cellS k).image fullTypes=R1.S 2:=by subst k;decide +kernel
theorem support1(g:ℝ)(gl:((1/9:ℚ):ℝ)<g)(gh:g<((1/8:ℚ):ℝ))(p:SortedGrid 3 → ℝ)
    (pn:∀x,0 ≤ p x)(pm:GridMoments p)(pp:(∑x,p x*gridProd x)=1/3+g):
    sharp g p ↔ posSupport (weights p)⊆cellS 1:=by
  have L:((4/9:ℚ):ℝ)<(∑x,p x*gridProd x):=by rw [pp];push_cast at gl ⊢;linarith
  have H:(∑x,p x*gridProd x)<((11/24:ℚ):ℝ):=by rw [pp];push_cast at gh ⊢;linarith
  have E:=R1.unique_support p pn pm L H
  rw [←face1 1 rfl,DiameterGrid.support_iff p (cellS 1)] at E
  have gl':(1/9:ℝ)<g:=by push_cast at gl;exact gl
  have gh':g<(1/8:ℝ):=by push_cast at gh;exact gh
  have HH:=DiameterProfile.h1 g gl' gh'
  constructor
  · rintro ⟨_,_,_,P⟩
    apply E.mp
    intro v vl vh
    have Z:=P v vl vh
    rw [HH] at Z
    rw [pp]
    push_cast at Z ⊢
    linarith only [Z]
  · intro P
    refine ⟨pn,pm,pp,?_⟩
    intro v vl vh
    have Z:=(E.mpr P) v vl vh
    rw [pp] at Z
    rw [HH]
    push_cast at Z ⊢
    linarith only [Z]
theorem face2(k:Fin 9)(K:k=2): (cellS k).image fullTypes=R2.S 0:=by subst k;decide +kernel
theorem support2(g:ℝ)(gl:((1/8:ℚ):ℝ)<g)(gh:g<((1/6:ℚ):ℝ))(p:SortedGrid 3 → ℝ)
    (pn:∀x,0 ≤ p x)(pm:GridMoments p)(pp:(∑x,p x*gridProd x)=1/3+g):
    sharp g p ↔ posSupport (weights p)⊆cellS 2:=by
  have L:((11/24:ℚ):ℝ)<(∑x,p x*gridProd x):=by rw [pp];push_cast at gl ⊢;linarith
  have H:(∑x,p x*gridProd x)<((1/2:ℚ):ℝ):=by rw [pp];push_cast at gh ⊢;linarith
  have E:=R2.unique_support p pn pm L H
  rw [←face2 2 rfl,DiameterGrid.support_iff p (cellS 2)] at E
  have gl':(1/8:ℝ)<g:=by push_cast at gl;exact gl
  have gh':g<(1/6:ℝ):=by push_cast at gh;exact gh
  have HH:=DiameterProfile.h2 g gl' gh'
  constructor
  · rintro ⟨_,_,_,P⟩
    apply E.mp
    intro v vl vh
    have Z:=P v vl vh
    rw [HH] at Z
    rw [pp]
    push_cast at Z ⊢
    linarith only [Z]
  · intro P
    refine ⟨pn,pm,pp,?_⟩
    intro v vl vh
    have Z:=(E.mpr P) v vl vh
    rw [pp] at Z
    rw [HH]
    push_cast at Z ⊢
    linarith only [Z]
theorem face3(k:Fin 9)(K:k=3): (cellS k).image fullTypes=R3.S 0:=by subst k;decide +kernel
theorem support3(g:ℝ)(gl:((1/6:ℚ):ℝ)<g)(gh:g<((4/15:ℚ):ℝ))(p:SortedGrid 3 → ℝ)
    (pn:∀x,0 ≤ p x)(pm:GridMoments p)(pp:(∑x,p x*gridProd x)=1/3+g):
    sharp g p ↔ posSupport (weights p)⊆cellS 3:=by
  have L:((1/2:ℚ):ℝ)<(∑x,p x*gridProd x):=by rw [pp];push_cast at gl ⊢;linarith
  have H:(∑x,p x*gridProd x)<((3/5:ℚ):ℝ):=by rw [pp];push_cast at gh ⊢;linarith
  have E:=R3.unique_support p pn pm L H
  rw [←face3 3 rfl,DiameterGrid.support_iff p (cellS 3)] at E
  have gl':(1/6:ℝ)<g:=by push_cast at gl;exact gl
  have gh':g<(4/15:ℝ):=by push_cast at gh;exact gh
  have HH:=DiameterProfile.h3 g gl' gh'
  constructor
  · rintro ⟨_,_,_,P⟩
    apply E.mp
    intro v vl vh
    have Z:=P v vl vh
    rw [HH] at Z
    rw [pp]
    push_cast at Z ⊢
    linarith only [Z]
  · intro P
    refine ⟨pn,pm,pp,?_⟩
    intro v vl vh
    have Z:=(E.mpr P) v vl vh
    rw [pp] at Z
    rw [HH]
    push_cast at Z ⊢
    linarith only [Z]
theorem face4(k:Fin 9)(K:k=4): (cellS k).image fullTypes=R4.S 0:=by subst k;decide +kernel
theorem support4(g:ℝ)(gl:((4/15:ℚ):ℝ)<g)(gh:g<((7/15:ℚ):ℝ))(p:SortedGrid 3 → ℝ)
    (pn:∀x,0 ≤ p x)(pm:GridMoments p)(pp:(∑x,p x*gridProd x)=1/3+g):
    sharp g p ↔ posSupport (weights p)⊆cellS 4:=by
  have L:((3/5:ℚ):ℝ)<(∑x,p x*gridProd x):=by rw [pp];push_cast at gl ⊢;linarith
  have H:(∑x,p x*gridProd x)<((4/5:ℚ):ℝ):=by rw [pp];push_cast at gh ⊢;linarith
  have E:=R4.unique_support p pn pm L H
  rw [←face4 4 rfl,DiameterGrid.support_iff p (cellS 4)] at E
  have gl':(4/15:ℝ)<g:=by push_cast at gl;exact gl
  have gh':g<(7/15:ℝ):=by push_cast at gh;exact gh
  have HH:=DiameterProfile.h4 g gl' gh'
  constructor
  · rintro ⟨_,_,_,P⟩
    apply E.mp
    intro v vl vh
    have Z:=P v vl vh
    rw [HH] at Z
    rw [pp]
    push_cast at Z ⊢
    linarith only [Z]
  · intro P
    refine ⟨pn,pm,pp,?_⟩
    intro v vl vh
    have Z:=(E.mpr P) v vl vh
    rw [pp] at Z
    rw [HH]
    push_cast at Z ⊢
    linarith only [Z]
theorem face5(k:Fin 9)(K:k=5): (cellS k).image fullTypes=R5.S 0:=by subst k;decide +kernel
theorem support5(g:ℝ)(gl:((7/15:ℚ):ℝ)<g)(gh:g<((202/177:ℚ):ℝ))(p:SortedGrid 3 → ℝ)
    (pn:∀x,0 ≤ p x)(pm:GridMoments p)(pp:(∑x,p x*gridProd x)=1/3+g):
    sharp g p ↔ posSupport (weights p)⊆cellS 5:=by
  have L:((4/5:ℚ):ℝ)<(∑x,p x*gridProd x):=by rw [pp];push_cast at gl ⊢;linarith
  have H:(∑x,p x*gridProd x)<((87/59:ℚ):ℝ):=by rw [pp];push_cast at gh ⊢;linarith
  have E:=R5.unique_support p pn pm L H
  rw [←face5 5 rfl,DiameterGrid.support_iff p (cellS 5)] at E
  have gl':(7/15:ℝ)<g:=by push_cast at gl;exact gl
  have gh':g<(202/177:ℝ):=by push_cast at gh;exact gh
  have HH:=DiameterProfile.h5 g gl' gh'
  constructor
  · rintro ⟨_,_,_,P⟩
    apply E.mp
    intro v vl vh
    have Z:=P v vl vh
    rw [HH] at Z
    rw [pp]
    push_cast at Z ⊢
    linarith only [Z]
  · intro P
    refine ⟨pn,pm,pp,?_⟩
    intro v vl vh
    have Z:=(E.mpr P) v vl vh
    rw [pp] at Z
    rw [HH]
    push_cast at Z ⊢
    linarith only [Z]
theorem face6(k:Fin 9)(K:k=6): (cellS k).image fullTypes=R6.S 0:=by subst k;decide +kernel
theorem support6(g:ℝ)(gl:((202/177:ℚ):ℝ)<g)(gh:g<((38/27:ℚ):ℝ))(p:SortedGrid 3 → ℝ)
    (pn:∀x,0 ≤ p x)(pm:GridMoments p)(pp:(∑x,p x*gridProd x)=1/3+g):
    sharp g p ↔ posSupport (weights p)⊆cellS 6:=by
  have L:((87/59:ℚ):ℝ)<(∑x,p x*gridProd x):=by rw [pp];push_cast at gl ⊢;linarith
  have H:(∑x,p x*gridProd x)<((47/27:ℚ):ℝ):=by rw [pp];push_cast at gh ⊢;linarith
  have E:=R6.unique_support p pn pm L H
  rw [←face6 6 rfl,DiameterGrid.support_iff p (cellS 6)] at E
  have gl':(202/177:ℝ)<g:=by push_cast at gl;exact gl
  have gh':g<(38/27:ℝ):=by push_cast at gh;exact gh
  have HH:=DiameterProfile.h6 g gl' gh'
  constructor
  · rintro ⟨_,_,_,P⟩
    apply E.mp
    intro v vl vh
    have Z:=P v vl vh
    rw [HH] at Z
    rw [pp]
    push_cast at Z ⊢
    linarith only [Z]
  · intro P
    refine ⟨pn,pm,pp,?_⟩
    intro v vl vh
    have Z:=(E.mpr P) v vl vh
    rw [pp] at Z
    rw [HH]
    push_cast at Z ⊢
    linarith only [Z]
theorem face7(k:Fin 9)(K:k=7): (cellS k).image fullTypes=R7.S 0:=by subst k;decide +kernel
theorem support7(g:ℝ)(gl:((38/27:ℚ):ℝ)<g)(gh:g<((37/26:ℚ):ℝ))(p:SortedGrid 3 → ℝ)
    (pn:∀x,0 ≤ p x)(pm:GridMoments p)(pp:(∑x,p x*gridProd x)=1/3+g):
    sharp g p ↔ posSupport (weights p)⊆cellS 7:=by
  have L:((47/27:ℚ):ℝ)<(∑x,p x*gridProd x):=by rw [pp];push_cast at gl ⊢;linarith
  have H:(∑x,p x*gridProd x)<((137/78:ℚ):ℝ):=by rw [pp];push_cast at gh ⊢;linarith
  have E:=R7.unique_support p pn pm L H
  rw [←face7 7 rfl,DiameterGrid.support_iff p (cellS 7)] at E
  have gl':(38/27:ℝ)<g:=by push_cast at gl;exact gl
  have gh':g<(37/26:ℝ):=by push_cast at gh;exact gh
  have HH:=DiameterProfile.h7 g gl' gh'
  constructor
  · rintro ⟨_,_,_,P⟩
    apply E.mp
    intro v vl vh
    have Z:=P v vl vh
    rw [HH] at Z
    rw [pp]
    push_cast at Z ⊢
    linarith only [Z]
  · intro P
    refine ⟨pn,pm,pp,?_⟩
    intro v vl vh
    have Z:=(E.mpr P) v vl vh
    rw [pp] at Z
    rw [HH]
    push_cast at Z ⊢
    linarith only [Z]
theorem face8(k:Fin 9)(K:k=8): (cellS k).image fullTypes=R8.S 0:=by subst k;decide +kernel
theorem support8(g:ℝ)(gl:((37/26:ℚ):ℝ)<g)(gh:g<((32/21:ℚ):ℝ))(p:SortedGrid 3 → ℝ)
    (pn:∀x,0 ≤ p x)(pm:GridMoments p)(pp:(∑x,p x*gridProd x)=1/3+g):
    sharp g p ↔ posSupport (weights p)⊆cellS 8:=by
  have L:((137/78:ℚ):ℝ)<(∑x,p x*gridProd x):=by rw [pp];push_cast at gl ⊢;linarith
  have H:(∑x,p x*gridProd x)<((13/7:ℚ):ℝ):=by rw [pp];push_cast at gh ⊢;linarith
  have E:=R8.unique_support p pn pm L H
  rw [←face8 8 rfl,DiameterGrid.support_iff p (cellS 8)] at E
  have gl':(37/26:ℝ)<g:=by push_cast at gl;exact gl
  have gh':g<(32/21:ℝ):=by push_cast at gh;exact gh
  have HH:=DiameterProfile.h8 g gl' gh'
  constructor
  · rintro ⟨_,_,_,P⟩
    apply E.mp
    intro v vl vh
    have Z:=P v vl vh
    rw [HH] at Z
    rw [pp]
    push_cast at Z ⊢
    linarith only [Z]
  · intro P
    refine ⟨pn,pm,pp,?_⟩
    intro v vl vh
    have Z:=(E.mpr P) v vl vh
    rw [pp] at Z
    rw [HH]
    push_cast at Z ⊢
    linarith only [Z]
theorem sharp_support(k:Fin 9)(g:ℝ)(gl:(cellLo k:ℝ)<g)(gh:g<(cellHi k:ℝ))
    (p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(pm:GridMoments p)(pp:(∑x,p x*gridProd x)=1/3+g):
    sharp g p ↔ posSupport (weights p)⊆cellS k:=by
  fin_cases k
  · exact support0 g gl gh p pn pm pp
  · exact support1 g gl gh p pn pm pp
  · exact support2 g gl gh p pn pm pp
  · exact support3 g gl gh p pn pm pp
  · exact support4 g gl gh p pn pm pp
  · exact support5 g gl gh p pn pm pp
  · exact support6 g gl gh p pn pm pp
  · exact support7 g gl gh p pn pm pp
  · exact support8 g gl gh p pn pm pp
theorem radius_pos(k:Fin 16)(g:ℝ)(gl:(cellLo (segment k):ℝ)<g)(gh:g<(cellHi (segment k):ℝ))
    (cl:((cert k).lo:ℝ) ≤ g)(ch:g ≤ ((cert k).hi:ℝ)):0<radius (cert k) g:=by
  fin_cases k
  · change ((3:ℚ):ℝ)*g+((0:ℚ):ℝ)>0;change ((0:ℚ):ℝ)<g at gl;change g<((1/9:ℚ):ℝ) at gh;change ((0:ℚ):ℝ) ≤ g at cl;change g ≤ ((1/33:ℚ):ℝ) at ch;push_cast at *;linarith
  · change ((1/4:ℚ):ℝ)*g+((1/12:ℚ):ℝ)>0;change ((0:ℚ):ℝ)<g at gl;change g<((1/9:ℚ):ℝ) at gh;change ((1/33:ℚ):ℝ) ≤ g at cl;change g ≤ ((1/15:ℚ):ℝ) at ch;push_cast at *;linarith
  · change ((-9/4:ℚ):ℝ)*g+((1/4:ℚ):ℝ)>0;change ((0:ℚ):ℝ)<g at gl;change g<((1/9:ℚ):ℝ) at gh;change ((1/15:ℚ):ℝ) ≤ g at cl;change g ≤ ((1/9:ℚ):ℝ) at ch;push_cast at *;linarith
  · change ((9/604:ℚ):ℝ)*g+((-1/604:ℚ):ℝ)>0;change ((1/9:ℚ):ℝ)<g at gl;change g<((1/8:ℚ):ℝ) at gh;change ((1/9:ℚ):ℝ) ≤ g at cl;change g ≤ ((1/8:ℚ):ℝ) at ch;push_cast at *;linarith
  · change ((-1:ℚ):ℝ)*g+((1/6:ℚ):ℝ)>0;change ((1/8:ℚ):ℝ)<g at gl;change g<((1/6:ℚ):ℝ) at gh;change ((1/8:ℚ):ℝ) ≤ g at cl;change g ≤ ((1/6:ℚ):ℝ) at ch;push_cast at *;linarith
  · change ((2/127:ℚ):ℝ)*g+((-1/381:ℚ):ℝ)>0;change ((1/6:ℚ):ℝ)<g at gl;change g<((4/15:ℚ):ℝ) at gh;change ((1/6:ℚ):ℝ) ≤ g at cl;change g ≤ ((4/15:ℚ):ℝ) at ch;push_cast at *;linarith
  · change ((2/3:ℚ):ℝ)*g+((-1/9:ℚ):ℝ)>0;change ((4/15:ℚ):ℝ)<g at gl;change g<((7/15:ℚ):ℝ) at gh;change ((4/15:ℚ):ℝ) ≤ g at cl;change g ≤ ((8/21:ℚ):ℝ) at ch;push_cast at *;linarith
  · change ((-5/3:ℚ):ℝ)*g+((7/9:ℚ):ℝ)>0;change ((4/15:ℚ):ℝ)<g at gl;change g<((7/15:ℚ):ℝ) at gh;change ((8/21:ℚ):ℝ) ≤ g at cl;change g ≤ ((7/15:ℚ):ℝ) at ch;push_cast at *;linarith
  · change ((5/241:ℚ):ℝ)*g+((-7/723:ℚ):ℝ)>0;change ((7/15:ℚ):ℝ)<g at gl;change g<((202/177:ℚ):ℝ) at gh;change ((7/15:ℚ):ℝ) ≤ g at cl;change g ≤ ((370/483:ℚ):ℝ) at ch;push_cast at *;linarith
  · change ((-1/145:ℚ):ℝ)*g+((1/87:ℚ):ℝ)>0;change ((7/15:ℚ):ℝ)<g at gl;change g<((202/177:ℚ):ℝ) at gh;change ((370/483:ℚ):ℝ) ≤ g at cl;change g ≤ ((695/678:ℚ):ℝ) at ch;push_cast at *;linarith
  · change ((-59/1549:ℚ):ℝ)*g+((202/4647:ℚ):ℝ)>0;change ((7/15:ℚ):ℝ)<g at gl;change g<((202/177:ℚ):ℝ) at gh;change ((695/678:ℚ):ℝ) ≤ g at cl;change g ≤ ((202/177:ℚ):ℝ) at ch;push_cast at *;linarith
  · change ((59/53:ℚ):ℝ)*g+((-202/159:ℚ):ℝ)>0;change ((202/177:ℚ):ℝ)<g at gl;change g<((38/27:ℚ):ℝ) at gh;change ((202/177:ℚ):ℝ) ≤ g at cl;change g ≤ ((191/165:ℚ):ℝ) at ch;push_cast at *;linarith
  · change ((4/53:ℚ):ℝ)*g+((-11/159:ℚ):ℝ)>0;change ((202/177:ℚ):ℝ)<g at gl;change g<((38/27:ℚ):ℝ) at gh;change ((191/165:ℚ):ℝ) ≤ g at cl;change g ≤ ((125/93:ℚ):ℝ) at ch;push_cast at *;linarith
  · change ((-27/53:ℚ):ℝ)*g+((38/53:ℚ):ℝ)>0;change ((202/177:ℚ):ℝ)<g at gl;change g<((38/27:ℚ):ℝ) at gh;change ((125/93:ℚ):ℝ) ≤ g at cl;change g ≤ ((38/27:ℚ):ℝ) at ch;push_cast at *;linarith
  · change ((9/11:ℚ):ℝ)*g+((-38/33:ℚ):ℝ)>0;change ((38/27:ℚ):ℝ)<g at gl;change g<((37/26:ℚ):ℝ) at gh;change ((38/27:ℚ):ℝ) ≤ g at cl;change g ≤ ((37/26:ℚ):ℝ) at ch;push_cast at *;linarith
  · change ((-21/502:ℚ):ℝ)*g+((16/251:ℚ):ℝ)>0;change ((37/26:ℚ):ℝ)<g at gl;change g<((32/21:ℚ):ℝ) at gh;change ((37/26:ℚ):ℝ) ≤ g at cl;change g ≤ ((32/21:ℚ):ℝ) at ch;push_cast at *;linarith
theorem radius_global(k:Fin 16)(g:ℝ)(cl:((cert k).lo:ℝ) ≤ g)(ch:g ≤ ((cert k).hi:ℝ)):
    radius (cert k) g ≤ 1/7 ∧ (radius (cert k) g=1/7 ↔ g=8/21 ∧ segment k=4):=by
  fin_cases k
  · change ((3:ℚ):ℝ)*g+((0:ℚ):ℝ) ≤ 1/7 ∧
      (((3:ℚ):ℝ)*g+((0:ℚ):ℝ)=1/7 ↔ g=8/21 ∧ (0:Fin 9)=4)
    change ((0:ℚ):ℝ) ≤ g at cl
    change g ≤ ((1/33:ℚ):ℝ) at ch
    push_cast at *
    constructor
    · linarith
    · constructor
      · intro H
        exfalso;linarith
      · rintro ⟨H,K⟩
        exfalso;first | exact K | exact (by decide : (0:Fin 9) ≠ 4) K
  · change ((1/4:ℚ):ℝ)*g+((1/12:ℚ):ℝ) ≤ 1/7 ∧
      (((1/4:ℚ):ℝ)*g+((1/12:ℚ):ℝ)=1/7 ↔ g=8/21 ∧ (0:Fin 9)=4)
    change ((1/33:ℚ):ℝ) ≤ g at cl
    change g ≤ ((1/15:ℚ):ℝ) at ch
    push_cast at *
    constructor
    · linarith
    · constructor
      · intro H
        exfalso;linarith
      · rintro ⟨H,K⟩
        exfalso;first | exact K | exact (by decide : (0:Fin 9) ≠ 4) K
  · change ((-9/4:ℚ):ℝ)*g+((1/4:ℚ):ℝ) ≤ 1/7 ∧
      (((-9/4:ℚ):ℝ)*g+((1/4:ℚ):ℝ)=1/7 ↔ g=8/21 ∧ (0:Fin 9)=4)
    change ((1/15:ℚ):ℝ) ≤ g at cl
    change g ≤ ((1/9:ℚ):ℝ) at ch
    push_cast at *
    constructor
    · linarith
    · constructor
      · intro H
        exfalso;linarith
      · rintro ⟨H,K⟩
        exfalso;first | exact K | exact (by decide : (0:Fin 9) ≠ 4) K
  · change ((9/604:ℚ):ℝ)*g+((-1/604:ℚ):ℝ) ≤ 1/7 ∧
      (((9/604:ℚ):ℝ)*g+((-1/604:ℚ):ℝ)=1/7 ↔ g=8/21 ∧ (1:Fin 9)=4)
    change ((1/9:ℚ):ℝ) ≤ g at cl
    change g ≤ ((1/8:ℚ):ℝ) at ch
    push_cast at *
    constructor
    · linarith
    · constructor
      · intro H
        exfalso;linarith
      · rintro ⟨H,K⟩
        exfalso;first | exact K | exact (by decide : (1:Fin 9) ≠ 4) K
  · change ((-1:ℚ):ℝ)*g+((1/6:ℚ):ℝ) ≤ 1/7 ∧
      (((-1:ℚ):ℝ)*g+((1/6:ℚ):ℝ)=1/7 ↔ g=8/21 ∧ (2:Fin 9)=4)
    change ((1/8:ℚ):ℝ) ≤ g at cl
    change g ≤ ((1/6:ℚ):ℝ) at ch
    push_cast at *
    constructor
    · linarith
    · constructor
      · intro H
        exfalso;linarith
      · rintro ⟨H,K⟩
        exfalso;first | exact K | exact (by decide : (2:Fin 9) ≠ 4) K
  · change ((2/127:ℚ):ℝ)*g+((-1/381:ℚ):ℝ) ≤ 1/7 ∧
      (((2/127:ℚ):ℝ)*g+((-1/381:ℚ):ℝ)=1/7 ↔ g=8/21 ∧ (3:Fin 9)=4)
    change ((1/6:ℚ):ℝ) ≤ g at cl
    change g ≤ ((4/15:ℚ):ℝ) at ch
    push_cast at *
    constructor
    · linarith
    · constructor
      · intro H
        exfalso;linarith
      · rintro ⟨H,K⟩
        exfalso;first | exact K | exact (by decide : (3:Fin 9) ≠ 4) K
  · change ((2/3:ℚ):ℝ)*g+((-1/9:ℚ):ℝ) ≤ 1/7 ∧
      (((2/3:ℚ):ℝ)*g+((-1/9:ℚ):ℝ)=1/7 ↔ g=8/21 ∧ (4:Fin 9)=4)
    change ((4/15:ℚ):ℝ) ≤ g at cl
    change g ≤ ((8/21:ℚ):ℝ) at ch
    push_cast at *
    constructor
    · linarith
    · constructor
      · intro H
        exact ⟨by linarith, by first | rfl | trivial⟩
      · rintro ⟨H,K⟩
        rw [H];norm_num
  · change ((-5/3:ℚ):ℝ)*g+((7/9:ℚ):ℝ) ≤ 1/7 ∧
      (((-5/3:ℚ):ℝ)*g+((7/9:ℚ):ℝ)=1/7 ↔ g=8/21 ∧ (4:Fin 9)=4)
    change ((8/21:ℚ):ℝ) ≤ g at cl
    change g ≤ ((7/15:ℚ):ℝ) at ch
    push_cast at *
    constructor
    · linarith
    · constructor
      · intro H
        exact ⟨by linarith, by first | rfl | trivial⟩
      · rintro ⟨H,K⟩
        rw [H];norm_num
  · change ((5/241:ℚ):ℝ)*g+((-7/723:ℚ):ℝ) ≤ 1/7 ∧
      (((5/241:ℚ):ℝ)*g+((-7/723:ℚ):ℝ)=1/7 ↔ g=8/21 ∧ (5:Fin 9)=4)
    change ((7/15:ℚ):ℝ) ≤ g at cl
    change g ≤ ((370/483:ℚ):ℝ) at ch
    push_cast at *
    constructor
    · linarith
    · constructor
      · intro H
        exfalso;linarith
      · rintro ⟨H,K⟩
        exfalso;first | exact K | exact (by decide : (5:Fin 9) ≠ 4) K
  · change ((-1/145:ℚ):ℝ)*g+((1/87:ℚ):ℝ) ≤ 1/7 ∧
      (((-1/145:ℚ):ℝ)*g+((1/87:ℚ):ℝ)=1/7 ↔ g=8/21 ∧ (5:Fin 9)=4)
    change ((370/483:ℚ):ℝ) ≤ g at cl
    change g ≤ ((695/678:ℚ):ℝ) at ch
    push_cast at *
    constructor
    · linarith
    · constructor
      · intro H
        exfalso;linarith
      · rintro ⟨H,K⟩
        exfalso;first | exact K | exact (by decide : (5:Fin 9) ≠ 4) K
  · change ((-59/1549:ℚ):ℝ)*g+((202/4647:ℚ):ℝ) ≤ 1/7 ∧
      (((-59/1549:ℚ):ℝ)*g+((202/4647:ℚ):ℝ)=1/7 ↔ g=8/21 ∧ (5:Fin 9)=4)
    change ((695/678:ℚ):ℝ) ≤ g at cl
    change g ≤ ((202/177:ℚ):ℝ) at ch
    push_cast at *
    constructor
    · linarith
    · constructor
      · intro H
        exfalso;linarith
      · rintro ⟨H,K⟩
        exfalso;first | exact K | exact (by decide : (5:Fin 9) ≠ 4) K
  · change ((59/53:ℚ):ℝ)*g+((-202/159:ℚ):ℝ) ≤ 1/7 ∧
      (((59/53:ℚ):ℝ)*g+((-202/159:ℚ):ℝ)=1/7 ↔ g=8/21 ∧ (6:Fin 9)=4)
    change ((202/177:ℚ):ℝ) ≤ g at cl
    change g ≤ ((191/165:ℚ):ℝ) at ch
    push_cast at *
    constructor
    · linarith
    · constructor
      · intro H
        exfalso;linarith
      · rintro ⟨H,K⟩
        exfalso;first | exact K | exact (by decide : (6:Fin 9) ≠ 4) K
  · change ((4/53:ℚ):ℝ)*g+((-11/159:ℚ):ℝ) ≤ 1/7 ∧
      (((4/53:ℚ):ℝ)*g+((-11/159:ℚ):ℝ)=1/7 ↔ g=8/21 ∧ (6:Fin 9)=4)
    change ((191/165:ℚ):ℝ) ≤ g at cl
    change g ≤ ((125/93:ℚ):ℝ) at ch
    push_cast at *
    constructor
    · linarith
    · constructor
      · intro H
        exfalso;linarith
      · rintro ⟨H,K⟩
        exfalso;first | exact K | exact (by decide : (6:Fin 9) ≠ 4) K
  · change ((-27/53:ℚ):ℝ)*g+((38/53:ℚ):ℝ) ≤ 1/7 ∧
      (((-27/53:ℚ):ℝ)*g+((38/53:ℚ):ℝ)=1/7 ↔ g=8/21 ∧ (6:Fin 9)=4)
    change ((125/93:ℚ):ℝ) ≤ g at cl
    change g ≤ ((38/27:ℚ):ℝ) at ch
    push_cast at *
    constructor
    · linarith
    · constructor
      · intro H
        exfalso;linarith
      · rintro ⟨H,K⟩
        exfalso;first | exact K | exact (by decide : (6:Fin 9) ≠ 4) K
  · change ((9/11:ℚ):ℝ)*g+((-38/33:ℚ):ℝ) ≤ 1/7 ∧
      (((9/11:ℚ):ℝ)*g+((-38/33:ℚ):ℝ)=1/7 ↔ g=8/21 ∧ (7:Fin 9)=4)
    change ((38/27:ℚ):ℝ) ≤ g at cl
    change g ≤ ((37/26:ℚ):ℝ) at ch
    push_cast at *
    constructor
    · linarith
    · constructor
      · intro H
        exfalso;linarith
      · rintro ⟨H,K⟩
        exfalso;first | exact K | exact (by decide : (7:Fin 9) ≠ 4) K
  · change ((-21/502:ℚ):ℝ)*g+((16/251:ℚ):ℝ) ≤ 1/7 ∧
      (((-21/502:ℚ):ℝ)*g+((16/251:ℚ):ℝ)=1/7 ↔ g=8/21 ∧ (8:Fin 9)=4)
    change ((37/26:ℚ):ℝ) ≤ g at cl
    change g ≤ ((32/21:ℚ):ℝ) at ch
    push_cast at *
    constructor
    · linarith
    · constructor
      · intro H
        exfalso;linarith
      · rintro ⟨H,K⟩
        exfalso;first | exact K | exact (by decide : (8:Fin 9) ≠ 4) K
/-- Actual sharp laws have an exact uniform floor on every open cell;
the optimal sorted count law is unique on all but the first certificate. -/
theorem actual_center(k:Fin 16)(g:ℝ)(gl:(cellLo (segment k):ℝ)<g)(gh:g<(cellHi (segment k):ℝ))
    (cl:((cert k).lo:ℝ) ≤ g)(ch:g ≤ ((cert k).hi:ℝ)):
    ∃P:Law (Ground 3 3),IsPI P (fun _=>1/3) ∧ sharp g (gridProb P) ∧
      posSupport (weights (gridProb P))=(cert k).S ∧
      (∀i ∈ (cert k).S,radius (cert k) g ≤ weights (gridProb P) i) ∧
      ∀p:SortedGrid 3 → ℝ,sharp g p →
        (∀r:ℝ,(∀i ∈ (cert k).S,r ≤ weights p i) → r ≤ radius (cert k) g) ∧
        (k ≠ 0 → (∀i ∈ (cert k).S,radius (cert k) g ≤ weights p i) → weights p=weights (gridProb P)):=by
  let c:=cert k
  let w:=center c g
  have D:=all_dual k
  have W:=all_witness k
  have pn:∀i,0 ≤ w i:=center_nn c W g cl ch
  have pm:=center_moments c W g
  have F:∀i ∈ c.S,radius c g ≤ w i:=center_floor c W g cl ch
  have O:∀i,i ∉ c.S → w i=0:=center_off c W g
  have rp:0<radius c g:=radius_pos k g gl gh cl ch
  have SS:posSupport w=c.S:=by
    ext i
    rw [mem_posSupport]
    constructor
    · intro H
      by_contra K
      rw [O i K] at H
      exact (lt_irrefl 0) H
    · intro H
      exact rp.trans_le (F i H)
  obtain ⟨GM,PP⟩:=from_moments w g pm
  have PN:∀x,0 ≤ fromWeights w x:=fun x=>pn _
  have K:sharp g (fromWeights w):=by
    apply (sharp_support (segment k) g gl gh _ PN GM PP).mpr
    change posSupport (weights (fromWeights w))⊆cellS (segment k)
    rw [weight_roundtrip,SS,cert_support k]
  obtain ⟨P,hP,E⟩:=gridMoments_realize (by decide) _ PN GM
  have X:weights (gridProb P)=w:=by rw [E,weight_roundtrip]
  refine ⟨P,hP,by rwa [E],by rw [X,SS],by rw [X];exact F,?_⟩
  intro p hp
  have ps:posSupport (weights p)⊆c.S:=by
    rw [cert_support k]
    exact (sharp_support (segment k) g gl gh p hp.1 hp.2.1 hp.2.2.1).mp hp
  have M:=DiameterGrid.moments p g hp.2.1 hp.2.2.1
  have off:=support_zero (fun i=>hp.1 _) ps
  constructor
  · intro r hr
    exact upper c D g r _ off M hr
  · intro hk hr
    rw [X]
    exact unique c D W (all_rank k hk) g cl ch _ off M hr
theorem piece_cover(s:Fin 9)(g:ℝ)(gl:(cellLo s:ℝ) ≤ g)(gh:g ≤ (cellHi s:ℝ)):
    ∃k:Fin 16,segment k=s ∧ ((cert k).lo:ℝ) ≤ g ∧ g ≤ ((cert k).hi:ℝ):=by
  fin_cases s
  · change ((0:ℚ):ℝ) ≤ g at gl
    change g ≤ ((1/9:ℚ):ℝ) at gh
    by_cases H0:g ≤ (1/33:ℝ)
    · refine ⟨0,rfl,?_,?_⟩
      · change ((0:ℚ):ℝ) ≤ g;push_cast at *;linarith
      · change g ≤ ((1/33:ℚ):ℝ);push_cast at *;linarith
    by_cases H1:g ≤ (1/15:ℝ)
    · refine ⟨1,rfl,?_,?_⟩
      · change ((1/33:ℚ):ℝ) ≤ g;push_cast at *;linarith
      · change g ≤ ((1/15:ℚ):ℝ);push_cast at *;linarith
    refine ⟨2,rfl,?_,?_⟩
    · change ((1/15:ℚ):ℝ) ≤ g;push_cast at *;linarith
    · change g ≤ ((1/9:ℚ):ℝ);push_cast at *;linarith
  · change ((1/9:ℚ):ℝ) ≤ g at gl
    change g ≤ ((1/8:ℚ):ℝ) at gh
    refine ⟨3,rfl,?_,?_⟩
    · change ((1/9:ℚ):ℝ) ≤ g;push_cast at *;linarith
    · change g ≤ ((1/8:ℚ):ℝ);push_cast at *;linarith
  · change ((1/8:ℚ):ℝ) ≤ g at gl
    change g ≤ ((1/6:ℚ):ℝ) at gh
    refine ⟨4,rfl,?_,?_⟩
    · change ((1/8:ℚ):ℝ) ≤ g;push_cast at *;linarith
    · change g ≤ ((1/6:ℚ):ℝ);push_cast at *;linarith
  · change ((1/6:ℚ):ℝ) ≤ g at gl
    change g ≤ ((4/15:ℚ):ℝ) at gh
    refine ⟨5,rfl,?_,?_⟩
    · change ((1/6:ℚ):ℝ) ≤ g;push_cast at *;linarith
    · change g ≤ ((4/15:ℚ):ℝ);push_cast at *;linarith
  · change ((4/15:ℚ):ℝ) ≤ g at gl
    change g ≤ ((7/15:ℚ):ℝ) at gh
    by_cases H0:g ≤ (8/21:ℝ)
    · refine ⟨6,rfl,?_,?_⟩
      · change ((4/15:ℚ):ℝ) ≤ g;push_cast at *;linarith
      · change g ≤ ((8/21:ℚ):ℝ);push_cast at *;linarith
    refine ⟨7,rfl,?_,?_⟩
    · change ((8/21:ℚ):ℝ) ≤ g;push_cast at *;linarith
    · change g ≤ ((7/15:ℚ):ℝ);push_cast at *;linarith
  · change ((7/15:ℚ):ℝ) ≤ g at gl
    change g ≤ ((202/177:ℚ):ℝ) at gh
    by_cases H0:g ≤ (370/483:ℝ)
    · refine ⟨8,rfl,?_,?_⟩
      · change ((7/15:ℚ):ℝ) ≤ g;push_cast at *;linarith
      · change g ≤ ((370/483:ℚ):ℝ);push_cast at *;linarith
    by_cases H1:g ≤ (695/678:ℝ)
    · refine ⟨9,rfl,?_,?_⟩
      · change ((370/483:ℚ):ℝ) ≤ g;push_cast at *;linarith
      · change g ≤ ((695/678:ℚ):ℝ);push_cast at *;linarith
    refine ⟨10,rfl,?_,?_⟩
    · change ((695/678:ℚ):ℝ) ≤ g;push_cast at *;linarith
    · change g ≤ ((202/177:ℚ):ℝ);push_cast at *;linarith
  · change ((202/177:ℚ):ℝ) ≤ g at gl
    change g ≤ ((38/27:ℚ):ℝ) at gh
    by_cases H0:g ≤ (191/165:ℝ)
    · refine ⟨11,rfl,?_,?_⟩
      · change ((202/177:ℚ):ℝ) ≤ g;push_cast at *;linarith
      · change g ≤ ((191/165:ℚ):ℝ);push_cast at *;linarith
    by_cases H1:g ≤ (125/93:ℝ)
    · refine ⟨12,rfl,?_,?_⟩
      · change ((191/165:ℚ):ℝ) ≤ g;push_cast at *;linarith
      · change g ≤ ((125/93:ℚ):ℝ);push_cast at *;linarith
    refine ⟨13,rfl,?_,?_⟩
    · change ((125/93:ℚ):ℝ) ≤ g;push_cast at *;linarith
    · change g ≤ ((38/27:ℚ):ℝ);push_cast at *;linarith
  · change ((38/27:ℚ):ℝ) ≤ g at gl
    change g ≤ ((37/26:ℚ):ℝ) at gh
    refine ⟨14,rfl,?_,?_⟩
    · change ((38/27:ℚ):ℝ) ≤ g;push_cast at *;linarith
    · change g ≤ ((37/26:ℚ):ℝ);push_cast at *;linarith
  · change ((37/26:ℚ):ℝ) ≤ g at gl
    change g ≤ ((32/21:ℚ):ℝ) at gh
    refine ⟨15,rfl,?_,?_⟩
    · change ((37/26:ℚ):ℝ) ≤ g;push_cast at *;linarith
    · change g ≤ ((32/21:ℚ):ℝ);push_cast at *;linarith
#print axioms piece_cover
#print axioms sharp_support
#print axioms radius_pos
#print axioms radius_global
#print axioms actual_center
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.AllCells
