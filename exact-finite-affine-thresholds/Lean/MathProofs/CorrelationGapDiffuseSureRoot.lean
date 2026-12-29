import MathProofs.CorrelationGapDiffuseSureAlgebraCore
namespace MathProofs.DiffuseTwoSure
open Set
noncomputable section
set_option maxHeartbeats 0

def lambdaUpper:ℝ:=1468/100000
def Xcrit (l:ℝ):ℝ:=Real.sqrt (2*l)
def discr (l:ℝ):ℝ:=1-7*l+2*l^2
def Bcrit (l:ℝ):ℝ:=(1-l+Real.sqrt (discr l))/(5-l)
def objective (l:ℝ):ℝ:=Dnum (Xcrit l) (Bcrit l)-l*Rnum (Xcrit l) (Bcrit l)

theorem critical_properties (l:ℝ)(lo:lambdaLower≤l)(hi:l≤lambdaUpper):
    (Xcrit l)^2=2*l ∧
    (5-l)*(Bcrit l)^2-2*(1-l)*Bcrit l+l=0 ∧
    0<Xcrit l ∧ Xcrit l≤1 ∧ 0≤Bcrit l ∧ Bcrit l≤1/2 ∧
    Xcrit l≤Bcrit l ∧ 2*Bcrit l+Xcrit l≤1 ∧ l<5 ∧
    0<2*(5-l)*Bcrit l-3*(1-l):=by
  unfold lambdaLower at lo
  unfold lambdaUpper at hi
  have lp:0<l:=by linarith
  have denp:0<5-l:=by linarith
  have dnn:0≤discr l:=by unfold discr; nlinarith [sq_nonneg l]
  have XE:(Xcrit l)^2=2*l:=Real.sq_sqrt (by positivity)
  have SE:(Real.sqrt (discr l))^2=discr l:=Real.sq_sqrt dnn
  have KB:(5-l)*Bcrit l=1-l+Real.sqrt (discr l):=by
    unfold Bcrit
    field_simp [ne_of_gt denp]
  have KE:((5-l)*Bcrit l-(1-l))^2=discr l:=by
    rw [KB]
    have K:1-l+Real.sqrt (discr l)-(1-l)=Real.sqrt (discr l):=by ring
    rw [K]
    exact SE
  have BE:(5-l)*(Bcrit l)^2-2*(1-l)*Bcrit l+l=0:=by
    have H:(5-l)*((5-l)*(Bcrit l)^2-2*(1-l)*Bcrit l+l)=0:=by
      unfold discr at KE
      linear_combination KE
    exact (mul_eq_zero.mp H).resolve_left (ne_of_gt denp)
  have XL: (17128/100000:ℝ) ≤ Xcrit l:=by
    unfold Xcrit
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    linarith
  have XU:Xcrit l≤(17135/100000:ℝ):=by
    unfold Xcrit
    apply Real.sqrt_le_iff.mpr
    constructor <;> linarith
  have SqL:(1467/100000:ℝ)^2≤l^2:=by
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) (show 0≤l+1467/100000 by linarith)]
  have SqU:l^2≤(1468/100000:ℝ)^2:=by
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0≤1468/100000+l by linarith)]
  have SL:(94745/100000:ℝ)≤Real.sqrt (discr l):=by
    apply (Real.le_sqrt (by norm_num) dnn).2
    unfold discr
    nlinarith only [hi,SqL]
  have SU:Real.sqrt (discr l)≤(94750/100000:ℝ):=by
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · unfold discr
      nlinarith only [lo,SqU]
  have BL:(38768/100000:ℝ)≤Bcrit l:=by
    unfold Bcrit
    apply (le_div_iff₀ denp).2
    linarith only [lo,hi,SL]
  have BU:Bcrit l≤(38772/100000:ℝ):=by
    unfold Bcrit
    apply (div_le_iff₀ denp).2
    linarith only [lo,hi,SU]
  have CP:0<2*(5-l)*Bcrit l-3*(1-l):=by
    rw [mul_assoc,KB]
    linarith only [SL,lo]
  exact ⟨XE,BE,by linarith,by linarith,by linarith,by linarith,
    by linarith,by linarith,by linarith,CP⟩

theorem positive_lower:0<objective lambdaLower:=by
  obtain ⟨XE,BE,XP,XL,BN,BL,_,_,LP,CP⟩:=
    critical_properties lambdaLower le_rfl (by norm_num [lambdaLower,lambdaUpper])
  have M:=(separated_optimum lambdaLower (Xcrit lambdaLower) (Bcrit lambdaLower) (171/1000) (388/1000)
    XE BE XP (by norm_num) (by norm_num) LP CP).1
  have W:0<Dnum (171/1000) (388/1000)-lambdaLower*Rnum (171/1000) (388/1000):=by
    norm_num [Dnum,Rnum,lambdaLower]
  exact lt_of_lt_of_le W M

theorem negative_upper:objective lambdaUpper<0:=by
  have XL:(17134759/100000000:ℝ)≤Xcrit lambdaUpper:=by
    unfold Xcrit lambdaUpper
    apply (Real.le_sqrt (by norm_num) (by norm_num)).2
    norm_num
  have XU:Xcrit lambdaUpper≤(17134760/100000000:ℝ):=by
    unfold Xcrit lambdaUpper
    apply Real.sqrt_le_iff.mpr
    norm_num
  have SL:(94745501/100000000:ℝ)≤Real.sqrt (discr lambdaUpper):=by
    apply (Real.le_sqrt (by norm_num) (by norm_num [discr,lambdaUpper])).2
    norm_num [discr,lambdaUpper]
  have SU:Real.sqrt (discr lambdaUpper)≤(94745502/100000000:ℝ):=by
    apply Real.sqrt_le_iff.mpr
    norm_num [discr,lambdaUpper]
  have denp:0<5-lambdaUpper:=by norm_num [lambdaUpper]
  have BL:(38769326/100000000:ℝ)≤Bcrit lambdaUpper:=by
    unfold Bcrit
    apply (le_div_iff₀ denp).2
    norm_num [lambdaUpper] at *
    linarith
  have BU:Bcrit lambdaUpper≤(38769328/100000000:ℝ):=by
    unfold Bcrit
    apply (div_le_iff₀ denp).2
    norm_num [lambdaUpper] at *
    linarith
  have XL3:(17134759/100000000:ℝ)^3≤(Xcrit lambdaUpper)^3:=by gcongr <;> positivity
  have BL2:(38769326/100000000:ℝ)^2≤(Bcrit lambdaUpper)^2:=by gcongr <;> positivity
  have BU2:(Bcrit lambdaUpper)^2≤(38769328/100000000:ℝ)^2:=by gcongr <;> positivity
  have BL3:(38769326/100000000:ℝ)^3≤(Bcrit lambdaUpper)^3:=by gcongr <;> positivity
  have BU3:(Bcrit lambdaUpper)^3≤(38769328/100000000:ℝ)^3:=by gcongr <;> positivity
  unfold objective Dnum Rnum lambdaUpper at *
  linarith only [XL3,XU,BL2,BU2,BL3,BU3,BL]

theorem root_exists:∃l:ℝ,lambdaLower<l ∧ l<lambdaUpper ∧ objective l=0:=by
  have AB:lambdaLower≤lambdaUpper:=by norm_num [lambdaLower,lambdaUpper]
  have XC:ContinuousOn Xcrit (Icc lambdaLower lambdaUpper):=by unfold Xcrit;fun_prop
  have BC:ContinuousOn Bcrit (Icc lambdaLower lambdaUpper):=by
    unfold Bcrit
    apply ContinuousOn.div (by unfold discr;fun_prop) (by fun_prop)
    intro l hl
    have H:=hl.2
    unfold lambdaUpper at H
    intro E
    linarith
  have OC:ContinuousOn objective (Icc lambdaLower lambdaUpper):=by
    unfold objective Dnum Rnum
    fun_prop
  have E:0∈Icc (objective lambdaUpper) (objective lambdaLower):=⟨negative_upper.le,positive_lower.le⟩
  obtain ⟨l,hl,E⟩:=intermediate_value_Icc' AB OC E
  refine ⟨l,?_ ,?_,E⟩
  · have H:=hl.1
    by_contra K
    have L:l=lambdaLower:=le_antisymm (le_of_not_gt K) H
    rw [L] at E
    linarith [positive_lower]
  · have H:=hl.2
    by_contra K
    have U:l=lambdaUpper:=le_antisymm H (le_of_not_gt K)
    rw [U] at E
    linarith [negative_upper]

theorem main_regime (l:ℝ)(lo:lambdaLower<l)(hi:l<lambdaUpper)(root:objective l=0)
    (x d:ℝ)(xn:0≤x)(xd:x≤d)(tri:2*d+x≤1):
    Dnum x d/Rnum x d≤l ∧
      (Dnum x d/Rnum x d=l ↔ x=Xcrit l ∧ d=Bcrit l):=by
  obtain ⟨XE,BE,XP,XL,BN,BL,_,_,LP,CP⟩:=critical_properties l lo.le hi.le
  exact sharp_from_root l (Xcrit l) (Bcrit l) x d XE BE XP XL BN BL xn
    (by linarith) (by linarith) (by linarith) LP CP root

theorem root_unique (l r:ℝ)(ll:lambdaLower<l)(lh:l<lambdaUpper)(lr:objective l=0)
    (rl:lambdaLower<r)(rh:r<lambdaUpper)(rr:objective r=0):l=r:=by
  obtain ⟨_,_,LP,_,_,_,LX,LT,_,_⟩:=critical_properties l ll.le lh.le
  obtain ⟨_,_,RP,_,_,_,RX,RT,_,_⟩:=critical_properties r rl.le rh.le
  have A:=main_regime l ll lh lr (Xcrit r) (Bcrit r) RP.le RX RT
  have B:=main_regime r rl rh rr (Xcrit l) (Bcrit l) LP.le LX LT
  have Al:=main_regime l ll lh lr (Xcrit l) (Bcrit l) LP.le LX LT
  have Ar:=main_regime r rl rh rr (Xcrit r) (Bcrit r) RP.le RX RT
  rw [Ar.2.mpr ⟨rfl,rfl⟩] at A
  rw [Al.2.mpr ⟨rfl,rfl⟩] at B
  exact le_antisymm B.1 A.1

#print axioms critical_properties
#print axioms positive_lower
#print axioms negative_upper
#print axioms root_exists
#print axioms main_regime
#print axioms root_unique
end
end MathProofs.DiffuseTwoSure
