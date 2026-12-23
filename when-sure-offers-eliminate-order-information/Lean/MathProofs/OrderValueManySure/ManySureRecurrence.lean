import MathProofs.OrderValueManySure.ManySureScalar
namespace ManySure
open scoped BigOperators
open Finset
noncomputable section

def weight (j : ℕ) : ℝ := (j:ℝ)+2
def cutoff (j : ℕ) (y : ℝ) : ℝ := 1+((j:ℝ)+1)/weight j*y

def hn (m : ℕ) (A B : ℝ→ℝ) (x y : ℝ) : ℝ :=
  2+x+y+∑ j∈range m, weight j*(A (cutoff j y)+B (cutoff j x))

def rn (m : ℕ) (A B : ℝ→ℝ) (x y : ℝ) : ℝ :=
  2+x+y+(m:ℝ)/2*(A (1+y)+B (1+x))

def hidden (m : ℕ) (A B : ℝ→ℝ) (x y : ℝ) : ℝ :=
  hn m A B x y / (((m:ℝ)+1)*((m:ℝ)+2))
def revealed (m : ℕ) (A B : ℝ→ℝ) (x y : ℝ) : ℝ :=
  rn m A B x y / ((m:ℝ)+2)

def soloActual (A : ℝ→ℝ) : ℕ→ℝ
  | 0 => A 0
  | m+1 => (A 1+((m:ℝ)+1)*soloActual A m)/((m:ℝ)+2)

def pairActual (A B : ℝ→ℝ) : ℕ→ℝ
  | 0 => (A (B 0)+B (A 0))/2
  | m+1 => (A (soloActual B (m+1))+B (soloActual A (m+1))+
      ((m:ℝ)+1)*pairActual A B m)/((m:ℝ)+3)

theorem solo_formula (A : ℝ→ℝ) (h : A 0=1) (m : ℕ) :
    soloActual A m=1+(m:ℝ)*(A 1-1)/((m:ℝ)+1) := by
  induction m with
  | zero => simp [soloActual,h]
  | succ m ih =>
    rw [soloActual,ih]
    push_cast
    have H : (m:ℝ)+1≠0 := by positivity
    have J : (m:ℝ)+1+1≠0 := by positivity
    have K : (m:ℝ)+2≠0 := by positivity
    field_simp [H,J,K]
    <;> ring

theorem pair_formula (A B : ℝ→ℝ) (hA : A 0=1) (hB : B 0=1) (m : ℕ) :
    pairActual A B m=hidden m A B (A 1-1) (B 1-1) := by
  induction m with
  | zero => simp [pairActual,hidden,hn,hA,hB]; ring
  | succ m ih =>
    rw [pairActual,solo_formula B hB,solo_formula A hA,ih]
    unfold hidden hn
    rw [sum_range_succ]
    push_cast
    unfold cutoff weight
    have H : (m:ℝ)+2≠0 := by positivity
    have J : (m:ℝ)+1≠0 := by positivity
    have K : (m:ℝ)+3≠0 := by positivity
    have L : (m:ℝ)+1+1=(m:ℝ)+2 := by ring
    have M : (m:ℝ)+1+2=(m:ℝ)+3 := by ring
    rw [L,M]
    rw [show 1+((m:ℝ)+1)*(B 1-1)/((m:ℝ)+2)=1+((m:ℝ)+1)/((m:ℝ)+2)*(B 1-1) by ring,
        show 1+((m:ℝ)+1)*(A 1-1)/((m:ℝ)+2)=1+((m:ℝ)+1)/((m:ℝ)+2)*(A 1-1) by ring]
    field_simp [H,J,K]
    <;> ring

theorem sum_weight (m : ℕ) : (∑ j∈range m,weight j)=(m:ℝ)*((m:ℝ)+3)/2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih]; unfold weight; push_cast; ring

theorem cutoff_le (j : ℕ) (y : ℝ) (hy : 0≤y) :
    cutoff j y≤1+y := by
  unfold cutoff weight
  have H : 0<(j:ℝ)+2 := by positivity
  have E : ((j:ℝ)+1)/((j:ℝ)+2)≤1 := (div_le_iff₀ H).2 (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr E) hy]

theorem weighted_loss (j : ℕ) (A B : ℝ→ℝ) (x y : ℝ)
    (hx : 0≤x) (hy : 0≤y)
    (lipA : ∀ s t, s≤t→A t≤A s+(t-s))
    (lipB : ∀ s t, s≤t→B t≤B s+(t-s)) :
    weight j*(A (1+y)+B (1+x)-(A (cutoff j y)+B (cutoff j x)))≤x+y := by
  have H := lipA _ _ (cutoff_le j y hy)
  have J := lipB _ _ (cutoff_le j x hx)
  have hw : 0<weight j := by unfold weight; positivity
  have E : weight j*((1+y-cutoff j y)+(1+x-cutoff j x))=x+y := by
    unfold cutoff weight
    field_simp
    <;> ring
  calc
    _ ≤ weight j*((1+y-cutoff j y)+(1+x-cutoff j x)) := by
      apply mul_le_mul_of_nonneg_left _ hw.le
      linarith
    _ = _ := E

theorem scaled_loss (m : ℕ) (A B : ℝ→ℝ) (x y K : ℝ)
    (hx : 0≤x) (hy : 0≤y)
    (lipA : ∀ s t, s≤t→A t≤A s+(t-s))
    (lipB : ∀ s t, s≤t→B t≤B s+(t-s))
    (hK : A (1+y)+B (1+x)=2+x+y+K) :
    ((m:ℝ)+1)*rn m A B x y-hn m A B x y≤(m:ℝ)*(x+y-K) := by
  have H := sum_le_sum (s:=range m) (fun j _=>weighted_loss j A B x y hx hy lipA lipB)
  simp only [mul_sub,sum_sub_distrib,←sum_mul,sum_const,card_range,nsmul_eq_mul] at H
  rw [sum_weight,hK] at H
  unfold rn hn
  rw [hK]
  nlinarith

theorem uniform_rate (m : ℕ) (A B : ℝ→ℝ) (x y K : ℝ)
    (hx : 0≤x) (hy : 0≤y) (hx' : x≤1) (hy' : y≤1)
    (lipA : ∀ s t, s≤t→A t≤A s+(t-s))
    (lipB : ∀ s t, s≤t→B t≤B s+(t-s))
    (hK : A (1+y)+B (1+x)=2+x+y+K)
    (hK' : k x y+k y x≤K) :
    ((m:ℝ)+1)*(1-hidden m A B x y/revealed m A B x y)≤c := by
  have h := scaled_loss m A B x y K hx hy lipA lipB hK
  have g := global_gap x y K hx hy hx' hy' hK'
  have hc := c_properties.1
  have hm : 0≤(m:ℝ) := by positivity
  have hK0 : 0≤K := by
    have H := le_max_left (0:ℝ) (raw x y)
    have J := le_max_left (0:ℝ) (raw y x)
    unfold k at hK'
    linarith
  have hpos : 0<rn m A B x y := by unfold rn; rw [hK]; positivity
  have hbound : (m:ℝ)*(x+y-K)≤c*rn m A B x y := by
    unfold rn
    rw [hK]
    nlinarith [mul_nonneg hm (sub_nonneg.mpr g),mul_nonneg hc.le (show 0≤2+x+y by positivity)]
  have he : ((m:ℝ)+1)*(1-hidden m A B x y/revealed m A B x y)=
      (((m:ℝ)+1)*rn m A B x y-hn m A B x y)/rn m A B x y := by
    unfold hidden revealed
    have H : (m:ℝ)+1≠0 := by positivity
    have J : (m:ℝ)+2≠0 := by positivity
    field_simp [H,J,ne_of_gt hpos]
    <;> ring
  rw [he,div_le_iff₀ hpos]
  exact h.trans hbound

#print axioms solo_formula
#print axioms pair_formula
#print axioms uniform_rate
end
end ManySure
