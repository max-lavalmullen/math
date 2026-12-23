import MathProofs.OrderValueShoulderExact
namespace OrderValue
noncomputable section

def peakLeft (a q f : ℝ) := (1-q)*a+q+f

def bestShoulderMean (a q f : ℝ) : ℝ :=
  if peakLeft a q f ≤ 1-a/2 then 1-a/2
  else max (q+f) (2-a-peakLeft a q f)

private lemma tent_span {a b w : ℝ} (ha : 0≤a) (hb : b≤w) :
    min (max 0 (a+b-1)) (max 0 (1-w)) ≤ a/2 := by
  by_cases h : a+b-1≤a/2
  · exact (min_le_left _ _).trans (max_le (by linarith only [ha]) h)
  · exact (min_le_right _ _).trans (max_le (by linarith only [ha]) (by linarith only [h,hb]))

theorem bestShoulderMean_dominates {a q f b : ℝ}
    (a0 : 0≤a) (q1 : q≤1) (bf : q+f≤b) (b1 : b≤1) :
    let B := bestShoulderMean a q f
    q+f≤B ∧ B≤1 ∧ peakH a q B f≤peakH a q b f ∧ peakD a q b f≤peakD a q B f := by
  dsimp only
  let s := peakLeft a q f
  let m := 1-a/2
  let low := q+f
  have ls : low≤s := by
    unfold low s peakLeft
    linarith only [mul_nonneg (sub_nonneg.mpr q1) a0]
  have lb : low≤b := bf
  have m1 : m≤1 := by dsimp [m]; linarith only [a0]
  by_cases h : s≤m
  · have eq : bestShoulderMean a q f=m := if_pos h
    rw [eq]
    refine ⟨ls.trans h,m1,?_⟩
    have W : peakW a q m f=m := max_eq_left h
    have EH : max 1 ((a+m+m)/2)=1 := by
      rw [show (a+m+m)/2=1 by dsimp [m]; ring, max_self]
    have ED : min (max 0 (a+m-1)) (max 0 (1-m))=a/2 := by
      rw [show a+m-1=a/2 by dsimp [m]; ring,show 1-m=a/2 by dsimp [m]; ring,
        max_eq_right (by linarith only [a0] : 0≤a/2),min_self]
    constructor
    · unfold peakH
      rw [W,EH]
      exact add_le_add_left (le_max_left _ _) _
    · unfold peakD
      rw [W,ED]
      exact add_le_add_left (tent_span a0 (le_max_left _ _)) _
  · let B := max low (2-a-s)
    have eq : bestShoulderMean a q f=B := if_neg h
    rw [eq]
    have ms : m≤s := le_of_not_ge h
    have Bs : B≤s := max_le ls (by dsimp [m] at ms; linarith only [ms])
    have B1 : B≤1 := max_le (lb.trans b1) (by dsimp [m] at ms; linarith only [ms,a0])
    have W : peakW a q B f=s := max_eq_right Bs
    have z : 2-a-s≤B := le_max_right _ _
    have d : max 0 (1-s)≤max 0 (a+B-1) :=
      max_le_max_left 0 (by linarith only [z])
    refine ⟨le_max_left _ _,B1,?_⟩
    constructor
    · unfold peakH
      rw [W]
      rcases le_total low (2-a-s) with z' | z'
      · have E : B=2-a-s := max_eq_right z'
        rw [E,show (a+(2-a-s)+s)/2=1 by ring,max_self]
        exact add_le_add_left (le_max_left _ _) _
      · have E : B=low := max_eq_left z'
        have sb : s≤peakW a q b f := le_max_right _ _
        exact add_le_add_left (max_le_max_left _ (by rw [E]; linarith only [lb,sb])) _
    · unfold peakD
      rw [W,min_eq_right d]
      have sb : s≤peakW a q b f := le_max_right _ _
      exact add_le_add_left ((min_le_right _ _).trans (max_le_max_left _ (sub_le_sub_left sb 1))) _

#print axioms bestShoulderMean_dominates
end
end OrderValue
