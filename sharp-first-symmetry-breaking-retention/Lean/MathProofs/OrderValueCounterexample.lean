import MathProofs.OrderValueTree

namespace OrderValue
open scoped BigOperators
noncomputable section

def after {n m : ℕ} (X : Law n) (Y : Law m) : ℝ := stop X (mu Y)
def averageAfter {n m : ℕ} (X : Law n) (Y : Law m) : ℝ :=
  (after X Y+after Y X)/2

def H3 {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k) : ℝ :=
  (stop X (averageAfter Y Z)+stop Y (averageAfter Z X)+stop Z (averageAfter X Y))/3
def R3 {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k) : ℝ :=
  (stop X (after Y Z)+stop X (after Z Y)+
   stop Y (after Z X)+stop Y (after X Z)+
   stop Z (after X Y)+stop Z (after Y X))/6

def two (p a b : ℝ) (hp : 0≤p) (hp1 : p≤1)
    (ha : 0≤a) (hb : 0≤b) : Law 2 where
  p := Fin.cases (1-p) (fun _=>p)
  x := Fin.cases a (fun _=>b)
  pp := Fin.cases (sub_nonneg.mpr hp1) (fun _=>hp)
  xp := Fin.cases ha (fun _=>hb)
  mass := by rw [Fin.sum_univ_two]; change (1-p)+p=1; ring

def sampleOffer {n : ℕ} (X : Law n) (tail : Tree) : Tree :=
  .sample n X.p X.pp X.mass (fun i=>.choice (.terminal (X.x i)) tail)

theorem sampleOffer_value {n : ℕ} (X : Law n) (tail : Tree) :
    value (sampleOffer X tail)=stop X (value tail) := rfl

theorem last_value {n : ℕ} (X : Law n) :
    value (sampleOffer X (.terminal 0))=mu X := by
  rw [sampleOffer_value,value]
  unfold stop mu
  exact Finset.sum_congr rfl (fun i _=>by rw [max_eq_left (X.xp i)])

def orderedPair {n m : ℕ} (X : Law n) (Y : Law m) : Tree :=
  sampleOffer X (sampleOffer Y (.terminal 0))

theorem pair_value {n m : ℕ} (X : Law n) (Y : Law m) :
    value (orderedPair X Y)=after X Y := by
  rw [orderedPair,sampleOffer_value,last_value,after]

def half (T U : Tree) : Tree := binary (1/2) (by norm_num) (by norm_num) T U
theorem half_value (T U : Tree) : value (half T U)=(value T+value U)/2 := by
  rw [half,binary_value]; ring

def threeWay (T U V : Tree) : Tree := binary (1/3) (by norm_num) (by norm_num) T (half U V)
theorem threeWay_value (T U V : Tree) : value (threeWay T U V)=(value T+value U+value V)/3 := by
  rw [threeWay,binary_value,half_value]; ring

def hiddenThreeTree {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k) : Tree :=
  threeWay
    (sampleOffer X (half (orderedPair Y Z) (orderedPair Z Y)))
    (sampleOffer Y (half (orderedPair Z X) (orderedPair X Z)))
    (sampleOffer Z (half (orderedPair X Y) (orderedPair Y X)))

def revealedThreeTree {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k) : Tree :=
  threeWay
    (half (sampleOffer X (orderedPair Y Z)) (sampleOffer X (orderedPair Z Y)))
    (half (sampleOffer Y (orderedPair Z X)) (sampleOffer Y (orderedPair X Z)))
    (half (sampleOffer Z (orderedPair X Y)) (sampleOffer Z (orderedPair Y X)))

theorem hiddenThree_value {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k) :
    value (hiddenThreeTree X Y Z)=H3 X Y Z := by
  simp only [hiddenThreeTree,threeWay_value,sampleOffer_value,half_value,pair_value,H3,averageAfter]

theorem revealedThree_value {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k) :
    value (revealedThreeTree X Y Z)=R3 X Y Z := by
  simp only [revealedThreeTree,threeWay_value,half_value,sampleOffer_value,pair_value,R3]
  ring

theorem two_calc (p a b t : ℝ) (hp : 0≤p) (hp1 : p≤1) (ha : 0≤a) (hb : 0≤b) :
    mu (two p a b hp hp1 ha hb)=(1-p)*a+p*b ∧
    stop (two p a b hp hp1 ha hb) t=(1-p)*max a t+p*max b t := by
  simp only [mu,stop,two,Fin.sum_univ_two,Fin.cases_zero,show (1 : Fin 2)=Fin.succ (0 : Fin 1) by decide,Fin.cases_succ,and_self]

def counterX : Law 2 := two (1/1000) 0 (6000/11)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
def counterY : Law 2 := two (1/4) (6/11) (14/11)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
def counterZ : Law 1 where
  p := fun _=>1
  x := fun _=>1
  pp := by simp
  xp := by simp
  mass := by simp

theorem counterValues :
    H3 counterX counterY counterZ=84719/66000 ∧
      R3 counterX counterY counterZ=353833/264000 := by
  have M0 : mu counterX=6/11 := by
    unfold counterX
    rw [(two_calc _ _ _ 0 _ _ _ _).1]
    norm_num
  have M1 : mu counterY=8/11 := by
    unfold counterY
    rw [(two_calc _ _ _ 0 _ _ _ _).1]
    norm_num
  have M2 : mu counterZ=1 := by simp [mu,counterZ]
  have S0 (t : ℝ) : stop counterX t=(1-1/1000)*max 0 t+(1/1000)*max (6000/11) t := by
    unfold counterX
    exact (two_calc _ _ _ _ _ _ _ _).2
  have S1 (t : ℝ) : stop counterY t=(1-1/4)*max (6/11) t+(1/4)*max (14/11) t := by
    unfold counterY
    exact (two_calc _ _ _ _ _ _ _ _).2
  have S2 (t : ℝ) : stop counterZ t=max 1 t := by simp [stop,counterZ]
  unfold H3 R3 averageAfter after
  simp only [M0,M1,M2,S0,S1,S2]
  norm_num [max_def]

theorem policy_counterexample :
    ∃ X Y : Law 2, ∃ Z : Law 1,
      0<value (revealedThreeTree X Y Z) ∧
      (∀ v, PolicyValue (hiddenThreeTree X Y Z) v →
        v≤(338876/353833:ℝ)*value (revealedThreeTree X Y Z)) ∧
      (338876/353833:ℝ)<24/25 := by
  refine ⟨counterX,counterY,counterZ,?_,?_,?_⟩
  · rw [revealedThree_value,counterValues.2]; norm_num
  · intro v hv
    refine (value_dominates hv).trans ?_
    rw [hiddenThree_value,revealedThree_value,counterValues.1,counterValues.2]
    norm_num
  · norm_num

#print axioms hiddenThree_value
#print axioms revealedThree_value
#print axioms counterValues
#print axioms policy_counterexample
end
end OrderValue
