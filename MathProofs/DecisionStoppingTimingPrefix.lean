import MathProofs.DecisionStoppingTimingGeneralCoupling
namespace DecisionStoppingTiming.Horizon
open Finset DecisionStoppingTiming.General
noncomputable section
universe u

def History (X : Type u) : ℕ → Type u
  | 0 => X
  | n+1 => History X n × X

instance historyFintype (X:Type u) [Fintype X] (n:ℕ):Fintype (History X n):=by
  induction n with
  | zero => exact inferInstanceAs (Fintype X)
  | succ n ih =>
    letI : Fintype (History X n):=ih
    exact inferInstanceAs (Fintype (History X n × X))

variable {X:Type u} [Fintype X]

def prefixValue (a₀ a₁:ℕ→X→ℝ):ℕ→ℝ
  | 0 => bayes (a₀ 0) (a₁ 0)
  | n+1 => max (prefixValue a₀ a₁ n) (bayes (a₀ (n+1)) (a₁ (n+1)))

/-- A tower is compatible with every prefix of a single joint law.
At each node the two masses have the fixed marginal source masses,
and the joint Bayes payoff equals the best source seen so far. -/
def PrefixTower (a₀ a₁:ℕ→X→ℝ): (n:ℕ)→(History X n→ℝ)→(History X n→ℝ)→Prop
  | 0,j₀,j₁ => j₀=a₀ 0 ∧ j₁=a₁ 0
  | n+1,j₀,j₁ => ∃ p₀ p₁:History X n→ℝ,
      PrefixTower a₀ a₁ n p₀ p₁ ∧
      Joint p₀ (a₀ (n+1)) (fun x y=>j₀ (x,y)) ∧
      Joint p₁ (a₁ (n+1)) (fun x y=>j₁ (x,y)) ∧
      bayes j₀ j₁=prefixValue a₀ a₁ (n+1)

theorem product_mass {A B:Type*} [Fintype A] [Fintype B] (f:A×B→ℝ) :
    mass f=∑ x,∑ y,f (x,y):=by
  unfold mass
  exact Fintype.sum_prod_type f

theorem product_bayes {A B:Type*} [Fintype A] [Fintype B] (f g:A×B→ℝ) :
    bayes f g=jointBayes (fun x y=>f (x,y)) (fun x y=>g (x,y)):=by
  unfold bayes jointBayes
  exact Fintype.sum_prod_type _

/-- A single actual joint distribution with all prefix Bayes values simultaneously
as low as the respective best available individual signal. -/
theorem simultaneous_prefix (a₀ a₁:ℕ→X→ℝ) (n:ℕ) (p₀ p₁:ℝ)
    (A₀:∀ k x,0≤a₀ k x) (A₁:∀ k x,0≤a₁ k x)
    (E₀:∀ k,mass (a₀ k)=p₀) (E₁:∀ k,mass (a₁ k)=p₁):
    ∃ j₀ j₁:History X n→ℝ,PrefixTower a₀ a₁ n j₀ j₁ ∧
      (∀ x,0≤j₀ x) ∧ (∀ x,0≤j₁ x) ∧ mass j₀=p₀ ∧ mass j₁=p₁ ∧
      bayes j₀ j₁=prefixValue a₀ a₁ n := by
  induction n with
  | zero =>
    exact ⟨a₀ 0,a₁ 0,⟨rfl,rfl⟩,A₀ 0,A₁ 0,E₀ 0,E₁ 0,rfl⟩
  | succ n ih =>
    obtain ⟨r₀,r₁,T,R₀,R₁,M₀,M₁,V⟩:=ih
    obtain ⟨q₀,q₁,J₀,J₁,Q⟩:=least_favorable_joint r₀ r₁ (a₀ (n+1)) (a₁ (n+1))
      R₀ R₁ (A₀ _) (A₁ _) (M₀.trans (E₀ _).symm) (M₁.trans (E₁ _).symm)
    let j₀:History X (n+1)→ℝ:=fun z=>q₀ z.1 z.2
    let j₁:History X (n+1)→ℝ:=fun z=>q₁ z.1 z.2
    have B:bayes j₀ j₁=prefixValue a₀ a₁ (n+1):=by
      change bayes (fun z:History X n×X=>q₀ z.1 z.2) (fun z:History X n×X=>q₁ z.1 z.2)=_
      rw [product_bayes]
      change jointBayes q₀ q₁=_
      rw [Q,V]
      rfl
    refine ⟨j₀,j₁,⟨r₀,r₁,T,J₀,J₁,B⟩,fun z=>J₀.1 z.1 z.2,fun z=>J₁.1 z.1 z.2,?_,?_,B⟩
    · change mass (fun z:History X n×X=>q₀ z.1 z.2)=p₀
      rw [product_mass]
      simp only [J₀.2.1]
      exact M₀
    · change mass (fun z:History X n×X=>q₁ z.1 z.2)=p₁
      rw [product_mass]
      simp only [J₁.2.1]
      exact M₁

#print axioms simultaneous_prefix
end
end DecisionStoppingTiming.Horizon
