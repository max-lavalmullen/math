import MathProofs.OrderValueDyadicScale
import MathProofs.OrderValueDyadicPackets

namespace OrderValueDyadic
open OrderValue

def In (box : Region) (point : Fin 8 → ℝ) : Prop := ∀ i, DH (box i) (point i)

lemma half_cover {b : Region} {x : Fin 8 → ℝ} (hx : In b x) (i : Fin 8) :
    In (cutBox b i).1 x ∨ In (cutBox b i).2 x := by
  have I := hx i
  rcases le_total (x i) (scaled (((b i).lo+(b i).hi)/2) : ℝ) with lo | hi
  · left
    intro j
    by_cases e : j=i
    · subst j
      simpa [cutBox,DH,OrderValueBox.Holds,realBox] using And.intro I.1 lo
    · simpa [cutBox,Function.update_of_ne e] using hx j
  · right
    intro j
    by_cases e : j=i
    · subst j
      simpa [cutBox,DH,OrderValueBox.Holds,realBox] using And.intro hi I.2
    · simpa [cutBox,Function.update_of_ne e] using hx j

theorem checked_cover {N M : ℤ} {cert : Cert} {box : Region} {p : Fin 8 → ℝ}
    (hp : In box p) (check : checks N M box cert = true) :
    ∃ b : Region, In b p ∧ 0 ≤ margin N M (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) := by
  induction cert generalizing box with
  | leaf => exact ⟨box, hp, of_decide_eq_true check⟩
  | branch i l r hl hr =>
    simp only [checks,Bool.and_eq_true] at check
    rcases half_cover hp i with hlp | hrp
    · exact hl hlp check.1
    · exact hr hrp check.2

theorem from_packet {N M : ℤ} (p : packetAt N M unit) : CoversDyadic N M := by
  intro b a x y z p₀ u v hb ha hx hy hz hp hu hv
  let pt : Fin 8 → ℝ := ![b,a,x,y,z,p₀,u,v]
  have h : In unit pt := by
    intro i; fin_cases i <;>
      simp [unit,pt,DH,OrderValueBox.Holds,realBox] <;> assumption
  rcases checked_cover h p.property with ⟨rr,hrr,hh⟩
  exact ⟨rr 0,rr 1,rr 2,rr 3,rr 4,rr 5,rr 6,rr 7,
    hrr 0,hrr 1,hrr 2,hrr 3,hrr 4,hrr 5,hrr 6,hrr 7,hh⟩

theorem policy_from_packet {N M : ℤ} {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k)
    (hn : 0<N) (hm : 0≤M) (p : packetAt N M unit) :
    (4*(N:ℝ)/(4*(N:ℝ)+(M:ℝ)))*value (revealedThreeTree X Y Z) ≤
      value (hiddenThreeTree X Y Z) := all_dyadic_policy X Y Z hn hm (from_packet p)

#print axioms checked_cover
#print axioms policy_from_packet
end OrderValueDyadic
