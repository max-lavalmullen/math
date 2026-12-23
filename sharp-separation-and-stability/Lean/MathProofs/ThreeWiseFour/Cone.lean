import MathProofs.ThreeWiseFour.Cuts.DDInit
import MathProofs.ThreeWiseFour.Cuts.DD01
import MathProofs.ThreeWiseFour.Cuts.DD02
import MathProofs.ThreeWiseFour.Cuts.DD03
import MathProofs.ThreeWiseFour.Cuts.DD04
import MathProofs.ThreeWiseFour.Cuts.DD05
import MathProofs.ThreeWiseFour.Cuts.DD06
import MathProofs.ThreeWiseFour.Cuts.DD07
import MathProofs.ThreeWiseFour.Cuts.DD08
import MathProofs.ThreeWiseFour.Cuts.DD09
import MathProofs.ThreeWiseFour.Cuts.DD10
import MathProofs.ThreeWiseFour.Cuts.DD11
import MathProofs.ThreeWiseFour.Cuts.DD12
import MathProofs.ThreeWiseFour.Cuts.DD13

namespace MathProofs.ThreeWiseFour.Cone
noncomputable section
open scoped BigOperators

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000
def coneRows : Fin 28 → Fin 15 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1], ![1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1], ![1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 1, -1], ![1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0], ![0, -1, 1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0], ![0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0], ![0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 1, -1], ![0, 1, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![-1, 0, 1, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 1, 0, -1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 1, 0, -1], ![0, 1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0], ![-1, 0, 1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, -1, 0], ![0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, -1], ![0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0], ![-1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0], ![0, -1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1, 0], ![0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1]]
theorem ddInitialRows : ∀ i : Fin 15, ∃ j : Fin 28, ∀ k, ddInit.rows i k=coneRows j k := by decide +kernel
theorem final_row_nonneg : ∀ i j, 0 ≤ zscore (coneRows i) (dd13.w j) := by decide +kernel
theorem final_rays_injZ : ∀ i j, (∀ k, dd13.w i k=dd13.w j k) → i=j := by decide +kernel
theorem final_rays_inj : Function.Injective (fun j => rv (dd13.w j)) := by
  intro i j h
  apply final_rays_injZ i j
  intro k
  have he : (dd13.w i k : ℝ) = (dd13.w j k : ℝ) := congrFun h k
  exact_mod_cast he
theorem four_cone_generated (x : Fin 15 → ℝ) :
    (∀ i, 0 ≤ rowLin (coneRows i) x) ↔ InConicSpan (fun j => rv (dd13.w j)) x := by
  constructor
  · intro h
    have h0' : ∀ i, 0 ≤ rowLin (ddInit.rows i) x := by
      intro i
      obtain ⟨j,hj⟩ := ddInitialRows i
      rw [funext hj]
      exact h j
    have h0 := ddInit.verify x h0'
    have h1 := dd01.verified x h0 (h 9)
    have h2 := dd02.verified x h1 (h 11)
    have h3 := dd03.verified x h2 (h 13)
    have h4 := dd04.verified x h3 (h 14)
    have h5 := dd05.verified x h4 (h 15)
    have h6 := dd06.verified x h5 (h 17)
    have h7 := dd07.verified x h6 (h 19)
    have h8 := dd08.verified x h7 (h 21)
    have h9 := dd09.verified x h8 (h 22)
    have h10 := dd10.verified x h9 (h 23)
    have h11 := dd11.verified x h10 (h 25)
    have h12 := dd12.verified x h11 (h 26)
    have h13 := dd13.verified x h12 (h 27)
    exact h13
  · rintro ⟨a,ha,rfl⟩ i
    rw [map_sum]
    apply Finset.sum_nonneg
    intro j _
    rw [map_smul,smul_eq_mul,rowLin_rv]
    exact mul_nonneg (ha j) (by exact_mod_cast final_row_nonneg i j)
#print axioms four_cone_generated

end
end MathProofs.ThreeWiseFour.Cone
