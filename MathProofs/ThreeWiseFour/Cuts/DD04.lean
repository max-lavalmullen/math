import MathProofs.ThreeWiseFour.ConeCore

namespace MathProofs.ThreeWiseFour.Cone
noncomputable section
open scoped BigOperators
namespace dd04
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
def v : Fin 21 → Fin 15 → ℤ := ![![0, 0, 0, 0, -1, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1], ![0, 0, 0, 0, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1], ![0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1], ![0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1], ![0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1], ![0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1], ![0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![0, 1, 1, 1, 1, 2, 2, 1, 1, 2, 2, 2, 2, 2, 2], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], ![1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 0, 1, 0, 1, 0, 1, 1, 2, 1, 1, 1, 1, 1, 1], ![1, 0, 1, 1, 2, 1, 2, 1, 2, 1, 2, 2, 2, 2, 2], ![1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1], ![1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1], ![1, 1, 2, 0, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2, 2], ![1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 3]]
def w : Fin 22 → Fin 15 → ℤ := ![![0, 0, 0, 0, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1], ![0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1], ![0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1], ![0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1], ![0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1], ![0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![0, 1, 1, 1, 1, 2, 2, 1, 1, 2, 2, 2, 2, 2, 2], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], ![1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 0, 1, 0, 1, 0, 1, 1, 2, 1, 1, 1, 1, 1, 1], ![1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1], ![1, 0, 1, 1, 2, 1, 2, 1, 2, 1, 2, 2, 2, 2, 2], ![1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1], ![1, 1, 2, 0, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2, 2], ![1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 3]]
def r : Fin 15 → ℤ := ![0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0]
def survIndex : Fin 21 → Fin 22 := ![0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 18, 0, 19, 20, 21]
def records : List (Fin 21 × Fin 21 × SparseConicWitness 22) := [(11,0,⟨1,[(1,1),(8,1)]⟩),
(11,17,⟨1,[(8,1),(19,1)]⟩),
(12,0,⟨1,[(1,1),(9,1)]⟩),
(12,17,⟨1,[(9,1),(19,1)]⟩),
(14,0,⟨1,[(12,1)]⟩),
(14,17,⟨1,[(8,1),(20,1)]⟩),
(15,0,⟨1,[(13,1)]⟩),
(15,17,⟨1,[(9,1),(20,1)]⟩),
(16,0,⟨1,[(17,1)]⟩),
(16,17,⟨1,[(9,1),(21,1)]⟩)]
def crossWitness (i j : Fin 21) : SparseConicWitness 22 :=
  (((records.find? (fun z => z.1 == i && z.2.1 == j)).map Prod.snd).map Prod.snd).getD ⟨1, []⟩
def scores : Fin 21 → ℤ := ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, -1, 0, 0, 0]
theorem scoresCheck : ∀ i, zscore r (v i) = scores i := by decide +kernel
def crossV (i j : Fin 21) (k : Fin 15) : ℤ := (scores i)*(v j k)-(scores j)*(v i k)
theorem crossVEq (i j : Fin 21) : zcross r (v i) (v j) = crossV i j := by
  funext k
  simp only [zcross,crossV,scoresCheck]
theorem survCheck : ∀ i, 0 ≤ scores i → ∀ k, w (survIndex i) k = v i k := by decide +kernel
theorem crossCheck : ∀ i j, 0 < scores i → scores j < 0 →
    SparseConicValid w (crossV i j) (crossWitness i j) := by decide +kernel
theorem verified (x : Fin 15 → ℝ) (hx : InConicSpan (fun i => rv (v i)) x)
    (hl : 0 ≤ rowLin r x) : InConicSpan (fun j => rv (w j)) x := by
  apply sparse_cut_sound v w r _ _ x hx hl
  · intro i hi
    exact ⟨survIndex i,survCheck i (scoresCheck i ▸ hi)⟩
  · intro i j hi hj
    rw [crossVEq]
    exact ⟨crossWitness i j,crossCheck i j (scoresCheck i ▸ hi) (scoresCheck j ▸ hj)⟩
#print axioms verified
end dd04
end
end MathProofs.ThreeWiseFour.Cone
