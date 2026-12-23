import MathProofs.ThreeWiseFour.ConeCore

namespace MathProofs.ThreeWiseFour.Cone
noncomputable section
open scoped BigOperators
namespace dd01
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
def v : Fin 15 → Fin 15 → ℤ := ![![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, -1, -1, -1, -1, 0, 0, 0, -1, -1, -1, -1, -1], ![0, 0, 0, 0, -1, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1], ![0, 0, 0, 0, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1], ![0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1], ![0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1], ![0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1], ![0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1], ![0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![0, 1, 1, 1, 1, 2, 2, 1, 1, 2, 2, 2, 2, 2, 2], ![1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], ![1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 0, 1, 1, 2, 1, 2, 1, 2, 1, 2, 2, 2, 2, 2], ![1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 3]]
def w : Fin 16 → Fin 15 → ℤ := ![![0, 0, -1, 0, -1, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1], ![0, 0, -1, 0, 0, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1], ![0, 0, 0, -1, -1, -1, -1, 0, 0, 0, -1, -1, -1, -1, -1], ![0, 0, 0, 0, -1, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1], ![0, 0, 0, 0, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1], ![0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1], ![0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1], ![0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1], ![0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1], ![0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![0, 1, 1, 1, 1, 2, 2, 1, 1, 2, 2, 2, 2, 2, 2], ![1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], ![1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 0, 1, 1, 2, 1, 2, 1, 2, 1, 2, 2, 2, 2, 2], ![1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 3]]
def r : Fin 15 → ℤ := ![0, -1, 1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0]
def survIndex : Fin 15 → Fin 16 := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
def records : List (Fin 15 × Fin 15 × SparseConicWitness 16) := [(2,0,⟨1,[(0,1)]⟩),
(4,0,⟨1,[(1,1)]⟩)]
def crossWitness (i j : Fin 15) : SparseConicWitness 16 :=
  (((records.find? (fun z => z.1 == i && z.2.1 == j)).map Prod.snd).map Prod.snd).getD ⟨1, []⟩
def scores : Fin 15 → ℤ := ![-1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem scoresCheck : ∀ i, zscore r (v i) = scores i := by decide +kernel
def crossV (i j : Fin 15) (k : Fin 15) : ℤ := (scores i)*(v j k)-(scores j)*(v i k)
theorem crossVEq (i j : Fin 15) : zcross r (v i) (v j) = crossV i j := by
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
end dd01
end
end MathProofs.ThreeWiseFour.Cone
