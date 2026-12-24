import MathProofs.OrderValueStrongAverage.Model
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cert21:List (Row 21 × ℚ) := [
  (.pair 0, (327/31654:ℚ)),
  (.strong 0, (18082/47481:ℚ)),
  (.orderedY 0 1, (48115/94962:ℚ)),
  (.strong 1, (115/294:ℚ)),
  (.orderedY 1 2, (19053/31654:ℚ)),
  (.strong 2, (115/294:ℚ)),
  (.orderedY 2 3, (46927/79135:ℚ)),
  (.strong 3, (115/294:ℚ)),
  (.orderedY 3 4, (165017/284886:ℚ)),
  (.deficit 4, (115/147:ℚ)),
  (.orderedY 4 5, (170381/284886:ℚ)),
  (.pair 5, (115/294:ℚ)),
  (.orderedY 5 6, (51845/189924:ℚ)),
  (.pair 6, (115/294:ℚ)),
  (.strong 7, (174275/569772:ℚ)),
  (.orderedX 7 8, (48595/284886:ℚ)),
  (.mean 8, (21529/54978:ℚ)),
  (.strong 8, (879481/3133746:ℚ)),
  (.mean 9, (46729/174097:ℚ)),
  (.strong 9, (19172/74613:ℚ)),
  (.mean 10, (385505/1234506:ℚ)),
  (.strong 10, (82895/352716:ℚ)),
  (.mean 11, (435133/1234506:ℚ)),
  (.strong 11, (176879/823004:ℚ)),
  (.mean 12, (277094/712215:ℚ)),
  (.strong 12, (280081/1424430:ℚ)),
  (.mean 13, (267277/633080:ℚ)),
  (.strong 13, (683969/3798480:ℚ)),
  (.mean 14, (17747/126616:ℚ)),
  (.pair 14, (6347/20349:ℚ)),
  (.strong 14, (1229/134064:ℚ)),
  (.mean 15, (25016/142443:ℚ)),
  (.pair 15, (86419/284886:ℚ)),
  (.mean 16, (1679/7497:ℚ)),
  (.pair 16, (299/1071:ℚ)),
  (.pair 17, (115/294:ℚ)),
  (.orderedY 17 18, (11201/83790:ℚ)),
  (.mean 18, (299/441:ℚ)),
  (.strong 18, (23/441:ℚ)),
  (.mean 19, (184/539:ℚ)),
  (.pair 19, (713/3234:ℚ)),
  (.mean 20, (201/539:ℚ)),
  (.pair 20, (331/1617:ℚ)),
  (.gapY 0, (1:ℚ)),
  (.gapY 1, (1:ℚ)),
  (.gapY 2, (1:ℚ)),
  (.gapY 3, (1:ℚ)),
  (.gapX 4, (3/7:ℚ)),
  (.gapY 4, (4/7:ℚ)),
  (.gapX 5, (1:ℚ)),
  (.gapX 6, (1:ℚ)),
  (.gapX 7, (1:ℚ)),
  (.gapX 8, (1:ℚ)),
  (.gapX 9, (1:ℚ)),
  (.gapX 10, (1:ℚ)),
  (.gapX 11, (1:ℚ)),
  (.gapX 12, (1:ℚ)),
  (.gapX 13, (1:ℚ)),
  (.gapX 14, (1:ℚ)),
  (.gapX 15, (1:ℚ)),
  (.gapX 16, (1:ℚ)),
  (.gapX 17, (1:ℚ)),
  (.gapX 18, (1:ℚ)),
  (.gapX 19, (1:ℚ)),
  (.gapX 20, (1:ℚ))]

theorem cert21_valid:validCertificate cert21:=by
  apply cert_valid_of_all
  decide +kernel

theorem cert21_eq:∀ k,certVector cert21 k=target (1/77:ℚ) k:=by
  intro k
  rw [←certVectorFast_eq,←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem strong_active_21_sorted {F:ℝ→ℝ}{c:Fin 21→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 21)),(c i:ℝ)≤B)
    (act:∀ i:Fin 21, B≤F (c i))(sorted:Antitone c):
    76*M.RB univ≤77*M.HB univ:=by
  have H:=strong_sorted_bound (by decide : 0<21) (1/77:ℚ) cert21 cert21_valid cert21_eq M hF muB bounds act sorted
  norm_num at H
  linarith only [H]

#print axioms cert21_valid
#print axioms cert21_eq
#print axioms strong_active_21_sorted
end
end StrongAverage
end HeterogeneousSure
end OrderValue
