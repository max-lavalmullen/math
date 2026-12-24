import MathProofs.OrderValueStrongAverage.Model
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cert33:List (Row 33 × ℚ) := [
  (.mean 0, (191163164971/1096196282896:ℚ)),
  (.strong 0, (704481767029/2192392565792:ℚ)),
  (.orderedY 0 1, (2339659621055/3288588848688:ℚ)),
  (.old 1, (1156497621041/9865766546064:ℚ)),
  (.orderedX 1 2, (139130652269/298962622608:ℚ)),
  (.orderedY 1 2, (2490846190717/9865766546064:ℚ)),
  (.deficit 2, (6655919422541/9865766546064:ℚ)),
  (.orderedX 2 3, (73728562/121308363:ℚ)),
  (.strong 3, (86421656/121308363:ℚ)),
  (.orderedY 3 4, (52616968/121308363:ℚ)),
  (.deficit 4, (5715109/10324116:ℚ)),
  (.orderedX 4 5, (127848877/485233452:ℚ)),
  (.strong 5, (524307877/970466904:ℚ)),
  (.orderedY 5 6, (7941913/62610768:ℚ)),
  (.deficit 6, (12250/14993:ℚ)),
  (.orderedY 6 7, (36119209/970466904:ℚ)),
  (.strong 7, (6125/14993:ℚ)),
  (.deficit 8, (388461647/485233452:ℚ)),
  (.mean 8, (7997353/485233452:ℚ)),
  (.deficit 9, (32846513/53914828:ℚ)),
  (.old 9, (3734829/53914828:ℚ)),
  (.old 10, (252263543/2102678292:ℚ)),
  (.strong 10, (320399457/1401785528:ℚ)),
  (.deficit 11, (341202605/525669573:ℚ)),
  (.mean 11, (88294645/525669573:ℚ)),
  (.old 12, (5741095/26957414:ℚ)),
  (.strong 12, (436565/4901348:ℚ)),
  (.deficit 13, (11293429/215659312:ℚ)),
  (.old 13, (164910571/646977936:ℚ)),
  (.deficit 14, (5755332653/10998624912:ℚ)),
  (.mean 14, (3231071347/10998624912:ℚ)),
  (.mean 15, (946189279/10998624912:ℚ)),
  (.old 15, (730928611/2999624976:ℚ)),
  (.mean 16, (417087965/3073145196:ℚ)),
  (.old 16, (190347185/838130508:ℚ)),
  (.mean 17, (2230585301/12292580784:ℚ)),
  (.old 17, (710276609/3352522032:ℚ)),
  (.mean 18, (48201169/215659312:ℚ)),
  (.old 18, (11636621/58816176:ℚ)),
  (.mean 19, (243671/929566:ℚ)),
  (.old 19, (171943/929566:ℚ)),
  (.mean 20, (738090759/2480082088:ℚ)),
  (.old 20, (1288255241/7440246264:ℚ)),
  (.mean 21, (1249168795/7440246264:ℚ)),
  (.pair 21, (4829869205/14880492528:ℚ)),
  (.mean 22, (155318821/431318624:ℚ)),
  (.old 22, (65696393/431318624:ℚ)),
  (.mean 23, (98787059/254870096:ℚ)),
  (.old 23, (1203994351/8410713168:ℚ)),
  (.mean 24, (578772929/1401785528:ℚ)),
  (.old 24, (566553071/4205356584:ℚ)),
  (.mean 25, (70545781/161744484:ℚ)),
  (.old 25, (61607219/485233452:ℚ)),
  (.mean 26, (2387555/5217564:ℚ)),
  (.old 26, (170495/1422972:ℚ)),
  (.mean 27, (207564/434797:ℚ)),
  (.old 27, (13426/118581:ℚ)),
  (.mean 28, (15710324/40436121:ℚ)),
  (.pair 28, (787633/3676011:ℚ)),
  (.mean 29, (7623245/14873056:ℚ)),
  (.old 29, (137235/1352096:ℚ)),
  (.mean 30, (7856065/14873056:ℚ)),
  (.old 30, (4295935/44619168:ℚ)),
  (.mean 31, (2213295/4078096:ℚ)),
  (.old 31, (1118705/12234288:ℚ)),
  (.mean 32, (119608/254881:ℚ)),
  (.pair 32, (943/5423:ℚ)),
  (.gapY 0, (1:ℚ)),
  (.gapY 1, (1:ℚ)),
  (.gapY 2, (1:ℚ)),
  (.gapY 3, (1:ℚ)),
  (.gapY 4, (1:ℚ)),
  (.gapY 5, (1:ℚ)),
  (.gapX 6, (1312/1363:ℚ)),
  (.gapY 6, (51/1363:ℚ)),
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
  (.gapX 20, (1:ℚ)),
  (.gapX 21, (1:ℚ)),
  (.gapX 22, (1:ℚ)),
  (.gapX 23, (1:ℚ)),
  (.gapX 24, (1:ℚ)),
  (.gapX 25, (1:ℚ)),
  (.gapX 26, (1:ℚ)),
  (.gapX 27, (1:ℚ)),
  (.gapX 28, (1:ℚ)),
  (.gapX 29, (1:ℚ)),
  (.gapX 30, (1:ℚ)),
  (.gapX 31, (1:ℚ)),
  (.gapX 32, (1:ℚ))]

theorem cert33_valid:validCertificate cert33:=by
  apply cert_valid_of_all
  decide +kernel

theorem cert33_eq:∀ k,certVector cert33 k=target (210/23171:ℚ) k:=by
  intro k
  rw [←certVectorFast_eq,←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem strong_active_33_sorted {F:ℝ→ℝ}{c:Fin 33→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 33)),(c i:ℝ)≤B)
    (act:∀ i:Fin 33, B≤F (c i))(sorted:Antitone c):
    22961*M.RB univ≤23171*M.HB univ:=by
  have H:=strong_sorted_bound (by decide : 0<33) (210/23171:ℚ) cert33 cert33_valid cert33_eq M hF muB bounds act sorted
  norm_num at H
  linarith only [H]

#print axioms cert33_valid
#print axioms cert33_eq
#print axioms strong_active_33_sorted
end
end StrongAverage
end HeterogeneousSure
end OrderValue
