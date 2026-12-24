import MathProofs.OrderValueStrongAverage.Model
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cert34:List (Row 34 × ℚ) := [
  (.strong 0, (9765/23834:ℚ)),
  (.orderedY 0 1, (10899/11917:ℚ)),
  (.old 1, (12644527/53566915:ℚ)),
  (.strong 1, (2980047/53566915:ℚ)),
  (.orderedY 1 2, (473250568/589236065:ℚ)),
  (.deficit 2, (9765/11917:ℚ)),
  (.orderedY 2 3, (3224599721/4713888520:ℚ)),
  (.strong 3, (95063521/589236065:ℚ)),
  (.orderedX 3 4, (292703383/589236065:ℚ)),
  (.deficit 4, (467638369317/1084194359600:ℚ)),
  (.strong 4, (959343837403/2168388719200:ℚ)),
  (.orderedY 4 5, (66707897/214267660:ℚ)),
  (.deficit 5, (283098641/428535320:ℚ)),
  (.orderedX 5 6, (68050759/428535320:ℚ)),
  (.strong 6, (158575557/342828256:ℚ)),
  (.orderedX 6 7, (45522533/857070640:ℚ)),
  (.strong 7, (747821333/1714141280:ℚ)),
  (.old 8, (2190307/2356944260:ℚ)),
  (.strong 8, (1924750779/4713888520:ℚ)),
  (.deficit 9, (90182253/117847213:ℚ)),
  (.mean 9, (6383832/117847213:ℚ)),
  (.old 10, (322894761/3064027538:ℚ)),
  (.strong 10, (1542033927/6128055076:ℚ)),
  (.old 11, (85750893/557095916:ℚ)),
  (.strong 11, (199241541/1114191832:ℚ)),
  (.old 12, (235101711/1178472130:ℚ)),
  (.strong 12, (260355717/2356944260:ℚ)),
  (.deficit 13, (160110447/277287560:ℚ)),
  (.mean 13, (1140765801/4713888520:ℚ)),
  (.mean 14, (47070513/3771110816:ℚ)),
  (.old 14, (1014348069/3771110816:ℚ)),
  (.deficit 15, (30500099/60824368:ℚ)),
  (.mean 15, (19340461/60824368:ℚ)),
  (.mean 16, (95919075/814217108:ℚ)),
  (.old 16, (190421595/814217108:ℚ)),
  (.mean 17, (167315421/1017771385:ℚ)),
  (.old 17, (222221468/1017771385:ℚ)),
  (.mean 18, (177650991/857070640:ℚ)),
  (.old 18, (174882603/857070640:ℚ)),
  (.deficit 19, (359950815/942777704:ℚ)),
  (.mean 19, (412577865/942777704:ℚ)),
  (.mean 20, (51339687/492815618:ℚ)),
  (.pair 20, (352482123/985631236:ℚ)),
  (.mean 21, (13718505087/43367774384:ℚ)),
  (.old 21, (7272604731/43367774384:ℚ)),
  (.mean 22, (406069839/2142676600:ℚ)),
  (.pair 22, (1349677161/4285353200:ℚ)),
  (.mean 23, (459847591119/1225611015200:ℚ)),
  (.old 23, (181479897627/1225611015200:ℚ)),
  (.mean 24, (4916733619/12256110152:ℚ)),
  (.old 24, (5126139221/36768330456:ℚ)),
  (.mean 25, (50095699/117847213:ℚ)),
  (.old 25, (46470386/353541639:ℚ)),
  (.mean 26, (421566639/942777704:ℚ)),
  (.old 26, (116987347/942777704:ℚ)),
  (.mean 27, (3231459/6911860:ℚ)),
  (.old 27, (47691/406580:ℚ)),
  (.mean 28, (52104843/107133830:ℚ)),
  (.old 28, (699657/6301990:ℚ)),
  (.mean 29, (294483/738854:ℚ)),
  (.pair 29, (18291/86924:ℚ)),
  (.mean 30, (440559/1048696:ℚ)),
  (.pair 30, (24633/123376:ℚ)),
  (.mean 31, (2243871/4194784:ℚ)),
  (.old 31, (397803/4194784:ℚ)),
  (.mean 32, (300621/655435:ℚ)),
  (.pair 32, (118227/655435:ℚ)),
  (.mean 33, (28359/59585:ℚ)),
  (.pair 33, (10233/59585:ℚ)),
  (.gapY 0, (1:ℚ)),
  (.gapY 1, (1:ℚ)),
  (.gapY 2, (1:ℚ)),
  (.gapY 3, (1:ℚ)),
  (.gapY 4, (1:ℚ)),
  (.gapY 5, (1:ℚ)),
  (.gapX 6, (603/701:ℚ)),
  (.gapY 6, (98/701:ℚ)),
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
  (.gapX 32, (1:ℚ)),
  (.gapX 33, (1:ℚ))]

theorem cert34_valid:validCertificate cert34:=by
  apply cert_valid_of_all
  decide +kernel

theorem cert34_eq:∀ k,certVector cert34 k=target (31/3505:ℚ) k:=by
  intro k
  rw [←certVectorFast_eq,←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem strong_active_34_sorted {F:ℝ→ℝ}{c:Fin 34→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 34)),(c i:ℝ)≤B)
    (act:∀ i:Fin 34, B≤F (c i))(sorted:Antitone c):
    3474*M.RB univ≤3505*M.HB univ:=by
  have H:=strong_sorted_bound (by decide : 0<34) (31/3505:ℚ) cert34 cert34_valid cert34_eq M hF muB bounds act sorted
  norm_num at H
  linarith only [H]

#print axioms cert34_valid
#print axioms cert34_eq
#print axioms strong_active_34_sorted
end
end StrongAverage
end HeterogeneousSure
end OrderValue
