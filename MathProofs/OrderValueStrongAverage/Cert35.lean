import MathProofs.OrderValueStrongAverage.Model
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cert35:List (Row 35 × ℚ) := [
  (.deficit 0, (1184/1441:ℚ)),
  (.orderedY 0 1, (20428/21615:ℚ)),
  (.deficit 1, (1184/1441:ℚ)),
  (.orderedY 1 2, (131306/122485:ℚ)),
  (.deficit 2, (2290181489711/7180314690120:ℚ)),
  (.pair 2, (41407623/242250833:ℚ)),
  (.strong 2, (1154891893729/14360629380240:ℚ)),
  (.orderedY 2 3, (85214883/110114015:ℚ)),
  (.strong 3, (592/1441:ℚ)),
  (.orderedY 3 4, (834156133/1453504998:ℚ)),
  (.strong 4, (592/1441:ℚ)),
  (.orderedY 4 5, (633689890/1695755831:ℚ)),
  (.strong 5, (1194187565/3876013328:ℚ)),
  (.orderedX 5 6, (398178771/1938006664:ℚ)),
  (.deficit 6, (1990545107/1938006664:ℚ)),
  (.orderedY 6 7, (182657164/2180257497:ℚ)),
  (.strong 7, (592/1441:ℚ)),
  (.orderedY 7 8, (35685203/2422508330:ℚ)),
  (.strong 8, (592/1441:ℚ)),
  (.old 9, (3648895/93774516:ℚ)),
  (.strong 9, (22034433/62516344:ℚ)),
  (.old 10, (17119999687/188955649740:ℚ)),
  (.strong 10, (34631906233/125970433160:ℚ)),
  (.strong 11, (592/1441:ℚ)),
  (.orderedY 11 12, (82328602/589433845:ℚ)),
  (.deficit 12, (43120342/252614505:ℚ)),
  (.pair 12, (82220389/252614505:ℚ)),
  (.pair 13, (391387967/1710005880:ℚ)),
  (.strong 13, (311126593/1710005880:ℚ)),
  (.deficit 14, (275012577/969003332:ℚ)),
  (.pair 14, (521170591/1938006664:ℚ)),
  (.deficit 15, (2285173438/10901287485:ℚ)),
  (.pair 15, (3335943601/10901287485:ℚ)),
  (.pair 16, (13755216593/69041487405:ℚ)),
  (.old 16, (29217617534/207124462215:ℚ)),
  (.mean 17, (72392561/492274420:ℚ)),
  (.old 17, (110695173/492274420:ℚ)),
  (.deficit 18, (9025025/462478863:ℚ)),
  (.pair 18, (370971487/924957726:ℚ)),
  (.mean 19, (92184139/399001372:ℚ)),
  (.old 19, (235655989/1197004116:ℚ)),
  (.mean 20, (29875500763/111435383180:ℚ)),
  (.old 20, (20561854519/111435383180:ℚ)),
  (.mean 21, (134706756359/445741532720:ℚ)),
  (.old 21, (231537500921/1337224598160:ℚ)),
  (.mean 22, (2938815153/8809121200:ℚ)),
  (.old 22, (4299213647/26427363600:ℚ)),
  (.mean 23, (10379112989/28629643900:ℚ)),
  (.old 23, (4381493537/28629643900:ℚ)),
  (.mean 24, (44122601273/113373389844:ℚ)),
  (.old 24, (49030829383/340120169532:ℚ)),
  (.mean 25, (252585915793/610472099160:ℚ)),
  (.old 25, (249009480047/1831416297480:ℚ)),
  (.mean 26, (29603743039/67830233240:ℚ)),
  (.old 26, (8709692907/67830233240:ℚ)),
  (.mean 27, (1108050057/2422508330:ℚ)),
  (.old 27, (882407863/7267524990:ℚ)),
  (.mean 28, (3088279/6477295:ℚ)),
  (.old 28, (2233801/19431885:ℚ)),
  (.mean 29, (353609/714736:ℚ)),
  (.old 29, (77885/714736:ℚ)),
  (.mean 30, (4020605/7862096:ℚ)),
  (.old 30, (2439299/23586288:ℚ)),
  (.mean 31, (141969/269467:ℚ)),
  (.old 31, (79439/808401:ℚ)),
  (.mean 32, (5104483/9431345:ℚ)),
  (.old 32, (881599/9431345:ℚ)),
  (.mean 33, (3592774/7716555:ℚ)),
  (.pair 33, (1373773/7716555:ℚ)),
  (.mean 34, (4903/8646:ℚ)),
  (.old 34, (2201/25938:ℚ)),
  (.gapY 0, (1:ℚ)),
  (.gapY 1, (1:ℚ)),
  (.gapY 2, (1:ℚ)),
  (.gapY 3, (1:ℚ)),
  (.gapY 4, (1:ℚ)),
  (.gapY 5, (1:ℚ)),
  (.gapX 6, (1092/1441:ℚ)),
  (.gapY 6, (349/1441:ℚ)),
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
  (.gapX 33, (1:ℚ)),
  (.gapX 34, (1:ℚ))]

theorem cert35_valid:validCertificate cert35:=by
  apply cert_valid_of_all
  decide +kernel

theorem cert35_eq:∀ k,certVector cert35 k=target (112/12969:ℚ) k:=by
  intro k
  rw [←certVectorFast_eq,←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem strong_active_35_sorted {F:ℝ→ℝ}{c:Fin 35→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 35)),(c i:ℝ)≤B)
    (act:∀ i:Fin 35, B≤F (c i))(sorted:Antitone c):
    12857*M.RB univ≤12969*M.HB univ:=by
  have H:=strong_sorted_bound (by decide : 0<35) (112/12969:ℚ) cert35 cert35_valid cert35_eq M hF muB bounds act sorted
  norm_num at H
  linarith only [H]

#print axioms cert35_valid
#print axioms cert35_eq
#print axioms strong_active_35_sorted
end
end StrongAverage
end HeterogeneousSure
end OrderValue
