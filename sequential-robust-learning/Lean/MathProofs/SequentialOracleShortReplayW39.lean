import MathProofs.SequentialOracleShortDyadicW39
open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1500000

abbrev OracleObsW39 := QNode 16
abbrev OracleTimeW39 := QNode 18

def oracleShortNodeW39 (A : DyadicBox) (q : OracleObsW39) :=
  (dyadicOracleSechW39 fineExpW38 A (ratBox (quadNodeQ 0 6 16 q))).map
    (fun D ↦ (ratBox (quadWeightQ 0 6 16 q)).mul D)

def oracleShortBoxW39 (A : DyadicBox) :=
  sumBoxes (oracleShortNodeW39 A) (quadNodes 16)

def oraclePrefixNodeW39 (A : DyadicBox) (p : OracleTimeW39) (q : OracleObsW39) :=
  (dyadicOraclePrefixNormW39 fineExpW38 A (ratBox (quadNodeQ 0 1 18 p)) (ratBox (quadNodeQ 0 6 16 q))).map
    (fun D ↦ (ratBox (quadWeightQ 0 6 16 q)).mul D)

def oraclePrefixObsPanelW39 (j : Fin 16) : List OracleObsW39 :=
  [j].product ((List.finRange 10).product [false,true])

def oraclePrefixChunkW39 (A : DyadicBox) (p : OracleTimeW39) (j : Fin 16) :=
  sumBoxes (oraclePrefixNodeW39 A p) (oraclePrefixObsPanelW39 j)

def oraclePrefixRowW39 (A : DyadicBox) (p : OracleTimeW39) :=
  (sumBoxes (oraclePrefixChunkW39 A p) (List.finRange 16)).map
    (fun D ↦ (ratBox (quadWeightQ 0 1 18 p)).mul D)

noncomputable section

theorem oracle_short_node_sound_w39 {A : DyadicBox} {a : ℝ} (ha : A.Holds a)
    (q : OracleObsW39) {D : DyadicBox} (h : oracleShortNodeW39 A q = some D) :
    D.Holds (compositeWeight 0 6 16 q * oracleSechDensity a (compositeNode 0 6 16 q)) := by
  have hZ : (ratBox (quadNodeQ 0 6 16 q)).Holds (compositeNode 0 6 16 q) := by
    simpa [quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 6 16 q)
  unfold oracleShortNodeW39 at h
  cases hc : dyadicOracleSechW39 fineExpW38 A (ratBox (quadNodeQ 0 6 16 q)) with
  | none => simp [hc] at h
  | some X =>
    have hD : (ratBox (quadWeightQ 0 6 16 q)).mul X = D :=
      Option.some.inj (by simpa [hc] using h)
    rw [←hD]
    have hW : (ratBox (quadWeightQ 0 6 16 q)).Holds (compositeWeight 0 6 16 q) := by
      simpa [quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 6 16 q)
    exact holds_mul hW (dyadicOracleSech_sound_w39 fineExp_sound_w38 ha hZ hc)

theorem oracle_short_box_sound_w39 {A D : DyadicBox} {a : ℝ} (ha : A.Holds a)
    (h : oracleShortBoxW39 A = some D) : D.Holds (oracleShortRuleW39 a) := by
  unfold oracleShortBoxW39 at h
  unfold oracleShortRuleW39
  rw [compositePanelRule_eq_sum,←quadNodes_sum]
  exact sumBoxes_sound _ _ _ (fun q _ X hq ↦ oracle_short_node_sound_w39 ha q hq) h

theorem oracle_prefix_node_sound_w39 {A : DyadicBox} {a : ℝ} (ha : A.Holds a)
    (p : OracleTimeW39) (q : OracleObsW39) {D : DyadicBox} (h : oraclePrefixNodeW39 A p q = some D) :
    D.Holds (compositeWeight 0 6 16 q *
      oraclePrefixNormW39 a (compositeNode 0 1 18 p) (compositeNode 0 6 16 q)) := by
  have hU : (ratBox (quadNodeQ 0 1 18 p)).Holds (compositeNode 0 1 18 p) := by
    simpa [quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 1 18 p)
  have hZ : (ratBox (quadNodeQ 0 6 16 q)).Holds (compositeNode 0 6 16 q) := by
    simpa [quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 6 16 q)
  unfold oraclePrefixNodeW39 at h
  cases hc : dyadicOraclePrefixNormW39 fineExpW38 A (ratBox (quadNodeQ 0 1 18 p))
      (ratBox (quadNodeQ 0 6 16 q)) with
  | none => simp [hc] at h
  | some X =>
    have hD : (ratBox (quadWeightQ 0 6 16 q)).mul X = D :=
      Option.some.inj (by simpa [hc] using h)
    rw [←hD]
    have hW : (ratBox (quadWeightQ 0 6 16 q)).Holds (compositeWeight 0 6 16 q) := by
      simpa [quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 6 16 q)
    exact holds_mul hW (dyadicOraclePrefixNorm_sound_w39 fineExp_sound_w38 ha hU hZ hc)

private theorem oracle_prefix_obs_sum_w39 (g : OracleObsW39 → ℝ) :
    ((List.finRange 16).map fun j ↦ ((oraclePrefixObsPanelW39 j).map g).sum).sum =
      ∑ q, g q := by
  rw [←quadNodes_sum]
  unfold quadNodes
  generalize List.finRange 16 = t
  induction t with
  | nil => rfl
  | cons j t ih =>
    change _ = (List.map g ((((List.finRange 10).product [false,true]).map
      (Prod.mk j)) ++ t.product ((List.finRange 10).product [false,true]))).sum
    rw [List.map_cons,List.sum_cons,List.map_append,List.sum_append,←ih]
    simp [oraclePrefixObsPanelW39,List.product]

theorem oracle_prefix_row_sound_w39 {A : DyadicBox} {a : ℝ} (ha : A.Holds a)
    (p : OracleTimeW39) {D : DyadicBox} (h : oraclePrefixRowW39 A p = some D) :
    D.Holds (compositeWeight 0 1 18 p * ∑ q : OracleObsW39,
      compositeWeight 0 6 16 q * oraclePrefixNormW39 a (compositeNode 0 1 18 p) (compositeNode 0 6 16 q)) := by
  let g (q : OracleObsW39) := compositeWeight 0 6 16 q *
    oraclePrefixNormW39 a (compositeNode 0 1 18 p) (compositeNode 0 6 16 q)
  let G (j : Fin 16) := ((oraclePrefixObsPanelW39 j).map g).sum
  let R := sumBoxes (oraclePrefixChunkW39 A p) (List.finRange 16)
  unfold oraclePrefixRowW39 at h
  change R.map _ = some D at h
  cases hr : R with
  | none => simp [hr] at h
  | some X =>
    have hD : (ratBox (quadWeightQ 0 1 18 p)).mul X = D :=
      Option.some.inj (by simpa [hr] using h)
    have hX : X.Holds (((List.finRange 16).map G).sum) :=
      sumBoxes_sound _ _ _ (fun j _ B hj ↦
        sumBoxes_sound _ _ _ (fun q _ C hq ↦ oracle_prefix_node_sound_w39 ha p q hq) hj) hr
    have hW : (ratBox (quadWeightQ 0 1 18 p)).Holds (compositeWeight 0 1 18 p) := by
      simpa [quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 1 18 p)
    rw [←hD]
    have E := holds_mul hW hX
    change ((ratBox (quadWeightQ 0 1 18 p)).mul X).Holds
      (compositeWeight 0 1 18 p * ((List.finRange 16).map fun j ↦ ((oraclePrefixObsPanelW39 j).map g).sum).sum) at E
    rw [oracle_prefix_obs_sum_w39] at E
    exact E

theorem oracle_prefix_lower_from_rows_w39 {A : DyadicBox} {a : ℝ}
    (ha : A.Holds a) (R : OracleTimeW39 → DyadicBox)
    (hR : ∀ p, oraclePrefixRowW39 A p = some (R p)) :
    (∑ p : OracleTimeW39, (R p).lower) ≤ oraclePrefixRuleW39 a := by
  unfold oraclePrefixRuleW39
  simp_rw [compositePanelRule_eq_sum]
  exact Finset.sum_le_sum fun p _ ↦ (oracle_prefix_row_sound_w39 ha p (hR p)).1

theorem exact_oracle_H_upper_w39 {A D : DyadicBox} {a : ℝ}
    (ha : A.Holds a) (hA : |a| ≤ 11/4) (h : oracleShortBoxW39 A = some D) :
    oracleH a ≤ D.upper+52/10^9 :=
  (oracleH_bounded_by_short_rule_w39 hA).trans
    (add_le_add_right (oracle_short_box_sound_w39 ha h).2 _)

theorem exact_oracle_P_lower_w39 {A : DyadicBox} {a : ℝ}
    (ha : A.Holds a) (hp : 0 < a) (hA : |a| ≤ 11/4)
    (R : OracleTimeW39 → DyadicBox) (hR : ∀ p, oraclePrefixRowW39 A p = some (R p)) :
    (∑ p, (R p).lower)-132/10^7 ≤ oracleSlopePrefix a :=
  (sub_le_sub_right (oracle_prefix_lower_from_rows_w39 ha R hR) _).trans
    (oraclePrefix_bounded_by_short_rule_w39 hp hA)

#print axioms exact_oracle_H_upper_w39
#print axioms exact_oracle_P_lower_w39
end
end MathProofs.SequentialRobustLearning
