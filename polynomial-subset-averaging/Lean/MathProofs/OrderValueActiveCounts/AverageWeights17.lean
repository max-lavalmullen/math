import MathProofs.OrderValueActiveCounts.AverageActiveRecurrences
import MathProofs.OrderValueActiveCounts.SmallChoose
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 0

theorem rank_weights_17_1 (y:Fin 17→ℝ):
    (∑ i:Fin 17, ((17-1-i.val).choose 0:ℝ)*y i)/(Nat.choose 17 1:ℝ)=(1/17:ℝ)*(y 0) + (1/17:ℝ)*(y 1) + (1/17:ℝ)*(y 2) + (1/17:ℝ)*(y 3) + (1/17:ℝ)*(y 4) + (1/17:ℝ)*(y 5) + (1/17:ℝ)*(y 6) + (1/17:ℝ)*(y 7) + (1/17:ℝ)*(y 8) + (1/17:ℝ)*(y 9) + (1/17:ℝ)*(y 10) + (1/17:ℝ)*(y 11) + (1/17:ℝ)*(y 12) + (1/17:ℝ)*(y 13) + (1/17:ℝ)*(y 14) + (1/17:ℝ)*(y 15) + (1/17:ℝ)*(y 16):=by
  have enum:(univ:Finset (Fin 17))=({0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17)):=by decide
  have C0:(17-1-(0:Fin 17).val).choose 0=1:=by
    change Nat.choose 16 0=1
    exact SmallChoose.choose_16_0
  have C1:(17-1-(1:Fin 17).val).choose 0=1:=by
    change Nat.choose 15 0=1
    exact SmallChoose.choose_15_0
  have C2:(17-1-(2:Fin 17).val).choose 0=1:=by
    change Nat.choose 14 0=1
    exact SmallChoose.choose_14_0
  have C3:(17-1-(3:Fin 17).val).choose 0=1:=by
    change Nat.choose 13 0=1
    exact SmallChoose.choose_13_0
  have C4:(17-1-(4:Fin 17).val).choose 0=1:=by
    change Nat.choose 12 0=1
    exact SmallChoose.choose_12_0
  have C5:(17-1-(5:Fin 17).val).choose 0=1:=by
    change Nat.choose 11 0=1
    exact SmallChoose.choose_11_0
  have C6:(17-1-(6:Fin 17).val).choose 0=1:=by
    change Nat.choose 10 0=1
    exact SmallChoose.choose_10_0
  have C7:(17-1-(7:Fin 17).val).choose 0=1:=by
    change Nat.choose 9 0=1
    exact SmallChoose.choose_9_0
  have C8:(17-1-(8:Fin 17).val).choose 0=1:=by
    change Nat.choose 8 0=1
    exact SmallChoose.choose_8_0
  have C9:(17-1-(9:Fin 17).val).choose 0=1:=by
    change Nat.choose 7 0=1
    exact SmallChoose.choose_7_0
  have C10:(17-1-(10:Fin 17).val).choose 0=1:=by
    change Nat.choose 6 0=1
    exact SmallChoose.choose_6_0
  have C11:(17-1-(11:Fin 17).val).choose 0=1:=by
    change Nat.choose 5 0=1
    exact SmallChoose.choose_5_0
  have C12:(17-1-(12:Fin 17).val).choose 0=1:=by
    change Nat.choose 4 0=1
    exact SmallChoose.choose_4_0
  have C13:(17-1-(13:Fin 17).val).choose 0=1:=by
    change Nat.choose 3 0=1
    exact SmallChoose.choose_3_0
  have C14:(17-1-(14:Fin 17).val).choose 0=1:=by
    change Nat.choose 2 0=1
    exact SmallChoose.choose_2_0
  have C15:(17-1-(15:Fin 17).val).choose 0=1:=by
    change Nat.choose 1 0=1
    exact SmallChoose.choose_1_0
  have C16:(17-1-(16:Fin 17).val).choose 0=1:=by
    change Nat.choose 0 0=1
    exact SmallChoose.choose_0_0
  rw [enum,Finset.sum_insert (by decide : (0:Fin 17)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (1:Fin 17)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (2:Fin 17)∉({3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (3:Fin 17)∉({4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (4:Fin 17)∉({5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (5:Fin 17)∉({6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (6:Fin 17)∉({7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (7:Fin 17)∉({8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (8:Fin 17)∉({9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (9:Fin 17)∉({10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (10:Fin 17)∉({11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (11:Fin 17)∉({12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (12:Fin 17)∉({13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (13:Fin 17)∉({14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (14:Fin 17)∉({15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (15:Fin 17)∉({16}:Finset (Fin 17))),Finset.sum_singleton]
  simp only [C0,C1,C2,C3,C4,C5,C6,C7,C8,C9,C10,C11,C12,C13,C14,C15,C16,SmallChoose.choose_17_1]
  norm_num <;> ring

theorem rank_weights_17_2 (y:Fin 17→ℝ):
    (∑ i:Fin 17, ((17-1-i.val).choose 1:ℝ)*y i)/(Nat.choose 17 2:ℝ)=(2/17:ℝ)*(y 0) + (15/136:ℝ)*(y 1) + (7/68:ℝ)*(y 2) + (13/136:ℝ)*(y 3) + (3/34:ℝ)*(y 4) + (11/136:ℝ)*(y 5) + (5/68:ℝ)*(y 6) + (9/136:ℝ)*(y 7) + (1/17:ℝ)*(y 8) + (7/136:ℝ)*(y 9) + (3/68:ℝ)*(y 10) + (5/136:ℝ)*(y 11) + (1/34:ℝ)*(y 12) + (3/136:ℝ)*(y 13) + (1/68:ℝ)*(y 14) + (1/136:ℝ)*(y 15):=by
  have enum:(univ:Finset (Fin 17))=({0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17)):=by decide
  have C0:(17-1-(0:Fin 17).val).choose 1=16:=by
    change Nat.choose 16 1=16
    exact SmallChoose.choose_16_1
  have C1:(17-1-(1:Fin 17).val).choose 1=15:=by
    change Nat.choose 15 1=15
    exact SmallChoose.choose_15_1
  have C2:(17-1-(2:Fin 17).val).choose 1=14:=by
    change Nat.choose 14 1=14
    exact SmallChoose.choose_14_1
  have C3:(17-1-(3:Fin 17).val).choose 1=13:=by
    change Nat.choose 13 1=13
    exact SmallChoose.choose_13_1
  have C4:(17-1-(4:Fin 17).val).choose 1=12:=by
    change Nat.choose 12 1=12
    exact SmallChoose.choose_12_1
  have C5:(17-1-(5:Fin 17).val).choose 1=11:=by
    change Nat.choose 11 1=11
    exact SmallChoose.choose_11_1
  have C6:(17-1-(6:Fin 17).val).choose 1=10:=by
    change Nat.choose 10 1=10
    exact SmallChoose.choose_10_1
  have C7:(17-1-(7:Fin 17).val).choose 1=9:=by
    change Nat.choose 9 1=9
    exact SmallChoose.choose_9_1
  have C8:(17-1-(8:Fin 17).val).choose 1=8:=by
    change Nat.choose 8 1=8
    exact SmallChoose.choose_8_1
  have C9:(17-1-(9:Fin 17).val).choose 1=7:=by
    change Nat.choose 7 1=7
    exact SmallChoose.choose_7_1
  have C10:(17-1-(10:Fin 17).val).choose 1=6:=by
    change Nat.choose 6 1=6
    exact SmallChoose.choose_6_1
  have C11:(17-1-(11:Fin 17).val).choose 1=5:=by
    change Nat.choose 5 1=5
    exact SmallChoose.choose_5_1
  have C12:(17-1-(12:Fin 17).val).choose 1=4:=by
    change Nat.choose 4 1=4
    exact SmallChoose.choose_4_1
  have C13:(17-1-(13:Fin 17).val).choose 1=3:=by
    change Nat.choose 3 1=3
    exact SmallChoose.choose_3_1
  have C14:(17-1-(14:Fin 17).val).choose 1=2:=by
    change Nat.choose 2 1=2
    exact SmallChoose.choose_2_1
  have C15:(17-1-(15:Fin 17).val).choose 1=1:=by
    change Nat.choose 1 1=1
    exact SmallChoose.choose_1_1
  have C16:(17-1-(16:Fin 17).val).choose 1=0:=by
    change Nat.choose 0 1=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  rw [enum,Finset.sum_insert (by decide : (0:Fin 17)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (1:Fin 17)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (2:Fin 17)∉({3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (3:Fin 17)∉({4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (4:Fin 17)∉({5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (5:Fin 17)∉({6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (6:Fin 17)∉({7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (7:Fin 17)∉({8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (8:Fin 17)∉({9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (9:Fin 17)∉({10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (10:Fin 17)∉({11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (11:Fin 17)∉({12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (12:Fin 17)∉({13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (13:Fin 17)∉({14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (14:Fin 17)∉({15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (15:Fin 17)∉({16}:Finset (Fin 17))),Finset.sum_singleton]
  simp only [C0,C1,C2,C3,C4,C5,C6,C7,C8,C9,C10,C11,C12,C13,C14,C15,C16,SmallChoose.choose_17_2]
  norm_num <;> ring

theorem rank_weights_17_3 (y:Fin 17→ℝ):
    (∑ i:Fin 17, ((17-1-i.val).choose 2:ℝ)*y i)/(Nat.choose 17 3:ℝ)=(3/17:ℝ)*(y 0) + (21/136:ℝ)*(y 1) + (91/680:ℝ)*(y 2) + (39/340:ℝ)*(y 3) + (33/340:ℝ)*(y 4) + (11/136:ℝ)*(y 5) + (9/136:ℝ)*(y 6) + (9/170:ℝ)*(y 7) + (7/170:ℝ)*(y 8) + (21/680:ℝ)*(y 9) + (3/136:ℝ)*(y 10) + (1/68:ℝ)*(y 11) + (3/340:ℝ)*(y 12) + (3/680:ℝ)*(y 13) + (1/680:ℝ)*(y 14):=by
  have enum:(univ:Finset (Fin 17))=({0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17)):=by decide
  have C0:(17-1-(0:Fin 17).val).choose 2=120:=by
    change Nat.choose 16 2=120
    exact SmallChoose.choose_16_2
  have C1:(17-1-(1:Fin 17).val).choose 2=105:=by
    change Nat.choose 15 2=105
    exact SmallChoose.choose_15_2
  have C2:(17-1-(2:Fin 17).val).choose 2=91:=by
    change Nat.choose 14 2=91
    exact SmallChoose.choose_14_2
  have C3:(17-1-(3:Fin 17).val).choose 2=78:=by
    change Nat.choose 13 2=78
    exact SmallChoose.choose_13_2
  have C4:(17-1-(4:Fin 17).val).choose 2=66:=by
    change Nat.choose 12 2=66
    exact SmallChoose.choose_12_2
  have C5:(17-1-(5:Fin 17).val).choose 2=55:=by
    change Nat.choose 11 2=55
    exact SmallChoose.choose_11_2
  have C6:(17-1-(6:Fin 17).val).choose 2=45:=by
    change Nat.choose 10 2=45
    exact SmallChoose.choose_10_2
  have C7:(17-1-(7:Fin 17).val).choose 2=36:=by
    change Nat.choose 9 2=36
    exact SmallChoose.choose_9_2
  have C8:(17-1-(8:Fin 17).val).choose 2=28:=by
    change Nat.choose 8 2=28
    exact SmallChoose.choose_8_2
  have C9:(17-1-(9:Fin 17).val).choose 2=21:=by
    change Nat.choose 7 2=21
    exact SmallChoose.choose_7_2
  have C10:(17-1-(10:Fin 17).val).choose 2=15:=by
    change Nat.choose 6 2=15
    exact SmallChoose.choose_6_2
  have C11:(17-1-(11:Fin 17).val).choose 2=10:=by
    change Nat.choose 5 2=10
    exact SmallChoose.choose_5_2
  have C12:(17-1-(12:Fin 17).val).choose 2=6:=by
    change Nat.choose 4 2=6
    exact SmallChoose.choose_4_2
  have C13:(17-1-(13:Fin 17).val).choose 2=3:=by
    change Nat.choose 3 2=3
    exact SmallChoose.choose_3_2
  have C14:(17-1-(14:Fin 17).val).choose 2=1:=by
    change Nat.choose 2 2=1
    exact SmallChoose.choose_2_2
  have C15:(17-1-(15:Fin 17).val).choose 2=0:=by
    change Nat.choose 1 2=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C16:(17-1-(16:Fin 17).val).choose 2=0:=by
    change Nat.choose 0 2=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  rw [enum,Finset.sum_insert (by decide : (0:Fin 17)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (1:Fin 17)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (2:Fin 17)∉({3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (3:Fin 17)∉({4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (4:Fin 17)∉({5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (5:Fin 17)∉({6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (6:Fin 17)∉({7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (7:Fin 17)∉({8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (8:Fin 17)∉({9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (9:Fin 17)∉({10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (10:Fin 17)∉({11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (11:Fin 17)∉({12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (12:Fin 17)∉({13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (13:Fin 17)∉({14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (14:Fin 17)∉({15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (15:Fin 17)∉({16}:Finset (Fin 17))),Finset.sum_singleton]
  simp only [C0,C1,C2,C3,C4,C5,C6,C7,C8,C9,C10,C11,C12,C13,C14,C15,C16,SmallChoose.choose_17_3]
  norm_num <;> ring

theorem rank_weights_17_4 (y:Fin 17→ℝ):
    (∑ i:Fin 17, ((17-1-i.val).choose 3:ℝ)*y i)/(Nat.choose 17 4:ℝ)=(4/17:ℝ)*(y 0) + (13/68:ℝ)*(y 1) + (13/85:ℝ)*(y 2) + (143/1190:ℝ)*(y 3) + (11/119:ℝ)*(y 4) + (33/476:ℝ)*(y 5) + (6/119:ℝ)*(y 6) + (3/85:ℝ)*(y 7) + (2/85:ℝ)*(y 8) + (1/68:ℝ)*(y 9) + (1/119:ℝ)*(y 10) + (1/238:ℝ)*(y 11) + (1/595:ℝ)*(y 12) + (1/2380:ℝ)*(y 13):=by
  have enum:(univ:Finset (Fin 17))=({0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17)):=by decide
  have C0:(17-1-(0:Fin 17).val).choose 3=560:=by
    change Nat.choose 16 3=560
    exact SmallChoose.choose_16_3
  have C1:(17-1-(1:Fin 17).val).choose 3=455:=by
    change Nat.choose 15 3=455
    exact SmallChoose.choose_15_3
  have C2:(17-1-(2:Fin 17).val).choose 3=364:=by
    change Nat.choose 14 3=364
    exact SmallChoose.choose_14_3
  have C3:(17-1-(3:Fin 17).val).choose 3=286:=by
    change Nat.choose 13 3=286
    exact SmallChoose.choose_13_3
  have C4:(17-1-(4:Fin 17).val).choose 3=220:=by
    change Nat.choose 12 3=220
    exact SmallChoose.choose_12_3
  have C5:(17-1-(5:Fin 17).val).choose 3=165:=by
    change Nat.choose 11 3=165
    exact SmallChoose.choose_11_3
  have C6:(17-1-(6:Fin 17).val).choose 3=120:=by
    change Nat.choose 10 3=120
    exact SmallChoose.choose_10_3
  have C7:(17-1-(7:Fin 17).val).choose 3=84:=by
    change Nat.choose 9 3=84
    exact SmallChoose.choose_9_3
  have C8:(17-1-(8:Fin 17).val).choose 3=56:=by
    change Nat.choose 8 3=56
    exact SmallChoose.choose_8_3
  have C9:(17-1-(9:Fin 17).val).choose 3=35:=by
    change Nat.choose 7 3=35
    exact SmallChoose.choose_7_3
  have C10:(17-1-(10:Fin 17).val).choose 3=20:=by
    change Nat.choose 6 3=20
    exact SmallChoose.choose_6_3
  have C11:(17-1-(11:Fin 17).val).choose 3=10:=by
    change Nat.choose 5 3=10
    exact SmallChoose.choose_5_3
  have C12:(17-1-(12:Fin 17).val).choose 3=4:=by
    change Nat.choose 4 3=4
    exact SmallChoose.choose_4_3
  have C13:(17-1-(13:Fin 17).val).choose 3=1:=by
    change Nat.choose 3 3=1
    exact SmallChoose.choose_3_3
  have C14:(17-1-(14:Fin 17).val).choose 3=0:=by
    change Nat.choose 2 3=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C15:(17-1-(15:Fin 17).val).choose 3=0:=by
    change Nat.choose 1 3=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C16:(17-1-(16:Fin 17).val).choose 3=0:=by
    change Nat.choose 0 3=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  rw [enum,Finset.sum_insert (by decide : (0:Fin 17)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (1:Fin 17)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (2:Fin 17)∉({3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (3:Fin 17)∉({4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (4:Fin 17)∉({5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (5:Fin 17)∉({6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (6:Fin 17)∉({7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (7:Fin 17)∉({8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (8:Fin 17)∉({9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (9:Fin 17)∉({10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (10:Fin 17)∉({11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (11:Fin 17)∉({12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (12:Fin 17)∉({13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (13:Fin 17)∉({14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (14:Fin 17)∉({15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (15:Fin 17)∉({16}:Finset (Fin 17))),Finset.sum_singleton]
  simp only [C0,C1,C2,C3,C4,C5,C6,C7,C8,C9,C10,C11,C12,C13,C14,C15,C16,SmallChoose.choose_17_4]
  norm_num <;> ring

theorem rank_weights_17_5 (y:Fin 17→ℝ):
    (∑ i:Fin 17, ((17-1-i.val).choose 4:ℝ)*y i)/(Nat.choose 17 5:ℝ)=(5/17:ℝ)*(y 0) + (15/68:ℝ)*(y 1) + (11/68:ℝ)*(y 2) + (55/476:ℝ)*(y 3) + (495/6188:ℝ)*(y 4) + (165/3094:ℝ)*(y 5) + (15/442:ℝ)*(y 6) + (9/442:ℝ)*(y 7) + (5/442:ℝ)*(y 8) + (5/884:ℝ)*(y 9) + (15/6188:ℝ)*(y 10) + (5/6188:ℝ)*(y 11) + (1/6188:ℝ)*(y 12):=by
  have enum:(univ:Finset (Fin 17))=({0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17)):=by decide
  have C0:(17-1-(0:Fin 17).val).choose 4=1820:=by
    change Nat.choose 16 4=1820
    exact SmallChoose.choose_16_4
  have C1:(17-1-(1:Fin 17).val).choose 4=1365:=by
    change Nat.choose 15 4=1365
    exact SmallChoose.choose_15_4
  have C2:(17-1-(2:Fin 17).val).choose 4=1001:=by
    change Nat.choose 14 4=1001
    exact SmallChoose.choose_14_4
  have C3:(17-1-(3:Fin 17).val).choose 4=715:=by
    change Nat.choose 13 4=715
    exact SmallChoose.choose_13_4
  have C4:(17-1-(4:Fin 17).val).choose 4=495:=by
    change Nat.choose 12 4=495
    exact SmallChoose.choose_12_4
  have C5:(17-1-(5:Fin 17).val).choose 4=330:=by
    change Nat.choose 11 4=330
    exact SmallChoose.choose_11_4
  have C6:(17-1-(6:Fin 17).val).choose 4=210:=by
    change Nat.choose 10 4=210
    exact SmallChoose.choose_10_4
  have C7:(17-1-(7:Fin 17).val).choose 4=126:=by
    change Nat.choose 9 4=126
    exact SmallChoose.choose_9_4
  have C8:(17-1-(8:Fin 17).val).choose 4=70:=by
    change Nat.choose 8 4=70
    exact SmallChoose.choose_8_4
  have C9:(17-1-(9:Fin 17).val).choose 4=35:=by
    change Nat.choose 7 4=35
    exact SmallChoose.choose_7_4
  have C10:(17-1-(10:Fin 17).val).choose 4=15:=by
    change Nat.choose 6 4=15
    exact SmallChoose.choose_6_4
  have C11:(17-1-(11:Fin 17).val).choose 4=5:=by
    change Nat.choose 5 4=5
    exact SmallChoose.choose_5_4
  have C12:(17-1-(12:Fin 17).val).choose 4=1:=by
    change Nat.choose 4 4=1
    exact SmallChoose.choose_4_4
  have C13:(17-1-(13:Fin 17).val).choose 4=0:=by
    change Nat.choose 3 4=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C14:(17-1-(14:Fin 17).val).choose 4=0:=by
    change Nat.choose 2 4=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C15:(17-1-(15:Fin 17).val).choose 4=0:=by
    change Nat.choose 1 4=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C16:(17-1-(16:Fin 17).val).choose 4=0:=by
    change Nat.choose 0 4=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  rw [enum,Finset.sum_insert (by decide : (0:Fin 17)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (1:Fin 17)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (2:Fin 17)∉({3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (3:Fin 17)∉({4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (4:Fin 17)∉({5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (5:Fin 17)∉({6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (6:Fin 17)∉({7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (7:Fin 17)∉({8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (8:Fin 17)∉({9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (9:Fin 17)∉({10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (10:Fin 17)∉({11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (11:Fin 17)∉({12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (12:Fin 17)∉({13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (13:Fin 17)∉({14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (14:Fin 17)∉({15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (15:Fin 17)∉({16}:Finset (Fin 17))),Finset.sum_singleton]
  simp only [C0,C1,C2,C3,C4,C5,C6,C7,C8,C9,C10,C11,C12,C13,C14,C15,C16,SmallChoose.choose_17_5]
  norm_num <;> ring

theorem rank_weights_17_6 (y:Fin 17→ℝ):
    (∑ i:Fin 17, ((17-1-i.val).choose 5:ℝ)*y i)/(Nat.choose 17 6:ℝ)=(6/17:ℝ)*(y 0) + (33/136:ℝ)*(y 1) + (11/68:ℝ)*(y 2) + (99/952:ℝ)*(y 3) + (99/1547:ℝ)*(y 4) + (33/884:ℝ)*(y 5) + (9/442:ℝ)*(y 6) + (9/884:ℝ)*(y 7) + (1/221:ℝ)*(y 8) + (3/1768:ℝ)*(y 9) + (3/6188:ℝ)*(y 10) + (1/12376:ℝ)*(y 11):=by
  have enum:(univ:Finset (Fin 17))=({0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17)):=by decide
  have C0:(17-1-(0:Fin 17).val).choose 5=4368:=by
    change Nat.choose 16 5=4368
    exact SmallChoose.choose_16_5
  have C1:(17-1-(1:Fin 17).val).choose 5=3003:=by
    change Nat.choose 15 5=3003
    exact SmallChoose.choose_15_5
  have C2:(17-1-(2:Fin 17).val).choose 5=2002:=by
    change Nat.choose 14 5=2002
    exact SmallChoose.choose_14_5
  have C3:(17-1-(3:Fin 17).val).choose 5=1287:=by
    change Nat.choose 13 5=1287
    exact SmallChoose.choose_13_5
  have C4:(17-1-(4:Fin 17).val).choose 5=792:=by
    change Nat.choose 12 5=792
    exact SmallChoose.choose_12_5
  have C5:(17-1-(5:Fin 17).val).choose 5=462:=by
    change Nat.choose 11 5=462
    exact SmallChoose.choose_11_5
  have C6:(17-1-(6:Fin 17).val).choose 5=252:=by
    change Nat.choose 10 5=252
    exact SmallChoose.choose_10_5
  have C7:(17-1-(7:Fin 17).val).choose 5=126:=by
    change Nat.choose 9 5=126
    exact SmallChoose.choose_9_5
  have C8:(17-1-(8:Fin 17).val).choose 5=56:=by
    change Nat.choose 8 5=56
    exact SmallChoose.choose_8_5
  have C9:(17-1-(9:Fin 17).val).choose 5=21:=by
    change Nat.choose 7 5=21
    exact SmallChoose.choose_7_5
  have C10:(17-1-(10:Fin 17).val).choose 5=6:=by
    change Nat.choose 6 5=6
    exact SmallChoose.choose_6_5
  have C11:(17-1-(11:Fin 17).val).choose 5=1:=by
    change Nat.choose 5 5=1
    exact SmallChoose.choose_5_5
  have C12:(17-1-(12:Fin 17).val).choose 5=0:=by
    change Nat.choose 4 5=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C13:(17-1-(13:Fin 17).val).choose 5=0:=by
    change Nat.choose 3 5=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C14:(17-1-(14:Fin 17).val).choose 5=0:=by
    change Nat.choose 2 5=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C15:(17-1-(15:Fin 17).val).choose 5=0:=by
    change Nat.choose 1 5=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C16:(17-1-(16:Fin 17).val).choose 5=0:=by
    change Nat.choose 0 5=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  rw [enum,Finset.sum_insert (by decide : (0:Fin 17)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (1:Fin 17)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (2:Fin 17)∉({3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (3:Fin 17)∉({4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (4:Fin 17)∉({5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (5:Fin 17)∉({6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (6:Fin 17)∉({7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (7:Fin 17)∉({8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (8:Fin 17)∉({9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (9:Fin 17)∉({10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (10:Fin 17)∉({11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (11:Fin 17)∉({12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (12:Fin 17)∉({13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (13:Fin 17)∉({14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (14:Fin 17)∉({15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (15:Fin 17)∉({16}:Finset (Fin 17))),Finset.sum_singleton]
  simp only [C0,C1,C2,C3,C4,C5,C6,C7,C8,C9,C10,C11,C12,C13,C14,C15,C16,SmallChoose.choose_17_6]
  norm_num <;> ring

theorem rank_weights_17_7 (y:Fin 17→ℝ):
    (∑ i:Fin 17, ((17-1-i.val).choose 6:ℝ)*y i)/(Nat.choose 17 7:ℝ)=(7/17:ℝ)*(y 0) + (35/136:ℝ)*(y 1) + (21/136:ℝ)*(y 2) + (3/34:ℝ)*(y 3) + (21/442:ℝ)*(y 4) + (21/884:ℝ)*(y 5) + (105/9724:ℝ)*(y 6) + (21/4862:ℝ)*(y 7) + (7/4862:ℝ)*(y 8) + (7/19448:ℝ)*(y 9) + (1/19448:ℝ)*(y 10):=by
  have enum:(univ:Finset (Fin 17))=({0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17)):=by decide
  have C0:(17-1-(0:Fin 17).val).choose 6=8008:=by
    change Nat.choose 16 6=8008
    exact SmallChoose.choose_16_6
  have C1:(17-1-(1:Fin 17).val).choose 6=5005:=by
    change Nat.choose 15 6=5005
    exact SmallChoose.choose_15_6
  have C2:(17-1-(2:Fin 17).val).choose 6=3003:=by
    change Nat.choose 14 6=3003
    exact SmallChoose.choose_14_6
  have C3:(17-1-(3:Fin 17).val).choose 6=1716:=by
    change Nat.choose 13 6=1716
    exact SmallChoose.choose_13_6
  have C4:(17-1-(4:Fin 17).val).choose 6=924:=by
    change Nat.choose 12 6=924
    exact SmallChoose.choose_12_6
  have C5:(17-1-(5:Fin 17).val).choose 6=462:=by
    change Nat.choose 11 6=462
    exact SmallChoose.choose_11_6
  have C6:(17-1-(6:Fin 17).val).choose 6=210:=by
    change Nat.choose 10 6=210
    exact SmallChoose.choose_10_6
  have C7:(17-1-(7:Fin 17).val).choose 6=84:=by
    change Nat.choose 9 6=84
    exact SmallChoose.choose_9_6
  have C8:(17-1-(8:Fin 17).val).choose 6=28:=by
    change Nat.choose 8 6=28
    exact SmallChoose.choose_8_6
  have C9:(17-1-(9:Fin 17).val).choose 6=7:=by
    change Nat.choose 7 6=7
    exact SmallChoose.choose_7_6
  have C10:(17-1-(10:Fin 17).val).choose 6=1:=by
    change Nat.choose 6 6=1
    exact SmallChoose.choose_6_6
  have C11:(17-1-(11:Fin 17).val).choose 6=0:=by
    change Nat.choose 5 6=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C12:(17-1-(12:Fin 17).val).choose 6=0:=by
    change Nat.choose 4 6=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C13:(17-1-(13:Fin 17).val).choose 6=0:=by
    change Nat.choose 3 6=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C14:(17-1-(14:Fin 17).val).choose 6=0:=by
    change Nat.choose 2 6=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C15:(17-1-(15:Fin 17).val).choose 6=0:=by
    change Nat.choose 1 6=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C16:(17-1-(16:Fin 17).val).choose 6=0:=by
    change Nat.choose 0 6=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  rw [enum,Finset.sum_insert (by decide : (0:Fin 17)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (1:Fin 17)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (2:Fin 17)∉({3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (3:Fin 17)∉({4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (4:Fin 17)∉({5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (5:Fin 17)∉({6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (6:Fin 17)∉({7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (7:Fin 17)∉({8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (8:Fin 17)∉({9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (9:Fin 17)∉({10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (10:Fin 17)∉({11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (11:Fin 17)∉({12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (12:Fin 17)∉({13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (13:Fin 17)∉({14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (14:Fin 17)∉({15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (15:Fin 17)∉({16}:Finset (Fin 17))),Finset.sum_singleton]
  simp only [C0,C1,C2,C3,C4,C5,C6,C7,C8,C9,C10,C11,C12,C13,C14,C15,C16,SmallChoose.choose_17_7]
  norm_num <;> ring

theorem rank_weights_17_8 (y:Fin 17→ℝ):
    (∑ i:Fin 17, ((17-1-i.val).choose 7:ℝ)*y i)/(Nat.choose 17 8:ℝ)=(8/17:ℝ)*(y 0) + (9/34:ℝ)*(y 1) + (12/85:ℝ)*(y 2) + (6/85:ℝ)*(y 3) + (36/1105:ℝ)*(y 4) + (3/221:ℝ)*(y 5) + (12/2431:ℝ)*(y 6) + (18/12155:ℝ)*(y 7) + (4/12155:ℝ)*(y 8) + (1/24310:ℝ)*(y 9):=by
  have enum:(univ:Finset (Fin 17))=({0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17)):=by decide
  have C0:(17-1-(0:Fin 17).val).choose 7=11440:=by
    change Nat.choose 16 7=11440
    exact SmallChoose.choose_16_7
  have C1:(17-1-(1:Fin 17).val).choose 7=6435:=by
    change Nat.choose 15 7=6435
    exact SmallChoose.choose_15_7
  have C2:(17-1-(2:Fin 17).val).choose 7=3432:=by
    change Nat.choose 14 7=3432
    exact SmallChoose.choose_14_7
  have C3:(17-1-(3:Fin 17).val).choose 7=1716:=by
    change Nat.choose 13 7=1716
    exact SmallChoose.choose_13_7
  have C4:(17-1-(4:Fin 17).val).choose 7=792:=by
    change Nat.choose 12 7=792
    exact SmallChoose.choose_12_7
  have C5:(17-1-(5:Fin 17).val).choose 7=330:=by
    change Nat.choose 11 7=330
    exact SmallChoose.choose_11_7
  have C6:(17-1-(6:Fin 17).val).choose 7=120:=by
    change Nat.choose 10 7=120
    exact SmallChoose.choose_10_7
  have C7:(17-1-(7:Fin 17).val).choose 7=36:=by
    change Nat.choose 9 7=36
    exact SmallChoose.choose_9_7
  have C8:(17-1-(8:Fin 17).val).choose 7=8:=by
    change Nat.choose 8 7=8
    exact SmallChoose.choose_8_7
  have C9:(17-1-(9:Fin 17).val).choose 7=1:=by
    change Nat.choose 7 7=1
    exact SmallChoose.choose_7_7
  have C10:(17-1-(10:Fin 17).val).choose 7=0:=by
    change Nat.choose 6 7=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C11:(17-1-(11:Fin 17).val).choose 7=0:=by
    change Nat.choose 5 7=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C12:(17-1-(12:Fin 17).val).choose 7=0:=by
    change Nat.choose 4 7=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C13:(17-1-(13:Fin 17).val).choose 7=0:=by
    change Nat.choose 3 7=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C14:(17-1-(14:Fin 17).val).choose 7=0:=by
    change Nat.choose 2 7=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C15:(17-1-(15:Fin 17).val).choose 7=0:=by
    change Nat.choose 1 7=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C16:(17-1-(16:Fin 17).val).choose 7=0:=by
    change Nat.choose 0 7=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  rw [enum,Finset.sum_insert (by decide : (0:Fin 17)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (1:Fin 17)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (2:Fin 17)∉({3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (3:Fin 17)∉({4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (4:Fin 17)∉({5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (5:Fin 17)∉({6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (6:Fin 17)∉({7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (7:Fin 17)∉({8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (8:Fin 17)∉({9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (9:Fin 17)∉({10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (10:Fin 17)∉({11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (11:Fin 17)∉({12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (12:Fin 17)∉({13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (13:Fin 17)∉({14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (14:Fin 17)∉({15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (15:Fin 17)∉({16}:Finset (Fin 17))),Finset.sum_singleton]
  simp only [C0,C1,C2,C3,C4,C5,C6,C7,C8,C9,C10,C11,C12,C13,C14,C15,C16,SmallChoose.choose_17_8]
  norm_num <;> ring

theorem rank_weights_17_9 (y:Fin 17→ℝ):
    (∑ i:Fin 17, ((17-1-i.val).choose 8:ℝ)*y i)/(Nat.choose 17 9:ℝ)=(9/17:ℝ)*(y 0) + (9/34:ℝ)*(y 1) + (21/170:ℝ)*(y 2) + (9/170:ℝ)*(y 3) + (9/442:ℝ)*(y 4) + (3/442:ℝ)*(y 5) + (9/4862:ℝ)*(y 6) + (9/24310:ℝ)*(y 7) + (1/24310:ℝ)*(y 8):=by
  have enum:(univ:Finset (Fin 17))=({0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17)):=by decide
  have C0:(17-1-(0:Fin 17).val).choose 8=12870:=by
    change Nat.choose 16 8=12870
    exact SmallChoose.choose_16_8
  have C1:(17-1-(1:Fin 17).val).choose 8=6435:=by
    change Nat.choose 15 8=6435
    exact SmallChoose.choose_15_8
  have C2:(17-1-(2:Fin 17).val).choose 8=3003:=by
    change Nat.choose 14 8=3003
    exact SmallChoose.choose_14_8
  have C3:(17-1-(3:Fin 17).val).choose 8=1287:=by
    change Nat.choose 13 8=1287
    exact SmallChoose.choose_13_8
  have C4:(17-1-(4:Fin 17).val).choose 8=495:=by
    change Nat.choose 12 8=495
    exact SmallChoose.choose_12_8
  have C5:(17-1-(5:Fin 17).val).choose 8=165:=by
    change Nat.choose 11 8=165
    exact SmallChoose.choose_11_8
  have C6:(17-1-(6:Fin 17).val).choose 8=45:=by
    change Nat.choose 10 8=45
    exact SmallChoose.choose_10_8
  have C7:(17-1-(7:Fin 17).val).choose 8=9:=by
    change Nat.choose 9 8=9
    exact SmallChoose.choose_9_8
  have C8:(17-1-(8:Fin 17).val).choose 8=1:=by
    change Nat.choose 8 8=1
    exact SmallChoose.choose_8_8
  have C9:(17-1-(9:Fin 17).val).choose 8=0:=by
    change Nat.choose 7 8=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C10:(17-1-(10:Fin 17).val).choose 8=0:=by
    change Nat.choose 6 8=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C11:(17-1-(11:Fin 17).val).choose 8=0:=by
    change Nat.choose 5 8=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C12:(17-1-(12:Fin 17).val).choose 8=0:=by
    change Nat.choose 4 8=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C13:(17-1-(13:Fin 17).val).choose 8=0:=by
    change Nat.choose 3 8=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C14:(17-1-(14:Fin 17).val).choose 8=0:=by
    change Nat.choose 2 8=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C15:(17-1-(15:Fin 17).val).choose 8=0:=by
    change Nat.choose 1 8=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C16:(17-1-(16:Fin 17).val).choose 8=0:=by
    change Nat.choose 0 8=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  rw [enum,Finset.sum_insert (by decide : (0:Fin 17)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (1:Fin 17)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (2:Fin 17)∉({3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (3:Fin 17)∉({4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (4:Fin 17)∉({5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (5:Fin 17)∉({6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (6:Fin 17)∉({7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (7:Fin 17)∉({8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (8:Fin 17)∉({9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (9:Fin 17)∉({10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (10:Fin 17)∉({11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (11:Fin 17)∉({12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (12:Fin 17)∉({13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (13:Fin 17)∉({14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (14:Fin 17)∉({15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (15:Fin 17)∉({16}:Finset (Fin 17))),Finset.sum_singleton]
  simp only [C0,C1,C2,C3,C4,C5,C6,C7,C8,C9,C10,C11,C12,C13,C14,C15,C16,SmallChoose.choose_17_9]
  norm_num <;> ring

theorem rank_weights_17_10 (y:Fin 17→ℝ):
    (∑ i:Fin 17, ((17-1-i.val).choose 9:ℝ)*y i)/(Nat.choose 17 10:ℝ)=(10/17:ℝ)*(y 0) + (35/136:ℝ)*(y 1) + (7/68:ℝ)*(y 2) + (5/136:ℝ)*(y 3) + (5/442:ℝ)*(y 4) + (5/1768:ℝ)*(y 5) + (5/9724:ℝ)*(y 6) + (1/19448:ℝ)*(y 7):=by
  have enum:(univ:Finset (Fin 17))=({0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17)):=by decide
  have C0:(17-1-(0:Fin 17).val).choose 9=11440:=by
    change Nat.choose 16 9=11440
    exact SmallChoose.choose_16_9
  have C1:(17-1-(1:Fin 17).val).choose 9=5005:=by
    change Nat.choose 15 9=5005
    exact SmallChoose.choose_15_9
  have C2:(17-1-(2:Fin 17).val).choose 9=2002:=by
    change Nat.choose 14 9=2002
    exact SmallChoose.choose_14_9
  have C3:(17-1-(3:Fin 17).val).choose 9=715:=by
    change Nat.choose 13 9=715
    exact SmallChoose.choose_13_9
  have C4:(17-1-(4:Fin 17).val).choose 9=220:=by
    change Nat.choose 12 9=220
    exact SmallChoose.choose_12_9
  have C5:(17-1-(5:Fin 17).val).choose 9=55:=by
    change Nat.choose 11 9=55
    exact SmallChoose.choose_11_9
  have C6:(17-1-(6:Fin 17).val).choose 9=10:=by
    change Nat.choose 10 9=10
    exact SmallChoose.choose_10_9
  have C7:(17-1-(7:Fin 17).val).choose 9=1:=by
    change Nat.choose 9 9=1
    exact SmallChoose.choose_9_9
  have C8:(17-1-(8:Fin 17).val).choose 9=0:=by
    change Nat.choose 8 9=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C9:(17-1-(9:Fin 17).val).choose 9=0:=by
    change Nat.choose 7 9=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C10:(17-1-(10:Fin 17).val).choose 9=0:=by
    change Nat.choose 6 9=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C11:(17-1-(11:Fin 17).val).choose 9=0:=by
    change Nat.choose 5 9=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C12:(17-1-(12:Fin 17).val).choose 9=0:=by
    change Nat.choose 4 9=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C13:(17-1-(13:Fin 17).val).choose 9=0:=by
    change Nat.choose 3 9=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C14:(17-1-(14:Fin 17).val).choose 9=0:=by
    change Nat.choose 2 9=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C15:(17-1-(15:Fin 17).val).choose 9=0:=by
    change Nat.choose 1 9=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C16:(17-1-(16:Fin 17).val).choose 9=0:=by
    change Nat.choose 0 9=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  rw [enum,Finset.sum_insert (by decide : (0:Fin 17)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (1:Fin 17)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (2:Fin 17)∉({3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (3:Fin 17)∉({4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (4:Fin 17)∉({5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (5:Fin 17)∉({6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (6:Fin 17)∉({7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (7:Fin 17)∉({8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (8:Fin 17)∉({9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (9:Fin 17)∉({10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (10:Fin 17)∉({11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (11:Fin 17)∉({12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (12:Fin 17)∉({13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (13:Fin 17)∉({14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (14:Fin 17)∉({15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (15:Fin 17)∉({16}:Finset (Fin 17))),Finset.sum_singleton]
  simp only [C0,C1,C2,C3,C4,C5,C6,C7,C8,C9,C10,C11,C12,C13,C14,C15,C16,SmallChoose.choose_17_10]
  norm_num <;> ring

theorem rank_weights_17_11 (y:Fin 17→ℝ):
    (∑ i:Fin 17, ((17-1-i.val).choose 10:ℝ)*y i)/(Nat.choose 17 11:ℝ)=(11/17:ℝ)*(y 0) + (33/136:ℝ)*(y 1) + (11/136:ℝ)*(y 2) + (11/476:ℝ)*(y 3) + (33/6188:ℝ)*(y 4) + (11/12376:ℝ)*(y 5) + (1/12376:ℝ)*(y 6):=by
  have enum:(univ:Finset (Fin 17))=({0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17)):=by decide
  have C0:(17-1-(0:Fin 17).val).choose 10=8008:=by
    change Nat.choose 16 10=8008
    exact SmallChoose.choose_16_10
  have C1:(17-1-(1:Fin 17).val).choose 10=3003:=by
    change Nat.choose 15 10=3003
    exact SmallChoose.choose_15_10
  have C2:(17-1-(2:Fin 17).val).choose 10=1001:=by
    change Nat.choose 14 10=1001
    exact SmallChoose.choose_14_10
  have C3:(17-1-(3:Fin 17).val).choose 10=286:=by
    change Nat.choose 13 10=286
    exact SmallChoose.choose_13_10
  have C4:(17-1-(4:Fin 17).val).choose 10=66:=by
    change Nat.choose 12 10=66
    exact SmallChoose.choose_12_10
  have C5:(17-1-(5:Fin 17).val).choose 10=11:=by
    change Nat.choose 11 10=11
    exact SmallChoose.choose_11_10
  have C6:(17-1-(6:Fin 17).val).choose 10=1:=by
    change Nat.choose 10 10=1
    exact SmallChoose.choose_10_10
  have C7:(17-1-(7:Fin 17).val).choose 10=0:=by
    change Nat.choose 9 10=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C8:(17-1-(8:Fin 17).val).choose 10=0:=by
    change Nat.choose 8 10=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C9:(17-1-(9:Fin 17).val).choose 10=0:=by
    change Nat.choose 7 10=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C10:(17-1-(10:Fin 17).val).choose 10=0:=by
    change Nat.choose 6 10=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C11:(17-1-(11:Fin 17).val).choose 10=0:=by
    change Nat.choose 5 10=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C12:(17-1-(12:Fin 17).val).choose 10=0:=by
    change Nat.choose 4 10=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C13:(17-1-(13:Fin 17).val).choose 10=0:=by
    change Nat.choose 3 10=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C14:(17-1-(14:Fin 17).val).choose 10=0:=by
    change Nat.choose 2 10=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C15:(17-1-(15:Fin 17).val).choose 10=0:=by
    change Nat.choose 1 10=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C16:(17-1-(16:Fin 17).val).choose 10=0:=by
    change Nat.choose 0 10=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  rw [enum,Finset.sum_insert (by decide : (0:Fin 17)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (1:Fin 17)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (2:Fin 17)∉({3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (3:Fin 17)∉({4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (4:Fin 17)∉({5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (5:Fin 17)∉({6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (6:Fin 17)∉({7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (7:Fin 17)∉({8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (8:Fin 17)∉({9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (9:Fin 17)∉({10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (10:Fin 17)∉({11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (11:Fin 17)∉({12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (12:Fin 17)∉({13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (13:Fin 17)∉({14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (14:Fin 17)∉({15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (15:Fin 17)∉({16}:Finset (Fin 17))),Finset.sum_singleton]
  simp only [C0,C1,C2,C3,C4,C5,C6,C7,C8,C9,C10,C11,C12,C13,C14,C15,C16,SmallChoose.choose_17_11]
  norm_num <;> ring

theorem rank_weights_17_12 (y:Fin 17→ℝ):
    (∑ i:Fin 17, ((17-1-i.val).choose 11:ℝ)*y i)/(Nat.choose 17 12:ℝ)=(12/17:ℝ)*(y 0) + (15/68:ℝ)*(y 1) + (1/17:ℝ)*(y 2) + (3/238:ℝ)*(y 3) + (3/1547:ℝ)*(y 4) + (1/6188:ℝ)*(y 5):=by
  have enum:(univ:Finset (Fin 17))=({0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17)):=by decide
  have C0:(17-1-(0:Fin 17).val).choose 11=4368:=by
    change Nat.choose 16 11=4368
    exact SmallChoose.choose_16_11
  have C1:(17-1-(1:Fin 17).val).choose 11=1365:=by
    change Nat.choose 15 11=1365
    exact SmallChoose.choose_15_11
  have C2:(17-1-(2:Fin 17).val).choose 11=364:=by
    change Nat.choose 14 11=364
    exact SmallChoose.choose_14_11
  have C3:(17-1-(3:Fin 17).val).choose 11=78:=by
    change Nat.choose 13 11=78
    exact SmallChoose.choose_13_11
  have C4:(17-1-(4:Fin 17).val).choose 11=12:=by
    change Nat.choose 12 11=12
    exact SmallChoose.choose_12_11
  have C5:(17-1-(5:Fin 17).val).choose 11=1:=by
    change Nat.choose 11 11=1
    exact SmallChoose.choose_11_11
  have C6:(17-1-(6:Fin 17).val).choose 11=0:=by
    change Nat.choose 10 11=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C7:(17-1-(7:Fin 17).val).choose 11=0:=by
    change Nat.choose 9 11=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C8:(17-1-(8:Fin 17).val).choose 11=0:=by
    change Nat.choose 8 11=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C9:(17-1-(9:Fin 17).val).choose 11=0:=by
    change Nat.choose 7 11=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C10:(17-1-(10:Fin 17).val).choose 11=0:=by
    change Nat.choose 6 11=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C11:(17-1-(11:Fin 17).val).choose 11=0:=by
    change Nat.choose 5 11=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C12:(17-1-(12:Fin 17).val).choose 11=0:=by
    change Nat.choose 4 11=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C13:(17-1-(13:Fin 17).val).choose 11=0:=by
    change Nat.choose 3 11=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C14:(17-1-(14:Fin 17).val).choose 11=0:=by
    change Nat.choose 2 11=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C15:(17-1-(15:Fin 17).val).choose 11=0:=by
    change Nat.choose 1 11=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C16:(17-1-(16:Fin 17).val).choose 11=0:=by
    change Nat.choose 0 11=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  rw [enum,Finset.sum_insert (by decide : (0:Fin 17)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (1:Fin 17)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (2:Fin 17)∉({3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (3:Fin 17)∉({4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (4:Fin 17)∉({5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (5:Fin 17)∉({6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (6:Fin 17)∉({7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (7:Fin 17)∉({8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (8:Fin 17)∉({9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (9:Fin 17)∉({10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (10:Fin 17)∉({11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (11:Fin 17)∉({12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (12:Fin 17)∉({13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (13:Fin 17)∉({14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (14:Fin 17)∉({15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (15:Fin 17)∉({16}:Finset (Fin 17))),Finset.sum_singleton]
  simp only [C0,C1,C2,C3,C4,C5,C6,C7,C8,C9,C10,C11,C12,C13,C14,C15,C16,SmallChoose.choose_17_12]
  norm_num <;> ring

theorem rank_weights_17_13 (y:Fin 17→ℝ):
    (∑ i:Fin 17, ((17-1-i.val).choose 12:ℝ)*y i)/(Nat.choose 17 13:ℝ)=(13/17:ℝ)*(y 0) + (13/68:ℝ)*(y 1) + (13/340:ℝ)*(y 2) + (13/2380:ℝ)*(y 3) + (1/2380:ℝ)*(y 4):=by
  have enum:(univ:Finset (Fin 17))=({0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17)):=by decide
  have C0:(17-1-(0:Fin 17).val).choose 12=1820:=by
    change Nat.choose 16 12=1820
    exact SmallChoose.choose_16_12
  have C1:(17-1-(1:Fin 17).val).choose 12=455:=by
    change Nat.choose 15 12=455
    exact SmallChoose.choose_15_12
  have C2:(17-1-(2:Fin 17).val).choose 12=91:=by
    change Nat.choose 14 12=91
    exact SmallChoose.choose_14_12
  have C3:(17-1-(3:Fin 17).val).choose 12=13:=by
    change Nat.choose 13 12=13
    exact SmallChoose.choose_13_12
  have C4:(17-1-(4:Fin 17).val).choose 12=1:=by
    change Nat.choose 12 12=1
    exact SmallChoose.choose_12_12
  have C5:(17-1-(5:Fin 17).val).choose 12=0:=by
    change Nat.choose 11 12=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C6:(17-1-(6:Fin 17).val).choose 12=0:=by
    change Nat.choose 10 12=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C7:(17-1-(7:Fin 17).val).choose 12=0:=by
    change Nat.choose 9 12=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C8:(17-1-(8:Fin 17).val).choose 12=0:=by
    change Nat.choose 8 12=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C9:(17-1-(9:Fin 17).val).choose 12=0:=by
    change Nat.choose 7 12=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C10:(17-1-(10:Fin 17).val).choose 12=0:=by
    change Nat.choose 6 12=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C11:(17-1-(11:Fin 17).val).choose 12=0:=by
    change Nat.choose 5 12=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C12:(17-1-(12:Fin 17).val).choose 12=0:=by
    change Nat.choose 4 12=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C13:(17-1-(13:Fin 17).val).choose 12=0:=by
    change Nat.choose 3 12=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C14:(17-1-(14:Fin 17).val).choose 12=0:=by
    change Nat.choose 2 12=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C15:(17-1-(15:Fin 17).val).choose 12=0:=by
    change Nat.choose 1 12=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C16:(17-1-(16:Fin 17).val).choose 12=0:=by
    change Nat.choose 0 12=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  rw [enum,Finset.sum_insert (by decide : (0:Fin 17)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (1:Fin 17)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (2:Fin 17)∉({3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (3:Fin 17)∉({4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (4:Fin 17)∉({5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (5:Fin 17)∉({6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (6:Fin 17)∉({7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (7:Fin 17)∉({8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (8:Fin 17)∉({9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (9:Fin 17)∉({10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (10:Fin 17)∉({11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (11:Fin 17)∉({12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (12:Fin 17)∉({13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (13:Fin 17)∉({14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (14:Fin 17)∉({15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (15:Fin 17)∉({16}:Finset (Fin 17))),Finset.sum_singleton]
  simp only [C0,C1,C2,C3,C4,C5,C6,C7,C8,C9,C10,C11,C12,C13,C14,C15,C16,SmallChoose.choose_17_13]
  norm_num <;> ring

theorem rank_weights_17_14 (y:Fin 17→ℝ):
    (∑ i:Fin 17, ((17-1-i.val).choose 13:ℝ)*y i)/(Nat.choose 17 14:ℝ)=(14/17:ℝ)*(y 0) + (21/136:ℝ)*(y 1) + (7/340:ℝ)*(y 2) + (1/680:ℝ)*(y 3):=by
  have enum:(univ:Finset (Fin 17))=({0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17)):=by decide
  have C0:(17-1-(0:Fin 17).val).choose 13=560:=by
    change Nat.choose 16 13=560
    exact SmallChoose.choose_16_13
  have C1:(17-1-(1:Fin 17).val).choose 13=105:=by
    change Nat.choose 15 13=105
    exact SmallChoose.choose_15_13
  have C2:(17-1-(2:Fin 17).val).choose 13=14:=by
    change Nat.choose 14 13=14
    exact SmallChoose.choose_14_13
  have C3:(17-1-(3:Fin 17).val).choose 13=1:=by
    change Nat.choose 13 13=1
    exact SmallChoose.choose_13_13
  have C4:(17-1-(4:Fin 17).val).choose 13=0:=by
    change Nat.choose 12 13=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C5:(17-1-(5:Fin 17).val).choose 13=0:=by
    change Nat.choose 11 13=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C6:(17-1-(6:Fin 17).val).choose 13=0:=by
    change Nat.choose 10 13=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C7:(17-1-(7:Fin 17).val).choose 13=0:=by
    change Nat.choose 9 13=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C8:(17-1-(8:Fin 17).val).choose 13=0:=by
    change Nat.choose 8 13=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C9:(17-1-(9:Fin 17).val).choose 13=0:=by
    change Nat.choose 7 13=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C10:(17-1-(10:Fin 17).val).choose 13=0:=by
    change Nat.choose 6 13=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C11:(17-1-(11:Fin 17).val).choose 13=0:=by
    change Nat.choose 5 13=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C12:(17-1-(12:Fin 17).val).choose 13=0:=by
    change Nat.choose 4 13=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C13:(17-1-(13:Fin 17).val).choose 13=0:=by
    change Nat.choose 3 13=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C14:(17-1-(14:Fin 17).val).choose 13=0:=by
    change Nat.choose 2 13=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C15:(17-1-(15:Fin 17).val).choose 13=0:=by
    change Nat.choose 1 13=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C16:(17-1-(16:Fin 17).val).choose 13=0:=by
    change Nat.choose 0 13=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  rw [enum,Finset.sum_insert (by decide : (0:Fin 17)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (1:Fin 17)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (2:Fin 17)∉({3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (3:Fin 17)∉({4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (4:Fin 17)∉({5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (5:Fin 17)∉({6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (6:Fin 17)∉({7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (7:Fin 17)∉({8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (8:Fin 17)∉({9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (9:Fin 17)∉({10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (10:Fin 17)∉({11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (11:Fin 17)∉({12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (12:Fin 17)∉({13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (13:Fin 17)∉({14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (14:Fin 17)∉({15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (15:Fin 17)∉({16}:Finset (Fin 17))),Finset.sum_singleton]
  simp only [C0,C1,C2,C3,C4,C5,C6,C7,C8,C9,C10,C11,C12,C13,C14,C15,C16,SmallChoose.choose_17_14]
  norm_num <;> ring

theorem rank_weights_17_15 (y:Fin 17→ℝ):
    (∑ i:Fin 17, ((17-1-i.val).choose 14:ℝ)*y i)/(Nat.choose 17 15:ℝ)=(15/17:ℝ)*(y 0) + (15/136:ℝ)*(y 1) + (1/136:ℝ)*(y 2):=by
  have enum:(univ:Finset (Fin 17))=({0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17)):=by decide
  have C0:(17-1-(0:Fin 17).val).choose 14=120:=by
    change Nat.choose 16 14=120
    exact SmallChoose.choose_16_14
  have C1:(17-1-(1:Fin 17).val).choose 14=15:=by
    change Nat.choose 15 14=15
    exact SmallChoose.choose_15_14
  have C2:(17-1-(2:Fin 17).val).choose 14=1:=by
    change Nat.choose 14 14=1
    exact SmallChoose.choose_14_14
  have C3:(17-1-(3:Fin 17).val).choose 14=0:=by
    change Nat.choose 13 14=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C4:(17-1-(4:Fin 17).val).choose 14=0:=by
    change Nat.choose 12 14=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C5:(17-1-(5:Fin 17).val).choose 14=0:=by
    change Nat.choose 11 14=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C6:(17-1-(6:Fin 17).val).choose 14=0:=by
    change Nat.choose 10 14=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C7:(17-1-(7:Fin 17).val).choose 14=0:=by
    change Nat.choose 9 14=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C8:(17-1-(8:Fin 17).val).choose 14=0:=by
    change Nat.choose 8 14=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C9:(17-1-(9:Fin 17).val).choose 14=0:=by
    change Nat.choose 7 14=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C10:(17-1-(10:Fin 17).val).choose 14=0:=by
    change Nat.choose 6 14=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C11:(17-1-(11:Fin 17).val).choose 14=0:=by
    change Nat.choose 5 14=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C12:(17-1-(12:Fin 17).val).choose 14=0:=by
    change Nat.choose 4 14=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C13:(17-1-(13:Fin 17).val).choose 14=0:=by
    change Nat.choose 3 14=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C14:(17-1-(14:Fin 17).val).choose 14=0:=by
    change Nat.choose 2 14=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C15:(17-1-(15:Fin 17).val).choose 14=0:=by
    change Nat.choose 1 14=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C16:(17-1-(16:Fin 17).val).choose 14=0:=by
    change Nat.choose 0 14=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  rw [enum,Finset.sum_insert (by decide : (0:Fin 17)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (1:Fin 17)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (2:Fin 17)∉({3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (3:Fin 17)∉({4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (4:Fin 17)∉({5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (5:Fin 17)∉({6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (6:Fin 17)∉({7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (7:Fin 17)∉({8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (8:Fin 17)∉({9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (9:Fin 17)∉({10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (10:Fin 17)∉({11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (11:Fin 17)∉({12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (12:Fin 17)∉({13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (13:Fin 17)∉({14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (14:Fin 17)∉({15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (15:Fin 17)∉({16}:Finset (Fin 17))),Finset.sum_singleton]
  simp only [C0,C1,C2,C3,C4,C5,C6,C7,C8,C9,C10,C11,C12,C13,C14,C15,C16,SmallChoose.choose_17_15]
  norm_num <;> ring

theorem rank_weights_17_16 (y:Fin 17→ℝ):
    (∑ i:Fin 17, ((17-1-i.val).choose 15:ℝ)*y i)/(Nat.choose 17 16:ℝ)=(16/17:ℝ)*(y 0) + (1/17:ℝ)*(y 1):=by
  have enum:(univ:Finset (Fin 17))=({0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17)):=by decide
  have C0:(17-1-(0:Fin 17).val).choose 15=16:=by
    change Nat.choose 16 15=16
    exact SmallChoose.choose_16_15
  have C1:(17-1-(1:Fin 17).val).choose 15=1:=by
    change Nat.choose 15 15=1
    exact SmallChoose.choose_15_15
  have C2:(17-1-(2:Fin 17).val).choose 15=0:=by
    change Nat.choose 14 15=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C3:(17-1-(3:Fin 17).val).choose 15=0:=by
    change Nat.choose 13 15=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C4:(17-1-(4:Fin 17).val).choose 15=0:=by
    change Nat.choose 12 15=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C5:(17-1-(5:Fin 17).val).choose 15=0:=by
    change Nat.choose 11 15=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C6:(17-1-(6:Fin 17).val).choose 15=0:=by
    change Nat.choose 10 15=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C7:(17-1-(7:Fin 17).val).choose 15=0:=by
    change Nat.choose 9 15=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C8:(17-1-(8:Fin 17).val).choose 15=0:=by
    change Nat.choose 8 15=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C9:(17-1-(9:Fin 17).val).choose 15=0:=by
    change Nat.choose 7 15=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C10:(17-1-(10:Fin 17).val).choose 15=0:=by
    change Nat.choose 6 15=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C11:(17-1-(11:Fin 17).val).choose 15=0:=by
    change Nat.choose 5 15=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C12:(17-1-(12:Fin 17).val).choose 15=0:=by
    change Nat.choose 4 15=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C13:(17-1-(13:Fin 17).val).choose 15=0:=by
    change Nat.choose 3 15=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C14:(17-1-(14:Fin 17).val).choose 15=0:=by
    change Nat.choose 2 15=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C15:(17-1-(15:Fin 17).val).choose 15=0:=by
    change Nat.choose 1 15=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C16:(17-1-(16:Fin 17).val).choose 15=0:=by
    change Nat.choose 0 15=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  rw [enum,Finset.sum_insert (by decide : (0:Fin 17)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (1:Fin 17)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (2:Fin 17)∉({3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (3:Fin 17)∉({4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (4:Fin 17)∉({5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (5:Fin 17)∉({6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (6:Fin 17)∉({7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (7:Fin 17)∉({8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (8:Fin 17)∉({9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (9:Fin 17)∉({10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (10:Fin 17)∉({11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (11:Fin 17)∉({12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (12:Fin 17)∉({13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (13:Fin 17)∉({14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (14:Fin 17)∉({15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (15:Fin 17)∉({16}:Finset (Fin 17))),Finset.sum_singleton]
  simp only [C0,C1,C2,C3,C4,C5,C6,C7,C8,C9,C10,C11,C12,C13,C14,C15,C16,SmallChoose.choose_17_16]
  norm_num <;> ring

theorem rank_weights_17_17 (y:Fin 17→ℝ):
    (∑ i:Fin 17, ((17-1-i.val).choose 16:ℝ)*y i)/(Nat.choose 17 17:ℝ)=(y 0):=by
  have enum:(univ:Finset (Fin 17))=({0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17)):=by decide
  have C0:(17-1-(0:Fin 17).val).choose 16=1:=by
    change Nat.choose 16 16=1
    exact SmallChoose.choose_16_16
  have C1:(17-1-(1:Fin 17).val).choose 16=0:=by
    change Nat.choose 15 16=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C2:(17-1-(2:Fin 17).val).choose 16=0:=by
    change Nat.choose 14 16=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C3:(17-1-(3:Fin 17).val).choose 16=0:=by
    change Nat.choose 13 16=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C4:(17-1-(4:Fin 17).val).choose 16=0:=by
    change Nat.choose 12 16=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C5:(17-1-(5:Fin 17).val).choose 16=0:=by
    change Nat.choose 11 16=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C6:(17-1-(6:Fin 17).val).choose 16=0:=by
    change Nat.choose 10 16=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C7:(17-1-(7:Fin 17).val).choose 16=0:=by
    change Nat.choose 9 16=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C8:(17-1-(8:Fin 17).val).choose 16=0:=by
    change Nat.choose 8 16=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C9:(17-1-(9:Fin 17).val).choose 16=0:=by
    change Nat.choose 7 16=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C10:(17-1-(10:Fin 17).val).choose 16=0:=by
    change Nat.choose 6 16=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C11:(17-1-(11:Fin 17).val).choose 16=0:=by
    change Nat.choose 5 16=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C12:(17-1-(12:Fin 17).val).choose 16=0:=by
    change Nat.choose 4 16=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C13:(17-1-(13:Fin 17).val).choose 16=0:=by
    change Nat.choose 3 16=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C14:(17-1-(14:Fin 17).val).choose 16=0:=by
    change Nat.choose 2 16=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C15:(17-1-(15:Fin 17).val).choose 16=0:=by
    change Nat.choose 1 16=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  have C16:(17-1-(16:Fin 17).val).choose 16=0:=by
    change Nat.choose 0 16=0
    exact Nat.choose_eq_zero_of_lt (by decide)
  rw [enum,Finset.sum_insert (by decide : (0:Fin 17)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (1:Fin 17)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (2:Fin 17)∉({3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (3:Fin 17)∉({4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (4:Fin 17)∉({5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (5:Fin 17)∉({6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (6:Fin 17)∉({7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (7:Fin 17)∉({8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (8:Fin 17)∉({9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (9:Fin 17)∉({10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (10:Fin 17)∉({11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (11:Fin 17)∉({12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (12:Fin 17)∉({13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (13:Fin 17)∉({14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (14:Fin 17)∉({15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (15:Fin 17)∉({16}:Finset (Fin 17))),Finset.sum_singleton]
  simp only [C0,C1,C2,C3,C4,C5,C6,C7,C8,C9,C10,C11,C12,C13,C14,C15,C16,SmallChoose.choose_17_17]
  norm_num <;> ring

end
end HeterogeneousSure
end OrderValue
