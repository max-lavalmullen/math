import Mathlib.Data.Nat.Choose.Basic
namespace OrderValue
namespace HeterogeneousSure
namespace SmallChoose
@[simp] theorem choose_0_0 : Nat.choose 0 0 = 1 := by simp
@[simp] theorem choose_1_0 : Nat.choose 1 0 = 1 := by simp
@[simp] theorem choose_1_1 : Nat.choose 1 1 = 1 := by simp
@[simp] theorem choose_2_0 : Nat.choose 2 0 = 1 := by simp
@[simp] theorem choose_2_1 : Nat.choose 2 1 = 2 := by rw [Nat.choose_succ_succ,choose_1_0,choose_1_1] <;> decide
@[simp] theorem choose_2_2 : Nat.choose 2 2 = 1 := by simp
@[simp] theorem choose_3_0 : Nat.choose 3 0 = 1 := by simp
@[simp] theorem choose_3_1 : Nat.choose 3 1 = 3 := by rw [Nat.choose_succ_succ,choose_2_0,choose_2_1] <;> decide
@[simp] theorem choose_3_2 : Nat.choose 3 2 = 3 := by rw [Nat.choose_succ_succ,choose_2_1,choose_2_2] <;> decide
@[simp] theorem choose_3_3 : Nat.choose 3 3 = 1 := by simp
@[simp] theorem choose_4_0 : Nat.choose 4 0 = 1 := by simp
@[simp] theorem choose_4_1 : Nat.choose 4 1 = 4 := by rw [Nat.choose_succ_succ,choose_3_0,choose_3_1] <;> decide
@[simp] theorem choose_4_2 : Nat.choose 4 2 = 6 := by rw [Nat.choose_succ_succ,choose_3_1,choose_3_2] <;> decide
@[simp] theorem choose_4_3 : Nat.choose 4 3 = 4 := by rw [Nat.choose_succ_succ,choose_3_2,choose_3_3] <;> decide
@[simp] theorem choose_4_4 : Nat.choose 4 4 = 1 := by simp
@[simp] theorem choose_5_0 : Nat.choose 5 0 = 1 := by simp
@[simp] theorem choose_5_1 : Nat.choose 5 1 = 5 := by rw [Nat.choose_succ_succ,choose_4_0,choose_4_1] <;> decide
@[simp] theorem choose_5_2 : Nat.choose 5 2 = 10 := by rw [Nat.choose_succ_succ,choose_4_1,choose_4_2] <;> decide
@[simp] theorem choose_5_3 : Nat.choose 5 3 = 10 := by rw [Nat.choose_succ_succ,choose_4_2,choose_4_3] <;> decide
@[simp] theorem choose_5_4 : Nat.choose 5 4 = 5 := by rw [Nat.choose_succ_succ,choose_4_3,choose_4_4] <;> decide
@[simp] theorem choose_5_5 : Nat.choose 5 5 = 1 := by simp
@[simp] theorem choose_6_0 : Nat.choose 6 0 = 1 := by simp
@[simp] theorem choose_6_1 : Nat.choose 6 1 = 6 := by rw [Nat.choose_succ_succ,choose_5_0,choose_5_1] <;> decide
@[simp] theorem choose_6_2 : Nat.choose 6 2 = 15 := by rw [Nat.choose_succ_succ,choose_5_1,choose_5_2] <;> decide
@[simp] theorem choose_6_3 : Nat.choose 6 3 = 20 := by rw [Nat.choose_succ_succ,choose_5_2,choose_5_3] <;> decide
@[simp] theorem choose_6_4 : Nat.choose 6 4 = 15 := by rw [Nat.choose_succ_succ,choose_5_3,choose_5_4] <;> decide
@[simp] theorem choose_6_5 : Nat.choose 6 5 = 6 := by rw [Nat.choose_succ_succ,choose_5_4,choose_5_5] <;> decide
@[simp] theorem choose_6_6 : Nat.choose 6 6 = 1 := by simp
@[simp] theorem choose_7_0 : Nat.choose 7 0 = 1 := by simp
@[simp] theorem choose_7_1 : Nat.choose 7 1 = 7 := by rw [Nat.choose_succ_succ,choose_6_0,choose_6_1] <;> decide
@[simp] theorem choose_7_2 : Nat.choose 7 2 = 21 := by rw [Nat.choose_succ_succ,choose_6_1,choose_6_2] <;> decide
@[simp] theorem choose_7_3 : Nat.choose 7 3 = 35 := by rw [Nat.choose_succ_succ,choose_6_2,choose_6_3] <;> decide
@[simp] theorem choose_7_4 : Nat.choose 7 4 = 35 := by rw [Nat.choose_succ_succ,choose_6_3,choose_6_4] <;> decide
@[simp] theorem choose_7_5 : Nat.choose 7 5 = 21 := by rw [Nat.choose_succ_succ,choose_6_4,choose_6_5] <;> decide
@[simp] theorem choose_7_6 : Nat.choose 7 6 = 7 := by rw [Nat.choose_succ_succ,choose_6_5,choose_6_6] <;> decide
@[simp] theorem choose_7_7 : Nat.choose 7 7 = 1 := by simp
@[simp] theorem choose_8_0 : Nat.choose 8 0 = 1 := by simp
@[simp] theorem choose_8_1 : Nat.choose 8 1 = 8 := by rw [Nat.choose_succ_succ,choose_7_0,choose_7_1] <;> decide
@[simp] theorem choose_8_2 : Nat.choose 8 2 = 28 := by rw [Nat.choose_succ_succ,choose_7_1,choose_7_2] <;> decide
@[simp] theorem choose_8_3 : Nat.choose 8 3 = 56 := by rw [Nat.choose_succ_succ,choose_7_2,choose_7_3] <;> decide
@[simp] theorem choose_8_4 : Nat.choose 8 4 = 70 := by rw [Nat.choose_succ_succ,choose_7_3,choose_7_4] <;> decide
@[simp] theorem choose_8_5 : Nat.choose 8 5 = 56 := by rw [Nat.choose_succ_succ,choose_7_4,choose_7_5] <;> decide
@[simp] theorem choose_8_6 : Nat.choose 8 6 = 28 := by rw [Nat.choose_succ_succ,choose_7_5,choose_7_6] <;> decide
@[simp] theorem choose_8_7 : Nat.choose 8 7 = 8 := by rw [Nat.choose_succ_succ,choose_7_6,choose_7_7] <;> decide
@[simp] theorem choose_8_8 : Nat.choose 8 8 = 1 := by simp
@[simp] theorem choose_9_0 : Nat.choose 9 0 = 1 := by simp
@[simp] theorem choose_9_1 : Nat.choose 9 1 = 9 := by rw [Nat.choose_succ_succ,choose_8_0,choose_8_1] <;> decide
@[simp] theorem choose_9_2 : Nat.choose 9 2 = 36 := by rw [Nat.choose_succ_succ,choose_8_1,choose_8_2] <;> decide
@[simp] theorem choose_9_3 : Nat.choose 9 3 = 84 := by rw [Nat.choose_succ_succ,choose_8_2,choose_8_3] <;> decide
@[simp] theorem choose_9_4 : Nat.choose 9 4 = 126 := by rw [Nat.choose_succ_succ,choose_8_3,choose_8_4] <;> decide
@[simp] theorem choose_9_5 : Nat.choose 9 5 = 126 := by rw [Nat.choose_succ_succ,choose_8_4,choose_8_5] <;> decide
@[simp] theorem choose_9_6 : Nat.choose 9 6 = 84 := by rw [Nat.choose_succ_succ,choose_8_5,choose_8_6] <;> decide
@[simp] theorem choose_9_7 : Nat.choose 9 7 = 36 := by rw [Nat.choose_succ_succ,choose_8_6,choose_8_7] <;> decide
@[simp] theorem choose_9_8 : Nat.choose 9 8 = 9 := by rw [Nat.choose_succ_succ,choose_8_7,choose_8_8] <;> decide
@[simp] theorem choose_9_9 : Nat.choose 9 9 = 1 := by simp
@[simp] theorem choose_10_0 : Nat.choose 10 0 = 1 := by simp
@[simp] theorem choose_10_1 : Nat.choose 10 1 = 10 := by rw [Nat.choose_succ_succ,choose_9_0,choose_9_1] <;> decide
@[simp] theorem choose_10_2 : Nat.choose 10 2 = 45 := by rw [Nat.choose_succ_succ,choose_9_1,choose_9_2] <;> decide
@[simp] theorem choose_10_3 : Nat.choose 10 3 = 120 := by rw [Nat.choose_succ_succ,choose_9_2,choose_9_3] <;> decide
@[simp] theorem choose_10_4 : Nat.choose 10 4 = 210 := by rw [Nat.choose_succ_succ,choose_9_3,choose_9_4] <;> decide
@[simp] theorem choose_10_5 : Nat.choose 10 5 = 252 := by rw [Nat.choose_succ_succ,choose_9_4,choose_9_5] <;> decide
@[simp] theorem choose_10_6 : Nat.choose 10 6 = 210 := by rw [Nat.choose_succ_succ,choose_9_5,choose_9_6] <;> decide
@[simp] theorem choose_10_7 : Nat.choose 10 7 = 120 := by rw [Nat.choose_succ_succ,choose_9_6,choose_9_7] <;> decide
@[simp] theorem choose_10_8 : Nat.choose 10 8 = 45 := by rw [Nat.choose_succ_succ,choose_9_7,choose_9_8] <;> decide
@[simp] theorem choose_10_9 : Nat.choose 10 9 = 10 := by rw [Nat.choose_succ_succ,choose_9_8,choose_9_9] <;> decide
@[simp] theorem choose_10_10 : Nat.choose 10 10 = 1 := by simp
@[simp] theorem choose_11_0 : Nat.choose 11 0 = 1 := by simp
@[simp] theorem choose_11_1 : Nat.choose 11 1 = 11 := by rw [Nat.choose_succ_succ,choose_10_0,choose_10_1] <;> decide
@[simp] theorem choose_11_2 : Nat.choose 11 2 = 55 := by rw [Nat.choose_succ_succ,choose_10_1,choose_10_2] <;> decide
@[simp] theorem choose_11_3 : Nat.choose 11 3 = 165 := by rw [Nat.choose_succ_succ,choose_10_2,choose_10_3] <;> decide
@[simp] theorem choose_11_4 : Nat.choose 11 4 = 330 := by rw [Nat.choose_succ_succ,choose_10_3,choose_10_4] <;> decide
@[simp] theorem choose_11_5 : Nat.choose 11 5 = 462 := by rw [Nat.choose_succ_succ,choose_10_4,choose_10_5] <;> decide
@[simp] theorem choose_11_6 : Nat.choose 11 6 = 462 := by rw [Nat.choose_succ_succ,choose_10_5,choose_10_6] <;> decide
@[simp] theorem choose_11_7 : Nat.choose 11 7 = 330 := by rw [Nat.choose_succ_succ,choose_10_6,choose_10_7] <;> decide
@[simp] theorem choose_11_8 : Nat.choose 11 8 = 165 := by rw [Nat.choose_succ_succ,choose_10_7,choose_10_8] <;> decide
@[simp] theorem choose_11_9 : Nat.choose 11 9 = 55 := by rw [Nat.choose_succ_succ,choose_10_8,choose_10_9] <;> decide
@[simp] theorem choose_11_10 : Nat.choose 11 10 = 11 := by rw [Nat.choose_succ_succ,choose_10_9,choose_10_10] <;> decide
@[simp] theorem choose_11_11 : Nat.choose 11 11 = 1 := by simp
@[simp] theorem choose_12_0 : Nat.choose 12 0 = 1 := by simp
@[simp] theorem choose_12_1 : Nat.choose 12 1 = 12 := by rw [Nat.choose_succ_succ,choose_11_0,choose_11_1] <;> decide
@[simp] theorem choose_12_2 : Nat.choose 12 2 = 66 := by rw [Nat.choose_succ_succ,choose_11_1,choose_11_2] <;> decide
@[simp] theorem choose_12_3 : Nat.choose 12 3 = 220 := by rw [Nat.choose_succ_succ,choose_11_2,choose_11_3] <;> decide
@[simp] theorem choose_12_4 : Nat.choose 12 4 = 495 := by rw [Nat.choose_succ_succ,choose_11_3,choose_11_4] <;> decide
@[simp] theorem choose_12_5 : Nat.choose 12 5 = 792 := by rw [Nat.choose_succ_succ,choose_11_4,choose_11_5] <;> decide
@[simp] theorem choose_12_6 : Nat.choose 12 6 = 924 := by rw [Nat.choose_succ_succ,choose_11_5,choose_11_6] <;> decide
@[simp] theorem choose_12_7 : Nat.choose 12 7 = 792 := by rw [Nat.choose_succ_succ,choose_11_6,choose_11_7] <;> decide
@[simp] theorem choose_12_8 : Nat.choose 12 8 = 495 := by rw [Nat.choose_succ_succ,choose_11_7,choose_11_8] <;> decide
@[simp] theorem choose_12_9 : Nat.choose 12 9 = 220 := by rw [Nat.choose_succ_succ,choose_11_8,choose_11_9] <;> decide
@[simp] theorem choose_12_10 : Nat.choose 12 10 = 66 := by rw [Nat.choose_succ_succ,choose_11_9,choose_11_10] <;> decide
@[simp] theorem choose_12_11 : Nat.choose 12 11 = 12 := by rw [Nat.choose_succ_succ,choose_11_10,choose_11_11] <;> decide
@[simp] theorem choose_12_12 : Nat.choose 12 12 = 1 := by simp
@[simp] theorem choose_13_0 : Nat.choose 13 0 = 1 := by simp
@[simp] theorem choose_13_1 : Nat.choose 13 1 = 13 := by rw [Nat.choose_succ_succ,choose_12_0,choose_12_1] <;> decide
@[simp] theorem choose_13_2 : Nat.choose 13 2 = 78 := by rw [Nat.choose_succ_succ,choose_12_1,choose_12_2] <;> decide
@[simp] theorem choose_13_3 : Nat.choose 13 3 = 286 := by rw [Nat.choose_succ_succ,choose_12_2,choose_12_3] <;> decide
@[simp] theorem choose_13_4 : Nat.choose 13 4 = 715 := by rw [Nat.choose_succ_succ,choose_12_3,choose_12_4] <;> decide
@[simp] theorem choose_13_5 : Nat.choose 13 5 = 1287 := by rw [Nat.choose_succ_succ,choose_12_4,choose_12_5] <;> decide
@[simp] theorem choose_13_6 : Nat.choose 13 6 = 1716 := by rw [Nat.choose_succ_succ,choose_12_5,choose_12_6] <;> decide
@[simp] theorem choose_13_7 : Nat.choose 13 7 = 1716 := by rw [Nat.choose_succ_succ,choose_12_6,choose_12_7] <;> decide
@[simp] theorem choose_13_8 : Nat.choose 13 8 = 1287 := by rw [Nat.choose_succ_succ,choose_12_7,choose_12_8] <;> decide
@[simp] theorem choose_13_9 : Nat.choose 13 9 = 715 := by rw [Nat.choose_succ_succ,choose_12_8,choose_12_9] <;> decide
@[simp] theorem choose_13_10 : Nat.choose 13 10 = 286 := by rw [Nat.choose_succ_succ,choose_12_9,choose_12_10] <;> decide
@[simp] theorem choose_13_11 : Nat.choose 13 11 = 78 := by rw [Nat.choose_succ_succ,choose_12_10,choose_12_11] <;> decide
@[simp] theorem choose_13_12 : Nat.choose 13 12 = 13 := by rw [Nat.choose_succ_succ,choose_12_11,choose_12_12] <;> decide
@[simp] theorem choose_13_13 : Nat.choose 13 13 = 1 := by simp
@[simp] theorem choose_14_0 : Nat.choose 14 0 = 1 := by simp
@[simp] theorem choose_14_1 : Nat.choose 14 1 = 14 := by rw [Nat.choose_succ_succ,choose_13_0,choose_13_1] <;> decide
@[simp] theorem choose_14_2 : Nat.choose 14 2 = 91 := by rw [Nat.choose_succ_succ,choose_13_1,choose_13_2] <;> decide
@[simp] theorem choose_14_3 : Nat.choose 14 3 = 364 := by rw [Nat.choose_succ_succ,choose_13_2,choose_13_3] <;> decide
@[simp] theorem choose_14_4 : Nat.choose 14 4 = 1001 := by rw [Nat.choose_succ_succ,choose_13_3,choose_13_4] <;> decide
@[simp] theorem choose_14_5 : Nat.choose 14 5 = 2002 := by rw [Nat.choose_succ_succ,choose_13_4,choose_13_5] <;> decide
@[simp] theorem choose_14_6 : Nat.choose 14 6 = 3003 := by rw [Nat.choose_succ_succ,choose_13_5,choose_13_6] <;> decide
@[simp] theorem choose_14_7 : Nat.choose 14 7 = 3432 := by rw [Nat.choose_succ_succ,choose_13_6,choose_13_7] <;> decide
@[simp] theorem choose_14_8 : Nat.choose 14 8 = 3003 := by rw [Nat.choose_succ_succ,choose_13_7,choose_13_8] <;> decide
@[simp] theorem choose_14_9 : Nat.choose 14 9 = 2002 := by rw [Nat.choose_succ_succ,choose_13_8,choose_13_9] <;> decide
@[simp] theorem choose_14_10 : Nat.choose 14 10 = 1001 := by rw [Nat.choose_succ_succ,choose_13_9,choose_13_10] <;> decide
@[simp] theorem choose_14_11 : Nat.choose 14 11 = 364 := by rw [Nat.choose_succ_succ,choose_13_10,choose_13_11] <;> decide
@[simp] theorem choose_14_12 : Nat.choose 14 12 = 91 := by rw [Nat.choose_succ_succ,choose_13_11,choose_13_12] <;> decide
@[simp] theorem choose_14_13 : Nat.choose 14 13 = 14 := by rw [Nat.choose_succ_succ,choose_13_12,choose_13_13] <;> decide
@[simp] theorem choose_14_14 : Nat.choose 14 14 = 1 := by simp
@[simp] theorem choose_15_0 : Nat.choose 15 0 = 1 := by simp
@[simp] theorem choose_15_1 : Nat.choose 15 1 = 15 := by rw [Nat.choose_succ_succ,choose_14_0,choose_14_1] <;> decide
@[simp] theorem choose_15_2 : Nat.choose 15 2 = 105 := by rw [Nat.choose_succ_succ,choose_14_1,choose_14_2] <;> decide
@[simp] theorem choose_15_3 : Nat.choose 15 3 = 455 := by rw [Nat.choose_succ_succ,choose_14_2,choose_14_3] <;> decide
@[simp] theorem choose_15_4 : Nat.choose 15 4 = 1365 := by rw [Nat.choose_succ_succ,choose_14_3,choose_14_4] <;> decide
@[simp] theorem choose_15_5 : Nat.choose 15 5 = 3003 := by rw [Nat.choose_succ_succ,choose_14_4,choose_14_5] <;> decide
@[simp] theorem choose_15_6 : Nat.choose 15 6 = 5005 := by rw [Nat.choose_succ_succ,choose_14_5,choose_14_6] <;> decide
@[simp] theorem choose_15_7 : Nat.choose 15 7 = 6435 := by rw [Nat.choose_succ_succ,choose_14_6,choose_14_7] <;> decide
@[simp] theorem choose_15_8 : Nat.choose 15 8 = 6435 := by rw [Nat.choose_succ_succ,choose_14_7,choose_14_8] <;> decide
@[simp] theorem choose_15_9 : Nat.choose 15 9 = 5005 := by rw [Nat.choose_succ_succ,choose_14_8,choose_14_9] <;> decide
@[simp] theorem choose_15_10 : Nat.choose 15 10 = 3003 := by rw [Nat.choose_succ_succ,choose_14_9,choose_14_10] <;> decide
@[simp] theorem choose_15_11 : Nat.choose 15 11 = 1365 := by rw [Nat.choose_succ_succ,choose_14_10,choose_14_11] <;> decide
@[simp] theorem choose_15_12 : Nat.choose 15 12 = 455 := by rw [Nat.choose_succ_succ,choose_14_11,choose_14_12] <;> decide
@[simp] theorem choose_15_13 : Nat.choose 15 13 = 105 := by rw [Nat.choose_succ_succ,choose_14_12,choose_14_13] <;> decide
@[simp] theorem choose_15_14 : Nat.choose 15 14 = 15 := by rw [Nat.choose_succ_succ,choose_14_13,choose_14_14] <;> decide
@[simp] theorem choose_15_15 : Nat.choose 15 15 = 1 := by simp
@[simp] theorem choose_16_0 : Nat.choose 16 0 = 1 := by simp
@[simp] theorem choose_16_1 : Nat.choose 16 1 = 16 := by rw [Nat.choose_succ_succ,choose_15_0,choose_15_1] <;> decide
@[simp] theorem choose_16_2 : Nat.choose 16 2 = 120 := by rw [Nat.choose_succ_succ,choose_15_1,choose_15_2] <;> decide
@[simp] theorem choose_16_3 : Nat.choose 16 3 = 560 := by rw [Nat.choose_succ_succ,choose_15_2,choose_15_3] <;> decide
@[simp] theorem choose_16_4 : Nat.choose 16 4 = 1820 := by rw [Nat.choose_succ_succ,choose_15_3,choose_15_4] <;> decide
@[simp] theorem choose_16_5 : Nat.choose 16 5 = 4368 := by rw [Nat.choose_succ_succ,choose_15_4,choose_15_5] <;> decide
@[simp] theorem choose_16_6 : Nat.choose 16 6 = 8008 := by rw [Nat.choose_succ_succ,choose_15_5,choose_15_6] <;> decide
@[simp] theorem choose_16_7 : Nat.choose 16 7 = 11440 := by rw [Nat.choose_succ_succ,choose_15_6,choose_15_7] <;> decide
@[simp] theorem choose_16_8 : Nat.choose 16 8 = 12870 := by rw [Nat.choose_succ_succ,choose_15_7,choose_15_8] <;> decide
@[simp] theorem choose_16_9 : Nat.choose 16 9 = 11440 := by rw [Nat.choose_succ_succ,choose_15_8,choose_15_9] <;> decide
@[simp] theorem choose_16_10 : Nat.choose 16 10 = 8008 := by rw [Nat.choose_succ_succ,choose_15_9,choose_15_10] <;> decide
@[simp] theorem choose_16_11 : Nat.choose 16 11 = 4368 := by rw [Nat.choose_succ_succ,choose_15_10,choose_15_11] <;> decide
@[simp] theorem choose_16_12 : Nat.choose 16 12 = 1820 := by rw [Nat.choose_succ_succ,choose_15_11,choose_15_12] <;> decide
@[simp] theorem choose_16_13 : Nat.choose 16 13 = 560 := by rw [Nat.choose_succ_succ,choose_15_12,choose_15_13] <;> decide
@[simp] theorem choose_16_14 : Nat.choose 16 14 = 120 := by rw [Nat.choose_succ_succ,choose_15_13,choose_15_14] <;> decide
@[simp] theorem choose_16_15 : Nat.choose 16 15 = 16 := by rw [Nat.choose_succ_succ,choose_15_14,choose_15_15] <;> decide
@[simp] theorem choose_16_16 : Nat.choose 16 16 = 1 := by simp
@[simp] theorem choose_17_0 : Nat.choose 17 0 = 1 := by simp
@[simp] theorem choose_17_1 : Nat.choose 17 1 = 17 := by rw [Nat.choose_succ_succ,choose_16_0,choose_16_1] <;> decide
@[simp] theorem choose_17_2 : Nat.choose 17 2 = 136 := by rw [Nat.choose_succ_succ,choose_16_1,choose_16_2] <;> decide
@[simp] theorem choose_17_3 : Nat.choose 17 3 = 680 := by rw [Nat.choose_succ_succ,choose_16_2,choose_16_3] <;> decide
@[simp] theorem choose_17_4 : Nat.choose 17 4 = 2380 := by rw [Nat.choose_succ_succ,choose_16_3,choose_16_4] <;> decide
@[simp] theorem choose_17_5 : Nat.choose 17 5 = 6188 := by rw [Nat.choose_succ_succ,choose_16_4,choose_16_5] <;> decide
@[simp] theorem choose_17_6 : Nat.choose 17 6 = 12376 := by rw [Nat.choose_succ_succ,choose_16_5,choose_16_6] <;> decide
@[simp] theorem choose_17_7 : Nat.choose 17 7 = 19448 := by rw [Nat.choose_succ_succ,choose_16_6,choose_16_7] <;> decide
@[simp] theorem choose_17_8 : Nat.choose 17 8 = 24310 := by rw [Nat.choose_succ_succ,choose_16_7,choose_16_8] <;> decide
@[simp] theorem choose_17_9 : Nat.choose 17 9 = 24310 := by rw [Nat.choose_succ_succ,choose_16_8,choose_16_9] <;> decide
@[simp] theorem choose_17_10 : Nat.choose 17 10 = 19448 := by rw [Nat.choose_succ_succ,choose_16_9,choose_16_10] <;> decide
@[simp] theorem choose_17_11 : Nat.choose 17 11 = 12376 := by rw [Nat.choose_succ_succ,choose_16_10,choose_16_11] <;> decide
@[simp] theorem choose_17_12 : Nat.choose 17 12 = 6188 := by rw [Nat.choose_succ_succ,choose_16_11,choose_16_12] <;> decide
@[simp] theorem choose_17_13 : Nat.choose 17 13 = 2380 := by rw [Nat.choose_succ_succ,choose_16_12,choose_16_13] <;> decide
@[simp] theorem choose_17_14 : Nat.choose 17 14 = 680 := by rw [Nat.choose_succ_succ,choose_16_13,choose_16_14] <;> decide
@[simp] theorem choose_17_15 : Nat.choose 17 15 = 136 := by rw [Nat.choose_succ_succ,choose_16_14,choose_16_15] <;> decide
@[simp] theorem choose_17_16 : Nat.choose 17 16 = 17 := by rw [Nat.choose_succ_succ,choose_16_15,choose_16_16] <;> decide
@[simp] theorem choose_17_17 : Nat.choose 17 17 = 1 := by simp
@[simp] theorem choose_18_0 : Nat.choose 18 0 = 1 := by simp
@[simp] theorem choose_18_1 : Nat.choose 18 1 = 18 := by rw [Nat.choose_succ_succ,choose_17_0,choose_17_1] <;> decide
@[simp] theorem choose_18_2 : Nat.choose 18 2 = 153 := by rw [Nat.choose_succ_succ,choose_17_1,choose_17_2] <;> decide
@[simp] theorem choose_18_3 : Nat.choose 18 3 = 816 := by rw [Nat.choose_succ_succ,choose_17_2,choose_17_3] <;> decide
@[simp] theorem choose_18_4 : Nat.choose 18 4 = 3060 := by rw [Nat.choose_succ_succ,choose_17_3,choose_17_4] <;> decide
@[simp] theorem choose_18_5 : Nat.choose 18 5 = 8568 := by rw [Nat.choose_succ_succ,choose_17_4,choose_17_5] <;> decide
@[simp] theorem choose_18_6 : Nat.choose 18 6 = 18564 := by rw [Nat.choose_succ_succ,choose_17_5,choose_17_6] <;> decide
@[simp] theorem choose_18_7 : Nat.choose 18 7 = 31824 := by rw [Nat.choose_succ_succ,choose_17_6,choose_17_7] <;> decide
@[simp] theorem choose_18_8 : Nat.choose 18 8 = 43758 := by rw [Nat.choose_succ_succ,choose_17_7,choose_17_8] <;> decide
@[simp] theorem choose_18_9 : Nat.choose 18 9 = 48620 := by rw [Nat.choose_succ_succ,choose_17_8,choose_17_9] <;> decide
@[simp] theorem choose_18_10 : Nat.choose 18 10 = 43758 := by rw [Nat.choose_succ_succ,choose_17_9,choose_17_10] <;> decide
@[simp] theorem choose_18_11 : Nat.choose 18 11 = 31824 := by rw [Nat.choose_succ_succ,choose_17_10,choose_17_11] <;> decide
@[simp] theorem choose_18_12 : Nat.choose 18 12 = 18564 := by rw [Nat.choose_succ_succ,choose_17_11,choose_17_12] <;> decide
@[simp] theorem choose_18_13 : Nat.choose 18 13 = 8568 := by rw [Nat.choose_succ_succ,choose_17_12,choose_17_13] <;> decide
@[simp] theorem choose_18_14 : Nat.choose 18 14 = 3060 := by rw [Nat.choose_succ_succ,choose_17_13,choose_17_14] <;> decide
@[simp] theorem choose_18_15 : Nat.choose 18 15 = 816 := by rw [Nat.choose_succ_succ,choose_17_14,choose_17_15] <;> decide
@[simp] theorem choose_18_16 : Nat.choose 18 16 = 153 := by rw [Nat.choose_succ_succ,choose_17_15,choose_17_16] <;> decide
@[simp] theorem choose_18_17 : Nat.choose 18 17 = 18 := by rw [Nat.choose_succ_succ,choose_17_16,choose_17_17] <;> decide
@[simp] theorem choose_18_18 : Nat.choose 18 18 = 1 := by simp
@[simp] theorem choose_19_0 : Nat.choose 19 0 = 1 := by simp
@[simp] theorem choose_19_1 : Nat.choose 19 1 = 19 := by rw [Nat.choose_succ_succ,choose_18_0,choose_18_1] <;> decide
@[simp] theorem choose_19_2 : Nat.choose 19 2 = 171 := by rw [Nat.choose_succ_succ,choose_18_1,choose_18_2] <;> decide
@[simp] theorem choose_19_3 : Nat.choose 19 3 = 969 := by rw [Nat.choose_succ_succ,choose_18_2,choose_18_3] <;> decide
@[simp] theorem choose_19_4 : Nat.choose 19 4 = 3876 := by rw [Nat.choose_succ_succ,choose_18_3,choose_18_4] <;> decide
@[simp] theorem choose_19_5 : Nat.choose 19 5 = 11628 := by rw [Nat.choose_succ_succ,choose_18_4,choose_18_5] <;> decide
@[simp] theorem choose_19_6 : Nat.choose 19 6 = 27132 := by rw [Nat.choose_succ_succ,choose_18_5,choose_18_6] <;> decide
@[simp] theorem choose_19_7 : Nat.choose 19 7 = 50388 := by rw [Nat.choose_succ_succ,choose_18_6,choose_18_7] <;> decide
@[simp] theorem choose_19_8 : Nat.choose 19 8 = 75582 := by rw [Nat.choose_succ_succ,choose_18_7,choose_18_8] <;> decide
@[simp] theorem choose_19_9 : Nat.choose 19 9 = 92378 := by rw [Nat.choose_succ_succ,choose_18_8,choose_18_9] <;> decide
@[simp] theorem choose_19_10 : Nat.choose 19 10 = 92378 := by rw [Nat.choose_succ_succ,choose_18_9,choose_18_10] <;> decide
@[simp] theorem choose_19_11 : Nat.choose 19 11 = 75582 := by rw [Nat.choose_succ_succ,choose_18_10,choose_18_11] <;> decide
@[simp] theorem choose_19_12 : Nat.choose 19 12 = 50388 := by rw [Nat.choose_succ_succ,choose_18_11,choose_18_12] <;> decide
@[simp] theorem choose_19_13 : Nat.choose 19 13 = 27132 := by rw [Nat.choose_succ_succ,choose_18_12,choose_18_13] <;> decide
@[simp] theorem choose_19_14 : Nat.choose 19 14 = 11628 := by rw [Nat.choose_succ_succ,choose_18_13,choose_18_14] <;> decide
@[simp] theorem choose_19_15 : Nat.choose 19 15 = 3876 := by rw [Nat.choose_succ_succ,choose_18_14,choose_18_15] <;> decide
@[simp] theorem choose_19_16 : Nat.choose 19 16 = 969 := by rw [Nat.choose_succ_succ,choose_18_15,choose_18_16] <;> decide
@[simp] theorem choose_19_17 : Nat.choose 19 17 = 171 := by rw [Nat.choose_succ_succ,choose_18_16,choose_18_17] <;> decide
@[simp] theorem choose_19_18 : Nat.choose 19 18 = 19 := by rw [Nat.choose_succ_succ,choose_18_17,choose_18_18] <;> decide
@[simp] theorem choose_19_19 : Nat.choose 19 19 = 1 := by simp
end SmallChoose
end HeterogeneousSure
end OrderValue
