import MathProofs.SequentialRiseShortA1050B1150Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1050B1150
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk004_00 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 4 0 12 = some ⟨-7887894101127088308160920204283296327,5074569590162473868612709460695684280⟩ := by decide +kernel
theorem chunk004_01 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 4 12 12 = some ⟨-16131360587252199985376436537928784852,9181795550774266280771665241455815001⟩ := by decide +kernel
theorem chunk004_02 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 4 24 12 = some ⟨-5582426663197037023292805572530993762,3040628188321335159307419353537466180⟩ := by decide +kernel
theorem chunk004_03 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 4 36 12 = some ⟨-508916954226018089389326303066601041,278711311047517684046038193875520634⟩ := by decide +kernel
theorem chunk004_04 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 4 48 12 = some ⟨-14120901812616862617258467532918852,8071000780257608877888447256944433⟩ := by decide +kernel
theorem chunk004_05 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 4 60 12 = some ⟨-125171109566056512389793244452142,72022566261622358492683405060514⟩ := by decide +kernel
theorem chunk004_06 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 4 72 12 = some ⟨-375212636614458971968228787824,233855258245506790726651823268⟩ := by decide +kernel
theorem chunk004_07 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 4 84 12 = some ⟨-382228885518582485125723167,241822955926380639630566092⟩ := by decide +kernel

theorem row004 : row 4 = some (R 4) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk004_07
  have h06 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 4 72 12 12 chunk004_06 h07
  have h05 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 4 60 12 24 chunk004_05 h06
  have h04 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 4 48 12 36 chunk004_04 h05
  have h03 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 4 36 12 48 chunk004_03 h04
  have h02 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 4 24 12 60 chunk004_02 h03
  have h01 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 4 12 12 72 chunk004_01 h02
  have h00 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 4 0 12 84 chunk004_00 h01
  exact h00
theorem chunk005_00 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 5 0 12 = some ⟨-13158418395220686585610637740369437392,7239283646951737105942187548190041184⟩ := by decide +kernel
theorem chunk005_01 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 5 12 12 = some ⟨-24977561576717706996923242258875193852,11274705838076572764940283063405202472⟩ := by decide +kernel
theorem chunk005_02 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 5 24 12 = some ⟨-7925256230343258329219990023076718280,3378737110901982000662215799539270307⟩ := by decide +kernel
theorem chunk005_03 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 5 36 12 = some ⟨-618884750903177051818641836057926616,270618260568550602400147147878371657⟩ := by decide +kernel
theorem chunk005_04 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 5 48 12 = some ⟨-14284062385589507062838730783810913,6617486473310172491766013738687516⟩ := by decide +kernel
theorem chunk005_05 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 5 60 12 = some ⟨-106230563936600660465301537257643,53160298796914890512135303570797⟩ := by decide +kernel
theorem chunk005_06 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 5 72 12 = some ⟨-257259182800791010824024907897,139588052676704247673675094225⟩ := by decide +kernel
theorem chunk005_07 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 5 84 12 = some ⟨-220857770502251720389158612,127844954584676018806315173⟩ := by decide +kernel

theorem row005 : row 5 = some (R 5) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk005_07
  have h06 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 5 72 12 12 chunk005_06 h07
  have h05 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 5 60 12 24 chunk005_05 h06
  have h04 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 5 48 12 36 chunk005_04 h05
  have h03 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 5 36 12 48 chunk005_03 h04
  have h02 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 5 24 12 60 chunk005_02 h03
  have h01 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 5 12 12 72 chunk005_01 h02
  have h00 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 5 0 12 84 chunk005_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1050B1150
