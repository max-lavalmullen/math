import MathProofs.SequentialLongMomentW44Block00
import MathProofs.SequentialLongMomentW44Block01
import MathProofs.SequentialLongMomentW44Block02
import MathProofs.SequentialLongMomentW44Block03
import MathProofs.SequentialLongMomentW44Block04
import MathProofs.SequentialLongMomentW44Block05
import MathProofs.SequentialLongMomentW44Block06
import MathProofs.SequentialLongMomentW44Block07
import MathProofs.SequentialLongMomentW44Block08
import MathProofs.SequentialLongMomentW44Block09
import MathProofs.SequentialLongMomentW44Block10
import MathProofs.SequentialLongMomentW44Block11

namespace MathProofs.SequentialRobustLearning
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000

theorem longMomentBound_w44 (m : ℕ) (hm : m < 120) :
    |rationalPanelMoment m - exactPanelMoment m| ≤ momentBoundW44 m := by
  by_cases h0 : m < 10
  · let i : Fin 10 := ⟨m-0,by omega⟩
    have e : 0+i.val = m := by dsimp [i]; omega
    simpa only [e] using longMomentBlock00_w44 i
  by_cases h1 : m < 20
  · let i : Fin 10 := ⟨m-10,by omega⟩
    have e : 10+i.val = m := by dsimp [i]; omega
    simpa only [e] using longMomentBlock01_w44 i
  by_cases h2 : m < 30
  · let i : Fin 10 := ⟨m-20,by omega⟩
    have e : 20+i.val = m := by dsimp [i]; omega
    simpa only [e] using longMomentBlock02_w44 i
  by_cases h3 : m < 40
  · let i : Fin 10 := ⟨m-30,by omega⟩
    have e : 30+i.val = m := by dsimp [i]; omega
    simpa only [e] using longMomentBlock03_w44 i
  by_cases h4 : m < 50
  · let i : Fin 10 := ⟨m-40,by omega⟩
    have e : 40+i.val = m := by dsimp [i]; omega
    simpa only [e] using longMomentBlock04_w44 i
  by_cases h5 : m < 60
  · let i : Fin 10 := ⟨m-50,by omega⟩
    have e : 50+i.val = m := by dsimp [i]; omega
    simpa only [e] using longMomentBlock05_w44 i
  by_cases h6 : m < 70
  · let i : Fin 10 := ⟨m-60,by omega⟩
    have e : 60+i.val = m := by dsimp [i]; omega
    simpa only [e] using longMomentBlock06_w44 i
  by_cases h7 : m < 80
  · let i : Fin 10 := ⟨m-70,by omega⟩
    have e : 70+i.val = m := by dsimp [i]; omega
    simpa only [e] using longMomentBlock07_w44 i
  by_cases h8 : m < 90
  · let i : Fin 10 := ⟨m-80,by omega⟩
    have e : 80+i.val = m := by dsimp [i]; omega
    simpa only [e] using longMomentBlock08_w44 i
  by_cases h9 : m < 100
  · let i : Fin 10 := ⟨m-90,by omega⟩
    have e : 90+i.val = m := by dsimp [i]; omega
    simpa only [e] using longMomentBlock09_w44 i
  by_cases h10 : m < 110
  · let i : Fin 10 := ⟨m-100,by omega⟩
    have e : 100+i.val = m := by dsimp [i]; omega
    simpa only [e] using longMomentBlock10_w44 i
  let i : Fin 10 := ⟨m-110,by omega⟩
  have e : 110+i.val = m := by dsimp [i]; omega
  simpa only [e] using longMomentBlock11_w44 i
#print axioms longMomentBound_w44
end MathProofs.SequentialRobustLearning
