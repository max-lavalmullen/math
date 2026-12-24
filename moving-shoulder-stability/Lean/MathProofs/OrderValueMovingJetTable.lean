import MathProofs.OrderValueMovingStageJet
namespace OrderValue
open Filter Topology Set
noncomputable section
set_option maxHeartbeats 8000000

theorem moving_tie_of_separated {b c:ℕ→ℝ}{v w:ℝ}
    (hb:Tendsto b atTop (𝓝 v))(hc:Tendsto c atTop (𝓝 w))
    (sep:∀ᶠ k in atTop,b k=c k ∨ (1:ℝ)/5≤|b k-c k|)(eq:v=w):
    ∀ᶠ k in atTop,c k=b k:=by
  have H:Tendsto (fun k=>|b k-c k|) atTop (𝓝 0):=by simpa [eq] using (hb.sub hc).abs
  filter_upwards [sep,H.eventually_lt_const (show (0:ℝ)<1/5 by norm_num)] with k hs hh
  rcases hs with h|h
  · exact h.symm
  · linarith

theorem moving_panel_positive (a:ℝ)(al:53/100≤a)(au:a≤56/100):
    ∀ i:Fin 19,0<fourPanel (movingA a) (movingB a) baseC i:=by
  obtain ⟨ql,qu⟩:=moving_weight_bounds a al au
  have A:∀ t,0≤t→0<movingA a t:=by intro t ht;unfold movingA;linarith [le_max_left 0 t]
  have B:∀ t,0≤t→0<movingB a t:=by
    intro t ht;unfold movingB
    apply add_pos_of_pos_of_nonneg
    · exact mul_pos (by linarith) ((show 0<a by linarith).trans_le (le_max_left _ _))
    · exact mul_nonneg (by linarith) (ht.trans (le_max_right _ _))
  have C:∀ t,0≤t→0<baseC t:=by intro t ht;unfold baseC;exact (show (0:ℝ)<1 by norm_num).trans_le (le_max_left _ _)
  have V1:0≤(0:ℝ):=by norm_num
  have V0:0<movingA a ((0:ℝ)):=A _ V1
  have V2:0<movingB a ((0:ℝ)):=B _ V1
  have V3:0<baseC ((0:ℝ)):=C _ V1
  have V4:0<movingA a (movingB a ((0:ℝ))):=A _ V2.le
  have V5:0<movingA a (baseC ((0:ℝ))):=A _ V3.le
  have V6:0<movingB a (movingA a ((0:ℝ))):=B _ V0.le
  have V7:0<movingB a (baseC ((0:ℝ))):=B _ V3.le
  have V8:0<baseC (movingA a ((0:ℝ))):=C _ V0.le
  have V9:0<baseC (movingB a ((0:ℝ))):=C _ V2.le
  have V10:0<((movingA a (movingB a ((0:ℝ))))+(movingB a (movingA a ((0:ℝ)))))/2:=by linarith only [V4,V6]
  have V11:0<((movingA a (baseC ((0:ℝ))))+(baseC (movingA a ((0:ℝ)))))/2:=by linarith only [V5,V8]
  have V12:0<((movingB a (baseC ((0:ℝ))))+(baseC (movingB a ((0:ℝ)))))/2:=by linarith only [V7,V9]
  have V13:0<movingA a (movingB a (baseC ((0:ℝ)))):=A _ V7.le
  have V14:0<movingA a (baseC (movingB a ((0:ℝ)))):=A _ V9.le
  have V15:0<movingB a (movingA a (baseC ((0:ℝ)))):=B _ V5.le
  have V16:0<movingB a (baseC (movingA a ((0:ℝ)))):=B _ V8.le
  have V17:0<baseC (movingA a (movingB a ((0:ℝ)))):=C _ V4.le
  have V18:0<baseC (movingB a (movingA a ((0:ℝ)))):=C _ V6.le
  have V20:0<movingA a (((movingB a (baseC ((0:ℝ))))+(baseC (movingB a ((0:ℝ)))))/2):=A _ V12.le
  have V22:0<((baseC (movingA a ((0:ℝ))))+(movingA a (baseC ((0:ℝ)))))/2:=by linarith only [V8,V5]
  have V21:0<movingB a (((baseC (movingA a ((0:ℝ))))+(movingA a (baseC ((0:ℝ)))))/2):=B _ V22.le
  have V23:0<baseC (((movingA a (movingB a ((0:ℝ))))+(movingB a (movingA a ((0:ℝ)))))/2):=C _ V10.le
  have V19:0<((movingA a (((movingB a (baseC ((0:ℝ))))+(baseC (movingB a ((0:ℝ)))))/2))+(movingB a (((baseC (movingA a ((0:ℝ))))+(movingA a (baseC ((0:ℝ)))))/2))+(baseC (((movingA a (movingB a ((0:ℝ))))+(movingB a (movingA a ((0:ℝ)))))/2)))/3:=by linarith only [V20,V21,V23]
  intro j;fin_cases j
  · exact V0
  · exact V2
  · exact V3
  · exact V4
  · exact V5
  · exact V6
  · exact V7
  · exact V8
  · exact V9
  · exact V10
  · exact V11
  · exact V12
  · exact V13
  · exact V14
  · exact V15
  · exact V16
  · exact V17
  · exact V18
  · exact V19

def mvJet0 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=0
def mvJet1 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=1
def mvJet2 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageCDeriv D (baseD ((0:ℝ))) (mvJet1 D a0 L)
def mvJet3 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageCDeriv D ((0:ℝ)) (mvJet0 D a0 L)
def mvJet4 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=mvJet3 D a0 L+L 2
def mvJet5 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=(mvJet2 D a0 L+mvJet4 D a0 L)/2
def mvJet6 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageBDeriv D a0 (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2) (mvJet5 D a0 L)
def mvJet7 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageBDeriv D a0 ((0:ℝ)) (mvJet0 D a0 L)
def mvJet8 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=mvJet7 D a0 L+L 1
def mvJet9 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageBDeriv D a0 (baseD ((0:ℝ))) (mvJet1 D a0 L)
def mvJet10 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=(mvJet8 D a0 L+mvJet9 D a0 L)/2
def mvJet11 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageCDeriv D (((baseD (movingB a0 ((0:ℝ))))+(movingB a0 (baseD ((0:ℝ)))))/2) (mvJet10 D a0 L)
def mvJet12 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageBDeriv D a0 (baseC ((0:ℝ))) (mvJet3 D a0 L)
def mvJet13 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageCDeriv D (movingB a0 ((0:ℝ))) (mvJet7 D a0 L)
def mvJet14 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=(mvJet12 D a0 L+mvJet13 D a0 L)/2
def mvJet15 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=mvJet14 D a0 L+L 11
def mvJet16 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=(mvJet6 D a0 L+mvJet11 D a0 L+mvJet15 D a0 L)/3
def mvJet17 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageADeriv D (((movingB a0 (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (movingB a0 ((0:ℝ))))+(movingB a0 (baseD ((0:ℝ)))))/2))+(baseD (((movingB a0 (baseC ((0:ℝ))))+(baseC (movingB a0 ((0:ℝ)))))/2)))/3) (mvJet16 D a0 L)
def mvJet18 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageADeriv D (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2) (mvJet5 D a0 L)
def mvJet19 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageADeriv D ((0:ℝ)) (mvJet0 D a0 L)
def mvJet20 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=mvJet19 D a0 L+L 0
def mvJet21 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageADeriv D (baseD ((0:ℝ))) (mvJet1 D a0 L)
def mvJet22 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=(mvJet20 D a0 L+mvJet21 D a0 L)/2
def mvJet23 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageCDeriv D (((baseD (movingA a0 ((0:ℝ))))+(movingA a0 (baseD ((0:ℝ)))))/2) (mvJet22 D a0 L)
def mvJet24 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageADeriv D (baseC ((0:ℝ))) (mvJet3 D a0 L)
def mvJet25 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageCDeriv D (movingA a0 ((0:ℝ))) (mvJet19 D a0 L)
def mvJet26 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=(mvJet24 D a0 L+mvJet25 D a0 L)/2
def mvJet27 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=mvJet26 D a0 L+L 10
def mvJet28 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=(mvJet18 D a0 L+mvJet23 D a0 L+mvJet27 D a0 L)/3
def mvJet29 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageBDeriv D a0 (((movingA a0 (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (movingA a0 ((0:ℝ))))+(movingA a0 (baseD ((0:ℝ)))))/2))+(baseD (((movingA a0 (baseC ((0:ℝ))))+(baseC (movingA a0 ((0:ℝ)))))/2)))/3) (mvJet28 D a0 L)
def mvJet30 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=(mvJet9 D a0 L+mvJet8 D a0 L)/2
def mvJet31 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageADeriv D (((movingB a0 (baseD ((0:ℝ))))+(baseD (movingB a0 ((0:ℝ)))))/2) (mvJet30 D a0 L)
def mvJet32 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageBDeriv D a0 (((baseD (movingA a0 ((0:ℝ))))+(movingA a0 (baseD ((0:ℝ)))))/2) (mvJet22 D a0 L)
def mvJet33 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageADeriv D (movingB a0 ((0:ℝ))) (mvJet7 D a0 L)
def mvJet34 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageBDeriv D a0 (movingA a0 ((0:ℝ))) (mvJet19 D a0 L)
def mvJet35 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=(mvJet33 D a0 L+mvJet34 D a0 L)/2
def mvJet36 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=mvJet35 D a0 L+L 9
def mvJet37 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=(mvJet31 D a0 L+mvJet32 D a0 L+mvJet36 D a0 L)/3
def mvJet38 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageCDeriv D (((movingA a0 (((movingB a0 (baseD ((0:ℝ))))+(baseD (movingB a0 ((0:ℝ)))))/2))+(movingB a0 (((baseD (movingA a0 ((0:ℝ))))+(movingA a0 (baseD ((0:ℝ)))))/2))+(baseD (((movingA a0 (movingB a0 ((0:ℝ))))+(movingB a0 (movingA a0 ((0:ℝ)))))/2)))/3) (mvJet37 D a0 L)
def mvJet39 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageADeriv D (((movingB a0 (baseC ((0:ℝ))))+(baseC (movingB a0 ((0:ℝ)))))/2) (mvJet14 D a0 L)
def mvJet40 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=(mvJet25 D a0 L+mvJet24 D a0 L)/2
def mvJet41 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageBDeriv D a0 (((baseC (movingA a0 ((0:ℝ))))+(movingA a0 (baseC ((0:ℝ)))))/2) (mvJet40 D a0 L)
def mvJet42 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageCDeriv D (((movingA a0 (movingB a0 ((0:ℝ))))+(movingB a0 (movingA a0 ((0:ℝ)))))/2) (mvJet35 D a0 L)
def mvJet43 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=(mvJet39 D a0 L+mvJet41 D a0 L+mvJet42 D a0 L)/3
def mvJet44 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=mvJet43 D a0 L+L 18
def mvJet45 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=(mvJet17 D a0 L+mvJet29 D a0 L+mvJet38 D a0 L+mvJet44 D a0 L)/4
def mvJet46 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageBDeriv D a0 (baseC (baseD ((0:ℝ)))) (mvJet2 D a0 L)
def mvJet47 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageADeriv D (movingB a0 (baseC (baseD ((0:ℝ))))) (mvJet46 D a0 L)
def mvJet48 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageBDeriv D a0 (baseD (baseC ((0:ℝ)))) (mvJet4 D a0 L)
def mvJet49 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageADeriv D (movingB a0 (baseD (baseC ((0:ℝ))))) (mvJet48 D a0 L)
def mvJet50 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageCDeriv D (movingB a0 (baseD ((0:ℝ)))) (mvJet9 D a0 L)
def mvJet51 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageADeriv D (baseC (movingB a0 (baseD ((0:ℝ))))) (mvJet50 D a0 L)
def mvJet52 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageCDeriv D (baseD (movingB a0 ((0:ℝ)))) (mvJet8 D a0 L)
def mvJet53 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageADeriv D (baseC (baseD (movingB a0 ((0:ℝ))))) (mvJet52 D a0 L)
def mvJet54 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=mvJet12 D a0 L+L 6
def mvJet55 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageADeriv D (baseD (movingB a0 (baseC ((0:ℝ))))) (mvJet54 D a0 L)
def mvJet56 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=mvJet13 D a0 L+L 8
def mvJet57 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageADeriv D (baseD (baseC (movingB a0 ((0:ℝ))))) (mvJet56 D a0 L)
def mvJet58 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageADeriv D (baseC (baseD ((0:ℝ)))) (mvJet2 D a0 L)
def mvJet59 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageBDeriv D a0 (movingA a0 (baseC (baseD ((0:ℝ))))) (mvJet58 D a0 L)
def mvJet60 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageADeriv D (baseD (baseC ((0:ℝ)))) (mvJet4 D a0 L)
def mvJet61 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageBDeriv D a0 (movingA a0 (baseD (baseC ((0:ℝ))))) (mvJet60 D a0 L)
def mvJet62 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageCDeriv D (movingA a0 (baseD ((0:ℝ)))) (mvJet21 D a0 L)
def mvJet63 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageBDeriv D a0 (baseC (movingA a0 (baseD ((0:ℝ))))) (mvJet62 D a0 L)
def mvJet64 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageCDeriv D (baseD (movingA a0 ((0:ℝ)))) (mvJet20 D a0 L)
def mvJet65 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageBDeriv D a0 (baseC (baseD (movingA a0 ((0:ℝ))))) (mvJet64 D a0 L)
def mvJet66 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=mvJet24 D a0 L+L 4
def mvJet67 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageBDeriv D a0 (baseD (movingA a0 (baseC ((0:ℝ))))) (mvJet66 D a0 L)
def mvJet68 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=mvJet25 D a0 L+L 7
def mvJet69 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageBDeriv D a0 (baseD (baseC (movingA a0 ((0:ℝ))))) (mvJet68 D a0 L)
def mvJet70 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageADeriv D (movingB a0 (baseD ((0:ℝ)))) (mvJet9 D a0 L)
def mvJet71 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageCDeriv D (movingA a0 (movingB a0 (baseD ((0:ℝ))))) (mvJet70 D a0 L)
def mvJet72 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageADeriv D (baseD (movingB a0 ((0:ℝ)))) (mvJet8 D a0 L)
def mvJet73 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageCDeriv D (movingA a0 (baseD (movingB a0 ((0:ℝ))))) (mvJet72 D a0 L)
def mvJet74 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageBDeriv D a0 (movingA a0 (baseD ((0:ℝ)))) (mvJet21 D a0 L)
def mvJet75 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageCDeriv D (movingB a0 (movingA a0 (baseD ((0:ℝ))))) (mvJet74 D a0 L)
def mvJet76 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageBDeriv D a0 (baseD (movingA a0 ((0:ℝ)))) (mvJet20 D a0 L)
def mvJet77 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageCDeriv D (movingB a0 (baseD (movingA a0 ((0:ℝ))))) (mvJet76 D a0 L)
def mvJet78 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=mvJet33 D a0 L+L 3
def mvJet79 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageCDeriv D (baseD (movingA a0 (movingB a0 ((0:ℝ))))) (mvJet78 D a0 L)
def mvJet80 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=mvJet34 D a0 L+L 5
def mvJet81 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageCDeriv D (baseD (movingB a0 (movingA a0 ((0:ℝ))))) (mvJet80 D a0 L)
def mvJet82 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageADeriv D (movingB a0 (baseC ((0:ℝ)))) (mvJet12 D a0 L)
def mvJet83 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=mvJet82 D a0 L+L 12
def mvJet84 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageADeriv D (baseC (movingB a0 ((0:ℝ)))) (mvJet13 D a0 L)
def mvJet85 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=mvJet84 D a0 L+L 13
def mvJet86 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageBDeriv D a0 (movingA a0 (baseC ((0:ℝ)))) (mvJet24 D a0 L)
def mvJet87 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=mvJet86 D a0 L+L 14
def mvJet88 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageBDeriv D a0 (baseC (movingA a0 ((0:ℝ)))) (mvJet25 D a0 L)
def mvJet89 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=mvJet88 D a0 L+L 15
def mvJet90 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageCDeriv D (movingA a0 (movingB a0 ((0:ℝ)))) (mvJet33 D a0 L)
def mvJet91 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=mvJet90 D a0 L+L 16
def mvJet92 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=movingStageCDeriv D (movingB a0 (movingA a0 ((0:ℝ)))) (mvJet34 D a0 L)
def mvJet93 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=mvJet92 D a0 L+L 17
def mvJet94 {n:ℕ}(D:FDirection n)(a0:ℝ)(L:Fin 19→ℝ):ℝ:=(mvJet47 D a0 L+mvJet49 D a0 L+mvJet51 D a0 L+mvJet53 D a0 L+mvJet55 D a0 L+mvJet57 D a0 L+mvJet59 D a0 L+mvJet61 D a0 L+mvJet63 D a0 L+mvJet65 D a0 L+mvJet67 D a0 L+mvJet69 D a0 L+mvJet71 D a0 L+mvJet73 D a0 L+mvJet75 D a0 L+mvJet77 D a0 L+mvJet79 D a0 L+mvJet81 D a0 L+mvJet83 D a0 L+mvJet85 D a0 L+mvJet87 D a0 L+mvJet89 D a0 L+mvJet91 D a0 L+mvJet93 D a0 L)/24
/-- Same centred first-order expansion for any shoulder base sequence
converging to a0, independently of its speed relative to e. -/
theorem moving_values_centered_jets {n:ℕ}(D:ℕ→FDirection n)(d0:FDirection n)(K:ℝ)
    (e a:ℕ→ℝ)(a0:ℝ)(g:ℕ→ℝ→ℝ)(L:Fin 19→ℝ)
    (h:∀ᶠ k in atTop,DirectionValid (D k) K)(hd:DirectionValid d0 K)
    (hv:∀ j,Tendsto (fun k=>D k j) atTop (𝓝 (d0 j)))
    (ha:Tendsto a atTop (𝓝 a0))(al:53/100≤a0)(au:a0≤56/100)
    (band:∀ᶠ k in atTop,53/100≤a k ∧ a k≤56/100)
    (ep:∀ᶠ k in atTop,0<e k)(et:Tendsto e atTop (𝓝 0))
    (gp:∀ᶠ k in atTop,FourthProfile (g k))
    (gt:∀ j,Tendsto (fun k=>g k (fourPanel (movingA a0) (movingB a0) baseC j)) atTop (𝓝 (L j))):
    let A:=fun k=>movingCompactA (a k) (D k) (e k)
    let B:=fun k=>movingCompactB (a k) (D k) (e k)
    let C:=fun k=>compactC (D k) (e k)
    let E:=fun k=>jointStageD (g k) (e k)
    CenteredJet e (fun k=>h4F (movingA (a k)) (movingB (a k)) baseC baseD)
      (fun k=>h4F (A k) (B k) (C k) (E k))
      (h4F (movingA a0) (movingB a0) baseC baseD) (mvJet45 d0 a0 L) ∧
    CenteredJet e (fun k=>r4F (movingA (a k)) (movingB (a k)) baseC baseD)
      (fun k=>r4F (A k) (B k) (C k) (E k))
      (r4F (movingA a0) (movingB a0) baseC baseD) (mvJet94 d0 a0 L):=by
  dsimp only
  let A:=fun k=>movingCompactA (a k) (D k) (e k)
  let B:=fun k=>movingCompactB (a k) (D k) (e k)
  let C:=fun k=>compactC (D k) (e k)
  let E:=fun k=>jointStageD (g k) (e k)
  have ah0:a0<2:=by linarith
  have ha0:0<a0:=by linarith
  have hc0:0<movingHi a0:=by unfold movingHi;linarith
  have hhi:=movingHi_tendsto ha
  have pos:=moving_panel_positive a0 al au

  have JmvJet0:CenteredJet e (fun k=>(0:ℝ)) (fun k=>(0:ℝ)) ((0:ℝ)) (mvJet0 d0 a0 L):=by
    exact centeredJet_const e 0
  have JmvJet1:CenteredJet e (fun k=>baseD ((0:ℝ))) (fun k=>E k ((0:ℝ))) (baseD ((0:ℝ))) (mvJet1 d0 a0 L):=by
    simpa only [baseD,max_self,mvJet1,E] using centered_fourth_terminal g e ep gp
  have JmvJet2:CenteredJet e (fun k=>baseC (baseD ((0:ℝ)))) (fun k=>C k (E k ((0:ℝ)))) (baseC (baseD ((0:ℝ)))) (mvJet2 d0 a0 L):=by
    apply moving_stageC_jet D d0 K e _ _ _ _ h hd hv JmvJet1 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet1.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.2.1 (2:Fin 19)
      exact H
  have JmvJet3:CenteredJet e (fun k=>baseC ((0:ℝ))) (fun k=>C k ((0:ℝ))) (baseC ((0:ℝ))) (mvJet3 d0 a0 L):=by
    apply moving_stageC_jet D d0 K e _ _ _ _ h hd hv JmvJet0 ep et
    · intro tie
      exfalso;linarith only [tie,ha0,hc0]
  have JmvJet4:CenteredJet e (fun k=>baseD (baseC ((0:ℝ)))) (fun k=>E k (C k ((0:ℝ)))) (baseD (baseC ((0:ℝ)))) (mvJet4 d0 a0 L):=by
    have p:0<baseC ((0:ℝ)):=pos 2
    have G:Tendsto (fun k=>g k (baseC ((0:ℝ)))) atTop (𝓝 (L 2)):=gt 2
    exact centered_fourth_positive g e _ _ _ _ _ JmvJet3 p ep et gp G
  have JmvJet5:CenteredJet e (fun k=>((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2) (fun k=>((C k (E k ((0:ℝ))))+(E k (C k ((0:ℝ)))))/2) (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2) (mvJet5 d0 a0 L):=by
    exact ((JmvJet2).add JmvJet4).div_const 2
  have JmvJet6:CenteredJet e (fun k=>movingB (a k) (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2)) (fun k=>B k (((C k (E k ((0:ℝ))))+(E k (C k ((0:ℝ)))))/2)) (movingB a0 (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2)) (mvJet6 d0 a0 L):=by
    apply moving_stageB_jet D d0 K e a _ _ a0 _ _ h hd hv ha ah0 JmvJet5 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet5.base ha ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.1 (11:Fin 19)
      exact H
    · intro tie
      refine moving_tie_of_separated JmvJet5.base hhi ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.1 (11:Fin 19)
      exact H
  have JmvJet7:CenteredJet e (fun k=>movingB (a k) ((0:ℝ))) (fun k=>B k ((0:ℝ))) (movingB a0 ((0:ℝ))) (mvJet7 d0 a0 L):=by
    apply moving_stageB_jet D d0 K e a _ _ a0 _ _ h hd hv ha ah0 JmvJet0 ep et
    · intro tie
      exfalso;linarith only [tie,ha0,hc0]
    · intro tie
      exfalso;linarith only [tie,ha0,hc0]
  have JmvJet8:CenteredJet e (fun k=>baseD (movingB (a k) ((0:ℝ)))) (fun k=>E k (B k ((0:ℝ)))) (baseD (movingB a0 ((0:ℝ)))) (mvJet8 d0 a0 L):=by
    have p:0<movingB a0 ((0:ℝ)):=pos 1
    have G:Tendsto (fun k=>g k (movingB a0 ((0:ℝ)))) atTop (𝓝 (L 1)):=gt 1
    exact centered_fourth_positive g e _ _ _ _ _ JmvJet7 p ep et gp G
  have JmvJet9:CenteredJet e (fun k=>movingB (a k) (baseD ((0:ℝ)))) (fun k=>B k (E k ((0:ℝ)))) (movingB a0 (baseD ((0:ℝ)))) (mvJet9 d0 a0 L):=by
    apply moving_stageB_jet D d0 K e a _ _ a0 _ _ h hd hv ha ah0 JmvJet1 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet1.base ha ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.1 (2:Fin 19)
      exact H
    · intro tie
      refine moving_tie_of_separated JmvJet1.base hhi ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.1 (2:Fin 19)
      exact H
  have JmvJet10:CenteredJet e (fun k=>((baseD (movingB (a k) ((0:ℝ))))+(movingB (a k) (baseD ((0:ℝ)))))/2) (fun k=>((E k (B k ((0:ℝ))))+(B k (E k ((0:ℝ)))))/2) (((baseD (movingB a0 ((0:ℝ))))+(movingB a0 (baseD ((0:ℝ)))))/2) (mvJet10 d0 a0 L):=by
    exact ((JmvJet8).add JmvJet9).div_const 2
  have JmvJet11:CenteredJet e (fun k=>baseC (((baseD (movingB (a k) ((0:ℝ))))+(movingB (a k) (baseD ((0:ℝ)))))/2)) (fun k=>C k (((E k (B k ((0:ℝ))))+(B k (E k ((0:ℝ)))))/2)) (baseC (((baseD (movingB a0 ((0:ℝ))))+(movingB a0 (baseD ((0:ℝ)))))/2)) (mvJet11 d0 a0 L):=by
    apply moving_stageC_jet D d0 K e _ _ _ _ h hd hv JmvJet10 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet10.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.2.1 (11:Fin 19)
      change ((movingB (a k) (baseD ((0:ℝ))))+(baseD (movingB (a k) ((0:ℝ)))))/2=1 ∨ (1:ℝ)/5≤|((movingB (a k) (baseD ((0:ℝ))))+(baseD (movingB (a k) ((0:ℝ)))))/2-1| at H
      have E:((baseD (movingB (a k) ((0:ℝ))))+(movingB (a k) (baseD ((0:ℝ)))))/2=((movingB (a k) (baseD ((0:ℝ))))+(baseD (movingB (a k) ((0:ℝ)))))/2:=by ring
      rwa [E]
  have JmvJet12:CenteredJet e (fun k=>movingB (a k) (baseC ((0:ℝ)))) (fun k=>B k (C k ((0:ℝ)))) (movingB a0 (baseC ((0:ℝ)))) (mvJet12 d0 a0 L):=by
    apply moving_stageB_jet D d0 K e a _ _ a0 _ _ h hd hv ha ah0 JmvJet3 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet3.base ha ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.1 (1:Fin 19)
      exact H
    · intro tie
      refine moving_tie_of_separated JmvJet3.base hhi ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.1 (1:Fin 19)
      exact H
  have JmvJet13:CenteredJet e (fun k=>baseC (movingB (a k) ((0:ℝ)))) (fun k=>C k (B k ((0:ℝ)))) (baseC (movingB a0 ((0:ℝ)))) (mvJet13 d0 a0 L):=by
    apply moving_stageC_jet D d0 K e _ _ _ _ h hd hv JmvJet7 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet7.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.2.1 (1:Fin 19)
      exact H
  have JmvJet14:CenteredJet e (fun k=>((movingB (a k) (baseC ((0:ℝ))))+(baseC (movingB (a k) ((0:ℝ)))))/2) (fun k=>((B k (C k ((0:ℝ))))+(C k (B k ((0:ℝ)))))/2) (((movingB a0 (baseC ((0:ℝ))))+(baseC (movingB a0 ((0:ℝ)))))/2) (mvJet14 d0 a0 L):=by
    exact ((JmvJet12).add JmvJet13).div_const 2
  have JmvJet15:CenteredJet e (fun k=>baseD (((movingB (a k) (baseC ((0:ℝ))))+(baseC (movingB (a k) ((0:ℝ)))))/2)) (fun k=>E k (((B k (C k ((0:ℝ))))+(C k (B k ((0:ℝ)))))/2)) (baseD (((movingB a0 (baseC ((0:ℝ))))+(baseC (movingB a0 ((0:ℝ)))))/2)) (mvJet15 d0 a0 L):=by
    have p:0<((movingB a0 (baseC ((0:ℝ))))+(baseC (movingB a0 ((0:ℝ)))))/2:=pos 11
    have G:Tendsto (fun k=>g k (((movingB a0 (baseC ((0:ℝ))))+(baseC (movingB a0 ((0:ℝ)))))/2)) atTop (𝓝 (L 11)):=gt 11
    exact centered_fourth_positive g e _ _ _ _ _ JmvJet14 p ep et gp G
  have JmvJet16:CenteredJet e (fun k=>((movingB (a k) (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (movingB (a k) ((0:ℝ))))+(movingB (a k) (baseD ((0:ℝ)))))/2))+(baseD (((movingB (a k) (baseC ((0:ℝ))))+(baseC (movingB (a k) ((0:ℝ)))))/2)))/3) (fun k=>((B k (((C k (E k ((0:ℝ))))+(E k (C k ((0:ℝ)))))/2))+(C k (((E k (B k ((0:ℝ))))+(B k (E k ((0:ℝ)))))/2))+(E k (((B k (C k ((0:ℝ))))+(C k (B k ((0:ℝ)))))/2)))/3) (((movingB a0 (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (movingB a0 ((0:ℝ))))+(movingB a0 (baseD ((0:ℝ)))))/2))+(baseD (((movingB a0 (baseC ((0:ℝ))))+(baseC (movingB a0 ((0:ℝ)))))/2)))/3) (mvJet16 d0 a0 L):=by
    exact (((JmvJet6).add JmvJet11).add JmvJet15).div_const 3
  have JmvJet17:CenteredJet e (fun k=>movingA (a k) (((movingB (a k) (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (movingB (a k) ((0:ℝ))))+(movingB (a k) (baseD ((0:ℝ)))))/2))+(baseD (((movingB (a k) (baseC ((0:ℝ))))+(baseC (movingB (a k) ((0:ℝ)))))/2)))/3)) (fun k=>A k (((B k (((C k (E k ((0:ℝ))))+(E k (C k ((0:ℝ)))))/2))+(C k (((E k (B k ((0:ℝ))))+(B k (E k ((0:ℝ)))))/2))+(E k (((B k (C k ((0:ℝ))))+(C k (B k ((0:ℝ)))))/2)))/3)) (movingA a0 (((movingB a0 (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (movingB a0 ((0:ℝ))))+(movingB a0 (baseD ((0:ℝ)))))/2))+(baseD (((movingB a0 (baseC ((0:ℝ))))+(baseC (movingB a0 ((0:ℝ)))))/2)))/3)) (mvJet17 d0 a0 L):=by
    apply moving_stageA_jet D d0 K e a _ _ a0 _ _ h hd hv ha JmvJet16 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet16.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).1 (18:Fin 19)
      exact H
  have JmvJet18:CenteredJet e (fun k=>movingA (a k) (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2)) (fun k=>A k (((C k (E k ((0:ℝ))))+(E k (C k ((0:ℝ)))))/2)) (movingA a0 (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2)) (mvJet18 d0 a0 L):=by
    apply moving_stageA_jet D d0 K e a _ _ a0 _ _ h hd hv ha JmvJet5 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet5.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).1 (11:Fin 19)
      exact H
  have JmvJet19:CenteredJet e (fun k=>movingA (a k) ((0:ℝ))) (fun k=>A k ((0:ℝ))) (movingA a0 ((0:ℝ))) (mvJet19 d0 a0 L):=by
    apply moving_stageA_jet D d0 K e a _ _ a0 _ _ h hd hv ha JmvJet0 ep et
    · intro tie
      exact Eventually.of_forall (fun _=>rfl)
  have JmvJet20:CenteredJet e (fun k=>baseD (movingA (a k) ((0:ℝ)))) (fun k=>E k (A k ((0:ℝ)))) (baseD (movingA a0 ((0:ℝ)))) (mvJet20 d0 a0 L):=by
    have p:0<movingA a0 ((0:ℝ)):=pos 0
    have G:Tendsto (fun k=>g k (movingA a0 ((0:ℝ)))) atTop (𝓝 (L 0)):=gt 0
    exact centered_fourth_positive g e _ _ _ _ _ JmvJet19 p ep et gp G
  have JmvJet21:CenteredJet e (fun k=>movingA (a k) (baseD ((0:ℝ)))) (fun k=>A k (E k ((0:ℝ)))) (movingA a0 (baseD ((0:ℝ)))) (mvJet21 d0 a0 L):=by
    apply moving_stageA_jet D d0 K e a _ _ a0 _ _ h hd hv ha JmvJet1 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet1.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).1 (2:Fin 19)
      exact H
  have JmvJet22:CenteredJet e (fun k=>((baseD (movingA (a k) ((0:ℝ))))+(movingA (a k) (baseD ((0:ℝ)))))/2) (fun k=>((E k (A k ((0:ℝ))))+(A k (E k ((0:ℝ)))))/2) (((baseD (movingA a0 ((0:ℝ))))+(movingA a0 (baseD ((0:ℝ)))))/2) (mvJet22 d0 a0 L):=by
    exact ((JmvJet20).add JmvJet21).div_const 2
  have JmvJet23:CenteredJet e (fun k=>baseC (((baseD (movingA (a k) ((0:ℝ))))+(movingA (a k) (baseD ((0:ℝ)))))/2)) (fun k=>C k (((E k (A k ((0:ℝ))))+(A k (E k ((0:ℝ)))))/2)) (baseC (((baseD (movingA a0 ((0:ℝ))))+(movingA a0 (baseD ((0:ℝ)))))/2)) (mvJet23 d0 a0 L):=by
    apply moving_stageC_jet D d0 K e _ _ _ _ h hd hv JmvJet22 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet22.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.2.1 (10:Fin 19)
      change ((movingA (a k) (baseD ((0:ℝ))))+(baseD (movingA (a k) ((0:ℝ)))))/2=1 ∨ (1:ℝ)/5≤|((movingA (a k) (baseD ((0:ℝ))))+(baseD (movingA (a k) ((0:ℝ)))))/2-1| at H
      have E:((baseD (movingA (a k) ((0:ℝ))))+(movingA (a k) (baseD ((0:ℝ)))))/2=((movingA (a k) (baseD ((0:ℝ))))+(baseD (movingA (a k) ((0:ℝ)))))/2:=by ring
      rwa [E]
  have JmvJet24:CenteredJet e (fun k=>movingA (a k) (baseC ((0:ℝ)))) (fun k=>A k (C k ((0:ℝ)))) (movingA a0 (baseC ((0:ℝ)))) (mvJet24 d0 a0 L):=by
    apply moving_stageA_jet D d0 K e a _ _ a0 _ _ h hd hv ha JmvJet3 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet3.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).1 (1:Fin 19)
      exact H
  have JmvJet25:CenteredJet e (fun k=>baseC (movingA (a k) ((0:ℝ)))) (fun k=>C k (A k ((0:ℝ)))) (baseC (movingA a0 ((0:ℝ)))) (mvJet25 d0 a0 L):=by
    apply moving_stageC_jet D d0 K e _ _ _ _ h hd hv JmvJet19 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet19.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.2.1 (0:Fin 19)
      exact H
  have JmvJet26:CenteredJet e (fun k=>((movingA (a k) (baseC ((0:ℝ))))+(baseC (movingA (a k) ((0:ℝ)))))/2) (fun k=>((A k (C k ((0:ℝ))))+(C k (A k ((0:ℝ)))))/2) (((movingA a0 (baseC ((0:ℝ))))+(baseC (movingA a0 ((0:ℝ)))))/2) (mvJet26 d0 a0 L):=by
    exact ((JmvJet24).add JmvJet25).div_const 2
  have JmvJet27:CenteredJet e (fun k=>baseD (((movingA (a k) (baseC ((0:ℝ))))+(baseC (movingA (a k) ((0:ℝ)))))/2)) (fun k=>E k (((A k (C k ((0:ℝ))))+(C k (A k ((0:ℝ)))))/2)) (baseD (((movingA a0 (baseC ((0:ℝ))))+(baseC (movingA a0 ((0:ℝ)))))/2)) (mvJet27 d0 a0 L):=by
    have p:0<((movingA a0 (baseC ((0:ℝ))))+(baseC (movingA a0 ((0:ℝ)))))/2:=pos 10
    have G:Tendsto (fun k=>g k (((movingA a0 (baseC ((0:ℝ))))+(baseC (movingA a0 ((0:ℝ)))))/2)) atTop (𝓝 (L 10)):=gt 10
    exact centered_fourth_positive g e _ _ _ _ _ JmvJet26 p ep et gp G
  have JmvJet28:CenteredJet e (fun k=>((movingA (a k) (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (movingA (a k) ((0:ℝ))))+(movingA (a k) (baseD ((0:ℝ)))))/2))+(baseD (((movingA (a k) (baseC ((0:ℝ))))+(baseC (movingA (a k) ((0:ℝ)))))/2)))/3) (fun k=>((A k (((C k (E k ((0:ℝ))))+(E k (C k ((0:ℝ)))))/2))+(C k (((E k (A k ((0:ℝ))))+(A k (E k ((0:ℝ)))))/2))+(E k (((A k (C k ((0:ℝ))))+(C k (A k ((0:ℝ)))))/2)))/3) (((movingA a0 (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (movingA a0 ((0:ℝ))))+(movingA a0 (baseD ((0:ℝ)))))/2))+(baseD (((movingA a0 (baseC ((0:ℝ))))+(baseC (movingA a0 ((0:ℝ)))))/2)))/3) (mvJet28 d0 a0 L):=by
    exact (((JmvJet18).add JmvJet23).add JmvJet27).div_const 3
  have JmvJet29:CenteredJet e (fun k=>movingB (a k) (((movingA (a k) (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (movingA (a k) ((0:ℝ))))+(movingA (a k) (baseD ((0:ℝ)))))/2))+(baseD (((movingA (a k) (baseC ((0:ℝ))))+(baseC (movingA (a k) ((0:ℝ)))))/2)))/3)) (fun k=>B k (((A k (((C k (E k ((0:ℝ))))+(E k (C k ((0:ℝ)))))/2))+(C k (((E k (A k ((0:ℝ))))+(A k (E k ((0:ℝ)))))/2))+(E k (((A k (C k ((0:ℝ))))+(C k (A k ((0:ℝ)))))/2)))/3)) (movingB a0 (((movingA a0 (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (movingA a0 ((0:ℝ))))+(movingA a0 (baseD ((0:ℝ)))))/2))+(baseD (((movingA a0 (baseC ((0:ℝ))))+(baseC (movingA a0 ((0:ℝ)))))/2)))/3)) (mvJet29 d0 a0 L):=by
    apply moving_stageB_jet D d0 K e a _ _ a0 _ _ h hd hv ha ah0 JmvJet28 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet28.base ha ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.1 (18:Fin 19)
      exact H
    · intro tie
      refine moving_tie_of_separated JmvJet28.base hhi ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.1 (18:Fin 19)
      exact H
  have JmvJet30:CenteredJet e (fun k=>((movingB (a k) (baseD ((0:ℝ))))+(baseD (movingB (a k) ((0:ℝ)))))/2) (fun k=>((B k (E k ((0:ℝ))))+(E k (B k ((0:ℝ)))))/2) (((movingB a0 (baseD ((0:ℝ))))+(baseD (movingB a0 ((0:ℝ)))))/2) (mvJet30 d0 a0 L):=by
    exact ((JmvJet9).add JmvJet8).div_const 2
  have JmvJet31:CenteredJet e (fun k=>movingA (a k) (((movingB (a k) (baseD ((0:ℝ))))+(baseD (movingB (a k) ((0:ℝ)))))/2)) (fun k=>A k (((B k (E k ((0:ℝ))))+(E k (B k ((0:ℝ)))))/2)) (movingA a0 (((movingB a0 (baseD ((0:ℝ))))+(baseD (movingB a0 ((0:ℝ)))))/2)) (mvJet31 d0 a0 L):=by
    apply moving_stageA_jet D d0 K e a _ _ a0 _ _ h hd hv ha JmvJet30 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet30.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).1 (10:Fin 19)
      exact H
  have JmvJet32:CenteredJet e (fun k=>movingB (a k) (((baseD (movingA (a k) ((0:ℝ))))+(movingA (a k) (baseD ((0:ℝ)))))/2)) (fun k=>B k (((E k (A k ((0:ℝ))))+(A k (E k ((0:ℝ)))))/2)) (movingB a0 (((baseD (movingA a0 ((0:ℝ))))+(movingA a0 (baseD ((0:ℝ)))))/2)) (mvJet32 d0 a0 L):=by
    apply moving_stageB_jet D d0 K e a _ _ a0 _ _ h hd hv ha ah0 JmvJet22 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet22.base ha ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.1 (10:Fin 19)
      change ((movingA (a k) (baseD ((0:ℝ))))+(baseD (movingA (a k) ((0:ℝ)))))/2=a k ∨ (1:ℝ)/5≤|((movingA (a k) (baseD ((0:ℝ))))+(baseD (movingA (a k) ((0:ℝ)))))/2-a k| at H
      have E:((baseD (movingA (a k) ((0:ℝ))))+(movingA (a k) (baseD ((0:ℝ)))))/2=((movingA (a k) (baseD ((0:ℝ))))+(baseD (movingA (a k) ((0:ℝ)))))/2:=by ring
      rwa [E]
    · intro tie
      refine moving_tie_of_separated JmvJet22.base hhi ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.1 (10:Fin 19)
      change ((movingA (a k) (baseD ((0:ℝ))))+(baseD (movingA (a k) ((0:ℝ)))))/2=movingHi (a k) ∨ (1:ℝ)/5≤|((movingA (a k) (baseD ((0:ℝ))))+(baseD (movingA (a k) ((0:ℝ)))))/2-movingHi (a k)| at H
      have E:((baseD (movingA (a k) ((0:ℝ))))+(movingA (a k) (baseD ((0:ℝ)))))/2=((movingA (a k) (baseD ((0:ℝ))))+(baseD (movingA (a k) ((0:ℝ)))))/2:=by ring
      rwa [E]
  have JmvJet33:CenteredJet e (fun k=>movingA (a k) (movingB (a k) ((0:ℝ)))) (fun k=>A k (B k ((0:ℝ)))) (movingA a0 (movingB a0 ((0:ℝ)))) (mvJet33 d0 a0 L):=by
    apply moving_stageA_jet D d0 K e a _ _ a0 _ _ h hd hv ha JmvJet7 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet7.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).1 (0:Fin 19)
      exact H
  have JmvJet34:CenteredJet e (fun k=>movingB (a k) (movingA (a k) ((0:ℝ)))) (fun k=>B k (A k ((0:ℝ)))) (movingB a0 (movingA a0 ((0:ℝ)))) (mvJet34 d0 a0 L):=by
    apply moving_stageB_jet D d0 K e a _ _ a0 _ _ h hd hv ha ah0 JmvJet19 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet19.base ha ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.1 (0:Fin 19)
      exact H
    · intro tie
      refine moving_tie_of_separated JmvJet19.base hhi ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.1 (0:Fin 19)
      exact H
  have JmvJet35:CenteredJet e (fun k=>((movingA (a k) (movingB (a k) ((0:ℝ))))+(movingB (a k) (movingA (a k) ((0:ℝ)))))/2) (fun k=>((A k (B k ((0:ℝ))))+(B k (A k ((0:ℝ)))))/2) (((movingA a0 (movingB a0 ((0:ℝ))))+(movingB a0 (movingA a0 ((0:ℝ)))))/2) (mvJet35 d0 a0 L):=by
    exact ((JmvJet33).add JmvJet34).div_const 2
  have JmvJet36:CenteredJet e (fun k=>baseD (((movingA (a k) (movingB (a k) ((0:ℝ))))+(movingB (a k) (movingA (a k) ((0:ℝ)))))/2)) (fun k=>E k (((A k (B k ((0:ℝ))))+(B k (A k ((0:ℝ)))))/2)) (baseD (((movingA a0 (movingB a0 ((0:ℝ))))+(movingB a0 (movingA a0 ((0:ℝ)))))/2)) (mvJet36 d0 a0 L):=by
    have p:0<((movingA a0 (movingB a0 ((0:ℝ))))+(movingB a0 (movingA a0 ((0:ℝ)))))/2:=pos 9
    have G:Tendsto (fun k=>g k (((movingA a0 (movingB a0 ((0:ℝ))))+(movingB a0 (movingA a0 ((0:ℝ)))))/2)) atTop (𝓝 (L 9)):=gt 9
    exact centered_fourth_positive g e _ _ _ _ _ JmvJet35 p ep et gp G
  have JmvJet37:CenteredJet e (fun k=>((movingA (a k) (((movingB (a k) (baseD ((0:ℝ))))+(baseD (movingB (a k) ((0:ℝ)))))/2))+(movingB (a k) (((baseD (movingA (a k) ((0:ℝ))))+(movingA (a k) (baseD ((0:ℝ)))))/2))+(baseD (((movingA (a k) (movingB (a k) ((0:ℝ))))+(movingB (a k) (movingA (a k) ((0:ℝ)))))/2)))/3) (fun k=>((A k (((B k (E k ((0:ℝ))))+(E k (B k ((0:ℝ)))))/2))+(B k (((E k (A k ((0:ℝ))))+(A k (E k ((0:ℝ)))))/2))+(E k (((A k (B k ((0:ℝ))))+(B k (A k ((0:ℝ)))))/2)))/3) (((movingA a0 (((movingB a0 (baseD ((0:ℝ))))+(baseD (movingB a0 ((0:ℝ)))))/2))+(movingB a0 (((baseD (movingA a0 ((0:ℝ))))+(movingA a0 (baseD ((0:ℝ)))))/2))+(baseD (((movingA a0 (movingB a0 ((0:ℝ))))+(movingB a0 (movingA a0 ((0:ℝ)))))/2)))/3) (mvJet37 d0 a0 L):=by
    exact (((JmvJet31).add JmvJet32).add JmvJet36).div_const 3
  have JmvJet38:CenteredJet e (fun k=>baseC (((movingA (a k) (((movingB (a k) (baseD ((0:ℝ))))+(baseD (movingB (a k) ((0:ℝ)))))/2))+(movingB (a k) (((baseD (movingA (a k) ((0:ℝ))))+(movingA (a k) (baseD ((0:ℝ)))))/2))+(baseD (((movingA (a k) (movingB (a k) ((0:ℝ))))+(movingB (a k) (movingA (a k) ((0:ℝ)))))/2)))/3)) (fun k=>C k (((A k (((B k (E k ((0:ℝ))))+(E k (B k ((0:ℝ)))))/2))+(B k (((E k (A k ((0:ℝ))))+(A k (E k ((0:ℝ)))))/2))+(E k (((A k (B k ((0:ℝ))))+(B k (A k ((0:ℝ)))))/2)))/3)) (baseC (((movingA a0 (((movingB a0 (baseD ((0:ℝ))))+(baseD (movingB a0 ((0:ℝ)))))/2))+(movingB a0 (((baseD (movingA a0 ((0:ℝ))))+(movingA a0 (baseD ((0:ℝ)))))/2))+(baseD (((movingA a0 (movingB a0 ((0:ℝ))))+(movingB a0 (movingA a0 ((0:ℝ)))))/2)))/3)) (mvJet38 d0 a0 L):=by
    apply moving_stageC_jet D d0 K e _ _ _ _ h hd hv JmvJet37 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet37.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.2.1 (18:Fin 19)
      exact H
  have JmvJet39:CenteredJet e (fun k=>movingA (a k) (((movingB (a k) (baseC ((0:ℝ))))+(baseC (movingB (a k) ((0:ℝ)))))/2)) (fun k=>A k (((B k (C k ((0:ℝ))))+(C k (B k ((0:ℝ)))))/2)) (movingA a0 (((movingB a0 (baseC ((0:ℝ))))+(baseC (movingB a0 ((0:ℝ)))))/2)) (mvJet39 d0 a0 L):=by
    apply moving_stageA_jet D d0 K e a _ _ a0 _ _ h hd hv ha JmvJet14 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet14.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).1 (9:Fin 19)
      exact H
  have JmvJet40:CenteredJet e (fun k=>((baseC (movingA (a k) ((0:ℝ))))+(movingA (a k) (baseC ((0:ℝ)))))/2) (fun k=>((C k (A k ((0:ℝ))))+(A k (C k ((0:ℝ)))))/2) (((baseC (movingA a0 ((0:ℝ))))+(movingA a0 (baseC ((0:ℝ)))))/2) (mvJet40 d0 a0 L):=by
    exact ((JmvJet25).add JmvJet24).div_const 2
  have JmvJet41:CenteredJet e (fun k=>movingB (a k) (((baseC (movingA (a k) ((0:ℝ))))+(movingA (a k) (baseC ((0:ℝ)))))/2)) (fun k=>B k (((C k (A k ((0:ℝ))))+(A k (C k ((0:ℝ)))))/2)) (movingB a0 (((baseC (movingA a0 ((0:ℝ))))+(movingA a0 (baseC ((0:ℝ)))))/2)) (mvJet41 d0 a0 L):=by
    apply moving_stageB_jet D d0 K e a _ _ a0 _ _ h hd hv ha ah0 JmvJet40 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet40.base ha ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.1 (9:Fin 19)
      change ((movingA (a k) (baseC ((0:ℝ))))+(baseC (movingA (a k) ((0:ℝ)))))/2=a k ∨ (1:ℝ)/5≤|((movingA (a k) (baseC ((0:ℝ))))+(baseC (movingA (a k) ((0:ℝ)))))/2-a k| at H
      have E:((baseC (movingA (a k) ((0:ℝ))))+(movingA (a k) (baseC ((0:ℝ)))))/2=((movingA (a k) (baseC ((0:ℝ))))+(baseC (movingA (a k) ((0:ℝ)))))/2:=by ring
      rwa [E]
    · intro tie
      refine moving_tie_of_separated JmvJet40.base hhi ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.1 (9:Fin 19)
      change ((movingA (a k) (baseC ((0:ℝ))))+(baseC (movingA (a k) ((0:ℝ)))))/2=movingHi (a k) ∨ (1:ℝ)/5≤|((movingA (a k) (baseC ((0:ℝ))))+(baseC (movingA (a k) ((0:ℝ)))))/2-movingHi (a k)| at H
      have E:((baseC (movingA (a k) ((0:ℝ))))+(movingA (a k) (baseC ((0:ℝ)))))/2=((movingA (a k) (baseC ((0:ℝ))))+(baseC (movingA (a k) ((0:ℝ)))))/2:=by ring
      rwa [E]
  have JmvJet42:CenteredJet e (fun k=>baseC (((movingA (a k) (movingB (a k) ((0:ℝ))))+(movingB (a k) (movingA (a k) ((0:ℝ)))))/2)) (fun k=>C k (((A k (B k ((0:ℝ))))+(B k (A k ((0:ℝ)))))/2)) (baseC (((movingA a0 (movingB a0 ((0:ℝ))))+(movingB a0 (movingA a0 ((0:ℝ)))))/2)) (mvJet42 d0 a0 L):=by
    apply moving_stageC_jet D d0 K e _ _ _ _ h hd hv JmvJet35 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet35.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.2.1 (9:Fin 19)
      exact H
  have JmvJet43:CenteredJet e (fun k=>((movingA (a k) (((movingB (a k) (baseC ((0:ℝ))))+(baseC (movingB (a k) ((0:ℝ)))))/2))+(movingB (a k) (((baseC (movingA (a k) ((0:ℝ))))+(movingA (a k) (baseC ((0:ℝ)))))/2))+(baseC (((movingA (a k) (movingB (a k) ((0:ℝ))))+(movingB (a k) (movingA (a k) ((0:ℝ)))))/2)))/3) (fun k=>((A k (((B k (C k ((0:ℝ))))+(C k (B k ((0:ℝ)))))/2))+(B k (((C k (A k ((0:ℝ))))+(A k (C k ((0:ℝ)))))/2))+(C k (((A k (B k ((0:ℝ))))+(B k (A k ((0:ℝ)))))/2)))/3) (((movingA a0 (((movingB a0 (baseC ((0:ℝ))))+(baseC (movingB a0 ((0:ℝ)))))/2))+(movingB a0 (((baseC (movingA a0 ((0:ℝ))))+(movingA a0 (baseC ((0:ℝ)))))/2))+(baseC (((movingA a0 (movingB a0 ((0:ℝ))))+(movingB a0 (movingA a0 ((0:ℝ)))))/2)))/3) (mvJet43 d0 a0 L):=by
    exact (((JmvJet39).add JmvJet41).add JmvJet42).div_const 3
  have JmvJet44:CenteredJet e (fun k=>baseD (((movingA (a k) (((movingB (a k) (baseC ((0:ℝ))))+(baseC (movingB (a k) ((0:ℝ)))))/2))+(movingB (a k) (((baseC (movingA (a k) ((0:ℝ))))+(movingA (a k) (baseC ((0:ℝ)))))/2))+(baseC (((movingA (a k) (movingB (a k) ((0:ℝ))))+(movingB (a k) (movingA (a k) ((0:ℝ)))))/2)))/3)) (fun k=>E k (((A k (((B k (C k ((0:ℝ))))+(C k (B k ((0:ℝ)))))/2))+(B k (((C k (A k ((0:ℝ))))+(A k (C k ((0:ℝ)))))/2))+(C k (((A k (B k ((0:ℝ))))+(B k (A k ((0:ℝ)))))/2)))/3)) (baseD (((movingA a0 (((movingB a0 (baseC ((0:ℝ))))+(baseC (movingB a0 ((0:ℝ)))))/2))+(movingB a0 (((baseC (movingA a0 ((0:ℝ))))+(movingA a0 (baseC ((0:ℝ)))))/2))+(baseC (((movingA a0 (movingB a0 ((0:ℝ))))+(movingB a0 (movingA a0 ((0:ℝ)))))/2)))/3)) (mvJet44 d0 a0 L):=by
    have p:0<((movingA a0 (((movingB a0 (baseC ((0:ℝ))))+(baseC (movingB a0 ((0:ℝ)))))/2))+(movingB a0 (((baseC (movingA a0 ((0:ℝ))))+(movingA a0 (baseC ((0:ℝ)))))/2))+(baseC (((movingA a0 (movingB a0 ((0:ℝ))))+(movingB a0 (movingA a0 ((0:ℝ)))))/2)))/3:=pos 18
    have G:Tendsto (fun k=>g k (((movingA a0 (((movingB a0 (baseC ((0:ℝ))))+(baseC (movingB a0 ((0:ℝ)))))/2))+(movingB a0 (((baseC (movingA a0 ((0:ℝ))))+(movingA a0 (baseC ((0:ℝ)))))/2))+(baseC (((movingA a0 (movingB a0 ((0:ℝ))))+(movingB a0 (movingA a0 ((0:ℝ)))))/2)))/3)) atTop (𝓝 (L 18)):=gt 18
    exact centered_fourth_positive g e _ _ _ _ _ JmvJet43 p ep et gp G
  have JmvJet45:CenteredJet e (fun k=>((movingA (a k) (((movingB (a k) (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (movingB (a k) ((0:ℝ))))+(movingB (a k) (baseD ((0:ℝ)))))/2))+(baseD (((movingB (a k) (baseC ((0:ℝ))))+(baseC (movingB (a k) ((0:ℝ)))))/2)))/3))+(movingB (a k) (((movingA (a k) (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (movingA (a k) ((0:ℝ))))+(movingA (a k) (baseD ((0:ℝ)))))/2))+(baseD (((movingA (a k) (baseC ((0:ℝ))))+(baseC (movingA (a k) ((0:ℝ)))))/2)))/3))+(baseC (((movingA (a k) (((movingB (a k) (baseD ((0:ℝ))))+(baseD (movingB (a k) ((0:ℝ)))))/2))+(movingB (a k) (((baseD (movingA (a k) ((0:ℝ))))+(movingA (a k) (baseD ((0:ℝ)))))/2))+(baseD (((movingA (a k) (movingB (a k) ((0:ℝ))))+(movingB (a k) (movingA (a k) ((0:ℝ)))))/2)))/3))+(baseD (((movingA (a k) (((movingB (a k) (baseC ((0:ℝ))))+(baseC (movingB (a k) ((0:ℝ)))))/2))+(movingB (a k) (((baseC (movingA (a k) ((0:ℝ))))+(movingA (a k) (baseC ((0:ℝ)))))/2))+(baseC (((movingA (a k) (movingB (a k) ((0:ℝ))))+(movingB (a k) (movingA (a k) ((0:ℝ)))))/2)))/3)))/4) (fun k=>((A k (((B k (((C k (E k ((0:ℝ))))+(E k (C k ((0:ℝ)))))/2))+(C k (((E k (B k ((0:ℝ))))+(B k (E k ((0:ℝ)))))/2))+(E k (((B k (C k ((0:ℝ))))+(C k (B k ((0:ℝ)))))/2)))/3))+(B k (((A k (((C k (E k ((0:ℝ))))+(E k (C k ((0:ℝ)))))/2))+(C k (((E k (A k ((0:ℝ))))+(A k (E k ((0:ℝ)))))/2))+(E k (((A k (C k ((0:ℝ))))+(C k (A k ((0:ℝ)))))/2)))/3))+(C k (((A k (((B k (E k ((0:ℝ))))+(E k (B k ((0:ℝ)))))/2))+(B k (((E k (A k ((0:ℝ))))+(A k (E k ((0:ℝ)))))/2))+(E k (((A k (B k ((0:ℝ))))+(B k (A k ((0:ℝ)))))/2)))/3))+(E k (((A k (((B k (C k ((0:ℝ))))+(C k (B k ((0:ℝ)))))/2))+(B k (((C k (A k ((0:ℝ))))+(A k (C k ((0:ℝ)))))/2))+(C k (((A k (B k ((0:ℝ))))+(B k (A k ((0:ℝ)))))/2)))/3)))/4) (((movingA a0 (((movingB a0 (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (movingB a0 ((0:ℝ))))+(movingB a0 (baseD ((0:ℝ)))))/2))+(baseD (((movingB a0 (baseC ((0:ℝ))))+(baseC (movingB a0 ((0:ℝ)))))/2)))/3))+(movingB a0 (((movingA a0 (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (movingA a0 ((0:ℝ))))+(movingA a0 (baseD ((0:ℝ)))))/2))+(baseD (((movingA a0 (baseC ((0:ℝ))))+(baseC (movingA a0 ((0:ℝ)))))/2)))/3))+(baseC (((movingA a0 (((movingB a0 (baseD ((0:ℝ))))+(baseD (movingB a0 ((0:ℝ)))))/2))+(movingB a0 (((baseD (movingA a0 ((0:ℝ))))+(movingA a0 (baseD ((0:ℝ)))))/2))+(baseD (((movingA a0 (movingB a0 ((0:ℝ))))+(movingB a0 (movingA a0 ((0:ℝ)))))/2)))/3))+(baseD (((movingA a0 (((movingB a0 (baseC ((0:ℝ))))+(baseC (movingB a0 ((0:ℝ)))))/2))+(movingB a0 (((baseC (movingA a0 ((0:ℝ))))+(movingA a0 (baseC ((0:ℝ)))))/2))+(baseC (((movingA a0 (movingB a0 ((0:ℝ))))+(movingB a0 (movingA a0 ((0:ℝ)))))/2)))/3)))/4) (mvJet45 d0 a0 L):=by
    exact ((((JmvJet17).add JmvJet29).add JmvJet38).add JmvJet44).div_const 4
  have JmvJet46:CenteredJet e (fun k=>movingB (a k) (baseC (baseD ((0:ℝ))))) (fun k=>B k (C k (E k ((0:ℝ))))) (movingB a0 (baseC (baseD ((0:ℝ))))) (mvJet46 d0 a0 L):=by
    apply moving_stageB_jet D d0 K e a _ _ a0 _ _ h hd hv ha ah0 JmvJet2 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet2.base ha ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.1 (6:Fin 19)
      exact H
    · intro tie
      refine moving_tie_of_separated JmvJet2.base hhi ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.1 (6:Fin 19)
      exact H
  have JmvJet47:CenteredJet e (fun k=>movingA (a k) (movingB (a k) (baseC (baseD ((0:ℝ)))))) (fun k=>A k (B k (C k (E k ((0:ℝ)))))) (movingA a0 (movingB a0 (baseC (baseD ((0:ℝ)))))) (mvJet47 d0 a0 L):=by
    apply moving_stageA_jet D d0 K e a _ _ a0 _ _ h hd hv ha JmvJet46 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet46.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).1 (12:Fin 19)
      exact H
  have JmvJet48:CenteredJet e (fun k=>movingB (a k) (baseD (baseC ((0:ℝ))))) (fun k=>B k (E k (C k ((0:ℝ))))) (movingB a0 (baseD (baseC ((0:ℝ))))) (mvJet48 d0 a0 L):=by
    apply moving_stageB_jet D d0 K e a _ _ a0 _ _ h hd hv ha ah0 JmvJet4 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet4.base ha ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.1 (8:Fin 19)
      exact H
    · intro tie
      refine moving_tie_of_separated JmvJet4.base hhi ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.1 (8:Fin 19)
      exact H
  have JmvJet49:CenteredJet e (fun k=>movingA (a k) (movingB (a k) (baseD (baseC ((0:ℝ)))))) (fun k=>A k (B k (E k (C k ((0:ℝ)))))) (movingA a0 (movingB a0 (baseD (baseC ((0:ℝ)))))) (mvJet49 d0 a0 L):=by
    apply moving_stageA_jet D d0 K e a _ _ a0 _ _ h hd hv ha JmvJet48 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet48.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).1 (13:Fin 19)
      exact H
  have JmvJet50:CenteredJet e (fun k=>baseC (movingB (a k) (baseD ((0:ℝ))))) (fun k=>C k (B k (E k ((0:ℝ))))) (baseC (movingB a0 (baseD ((0:ℝ))))) (mvJet50 d0 a0 L):=by
    apply moving_stageC_jet D d0 K e _ _ _ _ h hd hv JmvJet9 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet9.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.2.1 (6:Fin 19)
      exact H
  have JmvJet51:CenteredJet e (fun k=>movingA (a k) (baseC (movingB (a k) (baseD ((0:ℝ)))))) (fun k=>A k (C k (B k (E k ((0:ℝ)))))) (movingA a0 (baseC (movingB a0 (baseD ((0:ℝ)))))) (mvJet51 d0 a0 L):=by
    apply moving_stageA_jet D d0 K e a _ _ a0 _ _ h hd hv ha JmvJet50 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet50.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).1 (14:Fin 19)
      exact H
  have JmvJet52:CenteredJet e (fun k=>baseC (baseD (movingB (a k) ((0:ℝ))))) (fun k=>C k (E k (B k ((0:ℝ))))) (baseC (baseD (movingB a0 ((0:ℝ))))) (mvJet52 d0 a0 L):=by
    apply moving_stageC_jet D d0 K e _ _ _ _ h hd hv JmvJet8 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet8.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.2.1 (8:Fin 19)
      exact H
  have JmvJet53:CenteredJet e (fun k=>movingA (a k) (baseC (baseD (movingB (a k) ((0:ℝ)))))) (fun k=>A k (C k (E k (B k ((0:ℝ)))))) (movingA a0 (baseC (baseD (movingB a0 ((0:ℝ)))))) (mvJet53 d0 a0 L):=by
    apply moving_stageA_jet D d0 K e a _ _ a0 _ _ h hd hv ha JmvJet52 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet52.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).1 (15:Fin 19)
      exact H
  have JmvJet54:CenteredJet e (fun k=>baseD (movingB (a k) (baseC ((0:ℝ))))) (fun k=>E k (B k (C k ((0:ℝ))))) (baseD (movingB a0 (baseC ((0:ℝ))))) (mvJet54 d0 a0 L):=by
    have p:0<movingB a0 (baseC ((0:ℝ))):=pos 6
    have G:Tendsto (fun k=>g k (movingB a0 (baseC ((0:ℝ))))) atTop (𝓝 (L 6)):=gt 6
    exact centered_fourth_positive g e _ _ _ _ _ JmvJet12 p ep et gp G
  have JmvJet55:CenteredJet e (fun k=>movingA (a k) (baseD (movingB (a k) (baseC ((0:ℝ)))))) (fun k=>A k (E k (B k (C k ((0:ℝ)))))) (movingA a0 (baseD (movingB a0 (baseC ((0:ℝ)))))) (mvJet55 d0 a0 L):=by
    apply moving_stageA_jet D d0 K e a _ _ a0 _ _ h hd hv ha JmvJet54 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet54.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).1 (16:Fin 19)
      exact H
  have JmvJet56:CenteredJet e (fun k=>baseD (baseC (movingB (a k) ((0:ℝ))))) (fun k=>E k (C k (B k ((0:ℝ))))) (baseD (baseC (movingB a0 ((0:ℝ))))) (mvJet56 d0 a0 L):=by
    have p:0<baseC (movingB a0 ((0:ℝ))):=pos 8
    have G:Tendsto (fun k=>g k (baseC (movingB a0 ((0:ℝ))))) atTop (𝓝 (L 8)):=gt 8
    exact centered_fourth_positive g e _ _ _ _ _ JmvJet13 p ep et gp G
  have JmvJet57:CenteredJet e (fun k=>movingA (a k) (baseD (baseC (movingB (a k) ((0:ℝ)))))) (fun k=>A k (E k (C k (B k ((0:ℝ)))))) (movingA a0 (baseD (baseC (movingB a0 ((0:ℝ)))))) (mvJet57 d0 a0 L):=by
    apply moving_stageA_jet D d0 K e a _ _ a0 _ _ h hd hv ha JmvJet56 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet56.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).1 (17:Fin 19)
      exact H
  have JmvJet58:CenteredJet e (fun k=>movingA (a k) (baseC (baseD ((0:ℝ))))) (fun k=>A k (C k (E k ((0:ℝ))))) (movingA a0 (baseC (baseD ((0:ℝ))))) (mvJet58 d0 a0 L):=by
    apply moving_stageA_jet D d0 K e a _ _ a0 _ _ h hd hv ha JmvJet2 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet2.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).1 (6:Fin 19)
      exact H
  have JmvJet59:CenteredJet e (fun k=>movingB (a k) (movingA (a k) (baseC (baseD ((0:ℝ)))))) (fun k=>B k (A k (C k (E k ((0:ℝ)))))) (movingB a0 (movingA a0 (baseC (baseD ((0:ℝ)))))) (mvJet59 d0 a0 L):=by
    apply moving_stageB_jet D d0 K e a _ _ a0 _ _ h hd hv ha ah0 JmvJet58 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet58.base ha ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.1 (12:Fin 19)
      exact H
    · intro tie
      refine moving_tie_of_separated JmvJet58.base hhi ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.1 (12:Fin 19)
      exact H
  have JmvJet60:CenteredJet e (fun k=>movingA (a k) (baseD (baseC ((0:ℝ))))) (fun k=>A k (E k (C k ((0:ℝ))))) (movingA a0 (baseD (baseC ((0:ℝ))))) (mvJet60 d0 a0 L):=by
    apply moving_stageA_jet D d0 K e a _ _ a0 _ _ h hd hv ha JmvJet4 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet4.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).1 (8:Fin 19)
      exact H
  have JmvJet61:CenteredJet e (fun k=>movingB (a k) (movingA (a k) (baseD (baseC ((0:ℝ)))))) (fun k=>B k (A k (E k (C k ((0:ℝ)))))) (movingB a0 (movingA a0 (baseD (baseC ((0:ℝ)))))) (mvJet61 d0 a0 L):=by
    apply moving_stageB_jet D d0 K e a _ _ a0 _ _ h hd hv ha ah0 JmvJet60 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet60.base ha ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.1 (13:Fin 19)
      exact H
    · intro tie
      refine moving_tie_of_separated JmvJet60.base hhi ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.1 (13:Fin 19)
      exact H
  have JmvJet62:CenteredJet e (fun k=>baseC (movingA (a k) (baseD ((0:ℝ))))) (fun k=>C k (A k (E k ((0:ℝ))))) (baseC (movingA a0 (baseD ((0:ℝ))))) (mvJet62 d0 a0 L):=by
    apply moving_stageC_jet D d0 K e _ _ _ _ h hd hv JmvJet21 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet21.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.2.1 (4:Fin 19)
      exact H
  have JmvJet63:CenteredJet e (fun k=>movingB (a k) (baseC (movingA (a k) (baseD ((0:ℝ)))))) (fun k=>B k (C k (A k (E k ((0:ℝ)))))) (movingB a0 (baseC (movingA a0 (baseD ((0:ℝ)))))) (mvJet63 d0 a0 L):=by
    apply moving_stageB_jet D d0 K e a _ _ a0 _ _ h hd hv ha ah0 JmvJet62 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet62.base ha ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.1 (14:Fin 19)
      exact H
    · intro tie
      refine moving_tie_of_separated JmvJet62.base hhi ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.1 (14:Fin 19)
      exact H
  have JmvJet64:CenteredJet e (fun k=>baseC (baseD (movingA (a k) ((0:ℝ))))) (fun k=>C k (E k (A k ((0:ℝ))))) (baseC (baseD (movingA a0 ((0:ℝ))))) (mvJet64 d0 a0 L):=by
    apply moving_stageC_jet D d0 K e _ _ _ _ h hd hv JmvJet20 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet20.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.2.1 (7:Fin 19)
      exact H
  have JmvJet65:CenteredJet e (fun k=>movingB (a k) (baseC (baseD (movingA (a k) ((0:ℝ)))))) (fun k=>B k (C k (E k (A k ((0:ℝ)))))) (movingB a0 (baseC (baseD (movingA a0 ((0:ℝ)))))) (mvJet65 d0 a0 L):=by
    apply moving_stageB_jet D d0 K e a _ _ a0 _ _ h hd hv ha ah0 JmvJet64 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet64.base ha ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.1 (15:Fin 19)
      exact H
    · intro tie
      refine moving_tie_of_separated JmvJet64.base hhi ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.1 (15:Fin 19)
      exact H
  have JmvJet66:CenteredJet e (fun k=>baseD (movingA (a k) (baseC ((0:ℝ))))) (fun k=>E k (A k (C k ((0:ℝ))))) (baseD (movingA a0 (baseC ((0:ℝ))))) (mvJet66 d0 a0 L):=by
    have p:0<movingA a0 (baseC ((0:ℝ))):=pos 4
    have G:Tendsto (fun k=>g k (movingA a0 (baseC ((0:ℝ))))) atTop (𝓝 (L 4)):=gt 4
    exact centered_fourth_positive g e _ _ _ _ _ JmvJet24 p ep et gp G
  have JmvJet67:CenteredJet e (fun k=>movingB (a k) (baseD (movingA (a k) (baseC ((0:ℝ)))))) (fun k=>B k (E k (A k (C k ((0:ℝ)))))) (movingB a0 (baseD (movingA a0 (baseC ((0:ℝ)))))) (mvJet67 d0 a0 L):=by
    apply moving_stageB_jet D d0 K e a _ _ a0 _ _ h hd hv ha ah0 JmvJet66 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet66.base ha ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.1 (16:Fin 19)
      exact H
    · intro tie
      refine moving_tie_of_separated JmvJet66.base hhi ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.1 (16:Fin 19)
      exact H
  have JmvJet68:CenteredJet e (fun k=>baseD (baseC (movingA (a k) ((0:ℝ))))) (fun k=>E k (C k (A k ((0:ℝ))))) (baseD (baseC (movingA a0 ((0:ℝ))))) (mvJet68 d0 a0 L):=by
    have p:0<baseC (movingA a0 ((0:ℝ))):=pos 7
    have G:Tendsto (fun k=>g k (baseC (movingA a0 ((0:ℝ))))) atTop (𝓝 (L 7)):=gt 7
    exact centered_fourth_positive g e _ _ _ _ _ JmvJet25 p ep et gp G
  have JmvJet69:CenteredJet e (fun k=>movingB (a k) (baseD (baseC (movingA (a k) ((0:ℝ)))))) (fun k=>B k (E k (C k (A k ((0:ℝ)))))) (movingB a0 (baseD (baseC (movingA a0 ((0:ℝ)))))) (mvJet69 d0 a0 L):=by
    apply moving_stageB_jet D d0 K e a _ _ a0 _ _ h hd hv ha ah0 JmvJet68 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet68.base ha ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.1 (17:Fin 19)
      exact H
    · intro tie
      refine moving_tie_of_separated JmvJet68.base hhi ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.1 (17:Fin 19)
      exact H
  have JmvJet70:CenteredJet e (fun k=>movingA (a k) (movingB (a k) (baseD ((0:ℝ))))) (fun k=>A k (B k (E k ((0:ℝ))))) (movingA a0 (movingB a0 (baseD ((0:ℝ))))) (mvJet70 d0 a0 L):=by
    apply moving_stageA_jet D d0 K e a _ _ a0 _ _ h hd hv ha JmvJet9 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet9.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).1 (4:Fin 19)
      exact H
  have JmvJet71:CenteredJet e (fun k=>baseC (movingA (a k) (movingB (a k) (baseD ((0:ℝ)))))) (fun k=>C k (A k (B k (E k ((0:ℝ)))))) (baseC (movingA a0 (movingB a0 (baseD ((0:ℝ)))))) (mvJet71 d0 a0 L):=by
    apply moving_stageC_jet D d0 K e _ _ _ _ h hd hv JmvJet70 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet70.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.2.1 (12:Fin 19)
      exact H
  have JmvJet72:CenteredJet e (fun k=>movingA (a k) (baseD (movingB (a k) ((0:ℝ))))) (fun k=>A k (E k (B k ((0:ℝ))))) (movingA a0 (baseD (movingB a0 ((0:ℝ))))) (mvJet72 d0 a0 L):=by
    apply moving_stageA_jet D d0 K e a _ _ a0 _ _ h hd hv ha JmvJet8 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet8.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).1 (7:Fin 19)
      exact H
  have JmvJet73:CenteredJet e (fun k=>baseC (movingA (a k) (baseD (movingB (a k) ((0:ℝ)))))) (fun k=>C k (A k (E k (B k ((0:ℝ)))))) (baseC (movingA a0 (baseD (movingB a0 ((0:ℝ)))))) (mvJet73 d0 a0 L):=by
    apply moving_stageC_jet D d0 K e _ _ _ _ h hd hv JmvJet72 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet72.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.2.1 (13:Fin 19)
      exact H
  have JmvJet74:CenteredJet e (fun k=>movingB (a k) (movingA (a k) (baseD ((0:ℝ))))) (fun k=>B k (A k (E k ((0:ℝ))))) (movingB a0 (movingA a0 (baseD ((0:ℝ))))) (mvJet74 d0 a0 L):=by
    apply moving_stageB_jet D d0 K e a _ _ a0 _ _ h hd hv ha ah0 JmvJet21 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet21.base ha ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.1 (4:Fin 19)
      exact H
    · intro tie
      refine moving_tie_of_separated JmvJet21.base hhi ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.1 (4:Fin 19)
      exact H
  have JmvJet75:CenteredJet e (fun k=>baseC (movingB (a k) (movingA (a k) (baseD ((0:ℝ)))))) (fun k=>C k (B k (A k (E k ((0:ℝ)))))) (baseC (movingB a0 (movingA a0 (baseD ((0:ℝ)))))) (mvJet75 d0 a0 L):=by
    apply moving_stageC_jet D d0 K e _ _ _ _ h hd hv JmvJet74 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet74.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.2.1 (14:Fin 19)
      exact H
  have JmvJet76:CenteredJet e (fun k=>movingB (a k) (baseD (movingA (a k) ((0:ℝ))))) (fun k=>B k (E k (A k ((0:ℝ))))) (movingB a0 (baseD (movingA a0 ((0:ℝ))))) (mvJet76 d0 a0 L):=by
    apply moving_stageB_jet D d0 K e a _ _ a0 _ _ h hd hv ha ah0 JmvJet20 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet20.base ha ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.1 (7:Fin 19)
      exact H
    · intro tie
      refine moving_tie_of_separated JmvJet20.base hhi ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.1 (7:Fin 19)
      exact H
  have JmvJet77:CenteredJet e (fun k=>baseC (movingB (a k) (baseD (movingA (a k) ((0:ℝ)))))) (fun k=>C k (B k (E k (A k ((0:ℝ)))))) (baseC (movingB a0 (baseD (movingA a0 ((0:ℝ)))))) (mvJet77 d0 a0 L):=by
    apply moving_stageC_jet D d0 K e _ _ _ _ h hd hv JmvJet76 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet76.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.2.1 (15:Fin 19)
      exact H
  have JmvJet78:CenteredJet e (fun k=>baseD (movingA (a k) (movingB (a k) ((0:ℝ))))) (fun k=>E k (A k (B k ((0:ℝ))))) (baseD (movingA a0 (movingB a0 ((0:ℝ))))) (mvJet78 d0 a0 L):=by
    have p:0<movingA a0 (movingB a0 ((0:ℝ))):=pos 3
    have G:Tendsto (fun k=>g k (movingA a0 (movingB a0 ((0:ℝ))))) atTop (𝓝 (L 3)):=gt 3
    exact centered_fourth_positive g e _ _ _ _ _ JmvJet33 p ep et gp G
  have JmvJet79:CenteredJet e (fun k=>baseC (baseD (movingA (a k) (movingB (a k) ((0:ℝ)))))) (fun k=>C k (E k (A k (B k ((0:ℝ)))))) (baseC (baseD (movingA a0 (movingB a0 ((0:ℝ)))))) (mvJet79 d0 a0 L):=by
    apply moving_stageC_jet D d0 K e _ _ _ _ h hd hv JmvJet78 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet78.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.2.1 (16:Fin 19)
      exact H
  have JmvJet80:CenteredJet e (fun k=>baseD (movingB (a k) (movingA (a k) ((0:ℝ))))) (fun k=>E k (B k (A k ((0:ℝ))))) (baseD (movingB a0 (movingA a0 ((0:ℝ))))) (mvJet80 d0 a0 L):=by
    have p:0<movingB a0 (movingA a0 ((0:ℝ))):=pos 5
    have G:Tendsto (fun k=>g k (movingB a0 (movingA a0 ((0:ℝ))))) atTop (𝓝 (L 5)):=gt 5
    exact centered_fourth_positive g e _ _ _ _ _ JmvJet34 p ep et gp G
  have JmvJet81:CenteredJet e (fun k=>baseC (baseD (movingB (a k) (movingA (a k) ((0:ℝ)))))) (fun k=>C k (E k (B k (A k ((0:ℝ)))))) (baseC (baseD (movingB a0 (movingA a0 ((0:ℝ)))))) (mvJet81 d0 a0 L):=by
    apply moving_stageC_jet D d0 K e _ _ _ _ h hd hv JmvJet80 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet80.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.2.1 (17:Fin 19)
      exact H
  have JmvJet82:CenteredJet e (fun k=>movingA (a k) (movingB (a k) (baseC ((0:ℝ))))) (fun k=>A k (B k (C k ((0:ℝ))))) (movingA a0 (movingB a0 (baseC ((0:ℝ))))) (mvJet82 d0 a0 L):=by
    apply moving_stageA_jet D d0 K e a _ _ a0 _ _ h hd hv ha JmvJet12 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet12.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).1 (3:Fin 19)
      exact H
  have JmvJet83:CenteredJet e (fun k=>baseD (movingA (a k) (movingB (a k) (baseC ((0:ℝ)))))) (fun k=>E k (A k (B k (C k ((0:ℝ)))))) (baseD (movingA a0 (movingB a0 (baseC ((0:ℝ)))))) (mvJet83 d0 a0 L):=by
    have p:0<movingA a0 (movingB a0 (baseC ((0:ℝ)))):=pos 12
    have G:Tendsto (fun k=>g k (movingA a0 (movingB a0 (baseC ((0:ℝ)))))) atTop (𝓝 (L 12)):=gt 12
    exact centered_fourth_positive g e _ _ _ _ _ JmvJet82 p ep et gp G
  have JmvJet84:CenteredJet e (fun k=>movingA (a k) (baseC (movingB (a k) ((0:ℝ))))) (fun k=>A k (C k (B k ((0:ℝ))))) (movingA a0 (baseC (movingB a0 ((0:ℝ))))) (mvJet84 d0 a0 L):=by
    apply moving_stageA_jet D d0 K e a _ _ a0 _ _ h hd hv ha JmvJet13 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet13.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).1 (5:Fin 19)
      exact H
  have JmvJet85:CenteredJet e (fun k=>baseD (movingA (a k) (baseC (movingB (a k) ((0:ℝ)))))) (fun k=>E k (A k (C k (B k ((0:ℝ)))))) (baseD (movingA a0 (baseC (movingB a0 ((0:ℝ)))))) (mvJet85 d0 a0 L):=by
    have p:0<movingA a0 (baseC (movingB a0 ((0:ℝ)))):=pos 13
    have G:Tendsto (fun k=>g k (movingA a0 (baseC (movingB a0 ((0:ℝ)))))) atTop (𝓝 (L 13)):=gt 13
    exact centered_fourth_positive g e _ _ _ _ _ JmvJet84 p ep et gp G
  have JmvJet86:CenteredJet e (fun k=>movingB (a k) (movingA (a k) (baseC ((0:ℝ))))) (fun k=>B k (A k (C k ((0:ℝ))))) (movingB a0 (movingA a0 (baseC ((0:ℝ))))) (mvJet86 d0 a0 L):=by
    apply moving_stageB_jet D d0 K e a _ _ a0 _ _ h hd hv ha ah0 JmvJet24 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet24.base ha ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.1 (3:Fin 19)
      exact H
    · intro tie
      refine moving_tie_of_separated JmvJet24.base hhi ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.1 (3:Fin 19)
      exact H
  have JmvJet87:CenteredJet e (fun k=>baseD (movingB (a k) (movingA (a k) (baseC ((0:ℝ)))))) (fun k=>E k (B k (A k (C k ((0:ℝ)))))) (baseD (movingB a0 (movingA a0 (baseC ((0:ℝ)))))) (mvJet87 d0 a0 L):=by
    have p:0<movingB a0 (movingA a0 (baseC ((0:ℝ)))):=pos 14
    have G:Tendsto (fun k=>g k (movingB a0 (movingA a0 (baseC ((0:ℝ)))))) atTop (𝓝 (L 14)):=gt 14
    exact centered_fourth_positive g e _ _ _ _ _ JmvJet86 p ep et gp G
  have JmvJet88:CenteredJet e (fun k=>movingB (a k) (baseC (movingA (a k) ((0:ℝ))))) (fun k=>B k (C k (A k ((0:ℝ))))) (movingB a0 (baseC (movingA a0 ((0:ℝ))))) (mvJet88 d0 a0 L):=by
    apply moving_stageB_jet D d0 K e a _ _ a0 _ _ h hd hv ha ah0 JmvJet25 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet25.base ha ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.1 (5:Fin 19)
      exact H
    · intro tie
      refine moving_tie_of_separated JmvJet25.base hhi ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.1 (5:Fin 19)
      exact H
  have JmvJet89:CenteredJet e (fun k=>baseD (movingB (a k) (baseC (movingA (a k) ((0:ℝ)))))) (fun k=>E k (B k (C k (A k ((0:ℝ)))))) (baseD (movingB a0 (baseC (movingA a0 ((0:ℝ)))))) (mvJet89 d0 a0 L):=by
    have p:0<movingB a0 (baseC (movingA a0 ((0:ℝ)))):=pos 15
    have G:Tendsto (fun k=>g k (movingB a0 (baseC (movingA a0 ((0:ℝ)))))) atTop (𝓝 (L 15)):=gt 15
    exact centered_fourth_positive g e _ _ _ _ _ JmvJet88 p ep et gp G
  have JmvJet90:CenteredJet e (fun k=>baseC (movingA (a k) (movingB (a k) ((0:ℝ))))) (fun k=>C k (A k (B k ((0:ℝ))))) (baseC (movingA a0 (movingB a0 ((0:ℝ))))) (mvJet90 d0 a0 L):=by
    apply moving_stageC_jet D d0 K e _ _ _ _ h hd hv JmvJet33 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet33.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.2.1 (3:Fin 19)
      exact H
  have JmvJet91:CenteredJet e (fun k=>baseD (baseC (movingA (a k) (movingB (a k) ((0:ℝ)))))) (fun k=>E k (C k (A k (B k ((0:ℝ)))))) (baseD (baseC (movingA a0 (movingB a0 ((0:ℝ)))))) (mvJet91 d0 a0 L):=by
    have p:0<baseC (movingA a0 (movingB a0 ((0:ℝ)))):=pos 16
    have G:Tendsto (fun k=>g k (baseC (movingA a0 (movingB a0 ((0:ℝ)))))) atTop (𝓝 (L 16)):=gt 16
    exact centered_fourth_positive g e _ _ _ _ _ JmvJet90 p ep et gp G
  have JmvJet92:CenteredJet e (fun k=>baseC (movingB (a k) (movingA (a k) ((0:ℝ))))) (fun k=>C k (B k (A k ((0:ℝ))))) (baseC (movingB a0 (movingA a0 ((0:ℝ))))) (mvJet92 d0 a0 L):=by
    apply moving_stageC_jet D d0 K e _ _ _ _ h hd hv JmvJet34 ep et
    · intro tie
      refine moving_tie_of_separated JmvJet34.base tendsto_const_nhds ?_ tie
      filter_upwards [band] with k ab
      have H:=(moving_panel_table (a k) ab.1 ab.2).2.2.2.1 (5:Fin 19)
      exact H
  have JmvJet93:CenteredJet e (fun k=>baseD (baseC (movingB (a k) (movingA (a k) ((0:ℝ)))))) (fun k=>E k (C k (B k (A k ((0:ℝ)))))) (baseD (baseC (movingB a0 (movingA a0 ((0:ℝ)))))) (mvJet93 d0 a0 L):=by
    have p:0<baseC (movingB a0 (movingA a0 ((0:ℝ)))):=pos 17
    have G:Tendsto (fun k=>g k (baseC (movingB a0 (movingA a0 ((0:ℝ)))))) atTop (𝓝 (L 17)):=gt 17
    exact centered_fourth_positive g e _ _ _ _ _ JmvJet92 p ep et gp G
  have JmvJet94:CenteredJet e (fun k=>((movingA (a k) (movingB (a k) (baseC (baseD ((0:ℝ))))))+(movingA (a k) (movingB (a k) (baseD (baseC ((0:ℝ))))))+(movingA (a k) (baseC (movingB (a k) (baseD ((0:ℝ))))))+(movingA (a k) (baseC (baseD (movingB (a k) ((0:ℝ))))))+(movingA (a k) (baseD (movingB (a k) (baseC ((0:ℝ))))))+(movingA (a k) (baseD (baseC (movingB (a k) ((0:ℝ))))))+(movingB (a k) (movingA (a k) (baseC (baseD ((0:ℝ))))))+(movingB (a k) (movingA (a k) (baseD (baseC ((0:ℝ))))))+(movingB (a k) (baseC (movingA (a k) (baseD ((0:ℝ))))))+(movingB (a k) (baseC (baseD (movingA (a k) ((0:ℝ))))))+(movingB (a k) (baseD (movingA (a k) (baseC ((0:ℝ))))))+(movingB (a k) (baseD (baseC (movingA (a k) ((0:ℝ))))))+(baseC (movingA (a k) (movingB (a k) (baseD ((0:ℝ))))))+(baseC (movingA (a k) (baseD (movingB (a k) ((0:ℝ))))))+(baseC (movingB (a k) (movingA (a k) (baseD ((0:ℝ))))))+(baseC (movingB (a k) (baseD (movingA (a k) ((0:ℝ))))))+(baseC (baseD (movingA (a k) (movingB (a k) ((0:ℝ))))))+(baseC (baseD (movingB (a k) (movingA (a k) ((0:ℝ))))))+(baseD (movingA (a k) (movingB (a k) (baseC ((0:ℝ))))))+(baseD (movingA (a k) (baseC (movingB (a k) ((0:ℝ))))))+(baseD (movingB (a k) (movingA (a k) (baseC ((0:ℝ))))))+(baseD (movingB (a k) (baseC (movingA (a k) ((0:ℝ))))))+(baseD (baseC (movingA (a k) (movingB (a k) ((0:ℝ))))))+(baseD (baseC (movingB (a k) (movingA (a k) ((0:ℝ)))))))/24) (fun k=>((A k (B k (C k (E k ((0:ℝ))))))+(A k (B k (E k (C k ((0:ℝ))))))+(A k (C k (B k (E k ((0:ℝ))))))+(A k (C k (E k (B k ((0:ℝ))))))+(A k (E k (B k (C k ((0:ℝ))))))+(A k (E k (C k (B k ((0:ℝ))))))+(B k (A k (C k (E k ((0:ℝ))))))+(B k (A k (E k (C k ((0:ℝ))))))+(B k (C k (A k (E k ((0:ℝ))))))+(B k (C k (E k (A k ((0:ℝ))))))+(B k (E k (A k (C k ((0:ℝ))))))+(B k (E k (C k (A k ((0:ℝ))))))+(C k (A k (B k (E k ((0:ℝ))))))+(C k (A k (E k (B k ((0:ℝ))))))+(C k (B k (A k (E k ((0:ℝ))))))+(C k (B k (E k (A k ((0:ℝ))))))+(C k (E k (A k (B k ((0:ℝ))))))+(C k (E k (B k (A k ((0:ℝ))))))+(E k (A k (B k (C k ((0:ℝ))))))+(E k (A k (C k (B k ((0:ℝ))))))+(E k (B k (A k (C k ((0:ℝ))))))+(E k (B k (C k (A k ((0:ℝ))))))+(E k (C k (A k (B k ((0:ℝ))))))+(E k (C k (B k (A k ((0:ℝ)))))))/24) (((movingA a0 (movingB a0 (baseC (baseD ((0:ℝ))))))+(movingA a0 (movingB a0 (baseD (baseC ((0:ℝ))))))+(movingA a0 (baseC (movingB a0 (baseD ((0:ℝ))))))+(movingA a0 (baseC (baseD (movingB a0 ((0:ℝ))))))+(movingA a0 (baseD (movingB a0 (baseC ((0:ℝ))))))+(movingA a0 (baseD (baseC (movingB a0 ((0:ℝ))))))+(movingB a0 (movingA a0 (baseC (baseD ((0:ℝ))))))+(movingB a0 (movingA a0 (baseD (baseC ((0:ℝ))))))+(movingB a0 (baseC (movingA a0 (baseD ((0:ℝ))))))+(movingB a0 (baseC (baseD (movingA a0 ((0:ℝ))))))+(movingB a0 (baseD (movingA a0 (baseC ((0:ℝ))))))+(movingB a0 (baseD (baseC (movingA a0 ((0:ℝ))))))+(baseC (movingA a0 (movingB a0 (baseD ((0:ℝ))))))+(baseC (movingA a0 (baseD (movingB a0 ((0:ℝ))))))+(baseC (movingB a0 (movingA a0 (baseD ((0:ℝ))))))+(baseC (movingB a0 (baseD (movingA a0 ((0:ℝ))))))+(baseC (baseD (movingA a0 (movingB a0 ((0:ℝ))))))+(baseC (baseD (movingB a0 (movingA a0 ((0:ℝ))))))+(baseD (movingA a0 (movingB a0 (baseC ((0:ℝ))))))+(baseD (movingA a0 (baseC (movingB a0 ((0:ℝ))))))+(baseD (movingB a0 (movingA a0 (baseC ((0:ℝ))))))+(baseD (movingB a0 (baseC (movingA a0 ((0:ℝ))))))+(baseD (baseC (movingA a0 (movingB a0 ((0:ℝ))))))+(baseD (baseC (movingB a0 (movingA a0 ((0:ℝ)))))))/24) (mvJet94 d0 a0 L):=by
    exact ((((((((((((((((((((((((JmvJet47).add JmvJet49).add JmvJet51).add JmvJet53).add JmvJet55).add JmvJet57).add JmvJet59).add JmvJet61).add JmvJet63).add JmvJet65).add JmvJet67).add JmvJet69).add JmvJet71).add JmvJet73).add JmvJet75).add JmvJet77).add JmvJet79).add JmvJet81).add JmvJet83).add JmvJet85).add JmvJet87).add JmvJet89).add JmvJet91).add JmvJet93).div_const 24
  exact ⟨JmvJet45,JmvJet94⟩
#print axioms moving_values_centered_jets
end
end OrderValue
