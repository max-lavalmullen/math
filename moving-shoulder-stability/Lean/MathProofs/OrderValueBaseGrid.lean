import MathProofs.OrderValueUniformActual
import Mathlib.Tactic.FinCases
namespace OrderValue
noncomputable section
set_option maxHeartbeats 6000000

def baseA (s t:ℝ):ℝ:=jLo s+max 0 t
def baseB (s t:ℝ):ℝ:=(1-jQ s)*max (jLo s) t+jQ s*max (jHi s) t
def baseC (t:ℝ):ℝ:=max 1 t
def baseD (t:ℝ):ℝ:=max 0 t

/-- Each base cutoff either lies exactly at the relevant atom or is
separated from it by at least 1/5. -/
theorem base_panel_atom_separated (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9):
    (∀ i:Fin 19,let t:=fourPanel (baseB s) baseC baseD i;t=0 ∨ (1:ℝ)/5≤|t-0|) ∧
    (∀ i:Fin 19,let t:=fourPanel (baseA s) baseC baseD i;t=jLo s ∨ (1:ℝ)/5≤|t-jLo s|) ∧
    (∀ i:Fin 19,let t:=fourPanel (baseA s) baseC baseD i;t=jHi s ∨ (1:ℝ)/5≤|t-jHi s|) ∧
    (∀ i:Fin 19,let t:=fourPanel (baseA s) (baseB s) baseD i;t=1 ∨ (1:ℝ)/5≤|t-1|):=by
  have J1: (0:ℝ)=(0:ℝ):=by norm_num
  have J0:baseB s ((0:ℝ))=(((-5:ℝ)/7)+((1:ℝ)/7)*s):=by
    rw [J1]
    unfold baseB jLo jHi jQ
    change (1-((23:ℝ)/11+(-2/11)*s))*max ((24:ℝ)/7+(-2/7)*s) (0:ℝ)+((23:ℝ)/11+(-2/11)*s)*max ((19:ℝ)/7+(-1/7)*s) (0:ℝ)=(((-5:ℝ)/7)+((1:ℝ)/7)*s)
    rw [max_eq_left (show (0:ℝ)≤((24:ℝ)/7+(-2/7)*s) by linarith only [sl,su])]
    rw [max_eq_left (show (0:ℝ)≤((19:ℝ)/7+(-1/7)*s) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J2:baseC ((0:ℝ))=(1:ℝ):=by
    rw [J1]
    unfold baseC
    rw [max_eq_left (show (0:ℝ)≤(1:ℝ) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J3:baseD ((0:ℝ))=(0:ℝ):=by
    rw [J1]
    unfold baseD
    rw [max_eq_left (show (0:ℝ)≤(0:ℝ) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J4:baseB s (baseC ((0:ℝ)))=(((557:ℝ)/77)+((-47:ℝ)/77)*s):=by
    rw [J2]
    unfold baseB jLo jHi jQ
    change (1-((23:ℝ)/11+(-2/11)*s))*max ((24:ℝ)/7+(-2/7)*s) (1:ℝ)+((23:ℝ)/11+(-2/11)*s)*max ((19:ℝ)/7+(-1/7)*s) (1:ℝ)=(((557:ℝ)/77)+((-47:ℝ)/77)*s)
    rw [max_eq_right (show ((24:ℝ)/7+(-2/7)*s)≤(1:ℝ) by linarith only [sl,su])]
    rw [max_eq_left (show (1:ℝ)≤((19:ℝ)/7+(-1/7)*s) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J5:baseB s (baseD ((0:ℝ)))=(((-5:ℝ)/7)+((1:ℝ)/7)*s):=by
    rw [J3]
    unfold baseB jLo jHi jQ
    change (1-((23:ℝ)/11+(-2/11)*s))*max ((24:ℝ)/7+(-2/7)*s) (0:ℝ)+((23:ℝ)/11+(-2/11)*s)*max ((19:ℝ)/7+(-1/7)*s) (0:ℝ)=(((-5:ℝ)/7)+((1:ℝ)/7)*s)
    rw [max_eq_left (show (0:ℝ)≤((24:ℝ)/7+(-2/7)*s) by linarith only [sl,su])]
    rw [max_eq_left (show (0:ℝ)≤((19:ℝ)/7+(-1/7)*s) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J6:baseC (baseB s ((0:ℝ)))=(1:ℝ):=by
    rw [J0]
    unfold baseC
    rw [max_eq_left (show (((-5:ℝ)/7)+((1:ℝ)/7)*s)≤(1:ℝ) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J7:baseC (baseD ((0:ℝ)))=(1:ℝ):=by
    rw [J3]
    unfold baseC
    rw [max_eq_left (show (0:ℝ)≤(1:ℝ) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J8:baseD (baseB s ((0:ℝ)))=(((-5:ℝ)/7)+((1:ℝ)/7)*s):=by
    rw [J0]
    unfold baseD
    rw [max_eq_right (show (0:ℝ)≤(((-5:ℝ)/7)+((1:ℝ)/7)*s) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J9:baseD (baseC ((0:ℝ)))=(1:ℝ):=by
    rw [J2]
    unfold baseD
    rw [max_eq_right (show (0:ℝ)≤(1:ℝ) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J10:((baseB s (baseC ((0:ℝ))))+(baseC (baseB s ((0:ℝ)))))/2=(((317:ℝ)/77)+((-47:ℝ)/154)*s):=by
    rw [J4,J6]
    all_goals ring
  have J11:((baseB s (baseD ((0:ℝ))))+(baseD (baseB s ((0:ℝ)))))/2=(((-5:ℝ)/7)+((1:ℝ)/7)*s):=by
    rw [J5,J8]
    all_goals ring
  have J12:((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2=(1:ℝ):=by
    rw [J7,J9]
    all_goals ring
  have J13:baseB s (baseC (baseD ((0:ℝ))))=(((557:ℝ)/77)+((-47:ℝ)/77)*s):=by
    rw [J7]
    unfold baseB jLo jHi jQ
    change (1-((23:ℝ)/11+(-2/11)*s))*max ((24:ℝ)/7+(-2/7)*s) (1:ℝ)+((23:ℝ)/11+(-2/11)*s)*max ((19:ℝ)/7+(-1/7)*s) (1:ℝ)=(((557:ℝ)/77)+((-47:ℝ)/77)*s)
    rw [max_eq_right (show ((24:ℝ)/7+(-2/7)*s)≤(1:ℝ) by linarith only [sl,su])]
    rw [max_eq_left (show (1:ℝ)≤((19:ℝ)/7+(-1/7)*s) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J14:baseB s (baseD (baseC ((0:ℝ))))=(((557:ℝ)/77)+((-47:ℝ)/77)*s):=by
    rw [J9]
    unfold baseB jLo jHi jQ
    change (1-((23:ℝ)/11+(-2/11)*s))*max ((24:ℝ)/7+(-2/7)*s) (1:ℝ)+((23:ℝ)/11+(-2/11)*s)*max ((19:ℝ)/7+(-1/7)*s) (1:ℝ)=(((557:ℝ)/77)+((-47:ℝ)/77)*s)
    rw [max_eq_right (show ((24:ℝ)/7+(-2/7)*s)≤(1:ℝ) by linarith only [sl,su])]
    rw [max_eq_left (show (1:ℝ)≤((19:ℝ)/7+(-1/7)*s) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J15:baseC (baseB s (baseD ((0:ℝ))))=(1:ℝ):=by
    rw [J5]
    unfold baseC
    rw [max_eq_left (show (((-5:ℝ)/7)+((1:ℝ)/7)*s)≤(1:ℝ) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J16:baseC (baseD (baseB s ((0:ℝ))))=(1:ℝ):=by
    rw [J8]
    unfold baseC
    rw [max_eq_left (show (((-5:ℝ)/7)+((1:ℝ)/7)*s)≤(1:ℝ) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J17:baseD (baseB s (baseC ((0:ℝ))))=(((557:ℝ)/77)+((-47:ℝ)/77)*s):=by
    rw [J4]
    unfold baseD
    rw [max_eq_right (show (0:ℝ)≤(((557:ℝ)/77)+((-47:ℝ)/77)*s) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J18:baseD (baseC (baseB s ((0:ℝ))))=(1:ℝ):=by
    rw [J6]
    unfold baseD
    rw [max_eq_right (show (0:ℝ)≤(1:ℝ) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J20:baseB s (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2)=(((557:ℝ)/77)+((-47:ℝ)/77)*s):=by
    rw [J12]
    unfold baseB jLo jHi jQ
    change (1-((23:ℝ)/11+(-2/11)*s))*max ((24:ℝ)/7+(-2/7)*s) (1:ℝ)+((23:ℝ)/11+(-2/11)*s)*max ((19:ℝ)/7+(-1/7)*s) (1:ℝ)=(((557:ℝ)/77)+((-47:ℝ)/77)*s)
    rw [max_eq_right (show ((24:ℝ)/7+(-2/7)*s)≤(1:ℝ) by linarith only [sl,su])]
    rw [max_eq_left (show (1:ℝ)≤((19:ℝ)/7+(-1/7)*s) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J22:((baseD (baseB s ((0:ℝ))))+(baseB s (baseD ((0:ℝ)))))/2=(((-5:ℝ)/7)+((1:ℝ)/7)*s):=by
    rw [J8,J5]
    all_goals ring
  have J21:baseC (((baseD (baseB s ((0:ℝ))))+(baseB s (baseD ((0:ℝ)))))/2)=(1:ℝ):=by
    rw [J22]
    unfold baseC
    rw [max_eq_left (show (((-5:ℝ)/7)+((1:ℝ)/7)*s)≤(1:ℝ) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J23:baseD (((baseB s (baseC ((0:ℝ))))+(baseC (baseB s ((0:ℝ)))))/2)=(((317:ℝ)/77)+((-47:ℝ)/154)*s):=by
    rw [J10]
    unfold baseD
    rw [max_eq_right (show (0:ℝ)≤(((317:ℝ)/77)+((-47:ℝ)/154)*s) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J19:((baseB s (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (baseB s ((0:ℝ))))+(baseB s (baseD ((0:ℝ)))))/2))+(baseD (((baseB s (baseC ((0:ℝ))))+(baseC (baseB s ((0:ℝ)))))/2)))/3=(((317:ℝ)/77)+((-47:ℝ)/154)*s):=by
    rw [J20,J21,J23]
    all_goals ring
  have J24:baseA s ((0:ℝ))=(((24:ℝ)/7)+((-2:ℝ)/7)*s):=by
    rw [J1]
    unfold baseA jLo
    rw [max_eq_left (show (0:ℝ)≤(0:ℝ) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J25:baseA s (baseC ((0:ℝ)))=(((31:ℝ)/7)+((-2:ℝ)/7)*s):=by
    rw [J2]
    unfold baseA jLo
    rw [max_eq_right (show (0:ℝ)≤(1:ℝ) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J26:baseA s (baseD ((0:ℝ)))=(((24:ℝ)/7)+((-2:ℝ)/7)*s):=by
    rw [J3]
    unfold baseA jLo
    rw [max_eq_left (show (0:ℝ)≤(0:ℝ) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J27:baseC (baseA s ((0:ℝ)))=(1:ℝ):=by
    rw [J24]
    unfold baseC
    rw [max_eq_left (show (((24:ℝ)/7)+((-2:ℝ)/7)*s)≤(1:ℝ) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J28:baseD (baseA s ((0:ℝ)))=(((24:ℝ)/7)+((-2:ℝ)/7)*s):=by
    rw [J24]
    unfold baseD
    rw [max_eq_right (show (0:ℝ)≤(((24:ℝ)/7)+((-2:ℝ)/7)*s) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J29:((baseA s (baseC ((0:ℝ))))+(baseC (baseA s ((0:ℝ)))))/2=(((19:ℝ)/7)+((-1:ℝ)/7)*s):=by
    rw [J25,J27]
    all_goals ring
  have J30:((baseA s (baseD ((0:ℝ))))+(baseD (baseA s ((0:ℝ)))))/2=(((24:ℝ)/7)+((-2:ℝ)/7)*s):=by
    rw [J26,J28]
    all_goals ring
  have J31:baseA s (baseC (baseD ((0:ℝ))))=(((31:ℝ)/7)+((-2:ℝ)/7)*s):=by
    rw [J7]
    unfold baseA jLo
    rw [max_eq_right (show (0:ℝ)≤(1:ℝ) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J32:baseA s (baseD (baseC ((0:ℝ))))=(((31:ℝ)/7)+((-2:ℝ)/7)*s):=by
    rw [J9]
    unfold baseA jLo
    rw [max_eq_right (show (0:ℝ)≤(1:ℝ) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J33:baseC (baseA s (baseD ((0:ℝ))))=(1:ℝ):=by
    rw [J26]
    unfold baseC
    rw [max_eq_left (show (((24:ℝ)/7)+((-2:ℝ)/7)*s)≤(1:ℝ) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J34:baseC (baseD (baseA s ((0:ℝ))))=(1:ℝ):=by
    rw [J28]
    unfold baseC
    rw [max_eq_left (show (((24:ℝ)/7)+((-2:ℝ)/7)*s)≤(1:ℝ) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J35:baseD (baseA s (baseC ((0:ℝ))))=(((31:ℝ)/7)+((-2:ℝ)/7)*s):=by
    rw [J25]
    unfold baseD
    rw [max_eq_right (show (0:ℝ)≤(((31:ℝ)/7)+((-2:ℝ)/7)*s) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J36:baseD (baseC (baseA s ((0:ℝ))))=(1:ℝ):=by
    rw [J27]
    unfold baseD
    rw [max_eq_right (show (0:ℝ)≤(1:ℝ) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J38:baseA s (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2)=(((31:ℝ)/7)+((-2:ℝ)/7)*s):=by
    rw [J12]
    unfold baseA jLo
    rw [max_eq_right (show (0:ℝ)≤(1:ℝ) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J40:((baseD (baseA s ((0:ℝ))))+(baseA s (baseD ((0:ℝ)))))/2=(((24:ℝ)/7)+((-2:ℝ)/7)*s):=by
    rw [J28,J26]
    all_goals ring
  have J39:baseC (((baseD (baseA s ((0:ℝ))))+(baseA s (baseD ((0:ℝ)))))/2)=(1:ℝ):=by
    rw [J40]
    unfold baseC
    rw [max_eq_left (show (((24:ℝ)/7)+((-2:ℝ)/7)*s)≤(1:ℝ) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J41:baseD (((baseA s (baseC ((0:ℝ))))+(baseC (baseA s ((0:ℝ)))))/2)=(((19:ℝ)/7)+((-1:ℝ)/7)*s):=by
    rw [J29]
    unfold baseD
    rw [max_eq_right (show (0:ℝ)≤(((19:ℝ)/7)+((-1:ℝ)/7)*s) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J37:((baseA s (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (baseA s ((0:ℝ))))+(baseA s (baseD ((0:ℝ)))))/2))+(baseD (((baseA s (baseC ((0:ℝ))))+(baseC (baseA s ((0:ℝ)))))/2)))/3=(((19:ℝ)/7)+((-1:ℝ)/7)*s):=by
    rw [J38,J39,J41]
    all_goals ring
  have J42:baseA s (baseB s ((0:ℝ)))=(((19:ℝ)/7)+((-1:ℝ)/7)*s):=by
    rw [J0]
    unfold baseA jLo
    rw [max_eq_right (show (0:ℝ)≤(((-5:ℝ)/7)+((1:ℝ)/7)*s) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J43:baseB s (baseA s ((0:ℝ)))=(((-5:ℝ)/7)+((1:ℝ)/7)*s):=by
    rw [J24]
    unfold baseB jLo jHi jQ
    change (1-((23:ℝ)/11+(-2/11)*s))*max ((24:ℝ)/7+(-2/7)*s) (((24:ℝ)/7)+((-2:ℝ)/7)*s)+((23:ℝ)/11+(-2/11)*s)*max ((19:ℝ)/7+(-1/7)*s) (((24:ℝ)/7)+((-2:ℝ)/7)*s)=(((-5:ℝ)/7)+((1:ℝ)/7)*s)
    rw [max_eq_left (show (((24:ℝ)/7)+((-2:ℝ)/7)*s)≤((24:ℝ)/7+(-2/7)*s) by linarith only [sl,su])]
    rw [max_eq_left (show (((24:ℝ)/7)+((-2:ℝ)/7)*s)≤((19:ℝ)/7+(-1/7)*s) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J44:((baseA s (baseB s ((0:ℝ))))+(baseB s (baseA s ((0:ℝ)))))/2=(1:ℝ):=by
    rw [J42,J43]
    all_goals ring
  have J45:baseA s (baseB s (baseD ((0:ℝ))))=(((19:ℝ)/7)+((-1:ℝ)/7)*s):=by
    rw [J5]
    unfold baseA jLo
    rw [max_eq_right (show (0:ℝ)≤(((-5:ℝ)/7)+((1:ℝ)/7)*s) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J46:baseA s (baseD (baseB s ((0:ℝ))))=(((19:ℝ)/7)+((-1:ℝ)/7)*s):=by
    rw [J8]
    unfold baseA jLo
    rw [max_eq_right (show (0:ℝ)≤(((-5:ℝ)/7)+((1:ℝ)/7)*s) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J47:baseB s (baseA s (baseD ((0:ℝ))))=(((-5:ℝ)/7)+((1:ℝ)/7)*s):=by
    rw [J26]
    unfold baseB jLo jHi jQ
    change (1-((23:ℝ)/11+(-2/11)*s))*max ((24:ℝ)/7+(-2/7)*s) (((24:ℝ)/7)+((-2:ℝ)/7)*s)+((23:ℝ)/11+(-2/11)*s)*max ((19:ℝ)/7+(-1/7)*s) (((24:ℝ)/7)+((-2:ℝ)/7)*s)=(((-5:ℝ)/7)+((1:ℝ)/7)*s)
    rw [max_eq_left (show (((24:ℝ)/7)+((-2:ℝ)/7)*s)≤((24:ℝ)/7+(-2/7)*s) by linarith only [sl,su])]
    rw [max_eq_left (show (((24:ℝ)/7)+((-2:ℝ)/7)*s)≤((19:ℝ)/7+(-1/7)*s) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J48:baseB s (baseD (baseA s ((0:ℝ))))=(((-5:ℝ)/7)+((1:ℝ)/7)*s):=by
    rw [J28]
    unfold baseB jLo jHi jQ
    change (1-((23:ℝ)/11+(-2/11)*s))*max ((24:ℝ)/7+(-2/7)*s) (((24:ℝ)/7)+((-2:ℝ)/7)*s)+((23:ℝ)/11+(-2/11)*s)*max ((19:ℝ)/7+(-1/7)*s) (((24:ℝ)/7)+((-2:ℝ)/7)*s)=(((-5:ℝ)/7)+((1:ℝ)/7)*s)
    rw [max_eq_left (show (((24:ℝ)/7)+((-2:ℝ)/7)*s)≤((24:ℝ)/7+(-2/7)*s) by linarith only [sl,su])]
    rw [max_eq_left (show (((24:ℝ)/7)+((-2:ℝ)/7)*s)≤((19:ℝ)/7+(-1/7)*s) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J49:baseD (baseA s (baseB s ((0:ℝ))))=(((19:ℝ)/7)+((-1:ℝ)/7)*s):=by
    rw [J42]
    unfold baseD
    rw [max_eq_right (show (0:ℝ)≤(((19:ℝ)/7)+((-1:ℝ)/7)*s) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J50:baseD (baseB s (baseA s ((0:ℝ))))=(((-5:ℝ)/7)+((1:ℝ)/7)*s):=by
    rw [J43]
    unfold baseD
    rw [max_eq_right (show (0:ℝ)≤(((-5:ℝ)/7)+((1:ℝ)/7)*s) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J52:baseA s (((baseB s (baseD ((0:ℝ))))+(baseD (baseB s ((0:ℝ)))))/2)=(((19:ℝ)/7)+((-1:ℝ)/7)*s):=by
    rw [J11]
    unfold baseA jLo
    rw [max_eq_right (show (0:ℝ)≤(((-5:ℝ)/7)+((1:ℝ)/7)*s) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J53:baseB s (((baseD (baseA s ((0:ℝ))))+(baseA s (baseD ((0:ℝ)))))/2)=(((-5:ℝ)/7)+((1:ℝ)/7)*s):=by
    rw [J40]
    unfold baseB jLo jHi jQ
    change (1-((23:ℝ)/11+(-2/11)*s))*max ((24:ℝ)/7+(-2/7)*s) (((24:ℝ)/7)+((-2:ℝ)/7)*s)+((23:ℝ)/11+(-2/11)*s)*max ((19:ℝ)/7+(-1/7)*s) (((24:ℝ)/7)+((-2:ℝ)/7)*s)=(((-5:ℝ)/7)+((1:ℝ)/7)*s)
    rw [max_eq_left (show (((24:ℝ)/7)+((-2:ℝ)/7)*s)≤((24:ℝ)/7+(-2/7)*s) by linarith only [sl,su])]
    rw [max_eq_left (show (((24:ℝ)/7)+((-2:ℝ)/7)*s)≤((19:ℝ)/7+(-1/7)*s) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J54:baseD (((baseA s (baseB s ((0:ℝ))))+(baseB s (baseA s ((0:ℝ)))))/2)=(1:ℝ):=by
    rw [J44]
    unfold baseD
    rw [max_eq_right (show (0:ℝ)≤(1:ℝ) by linarith only [sl,su])]
    all_goals ring_nf <;> try rw [hr] <;> ring
  have J51:((baseA s (((baseB s (baseD ((0:ℝ))))+(baseD (baseB s ((0:ℝ)))))/2))+(baseB s (((baseD (baseA s ((0:ℝ))))+(baseA s (baseD ((0:ℝ)))))/2))+(baseD (((baseA s (baseB s ((0:ℝ))))+(baseB s (baseA s ((0:ℝ)))))/2)))/3=(1:ℝ):=by
    rw [J52,J53,J54]
    all_goals ring
  refine ⟨?_,?_,?_,?_⟩
  · intro j; fin_cases j
    · change baseB s ((0:ℝ))=(0:ℝ) ∨ (1:ℝ)/5≤|baseB s ((0:ℝ))-(0:ℝ)|
      rw [J0]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseC ((0:ℝ))=(0:ℝ) ∨ (1:ℝ)/5≤|baseC ((0:ℝ))-(0:ℝ)|
      rw [J2]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseD ((0:ℝ))=(0:ℝ) ∨ (1:ℝ)/5≤|baseD ((0:ℝ))-(0:ℝ)|
      rw [J3]
      left <;> (try simp only [jLo,jHi]) <;> ring
    · change baseB s (baseC ((0:ℝ)))=(0:ℝ) ∨ (1:ℝ)/5≤|baseB s (baseC ((0:ℝ)))-(0:ℝ)|
      rw [J4]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseB s (baseD ((0:ℝ)))=(0:ℝ) ∨ (1:ℝ)/5≤|baseB s (baseD ((0:ℝ)))-(0:ℝ)|
      rw [J5]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseC (baseB s ((0:ℝ)))=(0:ℝ) ∨ (1:ℝ)/5≤|baseC (baseB s ((0:ℝ)))-(0:ℝ)|
      rw [J6]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseC (baseD ((0:ℝ)))=(0:ℝ) ∨ (1:ℝ)/5≤|baseC (baseD ((0:ℝ)))-(0:ℝ)|
      rw [J7]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseD (baseB s ((0:ℝ)))=(0:ℝ) ∨ (1:ℝ)/5≤|baseD (baseB s ((0:ℝ)))-(0:ℝ)|
      rw [J8]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseD (baseC ((0:ℝ)))=(0:ℝ) ∨ (1:ℝ)/5≤|baseD (baseC ((0:ℝ)))-(0:ℝ)|
      rw [J9]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change ((baseB s (baseC ((0:ℝ))))+(baseC (baseB s ((0:ℝ)))))/2=(0:ℝ) ∨ (1:ℝ)/5≤|((baseB s (baseC ((0:ℝ))))+(baseC (baseB s ((0:ℝ)))))/2-(0:ℝ)|
      rw [J10]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change ((baseB s (baseD ((0:ℝ))))+(baseD (baseB s ((0:ℝ)))))/2=(0:ℝ) ∨ (1:ℝ)/5≤|((baseB s (baseD ((0:ℝ))))+(baseD (baseB s ((0:ℝ)))))/2-(0:ℝ)|
      rw [J11]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change ((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2=(0:ℝ) ∨ (1:ℝ)/5≤|((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2-(0:ℝ)|
      rw [J12]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseB s (baseC (baseD ((0:ℝ))))=(0:ℝ) ∨ (1:ℝ)/5≤|baseB s (baseC (baseD ((0:ℝ))))-(0:ℝ)|
      rw [J13]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseB s (baseD (baseC ((0:ℝ))))=(0:ℝ) ∨ (1:ℝ)/5≤|baseB s (baseD (baseC ((0:ℝ))))-(0:ℝ)|
      rw [J14]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseC (baseB s (baseD ((0:ℝ))))=(0:ℝ) ∨ (1:ℝ)/5≤|baseC (baseB s (baseD ((0:ℝ))))-(0:ℝ)|
      rw [J15]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseC (baseD (baseB s ((0:ℝ))))=(0:ℝ) ∨ (1:ℝ)/5≤|baseC (baseD (baseB s ((0:ℝ))))-(0:ℝ)|
      rw [J16]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseD (baseB s (baseC ((0:ℝ))))=(0:ℝ) ∨ (1:ℝ)/5≤|baseD (baseB s (baseC ((0:ℝ))))-(0:ℝ)|
      rw [J17]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseD (baseC (baseB s ((0:ℝ))))=(0:ℝ) ∨ (1:ℝ)/5≤|baseD (baseC (baseB s ((0:ℝ))))-(0:ℝ)|
      rw [J18]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change ((baseB s (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (baseB s ((0:ℝ))))+(baseB s (baseD ((0:ℝ)))))/2))+(baseD (((baseB s (baseC ((0:ℝ))))+(baseC (baseB s ((0:ℝ)))))/2)))/3=(0:ℝ) ∨ (1:ℝ)/5≤|((baseB s (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (baseB s ((0:ℝ))))+(baseB s (baseD ((0:ℝ)))))/2))+(baseD (((baseB s (baseC ((0:ℝ))))+(baseC (baseB s ((0:ℝ)))))/2)))/3-(0:ℝ)|
      rw [J19]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
  · intro j; fin_cases j
    · change baseA s ((0:ℝ))=jLo s ∨ (1:ℝ)/5≤|baseA s ((0:ℝ))-jLo s|
      rw [J24]
      left <;> (try simp only [jLo,jHi]) <;> ring
    · change baseC ((0:ℝ))=jLo s ∨ (1:ℝ)/5≤|baseC ((0:ℝ))-jLo s|
      rw [J2]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseD ((0:ℝ))=jLo s ∨ (1:ℝ)/5≤|baseD ((0:ℝ))-jLo s|
      rw [J3]
      right;rw [abs_of_nonpos (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseA s (baseC ((0:ℝ)))=jLo s ∨ (1:ℝ)/5≤|baseA s (baseC ((0:ℝ)))-jLo s|
      rw [J25]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseA s (baseD ((0:ℝ)))=jLo s ∨ (1:ℝ)/5≤|baseA s (baseD ((0:ℝ)))-jLo s|
      rw [J26]
      left <;> (try simp only [jLo,jHi]) <;> ring
    · change baseC (baseA s ((0:ℝ)))=jLo s ∨ (1:ℝ)/5≤|baseC (baseA s ((0:ℝ)))-jLo s|
      rw [J27]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseC (baseD ((0:ℝ)))=jLo s ∨ (1:ℝ)/5≤|baseC (baseD ((0:ℝ)))-jLo s|
      rw [J7]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseD (baseA s ((0:ℝ)))=jLo s ∨ (1:ℝ)/5≤|baseD (baseA s ((0:ℝ)))-jLo s|
      rw [J28]
      left <;> (try simp only [jLo,jHi]) <;> ring
    · change baseD (baseC ((0:ℝ)))=jLo s ∨ (1:ℝ)/5≤|baseD (baseC ((0:ℝ)))-jLo s|
      rw [J9]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change ((baseA s (baseC ((0:ℝ))))+(baseC (baseA s ((0:ℝ)))))/2=jLo s ∨ (1:ℝ)/5≤|((baseA s (baseC ((0:ℝ))))+(baseC (baseA s ((0:ℝ)))))/2-jLo s|
      rw [J29]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change ((baseA s (baseD ((0:ℝ))))+(baseD (baseA s ((0:ℝ)))))/2=jLo s ∨ (1:ℝ)/5≤|((baseA s (baseD ((0:ℝ))))+(baseD (baseA s ((0:ℝ)))))/2-jLo s|
      rw [J30]
      left <;> (try simp only [jLo,jHi]) <;> ring
    · change ((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2=jLo s ∨ (1:ℝ)/5≤|((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2-jLo s|
      rw [J12]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseA s (baseC (baseD ((0:ℝ))))=jLo s ∨ (1:ℝ)/5≤|baseA s (baseC (baseD ((0:ℝ))))-jLo s|
      rw [J31]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseA s (baseD (baseC ((0:ℝ))))=jLo s ∨ (1:ℝ)/5≤|baseA s (baseD (baseC ((0:ℝ))))-jLo s|
      rw [J32]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseC (baseA s (baseD ((0:ℝ))))=jLo s ∨ (1:ℝ)/5≤|baseC (baseA s (baseD ((0:ℝ))))-jLo s|
      rw [J33]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseC (baseD (baseA s ((0:ℝ))))=jLo s ∨ (1:ℝ)/5≤|baseC (baseD (baseA s ((0:ℝ))))-jLo s|
      rw [J34]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseD (baseA s (baseC ((0:ℝ))))=jLo s ∨ (1:ℝ)/5≤|baseD (baseA s (baseC ((0:ℝ))))-jLo s|
      rw [J35]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseD (baseC (baseA s ((0:ℝ))))=jLo s ∨ (1:ℝ)/5≤|baseD (baseC (baseA s ((0:ℝ))))-jLo s|
      rw [J36]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change ((baseA s (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (baseA s ((0:ℝ))))+(baseA s (baseD ((0:ℝ)))))/2))+(baseD (((baseA s (baseC ((0:ℝ))))+(baseC (baseA s ((0:ℝ)))))/2)))/3=jLo s ∨ (1:ℝ)/5≤|((baseA s (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (baseA s ((0:ℝ))))+(baseA s (baseD ((0:ℝ)))))/2))+(baseD (((baseA s (baseC ((0:ℝ))))+(baseC (baseA s ((0:ℝ)))))/2)))/3-jLo s|
      rw [J37]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
  · intro j; fin_cases j
    · change baseA s ((0:ℝ))=jHi s ∨ (1:ℝ)/5≤|baseA s ((0:ℝ))-jHi s|
      rw [J24]
      right;rw [abs_of_nonpos (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseC ((0:ℝ))=jHi s ∨ (1:ℝ)/5≤|baseC ((0:ℝ))-jHi s|
      rw [J2]
      right;rw [abs_of_nonpos (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseD ((0:ℝ))=jHi s ∨ (1:ℝ)/5≤|baseD ((0:ℝ))-jHi s|
      rw [J3]
      right;rw [abs_of_nonpos (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseA s (baseC ((0:ℝ)))=jHi s ∨ (1:ℝ)/5≤|baseA s (baseC ((0:ℝ)))-jHi s|
      rw [J25]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseA s (baseD ((0:ℝ)))=jHi s ∨ (1:ℝ)/5≤|baseA s (baseD ((0:ℝ)))-jHi s|
      rw [J26]
      right;rw [abs_of_nonpos (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseC (baseA s ((0:ℝ)))=jHi s ∨ (1:ℝ)/5≤|baseC (baseA s ((0:ℝ)))-jHi s|
      rw [J27]
      right;rw [abs_of_nonpos (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseC (baseD ((0:ℝ)))=jHi s ∨ (1:ℝ)/5≤|baseC (baseD ((0:ℝ)))-jHi s|
      rw [J7]
      right;rw [abs_of_nonpos (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseD (baseA s ((0:ℝ)))=jHi s ∨ (1:ℝ)/5≤|baseD (baseA s ((0:ℝ)))-jHi s|
      rw [J28]
      right;rw [abs_of_nonpos (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseD (baseC ((0:ℝ)))=jHi s ∨ (1:ℝ)/5≤|baseD (baseC ((0:ℝ)))-jHi s|
      rw [J9]
      right;rw [abs_of_nonpos (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change ((baseA s (baseC ((0:ℝ))))+(baseC (baseA s ((0:ℝ)))))/2=jHi s ∨ (1:ℝ)/5≤|((baseA s (baseC ((0:ℝ))))+(baseC (baseA s ((0:ℝ)))))/2-jHi s|
      rw [J29]
      left <;> (try simp only [jLo,jHi]) <;> ring
    · change ((baseA s (baseD ((0:ℝ))))+(baseD (baseA s ((0:ℝ)))))/2=jHi s ∨ (1:ℝ)/5≤|((baseA s (baseD ((0:ℝ))))+(baseD (baseA s ((0:ℝ)))))/2-jHi s|
      rw [J30]
      right;rw [abs_of_nonpos (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change ((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2=jHi s ∨ (1:ℝ)/5≤|((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2-jHi s|
      rw [J12]
      right;rw [abs_of_nonpos (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseA s (baseC (baseD ((0:ℝ))))=jHi s ∨ (1:ℝ)/5≤|baseA s (baseC (baseD ((0:ℝ))))-jHi s|
      rw [J31]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseA s (baseD (baseC ((0:ℝ))))=jHi s ∨ (1:ℝ)/5≤|baseA s (baseD (baseC ((0:ℝ))))-jHi s|
      rw [J32]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseC (baseA s (baseD ((0:ℝ))))=jHi s ∨ (1:ℝ)/5≤|baseC (baseA s (baseD ((0:ℝ))))-jHi s|
      rw [J33]
      right;rw [abs_of_nonpos (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseC (baseD (baseA s ((0:ℝ))))=jHi s ∨ (1:ℝ)/5≤|baseC (baseD (baseA s ((0:ℝ))))-jHi s|
      rw [J34]
      right;rw [abs_of_nonpos (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseD (baseA s (baseC ((0:ℝ))))=jHi s ∨ (1:ℝ)/5≤|baseD (baseA s (baseC ((0:ℝ))))-jHi s|
      rw [J35]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseD (baseC (baseA s ((0:ℝ))))=jHi s ∨ (1:ℝ)/5≤|baseD (baseC (baseA s ((0:ℝ))))-jHi s|
      rw [J36]
      right;rw [abs_of_nonpos (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change ((baseA s (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (baseA s ((0:ℝ))))+(baseA s (baseD ((0:ℝ)))))/2))+(baseD (((baseA s (baseC ((0:ℝ))))+(baseC (baseA s ((0:ℝ)))))/2)))/3=jHi s ∨ (1:ℝ)/5≤|((baseA s (((baseC (baseD ((0:ℝ))))+(baseD (baseC ((0:ℝ)))))/2))+(baseC (((baseD (baseA s ((0:ℝ))))+(baseA s (baseD ((0:ℝ)))))/2))+(baseD (((baseA s (baseC ((0:ℝ))))+(baseC (baseA s ((0:ℝ)))))/2)))/3-jHi s|
      rw [J37]
      left <;> (try simp only [jLo,jHi]) <;> ring
  · intro j; fin_cases j
    · change baseA s ((0:ℝ))=(1:ℝ) ∨ (1:ℝ)/5≤|baseA s ((0:ℝ))-(1:ℝ)|
      rw [J24]
      right;rw [abs_of_nonpos (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseB s ((0:ℝ))=(1:ℝ) ∨ (1:ℝ)/5≤|baseB s ((0:ℝ))-(1:ℝ)|
      rw [J0]
      right;rw [abs_of_nonpos (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseD ((0:ℝ))=(1:ℝ) ∨ (1:ℝ)/5≤|baseD ((0:ℝ))-(1:ℝ)|
      rw [J3]
      right;rw [abs_of_nonpos (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseA s (baseB s ((0:ℝ)))=(1:ℝ) ∨ (1:ℝ)/5≤|baseA s (baseB s ((0:ℝ)))-(1:ℝ)|
      rw [J42]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseA s (baseD ((0:ℝ)))=(1:ℝ) ∨ (1:ℝ)/5≤|baseA s (baseD ((0:ℝ)))-(1:ℝ)|
      rw [J26]
      right;rw [abs_of_nonpos (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseB s (baseA s ((0:ℝ)))=(1:ℝ) ∨ (1:ℝ)/5≤|baseB s (baseA s ((0:ℝ)))-(1:ℝ)|
      rw [J43]
      right;rw [abs_of_nonpos (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseB s (baseD ((0:ℝ)))=(1:ℝ) ∨ (1:ℝ)/5≤|baseB s (baseD ((0:ℝ)))-(1:ℝ)|
      rw [J5]
      right;rw [abs_of_nonpos (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseD (baseA s ((0:ℝ)))=(1:ℝ) ∨ (1:ℝ)/5≤|baseD (baseA s ((0:ℝ)))-(1:ℝ)|
      rw [J28]
      right;rw [abs_of_nonpos (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseD (baseB s ((0:ℝ)))=(1:ℝ) ∨ (1:ℝ)/5≤|baseD (baseB s ((0:ℝ)))-(1:ℝ)|
      rw [J8]
      right;rw [abs_of_nonpos (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change ((baseA s (baseB s ((0:ℝ))))+(baseB s (baseA s ((0:ℝ)))))/2=(1:ℝ) ∨ (1:ℝ)/5≤|((baseA s (baseB s ((0:ℝ))))+(baseB s (baseA s ((0:ℝ)))))/2-(1:ℝ)|
      rw [J44]
      left <;> (try simp only [jLo,jHi]) <;> ring
    · change ((baseA s (baseD ((0:ℝ))))+(baseD (baseA s ((0:ℝ)))))/2=(1:ℝ) ∨ (1:ℝ)/5≤|((baseA s (baseD ((0:ℝ))))+(baseD (baseA s ((0:ℝ)))))/2-(1:ℝ)|
      rw [J30]
      right;rw [abs_of_nonpos (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change ((baseB s (baseD ((0:ℝ))))+(baseD (baseB s ((0:ℝ)))))/2=(1:ℝ) ∨ (1:ℝ)/5≤|((baseB s (baseD ((0:ℝ))))+(baseD (baseB s ((0:ℝ)))))/2-(1:ℝ)|
      rw [J11]
      right;rw [abs_of_nonpos (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseA s (baseB s (baseD ((0:ℝ))))=(1:ℝ) ∨ (1:ℝ)/5≤|baseA s (baseB s (baseD ((0:ℝ))))-(1:ℝ)|
      rw [J45]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseA s (baseD (baseB s ((0:ℝ))))=(1:ℝ) ∨ (1:ℝ)/5≤|baseA s (baseD (baseB s ((0:ℝ))))-(1:ℝ)|
      rw [J46]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseB s (baseA s (baseD ((0:ℝ))))=(1:ℝ) ∨ (1:ℝ)/5≤|baseB s (baseA s (baseD ((0:ℝ))))-(1:ℝ)|
      rw [J47]
      right;rw [abs_of_nonpos (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseB s (baseD (baseA s ((0:ℝ))))=(1:ℝ) ∨ (1:ℝ)/5≤|baseB s (baseD (baseA s ((0:ℝ))))-(1:ℝ)|
      rw [J48]
      right;rw [abs_of_nonpos (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseD (baseA s (baseB s ((0:ℝ))))=(1:ℝ) ∨ (1:ℝ)/5≤|baseD (baseA s (baseB s ((0:ℝ))))-(1:ℝ)|
      rw [J49]
      right;rw [abs_of_nonneg (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change baseD (baseB s (baseA s ((0:ℝ))))=(1:ℝ) ∨ (1:ℝ)/5≤|baseD (baseB s (baseA s ((0:ℝ))))-(1:ℝ)|
      rw [J50]
      right;rw [abs_of_nonpos (by (try simp only [jLo,jHi]) <;> linarith only [sl,su])] <;> (try simp only [jLo,jHi]) <;> linarith only [sl,su]
    · change ((baseA s (((baseB s (baseD ((0:ℝ))))+(baseD (baseB s ((0:ℝ)))))/2))+(baseB s (((baseD (baseA s ((0:ℝ))))+(baseA s (baseD ((0:ℝ)))))/2))+(baseD (((baseA s (baseB s ((0:ℝ))))+(baseB s (baseA s ((0:ℝ)))))/2)))/3=(1:ℝ) ∨ (1:ℝ)/5≤|((baseA s (((baseB s (baseD ((0:ℝ))))+(baseD (baseB s ((0:ℝ)))))/2))+(baseB s (((baseD (baseA s ((0:ℝ))))+(baseA s (baseD ((0:ℝ)))))/2))+(baseD (((baseA s (baseB s ((0:ℝ))))+(baseB s (baseA s ((0:ℝ)))))/2)))/3-(1:ℝ)|
      rw [J51]
      left <;> (try simp only [jLo,jHi]) <;> ring
#print axioms base_panel_atom_separated
end
end OrderValue
