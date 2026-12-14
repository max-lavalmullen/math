import MathProofs.SequentialMemoLatticeW41Band00
import MathProofs.SequentialMemoLatticeW41Band01
import MathProofs.SequentialMemoLatticeW41Band02
import MathProofs.SequentialMemoLatticeW41Band03
import MathProofs.SequentialMemoLatticeW41Band04
import MathProofs.SequentialMemoLatticeW41Band05
import MathProofs.SequentialMemoLatticeW41Band06
import MathProofs.SequentialMemoLatticeW41Band07
import MathProofs.SequentialMemoLatticeW41Band08
import MathProofs.SequentialMemoLatticeW41Band09
import MathProofs.SequentialMemoLatticeW41Band10
import MathProofs.SequentialMemoLatticeW41Band11
import MathProofs.SequentialMemoLatticeW41Band12
import MathProofs.SequentialMemoLatticeW41Band13
import MathProofs.SequentialMemoLatticeW41Band14
import MathProofs.SequentialMemoLatticeW41Band15
import MathProofs.SequentialMemoLatticeW41Band16
import MathProofs.SequentialMemoLatticeW41Band17
import MathProofs.SequentialMemoLatticeW41Band18
import MathProofs.SequentialMemoLatticeW41Band19
import MathProofs.SequentialMemoLatticeW41Band20
import MathProofs.SequentialMemoLatticeW41Band21
import MathProofs.SequentialMemoLatticeW41Band22
import MathProofs.SequentialMemoLatticeW41Band23
import MathProofs.SequentialMemoLatticeW41Band24
import MathProofs.SequentialMemoLatticeW41Band25
import MathProofs.SequentialMemoLatticeW41Band26
import MathProofs.SequentialMemoLatticeW41Band27
import MathProofs.SequentialMemoLatticeW41Band28
import MathProofs.SequentialMemoLatticeW41Band29
import MathProofs.SequentialMemoLatticeW41Band30
import MathProofs.SequentialMemoLatticeW41Band31
import MathProofs.SequentialMemoLatticeW41Band32
import MathProofs.SequentialMemoLatticeW41Band33
import MathProofs.SequentialMemoLatticeW41Band34
import MathProofs.SequentialMemoLatticeW41Band35
import MathProofs.SequentialMemoLatticeW41Band36
import MathProofs.SequentialMemoLatticeW41Band37
import MathProofs.SequentialMemoLatticeW41Band38
import MathProofs.SequentialMemoLatticeW41Band39
import MathProofs.SequentialMemoLatticeW41Band40
import MathProofs.SequentialMemoLatticeW41Band41
import MathProofs.SequentialMemoLatticeW41Band42
import MathProofs.SequentialMemoLatticeW41Band43
import MathProofs.SequentialFineFusedTaylorW41

namespace MathProofs.SequentialRobustLearning.MemoLatticeW41
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000
def select (i r : ℕ) : DyadicBox :=
  (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then Band00.entry r else Band01.entry r) else (if i < 3 then Band02.entry r else (if i < 4 then Band03.entry r else Band04.entry r))) else (if i < 8 then (if i < 6 then Band05.entry r else (if i < 7 then Band06.entry r else Band07.entry r)) else (if i < 9 then Band08.entry r else (if i < 10 then Band09.entry r else Band10.entry r)))) else (if i < 16 then (if i < 13 then (if i < 12 then Band11.entry r else Band12.entry r) else (if i < 14 then Band13.entry r else (if i < 15 then Band14.entry r else Band15.entry r))) else (if i < 19 then (if i < 17 then Band16.entry r else (if i < 18 then Band17.entry r else Band18.entry r)) else (if i < 20 then Band19.entry r else (if i < 21 then Band20.entry r else Band21.entry r))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then Band22.entry r else Band23.entry r) else (if i < 25 then Band24.entry r else (if i < 26 then Band25.entry r else Band26.entry r))) else (if i < 30 then (if i < 28 then Band27.entry r else (if i < 29 then Band28.entry r else Band29.entry r)) else (if i < 31 then Band30.entry r else (if i < 32 then Band31.entry r else Band32.entry r)))) else (if i < 38 then (if i < 35 then (if i < 34 then Band33.entry r else Band34.entry r) else (if i < 36 then Band35.entry r else (if i < 37 then Band36.entry r else Band37.entry r))) else (if i < 41 then (if i < 39 then Band38.entry r else (if i < 40 then Band39.entry r else Band40.entry r)) else (if i < 42 then Band41.entry r else (if i < 43 then Band42.entry r else Band43.entry r))))))

theorem bands_checked (i : Fin 44) (r : Fin 256) :
    latticeEvalFastW37 ((-6656:ℤ)+(i.val:ℤ)*256+(r.val:ℤ)) =
      some (select i.val r.val) := by
  fin_cases i
  · exact Band00.band_checked r
  · exact Band01.band_checked r
  · exact Band02.band_checked r
  · exact Band03.band_checked r
  · exact Band04.band_checked r
  · exact Band05.band_checked r
  · exact Band06.band_checked r
  · exact Band07.band_checked r
  · exact Band08.band_checked r
  · exact Band09.band_checked r
  · exact Band10.band_checked r
  · exact Band11.band_checked r
  · exact Band12.band_checked r
  · exact Band13.band_checked r
  · exact Band14.band_checked r
  · exact Band15.band_checked r
  · exact Band16.band_checked r
  · exact Band17.band_checked r
  · exact Band18.band_checked r
  · exact Band19.band_checked r
  · exact Band20.band_checked r
  · exact Band21.band_checked r
  · exact Band22.band_checked r
  · exact Band23.band_checked r
  · exact Band24.band_checked r
  · exact Band25.band_checked r
  · exact Band26.band_checked r
  · exact Band27.band_checked r
  · exact Band28.band_checked r
  · exact Band29.band_checked r
  · exact Band30.band_checked r
  · exact Band31.band_checked r
  · exact Band32.band_checked r
  · exact Band33.band_checked r
  · exact Band34.band_checked r
  · exact Band35.band_checked r
  · exact Band36.band_checked r
  · exact Band37.band_checked r
  · exact Band38.band_checked r
  · exact Band39.band_checked r
  · exact Band40.band_checked r
  · exact Band41.band_checked r
  · exact Band42.band_checked r
  · exact Band43.band_checked r

def table (k : ℤ) : Option DyadicBox :=
  if -6656 ≤ k ∧ k < 4608 then
    let n := (k-(-6656:ℤ)).toNat
    some (select (n/256) (n%256))
  else latticeEvalFastW37 k

theorem memo_lattice_eq_w41 : table = latticeEvalFastW37 := by
  funext k
  unfold table
  split
  next h =>
    let s := (k-(-6656:ℤ)).toNat
    have hNs : (s:ℤ) = k-(-6656:ℤ) := Int.toNat_of_nonneg (by omega)
    have hs : s < 11264 := by omega
    have hd : s/256 < 44 := Nat.div_lt_of_lt_mul (by simpa using hs)
    have hr : s%256 < 256 := Nat.mod_lt _ (by decide)
    have hN := Nat.mod_add_div s 256
    have h' : (-6656:ℤ)+(↑(s/256:ℕ):ℤ)*256+(↑(s%256:ℕ):ℤ)=k := by omega
    have e := bands_checked ⟨s/256,hd⟩ ⟨s%256,hr⟩
    change latticeEvalFastW37 ((-6656:ℤ)+(↑(s/256:ℕ):ℤ)*256+(↑(s%256:ℕ):ℤ)) =
        some (select (s/256) (s%256)) at e
    rw [h'] at e
    exact e.symm
  next => rfl

def memoExpPoint (n : ℤ) : Option DyadicBox := do
  let S ← table (n/fineStepW38)
  let j := n%fineStepW38
  let D : DyadicBox := ⟨(fusedTaylorLowerW41 j 4).2,(fusedTaylorUpperW41 j 4).2⟩
  pure (S.mul (D.add fineSlackW38))

theorem memoExpPoint_eq_w41 (n : ℤ) : memoExpPoint n = fineExpFusedPointW41 n := by
  simp only [memoExpPoint,fineExpFusedPointW41,memo_lattice_eq_w41]

def memoExp (A : DyadicBox) : Option DyadicBox := do
  let L ← memoExpPoint A.lo
  let R ← memoExpPoint A.hi
  pure ⟨L.lo,R.hi⟩

theorem memoExp_eq_w41 : memoExp = fineExpW38 := by
  rw [←fineExpFused_eq_w41]
  funext A
  simp only [memoExp,fineExpFusedW41,memoExpPoint_eq_w41]

#print axioms memo_lattice_eq_w41
#print axioms memoExp_eq_w41
end MathProofs.SequentialRobustLearning.MemoLatticeW41
