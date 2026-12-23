import MathProofs.OrderValueBernsteinTensor

namespace OrderValue

def cubeIndex (i j : Fin 5) (k : Fin 4) : Fin 100 :=
  ⟨(i.val*5+j.val)*4+k.val,by omega⟩
def cubeI (v : Fin 100) : Fin 5 := ⟨v.val/20,by omega⟩
def cubeJ (v : Fin 100) : Fin 5 := ⟨(v.val/4)%5,by omega⟩
def cubeK (v : Fin 100) : Fin 4 := ⟨v.val%4,by omega⟩
theorem cubeI_index (i j : Fin 5) (k : Fin 4) : cubeI (cubeIndex i j k)=i := Fin.ext (by
  simp [cubeI,cubeIndex]
  omega)
theorem cubeJ_index (i j : Fin 5) (k : Fin 4) : cubeJ (cubeIndex i j k)=j := Fin.ext (by
  simp [cubeJ,cubeIndex]
  omega)
theorem cubeK_index (i j : Fin 5) (k : Fin 4) : cubeK (cubeIndex i j k)=k := Fin.ext (by
  simp [cubeK,cubeIndex])

def tensorOfArray (a : Array ℤ) : BernsteinTensor :=
  fun i j k => a[(cubeIndex i j k).val]!

def arrayOfTensor (p : BernsteinTensor) : Array ℤ :=
  Array.ofFn (fun i : Fin 100 => p (cubeI i) (cubeJ i) (cubeK i))

theorem tensorOfArray_roundtrip (p : BernsteinTensor) :
    tensorOfArray (arrayOfTensor p)=p := by
  funext i j k
  unfold tensorOfArray arrayOfTensor
  rw [getElem!_pos (Array.ofFn (fun v : Fin 100 => p (cubeI v) (cubeJ v) (cubeK v))) (cubeIndex i j k).val (by simpa using (cubeIndex i j k).isLt), Array.getElem_ofFn]
  simp [cubeI_index,cubeJ_index,cubeK_index]

def branchTensor (axis : Fin 3) (right : Bool) (p : BernsteinTensor) : BernsteinTensor :=
  if axis=0 then if right then tensorXR p else tensorXL p
  else if axis=1 then if right then tensorYR p else tensorYL p
  else if right then tensorZR p else tensorZL p

def branchArray (axis : Fin 3) (right : Bool) (a : Array ℤ) : Array ℤ :=
  arrayOfTensor (branchTensor axis right (tensorOfArray a))

theorem tensorOfArray_branch (axis : Fin 3) (right : Bool) (a : Array ℤ) :
    tensorOfArray (branchArray axis right a)=branchTensor axis right (tensorOfArray a) :=
  tensorOfArray_roundtrip _

def cubeNonnegative (a : Array ℤ) : Bool :=
  (List.finRange 100).all (fun v => decide (0≤a[v.val]!))

theorem tensorOfArray_nonneg (a : Array ℤ) (h : cubeNonnegative a=true) :
    ∀ i j k, 0≤tensorOfArray a i j k := by
  intro i j k
  unfold cubeNonnegative at h
  have H := List.all_eq_true.mp h (cubeIndex i j k) (by simp)
  simpa [tensorOfArray] using H

#print axioms tensorOfArray_branch
#print axioms tensorOfArray_nonneg
end OrderValue
