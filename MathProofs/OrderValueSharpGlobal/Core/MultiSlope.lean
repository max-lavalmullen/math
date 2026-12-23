import MathProofs.OrderValueSharpGlobal.Core.CenteredExpr
namespace SharpIntervals

structure MDBand where
  v : B
  d : Fin 6 → B

def mproj (a : MDBand) (i : Fin 6) : DBand := ⟨a.v,a.d i⟩
def mconst (a : B) : MDBand := ⟨a,fun _=>kZero⟩
def mvar (a : B) (i : Fin 6) : MDBand := ⟨a,fun j=>if i=j then kOne else kZero⟩
def madd (a b : MDBand) : MDBand := ⟨add a.v b.v,fun i=>add (a.d i) (b.d i)⟩
def mneg (a : MDBand) : MDBand := ⟨neg a.v,fun i=>neg (a.d i)⟩
def msub (a b : MDBand) : MDBand := madd a (mneg b)
def mmul (a b : MDBand) : MDBand :=
  ⟨mul a.v b.v,fun i=>add (mul a.v (b.d i)) (mul (a.d i) b.v)⟩
def minv (a : MDBand) : MDBand :=
  let v := div kOne a.v
  ⟨v,fun i=>mul (mul (neg (a.d i)) v) v⟩
def mdiv (a b : MDBand) : MDBand := mmul a (minv b)
def msup (a b : MDBand) : MDBand :=
  if b.v.hi ≤ a.v.lo then a else
  if a.v.hi ≤ b.v.lo then b else
    ⟨sup a.v b.v,fun i=>hullBox (a.d i) (b.d i)⟩
def minf (a b : MDBand) : MDBand :=
  if a.v.hi ≤ b.v.lo then a else
  if b.v.hi ≤ a.v.lo then b else
    ⟨inf a.v b.v,fun i=>hullBox (a.d i) (b.d i)⟩
def mabs (a : MDBand) : MDBand := msup a (mneg a)

theorem mproj_const (a : B) (i : Fin 6) : mproj (mconst a) i=dconst a := rfl
theorem mproj_var (a : B) (i j : Fin 6) :
    mproj (mvar a i) j=if i=j then dvar a else dconst a := by
  unfold mproj mvar dvar dconst
  split <;> simp_all
theorem mproj_add (a b : MDBand) (i : Fin 6) : mproj (madd a b) i=dadd (mproj a i) (mproj b i) := rfl
theorem mproj_neg (a : MDBand) (i : Fin 6) : mproj (mneg a) i=dneg (mproj a i) := rfl
theorem mproj_sub (a b : MDBand) (i : Fin 6) : mproj (msub a b) i=dsub (mproj a i) (mproj b i) := rfl
theorem mproj_mul (a b : MDBand) (i : Fin 6) : mproj (mmul a b) i=dmul (mproj a i) (mproj b i) := rfl
theorem mproj_div (a b : MDBand) (i : Fin 6) : mproj (mdiv a b) i=ddiv (mproj a i) (mproj b i) := rfl
theorem mproj_sup (a b : MDBand) (i : Fin 6) : mproj (msup a b) i=dsup (mproj a i) (mproj b i) := by
  by_cases h : b.v.hi ≤ a.v.lo <;> by_cases q : a.v.hi ≤ b.v.lo <;> simp [msup,dsup,mproj,h,q]
theorem mproj_inf (a b : MDBand) (i : Fin 6) : mproj (minf a b) i=dinf (mproj a i) (mproj b i) := by
  by_cases h : a.v.hi ≤ b.v.lo <;> by_cases q : b.v.hi ≤ a.v.lo <;> simp [minf,dinf,mproj,h,q]
theorem mproj_abs (a : MDBand) (i : Fin 6) : mproj (mabs a) i=dabs (mproj a i) := by
  simp only [mabs,dabs,mproj_sup,mproj_neg]

#print axioms mproj_sup
#print axioms mproj_inf
end SharpIntervals
