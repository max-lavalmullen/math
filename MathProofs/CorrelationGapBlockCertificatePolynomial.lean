import MathProofs.CorrelationGapBlockExcludedReduction
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly
noncomputable section
set_option maxHeartbeats 1500000

abbrev ZP:=List ℤ
def evaluate (p:ZP)(x:ℝ):ℝ:=match p with
  | []=>0
  | a::r=>a+x*evaluate r x
def add (p q:ZP):ZP:=match p,q with
  | [],q=>q
  | p,[]=>p
  | a::r,b::s=>(a+b)::add r s
def scale (a:ℤ)(p:ZP):ZP:=p.map (a*·)
def sub (p q:ZP):ZP:=add p (scale (-1) q)
def mul (p q:ZP):ZP:=match p with
  | []=>[]
  | a::r=>add (scale a q) (0::mul r q)
def sq (p:ZP):ZP:=mul p p
def cube (p:ZP):ZP:=mul (sq p) p
def const (a:ℤ):ZP:=[a]
def variableP:ZP:=[0,1]
def nonneg (p:ZP):Bool:=p.all (fun a=>decide (0 ≤ a))
def positive (p:ZP):Bool:=match p with
  | []=>false
  | a::r=>(decide (0 < a))&&nonneg r

theorem eval_add (p q:ZP)(x:ℝ):evaluate (add p q) x=evaluate p x+evaluate q x:=by
  induction p generalizing q with
  | nil=>simp [add,evaluate]
  | cons a r ih=>
    cases q with
    | nil=>simp [add,evaluate]
    | cons b s=>simp [add,evaluate,ih];ring
theorem eval_scale (a:ℤ)(p:ZP)(x:ℝ):evaluate (scale a p) x=(a:ℝ)*evaluate p x:=by
  induction p with
  | nil=>simp [scale,evaluate]
  | cons b r ih=>
    change (↑(a*b):ℝ)+x*evaluate (scale a r) x=(a:ℝ)*(b+x*evaluate r x)
    rw [ih];push_cast;ring
theorem eval_sub (p q:ZP)(x:ℝ):evaluate (sub p q) x=evaluate p x-evaluate q x:=by
  rw [sub,eval_add,eval_scale];push_cast;ring
theorem eval_mul (p q:ZP)(x:ℝ):evaluate (mul p q) x=evaluate p x*evaluate q x:=by
  induction p with
  | nil=>simp [mul,evaluate]
  | cons a r ih=>simp [mul,eval_add,eval_scale,evaluate,ih];ring
theorem eval_sq (p:ZP)(x:ℝ):evaluate (sq p) x=(evaluate p x)^2:=by rw [sq,eval_mul];ring
theorem eval_cube (p:ZP)(x:ℝ):evaluate (cube p) x=(evaluate p x)^3:=by rw [cube,eval_mul,eval_sq];ring
theorem eval_const (a:ℤ)(x:ℝ):evaluate (const a) x=a:=by simp [const,evaluate]
theorem eval_var (x:ℝ):evaluate variableP x=x:=by simp [variableP,evaluate]
theorem evaluate_nonneg (p:ZP)(x:ℝ)(hx:0 ≤ x)(H:nonneg p=true):0 ≤ evaluate p x:=by
  induction p with
  | nil=>simp [evaluate]
  | cons a r ih=>
    have H':0 ≤ a∧nonneg r=true:=by
      simpa [nonneg] using H
    exact add_nonneg (by exact_mod_cast H'.1) (mul_nonneg hx (ih H'.2))
theorem evaluate_positive (p:ZP)(x:ℝ)(hx:0 ≤ x)(H:positive p=true):0 < evaluate p x:=by
  cases p with
  | nil=>simp [positive] at H
  | cons a r=>
    have H':0 < a∧nonneg r=true:=by simpa [positive] using H
    exact add_pos_of_pos_of_nonneg (by exact_mod_cast H'.1) (mul_nonneg hx (evaluate_nonneg r x hx H'.2))
#print axioms evaluate_nonneg
#print axioms evaluate_positive
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly
