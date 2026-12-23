import MathProofs.OrderValueFourBernoulli.BernVertexRat
namespace OrderValue
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

/-- An unreduced fraction. Operations retain shared denominators instead of
performing a gcd normalization at each node of the stopping expression. -/
structure BernRaw where
 num : ℤ
 den : ℤ

def bernScale : ℤ := 281474976710656
def BernRaw.val (a : BernRaw) : ℚ := (a.num:ℚ)/(a.den:ℚ)
def BernRaw.zero : BernRaw := ⟨0,1⟩
def BernRaw.add (a b : BernRaw) : BernRaw :=
 if a.den=b.den then ⟨a.num+b.num,a.den⟩
 else ⟨a.num*b.den+b.num*a.den,a.den*b.den⟩
def BernRaw.divN (a : BernRaw) (d : Nat) : BernRaw := ⟨a.num,a.den*(d+1:Nat)⟩
def BernRaw.stage (s : ℤ) (a : BernRaw) (b : Option Bool) : BernRaw :=
 let x := bernScale*a.num
 let y := bernScale*a.den+(bernScale-s)*a.num
 ⟨match b with
   | none => max x y
   | some false => x
   | some true => y,
  bernScale*a.den⟩

def BernExpr.evalRaw (v : Fin 4→ℤ) (P : Nat→Option Bool) : BernExpr→BernRaw
 | .zero => BernRaw.zero
 | .add a b => (a.evalRaw v P).add (b.evalRaw v P)
 | .divN a d => (a.evalRaw v P).divN d
 | .stage i k a => BernRaw.stage (v i) (a.evalRaw v P) (P k)

theorem BernRaw.add_pos {a b : BernRaw} (ha : 0<a.den) (hb : 0<b.den) : 0<(a.add b).den := by
 unfold BernRaw.add
 split <;> simp only <;> positivity
theorem BernRaw.divN_pos {a : BernRaw} (ha : 0<a.den) (d : Nat) : 0<(a.divN d).den := by
 unfold BernRaw.divN; positivity
theorem BernRaw.stage_pos {a : BernRaw} (ha : 0<a.den) (s : ℤ) (b : Option Bool) : 0<(BernRaw.stage s a b).den := by
 unfold BernRaw.stage bernScale; positivity

theorem BernRaw.add_val {a b : BernRaw} (ha : 0<a.den) (hb : 0<b.den) : (a.add b).val=a.val+b.val := by
 have A : (a.den:ℚ)≠0 := by exact_mod_cast ha.ne'
 have B : (b.den:ℚ)≠0 := by exact_mod_cast hb.ne'
 unfold BernRaw.add
 split
 next h =>
   simp only [BernRaw.val,Int.cast_add]
   rw [← h]
   ring
 next h =>
   push_cast
   simp only [BernRaw.val,Int.cast_add,Int.cast_mul]
   field_simp [A,B]

theorem BernRaw.divN_val {a : BernRaw} (ha : 0<a.den) (d : Nat) : (a.divN d).val=a.val/(d+1:Nat) := by
 simp only [BernRaw.divN,BernRaw.val,Int.cast_mul,Int.cast_natCast]
 rw [div_div]

theorem BernRaw.stage_val {a : BernRaw} (ha : 0<a.den) (s : ℤ) (b : Option Bool) :
 (BernRaw.stage s a b).val=bernStageChoiceQ ((s:ℚ)/(bernScale:ℚ)) a.val b := by
 have A : (a.den:ℚ)≠0 := by exact_mod_cast ha.ne'
 have Q : (bernScale:ℚ)>0 := by norm_num [bernScale]
 have Z : 0<bernScale*a.den := mul_pos (by norm_num [bernScale]) ha
 have Zq : 0<((bernScale*a.den:ℤ):ℚ) := by exact_mod_cast Z
 have X : ((bernScale*a.num:ℤ):ℚ)/((bernScale*a.den:ℤ):ℚ)=a.val := by
   simp only [BernRaw.val,Int.cast_mul]
   field_simp [Q.ne',A]
   <;> ring
 have Y : ((bernScale*a.den+(bernScale-s)*a.num:ℤ):ℚ)/((bernScale*a.den:ℤ):ℚ)=1+(1-(s:ℚ)/(bernScale:ℚ))*a.val := by
   simp only [BernRaw.val,Int.cast_add,Int.cast_mul,Int.cast_sub]
   field_simp [Q.ne',A]
   <;> ring
 cases b with
 | none =>
   unfold BernRaw.stage bernStageChoiceQ
   dsimp only
   rcases le_total (bernScale*a.num) (bernScale*a.den+(bernScale-s)*a.num) with h|h
   · rw [max_eq_right h]
     change _ = max _ _
     rw [← Y,← X,max_eq_right]
     · rfl
     · have Hq : ((bernScale*a.num:ℤ):ℚ)≤((bernScale*a.den+(bernScale-s)*a.num:ℤ):ℚ) := by exact_mod_cast h
       exact div_le_div_of_nonneg_right Hq Zq.le
   · rw [max_eq_left h]
     change _ = max _ _
     rw [← Y,← X,max_eq_left]
     · rfl
     · have Hq : ((bernScale*a.den+(bernScale-s)*a.num:ℤ):ℚ)≤((bernScale*a.num:ℤ):ℚ) := by exact_mod_cast h
       exact div_le_div_of_nonneg_right Hq Zq.le
 | some b =>
   cases b
   · exact X
   · exact Y

theorem BernExpr.evalRaw_pos (T : BernExpr) (v : Fin 4→ℤ) (P : Nat→Option Bool) : 0<(T.evalRaw v P).den := by
 induction T with
 | zero => norm_num [BernExpr.evalRaw,BernRaw.zero]
 | add a b ha hb => exact BernRaw.add_pos ha hb
 | divN a d ha => exact BernRaw.divN_pos ha d
 | stage i k a ha => exact BernRaw.stage_pos ha _ _

theorem BernExpr.evalRaw_val (T : BernExpr) (v : Fin 4→ℤ) (P : Nat→Option Bool) :
 (T.evalRaw v P).val=T.evalQ (fun i=>(v i:ℚ)/(bernScale:ℚ)) P := by
 induction T with
 | zero => norm_num [BernExpr.evalRaw,BernRaw.zero,BernRaw.val,BernExpr.evalQ]
 | add a b ha hb =>
   simp only [BernExpr.evalRaw,BernExpr.evalQ,BernRaw.add_val (BernExpr.evalRaw_pos _ _ _) (BernExpr.evalRaw_pos _ _ _),ha,hb]
 | divN a d ha =>
   simp only [BernExpr.evalRaw,BernExpr.evalQ,BernRaw.divN_val (BernExpr.evalRaw_pos _ _ _),ha]
 | stage i k a ha =>
   simp only [BernExpr.evalRaw,BernExpr.evalQ,BernRaw.stage_val (BernExpr.evalRaw_pos _ _ _),ha]

#print axioms BernExpr.evalRaw_val
end OrderValue
