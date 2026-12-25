import MathProofs.CorrelationGapBlockExcludedReduction
import MathProofs.CorrelationGapBlockGridUnivariate
namespace MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000

def quadratic (a b c x:ℝ):ℝ:=a + b*x + c*x^2
def qdelta (b c x:ℝ):ℝ:=b + c*(2*x + 1)
theorem quadratic_step (a b c x:ℝ):
    quadratic a b c (x + 1)-quadratic a b c x = qdelta b c x:=by unfold quadratic qdelta;ring
theorem qdelta_monotone {b c:ℝ}(hc:0 ≤ c){x y:ℝ}(H:x ≤ y):qdelta b c x ≤ qdelta b c y:=by
  unfold qdelta
  nlinarith only [mul_nonneg hc (sub_nonneg.mpr H)]
theorem quadratic_left {a b c:ℝ}{m:ℕ}(hc:0 ≤ c)(hm:1 ≤ m)
    (hs:qdelta b c ((m:ℝ)-1)≤0)(he:0 ≤ quadratic a b c m):
    ∀q ≤ m,0 ≤ quadratic a b c q:=by
  intro q hq
  let f:ℕ→ℝ:=fun n=>quadratic a b c n
  have E:∀n:ℕ,f (n + 1)-f n = qdelta b c n:=by intro n;unfold f;push_cast;exact quadratic_step _ _ _ _
  have B:=walk_nonincreasing (f:=f) hq (fun n hn hnm=>by
    have H:(n:ℝ)≤(m:ℝ)-1:=by
      have N:(n:ℝ)+1 ≤ m:=by exact_mod_cast (show n + 1 ≤ m from by omega)
      linarith
    have V:=qdelta_monotone (b:=b) hc H
    linarith only [E n,V,hs])
  exact le_trans he B
theorem quadratic_right {a b c:ℝ}{m:ℕ}(hc:0 ≤ c)
    (hs:0 ≤ qdelta b c m)(he:0 ≤ quadratic a b c m):
    ∀q:ℕ,m ≤ q→0 ≤ quadratic a b c q:=by
  intro q hq
  let f:ℕ→ℝ:=fun n=>quadratic a b c n
  have E:∀n:ℕ,f (n + 1)-f n = qdelta b c n:=by intro n;unfold f;push_cast;exact quadratic_step _ _ _ _
  have B:=walk_nondecreasing (f:=f) hq (fun n hmn hnq=>by
    have H:(m:ℝ)≤n:=by exact_mod_cast hmn
    have V:=qdelta_monotone (b:=b) hc H
    linarith only [E n,V,hs])
  exact le_trans he B
theorem quadratic_gap {a b c:ℝ}{j:ℕ}(hc:0 ≤ c)(hj:2 ≤ j)
    (hl:0 ≤ quadratic a b c ((j:ℝ)-1))(hr:0 ≤ quadratic a b c ((j:ℝ)+1))
    (hld:qdelta b c ((j:ℝ)-2)≤0)(hrd:0 ≤ qdelta b c ((j:ℝ)+1)):
    ∀q:ℕ,q ≠ j→0 ≤ quadratic a b c q:=by
  intro q h
  by_cases Q:q < j
  · have E:((j - 1:ℕ):ℝ)=(j:ℝ)-1:=by rw [Nat.cast_sub (by omega:1 ≤ j)];norm_num
    have B:((j - 1:ℕ):ℝ)-1 = (j:ℝ)-2:=by rw [E];ring
    exact quadratic_left (m:=j - 1) hc (by omega) (by rwa [B]) (by rwa [E]) q (by omega)
  · have E:((j + 1:ℕ):ℝ)=(j:ℝ)+1:=by push_cast;ring
    exact quadratic_right (m:=j + 1) hc (by rwa [E]) (by rwa [E]) q (by omega)

theorem cubic_lower_range {a b c e:ℝ}{m:ℕ}(hm:3 ≤ m)(he:0 ≤ e)
    (hLow:delta b c e ((m:ℝ)-3)≤0)(hSlope:0 ≤ deltaSlope c e ((m:ℝ)-3))
    (hC:0 ≤ cubic a b c e ((m:ℝ)-2)):
    ∀q ≤ m - 2,0 ≤ cubic a b c e q:=by
  intro q hq
  let f:ℕ→ℝ:=fun n=>cubic a b c e n
  have step:∀n:ℕ,f (n + 1)-f n = delta b c e n:=by intro n;unfold f;push_cast;exact cubic_step _ _ _ _ _
  have E:0 ≤ f (m - 2):=by unfold f;rw [Nat.cast_sub (by omega:2 ≤ m)];simpa using hC
  have B:=walk_nonincreasing (f:=f) hq (fun n hn hnm=>by
    have N:(n:ℝ)≤(m:ℝ)-3:=by
      have V:(n:ℝ)+3 ≤ m:=by exact_mod_cast (show n + 3 ≤ m from by omega)
      linarith
    have D:=cubic_low_step he N hSlope hLow
    linarith only [step n,D])
  exact le_trans E B
theorem cubic_upper_range {a b c e:ℝ}{m endpt:ℕ}(he:0 ≤ e)
    (hHigh:0 ≤ delta b c e ((m:ℝ)+1))
    (hC:0 ≤ cubic a b c e ((m:ℝ)+1))(hE:0 ≤ cubic a b c e endpt):
    ∀q:ℕ,m + 1 ≤ q→q ≤ endpt→0 ≤ cubic a b c e q:=by
  intro q hq hqe
  let f:ℕ→ℝ:=fun n=>cubic a b c e n
  have step:∀n:ℕ,f (n + 1)-f n = delta b c e n:=by intro n;unfold f;push_cast;exact cubic_step _ _ _ _ _
  have E:0 ≤ f (m + 1):=by unfold f;push_cast;exact hC
  by_cases H:∀n:ℕ,m + 1 ≤ n→n < q→0 ≤ delta b c e n
  · have D:=walk_nondecreasing (f:=f) hq (fun n hn hnq=>by linarith only [step n,H n hn hnq])
    exact le_trans E D
  · push_neg at H
    obtain ⟨n,hn,hnq,hd⟩:=H
    have D:=walk_nonincreasing (f:=f) hqe (fun z hz hzE=>by
      have I:((m:ℝ)+1)≤(n:ℝ):=by exact_mod_cast hn
      have J:(n:ℝ)≤(z:ℝ):=by exact_mod_cast (show n ≤ z from by omega)
      have V:=cubic_high_step he I J hHigh hd
      linarith only [step z,V])
    exact le_trans hE D
#print axioms quadratic_gap
#print axioms cubic_lower_range
#print axioms cubic_upper_range
end
end MathProofs.CorrelationGapBlockGridReduction
