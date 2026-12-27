import MathProofs.CorrelationGapBlockPrivateSimplexMetricCore
namespace MathProofs.FiniteMomentCompression
open Finset MathProofs.DiametralMixtures
noncomputable section
set_option maxHeartbeats 600000
variable {α ι:Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]

theorem mixture_moments {k:ℕ}(φ:α→Fin k→ℝ)(m:Fin k→ℝ)(V:ι→α→ℝ)
    (vm:∀i j,∑x,V i x*φ x j=m j)(a:ι→ℝ)(asum:∑i,a i=1):
    ∀j,∑x,mix V a x*φ x j=m j:=by
  intro j
  unfold mix
  simp_rw [sum_mul]
  rw [sum_comm]
  simp_rw [mul_assoc,←mul_sum,vm,←sum_mul,asum,one_mul]

/-- All private-coordinate simplexes with the same complement and pivot
weights are homothetic on their affine difference spaces, even if the
target moment vectors are different. -/
theorem private_difference_homothety {k:ℕ}(φ:α→Fin k→ℝ)(S C:Finset α)
    (pivot:ι→α)(cover:∀x∈S,x∈C∨∃i,x=pivot i)
    (CI:LinearIndepOn ℝ φ (C:Set α))(W:ι→ℝ)(Wp:∀i,0<W i)
    (T T':ℝ)(V V':ι→α→ℝ)(m m':Fin k→ℝ)
    (v0:∀i x,x∉S→V i x=0)(v0':∀i x,x∉S→V' i x=0)
    (vm:∀i j,∑x,V i x*φ x j=m j)(vm':∀i j,∑x,V' i x*φ x j=m' j)
    (sp:∀i j,V i (pivot j)=if i=j then T/W j else 0)
    (sp':∀i j,V' i (pivot j)=if i=j then T'/W j else 0)
    (a b:ι→ℝ)(asum:∑i,a i=1)(bsum:∑i,b i=1):
    (fun x=>T'*mixtureDiff V a b x)=(fun x=>T*mixtureDiff V' a b x):=by
  let d:α→ℝ:=fun x=>T'*mixtureDiff V a b x-T*mixtureDiff V' a b x
  have off(x:α)(hx:x∉C):d x=0:=by
    by_cases H:x∈S
    · rcases cover x H with I|⟨j,rfl⟩
      · exact False.elim (hx I)
      · unfold d mixtureDiff
        simp_rw [private_coordinate_readout V pivot W T sp,
          private_coordinate_readout V' pivot W T' sp']
        ring
    · unfold d mixtureDiff mix
      simp [v0 _ x H,v0' _ x H]
  have Ma:=mixture_moments φ m V vm a asum
  have Mb:=mixture_moments φ m V vm b bsum
  have Ma':=mixture_moments φ m' V' vm' a asum
  have Mb':=mixture_moments φ m' V' vm' b bsum
  have M(j:Fin k):∑x,d x*φ x j=0:=by
    unfold d mixtureDiff
    simp_rw [sub_mul,sum_sub_distrib,mul_assoc,←mul_sum,sub_mul,sum_sub_distrib,Ma j,Mb j,Ma' j,Mb' j,sub_self,mul_zero,sub_self]
  have H:d=(fun _=>0):=independent_moment_unique φ C d _ CI off (fun _ _=>rfl) (fun j=>by simp [M j])
  funext x
  exact sub_eq_zero.mp (congrFun H x)

theorem private_tv_homothety {k:ℕ}(φ:α→Fin k→ℝ)(S C:Finset α)
    (pivot:ι→α)(cover:∀x∈S,x∈C∨∃i,x=pivot i)
    (CI:LinearIndepOn ℝ φ (C:Set α))(W:ι→ℝ)(Wp:∀i,0<W i)
    (T T':ℝ)(Tp:0<T)(Tp':0<T')(V V':ι→α→ℝ)(m m':Fin k→ℝ)
    (v0:∀i x,x∉S→V i x=0)(v0':∀i x,x∉S→V' i x=0)
    (vm:∀i j,∑x,V i x*φ x j=m j)(vm':∀i j,∑x,V' i x*φ x j=m' j)
    (sp:∀i j,V i (pivot j)=if i=j then T/W j else 0)
    (sp':∀i j,V' i (pivot j)=if i=j then T'/W j else 0)
    (a b:ι→ℝ)(asum:∑i,a i=1)(bsum:∑i,b i=1):
    T'*tv (mix V a) (mix V b)=T*tv (mix V' a) (mix V' b):=by
  have H:=private_difference_homothety φ S C pivot cover CI W Wp T T' V V' m m'
    v0 v0' vm vm' sp sp' a b asum bsum
  have Q(x:α):T'*|mixtureDiff V a b x|=T*|mixtureDiff V' a b x|:=by
    have E:=congrArg abs (congrFun H x)
    simpa only [abs_mul,abs_of_nonneg Tp.le,abs_of_nonneg Tp'.le] using E
  unfold tv
  change T'*((∑x,|mixtureDiff V a b x|)/2)=T*((∑x,|mixtureDiff V' a b x|)/2)
  rw [←mul_div_assoc,←mul_div_assoc,mul_sum,mul_sum]
  simp_rw [Q]

#print axioms mixture_moments
#print axioms private_difference_homothety
#print axioms private_tv_homothety
end
end MathProofs.FiniteMomentCompression
