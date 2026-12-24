import MathProofs.OrderValueThresholdInterpolation

namespace OrderValue
noncomputable section

/-- A point between the extreme knots admits a positive barycentric
representation preserving all hinge evaluations at the knots. -/
theorem atom_on_knots {n : ℕ} (g : Fin (n+1) → ℝ) (hg : Monotone g)
    (x : ℝ) (lo : g 0 ≤ x) (hi : x ≤ g (Fin.last n)) :
    ∃ p : Fin (n+1) → ℝ, (∀ i, 0≤p i) ∧ (∑ i,p i)=1 ∧
      ∀ j, (∑ i,p i*max (g i) (g j))=max x (g j) := by
  classical
  by_cases e : ∃ i, g i=x
  · obtain ⟨i,hi⟩ := e
    refine ⟨fun k => if k=i then 1 else 0,fun k => by by_cases h : k=i <;> simp [h],?_,?_⟩
    · simp
    · intro j
      simp [ite_mul,hi]
  have ee (i : Fin (n+1)) : g i≠x := fun h => e ⟨i,h⟩
  let f := fun i : ℕ => ∃ h : i<n+1, x<g ⟨i,h⟩
  have ex : ∃ i, f i := ⟨n, Nat.lt_succ_self n, lt_of_le_of_ne hi (Ne.symm (ee _))⟩
  let a := Nat.find ex
  obtain ⟨ha,ha'⟩ := Nat.find_spec ex
  have ap : 0<a := by
    by_contra! h
    have h0 : a=0 := by omega
    have hzero : (⟨Nat.find ex,ha⟩ : Fin (n+1))=0 := Fin.ext h0
    exact (not_lt_of_ge lo) (hzero ▸ ha')
  let l : Fin (n+1) := ⟨a-1, by omega⟩
  let u : Fin (n+1) := ⟨a,ha⟩
  have hlu : l<u := by change a-1<a; omega
  have xl : g l≤x := by
    by_contra! hl
    exact (Nat.find_min ex (show a-1<Nat.find ex from by change a-1<a; omega)) ⟨l.isLt,hl⟩
  have xu : x<g u := ha'
  have gap : g l<g u := xl.trans_lt xu
  let L := (g u-x)/(g u-g l)
  let U := (x-g l)/(g u-g l)
  let p (i : Fin (n+1)) := (if i=l then L else 0)+(if i=u then U else 0)
  have LM : L+U=1 := by dsimp [L,U]; rw [← add_div]; apply (div_eq_iff (sub_ne_zero.mpr (ne_of_gt gap))).mpr; ring
  have pos (i : Fin (n+1)) : 0≤p i := by
    dsimp [p]
    apply add_nonneg <;> split
    · exact div_nonneg (sub_nonneg.mpr xu.le) (sub_nonneg.mpr gap.le)
    · exact le_rfl
    · exact div_nonneg (sub_nonneg.mpr xl) (sub_nonneg.mpr gap.le)
    · exact le_rfl
  refine ⟨p,pos,?_,?_⟩
  · simpa [p,Finset.sum_add_distrib] using LM
  · intro j
    have out : g j≤g l ∨ g u≤g j := by
      by_cases h : j≤l
      · exact Or.inl (hg h)
      · right
        apply hg
        have H : l.val<j.val := lt_of_not_ge h
        change a≤j.val
        change a-1<j.val at H
        omega
    simpa [p,add_mul,ite_mul,Finset.sum_add_distrib] using
      (hinge_adjacent_interpolation (g l) (g u) x (g j) gap xl xu.le out).symm

/-- Mixing the single-atom representations onto one common array of knots
keeps the number of resulting masses equal to the number of knots. -/
theorem finite_law_on_knots {n m : ℕ} (X : Law m)
    (g : Fin (n+1) → ℝ) (hg : Monotone g) (hg0 : g 0=0)
    (hi : ∀ i, X.x i≤g (Fin.last n)) :
    ∃ w : Fin (n+1) → ℝ, (∀ j, 0≤w j) ∧ (∑ j,w j)=1 ∧
      ∀ j, (∑ k,w k*max (g k) (g j))=stop X (g j) := by
  classical
  choose p hp hm he using
    fun i => atom_on_knots g hg (X.x i) (hg0 ▸ X.xp i) (hi i)
  let w (j : Fin (n+1)) := ∑ i, X.p i*p i j
  refine ⟨w,fun j => Finset.sum_nonneg (fun i _ => mul_nonneg (X.pp i) (hp i j)),?_,?_⟩
  · unfold w
    rw [Finset.sum_comm]
    simpa only [← Finset.mul_sum,hm,mul_one] using X.mass
  · intro j
    unfold w stop
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mul_assoc, ← Finset.mul_sum, he]

#print axioms finite_law_on_knots
#print axioms atom_on_knots
end
end OrderValue
