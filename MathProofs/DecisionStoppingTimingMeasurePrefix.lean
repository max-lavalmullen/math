import MathProofs.DecisionStoppingTimingMeasureBayes
namespace DecisionStoppingTiming.MeasureCoupling
open MeasureTheory Set
open scoped ENNReal
noncomputable section
universe u

def History (A:ℕ→Type u):ℕ→Type u
  | 0=>A 0
  | n+1=>History A n×A (n+1)

instance historyMeasurable (A:ℕ→Type u) [∀ k,MeasurableSpace (A k)] (n:ℕ):
    MeasurableSpace (History A n):=by
  induction n with
  | zero=>exact inferInstanceAs (MeasurableSpace (A 0))
  | succ n ih =>
    letI:MeasurableSpace (History A n):=ih
    exact inferInstanceAs (MeasurableSpace (History A n×A (n+1)))

variable {A:ℕ→Type u} [∀ k,MeasurableSpace (A k)]

def prefixOverlap (a₀ a₁:∀ k,Measure (A k)):ℕ→ℝ≥0∞
  | 0=>overlap (a₀ 0) (a₁ 0)
  | n+1=>min (prefixOverlap a₀ a₁ n) (overlap (a₀ (n+1)) (a₁ (n+1)))

structure Node (a₀ a₁:∀ k,Measure (A k)) (p₀ p₁:ℝ≥0∞) (n:ℕ) where
  j₀:Measure (History A n)
  j₁:Measure (History A n)
  mass0:j₀ univ=p₀
  mass1:j₁ univ=p₁
  error:overlap j₀ j₁=prefixOverlap a₀ a₁ n

theorem extension_exists (a₀ a₁:∀ k,Measure (A k)) (p₀ p₁:ℝ≥0∞)
    (P₀:p₀≠⊤) (P₁:p₁≠⊤) (E₀:∀ k,a₀ k univ=p₀) (E₁:∀ k,a₁ k univ=p₁)
    (n:ℕ) (P:Node a₀ a₁ p₀ p₁ n):
    ∃ Q:Node a₀ a₁ p₀ p₁ (n+1),
      Joint P.j₀ (a₀ (n+1)) Q.j₀ ∧ Joint P.j₁ (a₁ (n+1)) Q.j₁:=by
  haveI : IsFiniteMeasure P.j₀:=⟨by rw [P.mass0];exact lt_top_iff_ne_top.mpr P₀⟩
  haveI : IsFiniteMeasure P.j₁:=⟨by rw [P.mass1];exact lt_top_iff_ne_top.mpr P₁⟩
  haveI : IsFiniteMeasure (a₀ (n+1)):=⟨by rw [E₀];exact lt_top_iff_ne_top.mpr P₀⟩
  haveI : IsFiniteMeasure (a₁ (n+1)):=⟨by rw [E₁];exact lt_top_iff_ne_top.mpr P₁⟩
  obtain ⟨q₀,q₁,J₀,J₁,V⟩:=least_favorable_measurable P.j₀ P.j₁ (a₀ (n+1)) (a₁ (n+1))
    (P.mass0.trans (E₀ _).symm) (P.mass1.trans (E₁ _).symm)
  let Q:Node a₀ a₁ p₀ p₁ (n+1):={
    j₀:=q₀
    j₁:=q₁
    mass0:=(joint_mass _ _ _ J₀).trans P.mass0
    mass1:=(joint_mass _ _ _ J₁).trans P.mass1
    error:=by change overlap q₀ q₁=_;rw [V,P.error];rfl}
  exact ⟨Q,J₀,J₁⟩

def coherentNodes (a₀ a₁:∀ k,Measure (A k)) (p₀ p₁:ℝ≥0∞)
    (P₀:p₀≠⊤) (P₁:p₁≠⊤) (E₀:∀ k,a₀ k univ=p₀) (E₁:∀ k,a₁ k univ=p₁):
    ∀ n,Node a₀ a₁ p₀ p₁ n
  | 0=>⟨a₀ 0,a₁ 0,E₀ 0,E₁ 0,rfl⟩
  | n+1=> Classical.choose (extension_exists a₀ a₁ p₀ p₁ P₀ P₁ E₀ E₁ n
    (coherentNodes a₀ a₁ p₀ p₁ P₀ P₁ E₀ E₁ n))

/-- Every finite prefix is a marginal of a single actual final measure.
The history at each prefix can have a different arbitrary measurable
alphabet. No topological or countable-generation assumption is made. -/
theorem coherent_measurable_family (a₀ a₁:∀ k,Measure (A k)) (p₀ p₁:ℝ≥0∞)
    (P₀:p₀≠⊤) (P₁:p₁≠⊤) (E₀:∀ k,a₀ k univ=p₀) (E₁:∀ k,a₁ k univ=p₁):
    ∃ j₀ j₁:∀ k,Measure (History A k),
      j₀ 0=a₀ 0 ∧ j₁ 0=a₁ 0 ∧
      (∀ k,Joint (j₀ k) (a₀ (k+1)) (j₀ (k+1))) ∧
      (∀ k,Joint (j₁ k) (a₁ (k+1)) (j₁ (k+1))) ∧
      (∀ k,j₀ k univ=p₀) ∧ (∀ k,j₁ k univ=p₁) ∧
      (∀ k,overlap (j₀ k) (j₁ k)=prefixOverlap a₀ a₁ k):=by
  let f:=coherentNodes a₀ a₁ p₀ p₁ P₀ P₁ E₀ E₁
  refine ⟨fun k=>(f k).j₀,fun k=>(f k).j₁,rfl,rfl,?_,?_,fun k=>(f k).mass0,fun k=>(f k).mass1,fun k=>(f k).error⟩
  · intro k;exact (Classical.choose_spec (extension_exists a₀ a₁ p₀ p₁ P₀ P₁ E₀ E₁ k (f k))).1
  · intro k;exact (Classical.choose_spec (extension_exists a₀ a₁ p₀ p₁ P₀ P₁ E₀ E₁ k (f k))).2

/-- Prefix projection from one fixed finite history. -/
def project (A:ℕ→Type u):∀ n k, k≤n→History A n→History A k
  | 0,k,H,x=> (show k=0 by omega).symm ▸ x
  | n+1,k,H,x=> if E:k=n+1 then E.symm ▸ x else project A n k (by omega) x.1

theorem project_measurable (n k:ℕ) (H:k≤n):Measurable (project A n k H):=by
  induction n with
  | zero =>
    have E:k=0:=by omega
    subst k
    exact measurable_id
  | succ n ih =>
    by_cases E:k=n+1
    · subst k
      simpa [project] using (measurable_id : Measurable (id : History A (n+1)→History A (n+1)))
    · have L:k≤n:=by omega
      have Q:project A (n+1) k H=project A n k L ∘ Prod.fst:=by
        funext x
        simp [project,E,Function.comp_def]
      rw [Q]
      exact (ih L).comp measurable_fst

theorem project_preserves (j:∀ k,Measure (History A k)) (a:∀ k,Measure (A k))
    (J:∀ k,Joint (j k) (a (k+1)) (j (k+1))) (n k:ℕ) (H:k≤n):
    (j n).map (project A n k H)=j k:=by
  induction n with
  | zero =>
    have E:k=0:=by omega
    subst k
    exact Measure.map_id
  | succ n ih =>
    by_cases E:k=n+1
    · subst k
      simp [project]
    · have L:k≤n:=by omega
      have Q:project A (n+1) k H=project A n k L ∘ Prod.fst:=by
        funext x
        simp [project,E,Function.comp_def]
      rw [Q,←Measure.map_map (project_measurable n k L) measurable_fst,(J n).1]
      exact ih L

#print axioms coherent_measurable_family
#print axioms project_preserves
end
end DecisionStoppingTiming.MeasureCoupling
