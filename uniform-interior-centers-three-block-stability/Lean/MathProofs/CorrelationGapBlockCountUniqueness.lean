import MathProofs.CorrelationGapBlockCountLaw
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 1500000

def sortedAtom (counts:Fin 4→Fin 3→ℕ)(v:Fin 4):Triple:=
  sortTriple (counts v 0) (counts v 1) (counts v 2)
theorem sortedAtomS (counts:Fin 4→Fin 3→ℕ)(v:Fin 4):
    tripleS (sortedAtom counts v)=sum3 (countRaw counts v):=by
  unfold sortedAtom;rw [sort_triple_S];rfl
theorem sortedAtomD (counts:Fin 4→Fin 3→ℕ)(v:Fin 4):
    tripleD (sortedAtom counts v)=sq3 (countRaw counts v):=by
  unfold sortedAtom;rw [sort_triple_D];rfl
theorem sortedAtomC (counts:Fin 4→Fin 3→ℕ)(v:Fin 4):
    tripleC (sortedAtom counts v)=cross3 (countRaw counts v):=by
  unfold sortedAtom;rw [sort_triple_C];rfl
theorem sortedAtom_row (counts:Fin 4→Fin 3→ℕ)(v:Fin 4):
    featureMatrix counts v=![1,tripleS (sortedAtom counts v),tripleD (sortedAtom counts v),tripleC (sortedAtom counts v)]:=by
  simp only [featureMatrix,sortedAtomS,sortedAtomD,sortedAtomC]
theorem sortedAtom_injective (counts:Fin 4→Fin 3→ℕ)(hdet:(featureMatrix counts).det≠0):
    Function.Injective (sortedAtom counts):=by
  intro u v E
  by_contra hn
  have K:featureMatrix counts u=featureMatrix counts v:=by rw [sortedAtom_row,sortedAtom_row,E]
  exact hdet (Matrix.det_zero_of_row_eq hn K)
def momentVector (L:ℕ):Fin 4→ℝ:=![1,L,((L:ℝ)^2+2*L)/3,(L:ℝ)^2/3]
theorem sortedAtom_vecMul {L:ℕ}(counts:Fin 4→Fin 3→ℕ)(w:Fin 4→ℝ)
    (A:∑v,w v=1)(B:∑v,w v*tripleS (sortedAtom counts v)=L)
    (C:∑v,w v*tripleD (sortedAtom counts v)=((L:ℝ)^2+2*L)/3)
    (D:∑v,w v*tripleC (sortedAtom counts v)=(L:ℝ)^2/3):
    Matrix.vecMul w (featureMatrix counts)=momentVector L:=by
  funext k
  fin_cases k
  · simpa [Matrix.vecMul,dotProduct,sortedAtom_row,momentVector] using A
  · simpa [Matrix.vecMul,dotProduct,sortedAtom_row,momentVector] using B
  · simpa [Matrix.vecMul,dotProduct,sortedAtom_row,momentVector] using C
  · simpa [Matrix.vecMul,dotProduct,sortedAtom_row,momentVector] using D
theorem normalizedWeights_vecMul {L:ℕ}{counts:Fin 4→Fin 3→ℕ}{w:Fin 4→ℝ}{W:ℝ}
    (H:RawMassCert L counts w W):
    Matrix.vecMul (fun v=>w v/W) (featureMatrix counts)=momentVector L:=by
  have Wn:=H.mass_positive.ne'
  apply sortedAtom_vecMul
  · rw [←sum_div,H.mass_sum,div_self Wn]
  · simp_rw [sortedAtomS,div_mul_eq_mul_div,←sum_div,H.sums]
    field_simp [Wn] <;> ring
  · simp_rw [sortedAtomD,div_mul_eq_mul_div,←sum_div,H.squares]
    field_simp [Wn] <;> ring
  · simp_rw [sortedAtomC,div_mul_eq_mul_div,←sum_div,H.crosses]
    field_simp [Wn] <;> ring
theorem unique_count_type_masses {L:ℕ}(hL:0 < L)(q:Law (Ground 3 L))(hq:IsPI q (fun _=>1/3))
    {counts:Fin 4→Fin 3→ℕ}{w:Fin 4→ℝ}{W:ℝ}
    (H:RawMassCert L counts w W)(hdet:(featureMatrix counts).det≠0)
    (support:∀S:Bundle (Ground 3 L),0 < q S→∃v,sortedBlockCounts S=sortedAtom counts v):
    ∀v,countTypeMass q (sortedAtom counts v)=w v/W:=by
  have M:=countTypeMass_moments hL q hq (sortedAtom counts) (sortedAtom_injective counts hdet) support
  have A:=sortedAtom_vecMul (L:=L) counts _ M.1 M.2.1 M.2.2.1 M.2.2.2
  have B:=normalizedWeights_vecMul H
  have E:Matrix.vecMul (fun v=>countTypeMass q (sortedAtom counts v)) (featureMatrix counts)=Matrix.vecMul (fun v=>w v/W) (featureMatrix counts):=A.trans B.symm
  have U:IsUnit (featureMatrix counts):=(Matrix.isUnit_iff_isUnit_det (featureMatrix counts)).mpr (isUnit_iff_ne_zero.mpr hdet)
  have V:=Matrix.vecMul_injective_of_isUnit U E
  intro v
  exact congrFun V v
theorem other_count_type_mass_zero {L n:ℕ}(q:Law (Ground 3 L))(hq:IsPI q (fun _=>1/3))
    (vs:Fin n→Triple)
    (support:∀S:Bundle (Ground 3 L),0 < q S→∃v,sortedBlockCounts S=vs v)
    (x:Triple)(out:∀v,x≠vs v):countTypeMass q x=0:=by
  unfold countTypeMass
  apply sum_eq_zero
  intro S _
  split_ifs with X
  · by_contra N
    obtain ⟨v,V⟩:=support S (lt_of_le_of_ne (hq.nonneg S) (Ne.symm N))
    exact out v (X.symm.trans V)
  · rfl
#print axioms unique_count_type_masses
#print axioms other_count_type_mass_zero
structure CountLawResult {L:ℕ}(q:Law (Ground 3 L))(counts:Fin 4→Fin 3→ℕ)(w:Fin 4→ℝ)(W:ℝ):Prop where
  supported : ∀S:Bundle (Ground 3 L),0 < q S→∃v,sortedBlockCounts S=sortedAtom counts v
  mass_eq : ∀v,countTypeMass q (sortedAtom counts v)=w v/W
  other_zero : ∀x:Triple,(∀v,x≠sortedAtom counts v)→countTypeMass q x=0

theorem count_law_from_support {L:ℕ}(hL:0 < L)(q:Law (Ground 3 L))(hq:IsPI q (fun _=>1/3))
    {counts:Fin 4→Fin 3→ℕ}{w:Fin 4→ℝ}{W:ℝ}
    (H:RawMassCert L counts w W)(hdet:(featureMatrix counts).det≠0)
    (support:∀S:Bundle (Ground 3 L),0 < q S→∃v,sortedBlockCounts S=sortedAtom counts v):
    CountLawResult q counts w W:=
  ⟨support,unique_count_type_masses hL q hq H hdet support,
    fun x hx=>other_count_type_mass_zero q hq (sortedAtom counts) support x hx⟩
#print axioms count_law_from_support
end
end MathProofs.CorrelationGapBlockGridReduction
