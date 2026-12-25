import MathProofs.OrderValueStrongAverage.CompactX
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section

theorem mixedChoice_mono_last {n:ℕ}(ext:Fin n→ℕ)(thresholds:List ℕ)(last:Fin n)
    (k:Fin n→ℕ)(a:ℕ)(ha:a≤k last)
    (h:mixedChoice ext thresholds last (Function.update k last a)=true):
    mixedChoice ext thresholds last k=true:=by
  simp only [mixedChoice,Function.update_self,Function.update_idem,decide_eq_true_eq] at h ⊢
  exact h.trans ha

theorem outside_choice_prefix {n:ℕ}(sizes ext rangeExt:Fin n→ℕ)(thresholds:List ℕ)(last:Fin n)
    (outer:∀ p∈compactGrid (Function.update (fun j=>sizes j+1) last 1),
      (∃ l:Fin n,l≠last ∧ ext l≤p l)→mixedChoice rangeExt thresholds last p=true)
    (tail:∀ p∈compactGrid (Function.update (fun j=>sizes j+1) last 1),
      mixedChoice rangeExt thresholds last (Function.update p last (ext last))=true):
    ∀ k∈fastGrid sizes,k∉compactGrid ext→mixedChoice rangeExt thresholds last k=true:=by
  intro k hk hn
  let p:=Function.update k last 0
  have hp:p∈compactGrid (Function.update (fun j=>sizes j+1) last 1):=by
    apply (mem_compactGrid _ _).mpr
    intro l
    by_cases h:l=last
    · subst l;simp [p]
    · have hK: k l≤sizes l:=(mem_fastGrid sizes k).mp hk l
      simpa [p,Function.update_of_ne h] using Nat.lt_succ_of_le hK
  have H:∃ l:Fin n,ext l≤k l:=by
    by_contra! h
    exact hn ((mem_compactGrid ext k).mpr h)
  obtain ⟨l,hl⟩:=H
  by_cases e:l=last
  · subst l
    apply mixedChoice_mono_last rangeExt thresholds last k (ext last) hl
    simpa [p,Function.update_idem] using tail p hp
  · apply mixedChoice_mono_last rangeExt thresholds last k 0 (Nat.zero_le _)
    apply outer p hp
    exact ⟨l,e,by simpa [p,Function.update_of_ne e] using hl⟩

#print axioms outside_choice_prefix
end
end StrongAverage
end HeterogeneousSure
end OrderValue
