import MathProofs.OrderValueStrongAverage.CompactMassIndexed
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 1500000

def massExt6 : Fin 6→ℕ:=![8,2,2,2,2,16]
def massStride6 : Fin 6→ℕ:=![256,128,64,32,16,1]

theorem massIndex6 (k:Fin 6→ℕ): mixedIndex massExt6 k=k 0*256+k 1*128+k 2*64+k 3*32+k 4*16+k 5:=by
  unfold mixedIndex
  change (((((0*8+k 0)*2+k 1)*2+k 2)*2+k 3)*2+k 4)*16+k 5=_
  omega

theorem massGrid6_bdd (j:Fin 6)(t:ℕ)(ht:t<massExt6 j)(k:Fin 6→ℕ)(hk:k∈sliceGrid massExt6 j t):
    ∀ l,k l<massExt6 l:=by
  have H:=Fintype.mem_piFinset.mp hk
  intro l
  have h:=H l
  by_cases e:l<j
  · simp [e] at h;rw [h];fin_cases l <;> decide
  · by_cases ej:l=j
    · subst l;simp at h;rw [h];exact ht
    · simpa [e,ej] using h

theorem massIndex6_inj (j:Fin 6)(t:ℕ)(ht:t<massExt6 j):
    Set.InjOn (mixedIndex massExt6) (sliceGrid massExt6 j t):=by
  intro k hk l hl eq
  have A:=massGrid6_bdd j t ht k hk
  have B:=massGrid6_bdd j t ht l hl
  have A0:=A 0;have A1:=A 1;have A2:=A 2;have A3:=A 3;have A4:=A 4;have A5:=A 5
  have B0:=B 0;have B1:=B 1;have B2:=B 2;have B3:=B 3;have B4:=B 4;have B5:=B 5
  change k 0<8 at A0
  change k 1<2 at A1
  change k 2<2 at A2
  change k 3<2 at A3
  change k 4<2 at A4
  change k 5<16 at A5
  change l 0<8 at B0
  change l 1<2 at B1
  change l 2<2 at B2
  change l 3<2 at B3
  change l 4<2 at B4
  change l 5<16 at B5
  rw [massIndex6,massIndex6] at eq
  ext i
  fin_cases i
  · change k 0=l 0;omega
  · change k 1=l 1;omega
  · change k 2=l 2;omega
  · change k 3=l 3;omega
  · change k 4=l 4;omega
  · change k 5=l 5;omega

theorem massIndex6_image (j:Fin 6)(t:ℕ)(ht:t<massExt6 j):
    (sliceGrid massExt6 j t).image (mixedIndex massExt6)=Ico (t*massStride6 j) (t*massStride6 j+massStride6 j):=by
  ext a
  simp only [mem_image,mem_Ico]
  constructor
  · rintro ⟨k,hk,rfl⟩
    have H:=Fintype.mem_piFinset.mp hk
    have A0:=H 0;have A1:=H 1;have A2:=H 2;have A3:=H 3;have A4:=H 4;have A5:=H 5
    rw [massIndex6]
    fin_cases j
    · change t*256≤k 0*256+k 1*128+k 2*64+k 3*32+k 4*16+k 5 ∧ k 0*256+k 1*128+k 2*64+k 3*32+k 4*16+k 5<t*256+256
      change k 0∈({t}:Finset ℕ) at A0
      change k 1∈range 2 at A1
      change k 2∈range 2 at A2
      change k 3∈range 2 at A3
      change k 4∈range 2 at A4
      change k 5∈range 16 at A5
      simp only [mem_singleton,mem_range] at A0 A1 A2 A3 A4 A5
      omega
    · change t*128≤k 0*256+k 1*128+k 2*64+k 3*32+k 4*16+k 5 ∧ k 0*256+k 1*128+k 2*64+k 3*32+k 4*16+k 5<t*128+128
      change k 0∈({0}:Finset ℕ) at A0
      change k 1∈({t}:Finset ℕ) at A1
      change k 2∈range 2 at A2
      change k 3∈range 2 at A3
      change k 4∈range 2 at A4
      change k 5∈range 16 at A5
      simp only [mem_singleton,mem_range] at A0 A1 A2 A3 A4 A5
      omega
    · change t*64≤k 0*256+k 1*128+k 2*64+k 3*32+k 4*16+k 5 ∧ k 0*256+k 1*128+k 2*64+k 3*32+k 4*16+k 5<t*64+64
      change k 0∈({0}:Finset ℕ) at A0
      change k 1∈({0}:Finset ℕ) at A1
      change k 2∈({t}:Finset ℕ) at A2
      change k 3∈range 2 at A3
      change k 4∈range 2 at A4
      change k 5∈range 16 at A5
      simp only [mem_singleton,mem_range] at A0 A1 A2 A3 A4 A5
      omega
    · change t*32≤k 0*256+k 1*128+k 2*64+k 3*32+k 4*16+k 5 ∧ k 0*256+k 1*128+k 2*64+k 3*32+k 4*16+k 5<t*32+32
      change k 0∈({0}:Finset ℕ) at A0
      change k 1∈({0}:Finset ℕ) at A1
      change k 2∈({0}:Finset ℕ) at A2
      change k 3∈({t}:Finset ℕ) at A3
      change k 4∈range 2 at A4
      change k 5∈range 16 at A5
      simp only [mem_singleton,mem_range] at A0 A1 A2 A3 A4 A5
      omega
    · change t*16≤k 0*256+k 1*128+k 2*64+k 3*32+k 4*16+k 5 ∧ k 0*256+k 1*128+k 2*64+k 3*32+k 4*16+k 5<t*16+16
      change k 0∈({0}:Finset ℕ) at A0
      change k 1∈({0}:Finset ℕ) at A1
      change k 2∈({0}:Finset ℕ) at A2
      change k 3∈({0}:Finset ℕ) at A3
      change k 4∈({t}:Finset ℕ) at A4
      change k 5∈range 16 at A5
      simp only [mem_singleton,mem_range] at A0 A1 A2 A3 A4 A5
      omega
    · change t*1≤k 0*256+k 1*128+k 2*64+k 3*32+k 4*16+k 5 ∧ k 0*256+k 1*128+k 2*64+k 3*32+k 4*16+k 5<t*1+1
      change k 0∈({0}:Finset ℕ) at A0
      change k 1∈({0}:Finset ℕ) at A1
      change k 2∈({0}:Finset ℕ) at A2
      change k 3∈({0}:Finset ℕ) at A3
      change k 4∈({0}:Finset ℕ) at A4
      change k 5∈({t}:Finset ℕ) at A5
      simp only [mem_singleton,mem_range] at A0 A1 A2 A3 A4 A5
      omega
  · intro ha
    let k:Fin 6→ℕ:=![a/256,a/128%2,a/64%2,a/32%2,a/16%2,a%16]
    have K:mixedIndex massExt6 k=a:=by
      rw [massIndex6]
      change (a/256)*256+(a/128%2)*128+(a/64%2)*64+(a/32%2)*32+(a/16%2)*16+a%16=a
      omega
    refine ⟨k,?_,K⟩
    apply Fintype.mem_piFinset.mpr
    intro l
    fin_cases j
    · change t*256≤a ∧ a<t*256+256 at ha
      change t<8 at ht
      fin_cases l
      · change a/256∈({t}:Finset ℕ);simp only [mem_singleton,mem_range];omega
      · change a/128%2∈range 2;simp only [mem_singleton,mem_range];omega
      · change a/64%2∈range 2;simp only [mem_singleton,mem_range];omega
      · change a/32%2∈range 2;simp only [mem_singleton,mem_range];omega
      · change a/16%2∈range 2;simp only [mem_singleton,mem_range];omega
      · change a%16∈range 16;simp only [mem_singleton,mem_range];omega
    · change t*128≤a ∧ a<t*128+128 at ha
      change t<2 at ht
      fin_cases l
      · change a/256∈({0}:Finset ℕ);simp only [mem_singleton,mem_range];omega
      · change a/128%2∈({t}:Finset ℕ);simp only [mem_singleton,mem_range];omega
      · change a/64%2∈range 2;simp only [mem_singleton,mem_range];omega
      · change a/32%2∈range 2;simp only [mem_singleton,mem_range];omega
      · change a/16%2∈range 2;simp only [mem_singleton,mem_range];omega
      · change a%16∈range 16;simp only [mem_singleton,mem_range];omega
    · change t*64≤a ∧ a<t*64+64 at ha
      change t<2 at ht
      fin_cases l
      · change a/256∈({0}:Finset ℕ);simp only [mem_singleton,mem_range];omega
      · change a/128%2∈({0}:Finset ℕ);simp only [mem_singleton,mem_range];omega
      · change a/64%2∈({t}:Finset ℕ);simp only [mem_singleton,mem_range];omega
      · change a/32%2∈range 2;simp only [mem_singleton,mem_range];omega
      · change a/16%2∈range 2;simp only [mem_singleton,mem_range];omega
      · change a%16∈range 16;simp only [mem_singleton,mem_range];omega
    · change t*32≤a ∧ a<t*32+32 at ha
      change t<2 at ht
      fin_cases l
      · change a/256∈({0}:Finset ℕ);simp only [mem_singleton,mem_range];omega
      · change a/128%2∈({0}:Finset ℕ);simp only [mem_singleton,mem_range];omega
      · change a/64%2∈({0}:Finset ℕ);simp only [mem_singleton,mem_range];omega
      · change a/32%2∈({t}:Finset ℕ);simp only [mem_singleton,mem_range];omega
      · change a/16%2∈range 2;simp only [mem_singleton,mem_range];omega
      · change a%16∈range 16;simp only [mem_singleton,mem_range];omega
    · change t*16≤a ∧ a<t*16+16 at ha
      change t<2 at ht
      fin_cases l
      · change a/256∈({0}:Finset ℕ);simp only [mem_singleton,mem_range];omega
      · change a/128%2∈({0}:Finset ℕ);simp only [mem_singleton,mem_range];omega
      · change a/64%2∈({0}:Finset ℕ);simp only [mem_singleton,mem_range];omega
      · change a/32%2∈({0}:Finset ℕ);simp only [mem_singleton,mem_range];omega
      · change a/16%2∈({t}:Finset ℕ);simp only [mem_singleton,mem_range];omega
      · change a%16∈range 16;simp only [mem_singleton,mem_range];omega
    · change t*1≤a ∧ a<t*1+1 at ha
      change t<16 at ht
      fin_cases l
      · change a/256∈({0}:Finset ℕ);simp only [mem_singleton,mem_range];omega
      · change a/128%2∈({0}:Finset ℕ);simp only [mem_singleton,mem_range];omega
      · change a/64%2∈({0}:Finset ℕ);simp only [mem_singleton,mem_range];omega
      · change a/32%2∈({0}:Finset ℕ);simp only [mem_singleton,mem_range];omega
      · change a/16%2∈({0}:Finset ℕ);simp only [mem_singleton,mem_range];omega
      · change a%16∈({t}:Finset ℕ);simp only [mem_singleton,mem_range];omega

theorem sliceMass_six (entries:List ℚ)(j:Fin 6)(t:ℕ)(ht:t<massExt6 j)(tn:t≠0)
    (hlen:t*massStride6 j+massStride6 j≤entries.length):
    sliceMass massExt6 entries j t=((entries.drop (t*massStride6 j)).take (massStride6 j)).sum:=by
  apply sliceMass_indexed massExt6 entries j t _ _ (by decide) ht tn (massIndex6_image j t ht) (Finset.card_image_iff.mpr (massIndex6_inj j t ht)) hlen

#print axioms massIndex6_inj
#print axioms massIndex6_image
#print axioms sliceMass_six
end
end StrongAverage
end HeterogeneousSure
end OrderValue
