import MathProofs.CorrelationGapBlockMinimumThreeGlobalWitness0

import MathProofs.CorrelationGapBlockMinimumThreeGlobalWitness1

import MathProofs.CorrelationGapBlockMinimumThreeGlobalWitness2

import MathProofs.CorrelationGapBlockMinimumThreeGlobalWitness3

import MathProofs.CorrelationGapBlockMinimumThreeGlobalWitness4

import MathProofs.CorrelationGapBlockMinimumThreeGlobalWitness5

import MathProofs.CorrelationGapBlockMinimumThreeGlobalWitness6

import MathProofs.CorrelationGapBlockMinimumThreeGlobalWitness7

import MathProofs.CorrelationGapBlockMinimumThreeGlobalWitness8

namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global

open MathProofs.CorrelationGapBlock

open MathProofs.CorrelationGapFinite

open Finset hiding expect

noncomputable section

set_option maxHeartbeats 0

def profile (G:ℝ):ℝ:=
  if G≤(1/9:ℝ) then (9/2:ℝ)*G+(0:ℝ) else
  if G≤(1/8:ℝ) then (0:ℝ)*G+(1/2:ℝ) else
  if G≤(1/6:ℝ) then (4:ℝ)*G+(0:ℝ) else
  if G≤(4/15:ℝ) then (0:ℝ)*G+(2/3:ℝ) else
  if G≤(7/15:ℝ) then (5/3:ℝ)*G+(2/9:ℝ) else
  if G≤(202/177:ℝ) then (0:ℝ)*G+(1:ℝ) else
  if G≤(38/27:ℝ) then (-59/53:ℝ)*G+(361/159:ℝ) else
  if G≤(37/26:ℝ) then (-26/11:ℝ)*G+(133/33:ℝ) else (0:ℝ)*G+(2/3:ℝ)

theorem profile0 (G:ℝ)(lo:(0:ℝ)≤ G)(hi:G≤(1/9:ℝ)):profile G=(9/2:ℝ)*G+(0:ℝ):=by
  unfold profile
  split_ifs <;> linarith

theorem profile1 (G:ℝ)(lo:(1/9:ℝ)≤ G)(hi:G≤(1/8:ℝ)):profile G=(0:ℝ)*G+(1/2:ℝ):=by
  unfold profile
  split_ifs <;> linarith

theorem profile2 (G:ℝ)(lo:(1/8:ℝ)≤ G)(hi:G≤(1/6:ℝ)):profile G=(4:ℝ)*G+(0:ℝ):=by
  unfold profile
  split_ifs <;> linarith

theorem profile3 (G:ℝ)(lo:(1/6:ℝ)≤ G)(hi:G≤(4/15:ℝ)):profile G=(0:ℝ)*G+(2/3:ℝ):=by
  unfold profile
  split_ifs <;> linarith

theorem profile4 (G:ℝ)(lo:(4/15:ℝ)≤ G)(hi:G≤(7/15:ℝ)):profile G=(5/3:ℝ)*G+(2/9:ℝ):=by
  unfold profile
  split_ifs <;> linarith

theorem profile5 (G:ℝ)(lo:(7/15:ℝ)≤ G)(hi:G≤(202/177:ℝ)):profile G=(0:ℝ)*G+(1:ℝ):=by
  unfold profile
  split_ifs <;> linarith

theorem profile6 (G:ℝ)(lo:(202/177:ℝ)≤ G)(hi:G≤(38/27:ℝ)):profile G=(-59/53:ℝ)*G+(361/159:ℝ):=by
  unfold profile
  split_ifs <;> linarith

theorem profile7 (G:ℝ)(lo:(38/27:ℝ)≤ G)(hi:G≤(37/26:ℝ)):profile G=(-26/11:ℝ)*G+(133/33:ℝ):=by
  unfold profile
  split_ifs <;> linarith

theorem profile8 (G:ℝ)(lo:(37/26:ℝ)≤ G)(hi:G≤(32/21:ℝ)):profile G=(0:ℝ)*G+(2/3:ℝ):=by
  unfold profile
  split_ifs <;> linarith

theorem raw_gap (q:Law (Ground 3 3))(hq:IsPI q (fun _=>1/3)):
    (∑x,gridProb q x*gridProd x)-1/3=27*(expect q coverage-sharpMinValue 3):=by
  rw [gridProd_gap (by decide) q hq]
  norm_num [sharpMinValue,Minimum3.z,exactGridValue,Minimum4.z,Minimum5.z]
  ring

theorem gap_domain (q:Law (Ground 3 3))(hq:IsPI q (fun _=>1/3)):
    0≤ 27*(expect q coverage-sharpMinValue 3)∧27*(expect q coverage-sharpMinValue 3)≤ 32/21:=by
  have L:sharpMinValue 3≤expect q coverage:=(all_sizes_minimum 3 (by decide)).1 q hq
  have U:=max_product (gridProb q) (gridProb_nonneg q hq) (gridProb_has_moments (by decide) q hq)
  have R:=raw_gap q hq
  constructor <;> linarith only [L,U,R]

theorem intervals (G:ℝ)(lo:0≤ G)(hi:G≤ 32/21):
    ((0:ℝ)≤ G∧G≤(1/9:ℝ))∨
    ((1/9:ℝ)≤ G∧G≤(1/8:ℝ))∨
    ((1/8:ℝ)≤ G∧G≤(1/6:ℝ))∨
    ((1/6:ℝ)≤ G∧G≤(4/15:ℝ))∨
    ((4/15:ℝ)≤ G∧G≤(7/15:ℝ))∨
    ((7/15:ℝ)≤ G∧G≤(202/177:ℝ))∨
    ((202/177:ℝ)≤ G∧G≤(38/27:ℝ))∨
    ((38/27:ℝ)≤ G∧G≤(37/26:ℝ))∨
    ((37/26:ℝ)≤ G∧G≤(32/21:ℝ)):=by

  by_cases H0:G≤(1/9:ℝ)

  · exact Or.inl ⟨by linarith,H0⟩

  · apply Or.inr

    by_cases H1:G≤(1/8:ℝ)

    · exact Or.inl ⟨by linarith,H1⟩

    · apply Or.inr

      by_cases H2:G≤(1/6:ℝ)

      · exact Or.inl ⟨by linarith,H2⟩

      · apply Or.inr

        by_cases H3:G≤(4/15:ℝ)

        · exact Or.inl ⟨by linarith,H3⟩

        · apply Or.inr

          by_cases H4:G≤(7/15:ℝ)

          · exact Or.inl ⟨by linarith,H4⟩

          · apply Or.inr

            by_cases H5:G≤(202/177:ℝ)

            · exact Or.inl ⟨by linarith,H5⟩

            · apply Or.inr

              by_cases H6:G≤(38/27:ℝ)

              · exact Or.inl ⟨by linarith,H6⟩

              · apply Or.inr

                by_cases H7:G≤(37/26:ℝ)

                · exact Or.inl ⟨by linarith,H7⟩

                · apply Or.inr

                  exact ⟨by linarith,hi⟩

theorem all_laws_upper (q:Law (Ground 3 3))(hq:IsPI q (fun _=>1/3)):
    ∃r:Law (Ground 3 3),IsPI r (fun _=>1/3)∧expect r coverage=sharpMinValue 3∧
      tvDistance (gridProb q) (gridProb r)≤profile (27*(expect q coverage-sharpMinValue 3)):=by
  let G:=27*(expect q coverage-sharpMinValue 3)
  have H:=gap_domain q hq
  have R:=raw_gap q hq
  change (∑x,gridProb q x*gridProd x)-1/3=G at R
  rcases intervals G H.1 H.2 with J|J|J|J|J|J|J|J|J

  · obtain ⟨t,t0,t1,T⟩:=S0.bound (gridProb q) (gridProb_nonneg q hq) (gridProb_has_moments (by decide) q hq) (by linarith only [J.1,R]) (by linarith only [J.2,R])
    obtain ⟨r,rp,rmin,E⟩:=FiniteMinimum3.all_laws_realized t t0 t1
    refine ⟨r,rp,rmin,?_⟩
    rw [E,show 27*(expect q coverage-sharpMinValue 3)=G from rfl,profile0 G J.1 J.2]
    rw [R] at T
    exact T

  · obtain ⟨t,t0,t1,T⟩:=S1.bound (gridProb q) (gridProb_nonneg q hq) (gridProb_has_moments (by decide) q hq) (by linarith only [J.1,R]) (by linarith only [J.2,R])
    obtain ⟨r,rp,rmin,E⟩:=FiniteMinimum3.all_laws_realized t t0 t1
    refine ⟨r,rp,rmin,?_⟩
    rw [E,show 27*(expect q coverage-sharpMinValue 3)=G from rfl,profile1 G J.1 J.2]
    rw [R] at T
    exact T

  · obtain ⟨t,t0,t1,T⟩:=S2.bound (gridProb q) (gridProb_nonneg q hq) (gridProb_has_moments (by decide) q hq) (by linarith only [J.1,R]) (by linarith only [J.2,R])
    obtain ⟨r,rp,rmin,E⟩:=FiniteMinimum3.all_laws_realized t t0 t1
    refine ⟨r,rp,rmin,?_⟩
    rw [E,show 27*(expect q coverage-sharpMinValue 3)=G from rfl,profile2 G J.1 J.2]
    rw [R] at T
    exact T

  · obtain ⟨t,t0,t1,T⟩:=S3.bound (gridProb q) (gridProb_nonneg q hq) (gridProb_has_moments (by decide) q hq) (by linarith only [J.1,R]) (by linarith only [J.2,R])
    obtain ⟨r,rp,rmin,E⟩:=FiniteMinimum3.all_laws_realized t t0 t1
    refine ⟨r,rp,rmin,?_⟩
    rw [E,show 27*(expect q coverage-sharpMinValue 3)=G from rfl,profile3 G J.1 J.2]
    rw [R] at T
    exact T

  · obtain ⟨t,t0,t1,T⟩:=S4.bound (gridProb q) (gridProb_nonneg q hq) (gridProb_has_moments (by decide) q hq) (by linarith only [J.1,R]) (by linarith only [J.2,R])
    obtain ⟨r,rp,rmin,E⟩:=FiniteMinimum3.all_laws_realized t t0 t1
    refine ⟨r,rp,rmin,?_⟩
    rw [E,show 27*(expect q coverage-sharpMinValue 3)=G from rfl,profile4 G J.1 J.2]
    rw [R] at T
    exact T

  · obtain ⟨t,t0,t1,T⟩:=S5.bound (gridProb q) (gridProb_nonneg q hq) (gridProb_has_moments (by decide) q hq) (by linarith only [J.1,R]) (by linarith only [J.2,R])
    obtain ⟨r,rp,rmin,E⟩:=FiniteMinimum3.all_laws_realized t t0 t1
    refine ⟨r,rp,rmin,?_⟩
    rw [E,show 27*(expect q coverage-sharpMinValue 3)=G from rfl,profile5 G J.1 J.2]
    rw [R] at T
    exact T

  · obtain ⟨t,t0,t1,T⟩:=S6.bound (gridProb q) (gridProb_nonneg q hq) (gridProb_has_moments (by decide) q hq) (by linarith only [J.1,R]) (by linarith only [J.2,R])
    obtain ⟨r,rp,rmin,E⟩:=FiniteMinimum3.all_laws_realized t t0 t1
    refine ⟨r,rp,rmin,?_⟩
    rw [E,show 27*(expect q coverage-sharpMinValue 3)=G from rfl,profile6 G J.1 J.2]
    rw [R] at T
    exact T

  · obtain ⟨t,t0,t1,T⟩:=S7.bound (gridProb q) (gridProb_nonneg q hq) (gridProb_has_moments (by decide) q hq) (by linarith only [J.1,R]) (by linarith only [J.2,R])
    obtain ⟨r,rp,rmin,E⟩:=FiniteMinimum3.all_laws_realized t t0 t1
    refine ⟨r,rp,rmin,?_⟩
    rw [E,show 27*(expect q coverage-sharpMinValue 3)=G from rfl,profile7 G J.1 J.2]
    rw [R] at T
    exact T

  · obtain ⟨t,t0,t1,T⟩:=S8.bound (gridProb q) (gridProb_nonneg q hq) (gridProb_has_moments (by decide) q hq) (by linarith only [J.1,R]) (by linarith only [J.2,R])
    obtain ⟨r,rp,rmin,E⟩:=FiniteMinimum3.all_laws_realized t t0 t1
    refine ⟨r,rp,rmin,?_⟩
    rw [E,show 27*(expect q coverage-sharpMinValue 3)=G from rfl,profile8 G J.1 J.2]
    rw [R] at T
    exact T

theorem all_gaps_realized (G:ℝ)(lo:0≤ G)(hi:G≤ 32/21):
    ∃q:Law (Ground 3 3),IsPI q (fun _=>1/3)∧27*(expect q coverage-sharpMinValue 3)=G∧
      (∀r:Law (Ground 3 3),IsPI r (fun _=>1/3)→expect r coverage=sharpMinValue 3→profile G≤tvDistance (gridProb q) (gridProb r))∧
      ∃r:Law (Ground 3 3),IsPI r (fun _=>1/3)∧expect r coverage=sharpMinValue 3∧tvDistance (gridProb q) (gridProb r)=profile G:=by
  rcases intervals G lo hi with J|J|J|J|J|J|J|J|J

  · let t:ℝ:=(G-(0:ℝ))/(1/9:ℝ)
    have t0:0≤ t:=div_nonneg (sub_nonneg.mpr J.1) (by norm_num)
    have t1:t≤ 1:=(div_le_one (by norm_num:0<(1/9:ℝ))).mpr (by linarith only [J.2])
    have E:(1-t)*(1/3:ℝ)+t*(4/9:ℝ)=G+1/3:=by dsimp [t];ring
    obtain ⟨q,hq,Q,LOW,s,s0,s1,EX⟩:=S0.exact_segment t t0 t1
    have R:=raw_gap q hq
    rw [Q,E] at R
    refine ⟨q,hq,by linarith only [R],?_,?_⟩
    · intro z hz zmin
      obtain ⟨u,u0,u1,Uz⟩:=(FiniteMinimum3.rigidity z hz).mp zmin
      rw [Uz,profile0 G J.1 J.2]
      have H:=LOW u u0 u1
      rw [E] at H
      linarith only [H]
    · obtain ⟨z,hz,zmin,Ez⟩:=FiniteMinimum3.all_laws_realized s s0 s1
      refine ⟨z,hz,zmin,?_⟩
      rw [Ez,EX,E,profile0 G J.1 J.2]
      ring

  · let t:ℝ:=(G-(1/9:ℝ))/(1/72:ℝ)
    have t0:0≤ t:=div_nonneg (sub_nonneg.mpr J.1) (by norm_num)
    have t1:t≤ 1:=(div_le_one (by norm_num:0<(1/72:ℝ))).mpr (by linarith only [J.2])
    have E:(1-t)*(4/9:ℝ)+t*(11/24:ℝ)=G+1/3:=by dsimp [t];ring
    obtain ⟨q,hq,Q,LOW,s,s0,s1,EX⟩:=S1.exact_segment t t0 t1
    have R:=raw_gap q hq
    rw [Q,E] at R
    refine ⟨q,hq,by linarith only [R],?_,?_⟩
    · intro z hz zmin
      obtain ⟨u,u0,u1,Uz⟩:=(FiniteMinimum3.rigidity z hz).mp zmin
      rw [Uz,profile1 G J.1 J.2]
      have H:=LOW u u0 u1
      rw [E] at H
      linarith only [H]
    · obtain ⟨z,hz,zmin,Ez⟩:=FiniteMinimum3.all_laws_realized s s0 s1
      refine ⟨z,hz,zmin,?_⟩
      rw [Ez,EX,E,profile1 G J.1 J.2]
      ring

  · let t:ℝ:=(G-(1/8:ℝ))/(1/24:ℝ)
    have t0:0≤ t:=div_nonneg (sub_nonneg.mpr J.1) (by norm_num)
    have t1:t≤ 1:=(div_le_one (by norm_num:0<(1/24:ℝ))).mpr (by linarith only [J.2])
    have E:(1-t)*(11/24:ℝ)+t*(1/2:ℝ)=G+1/3:=by dsimp [t];ring
    obtain ⟨q,hq,Q,LOW,s,s0,s1,EX⟩:=S2.exact_segment t t0 t1
    have R:=raw_gap q hq
    rw [Q,E] at R
    refine ⟨q,hq,by linarith only [R],?_,?_⟩
    · intro z hz zmin
      obtain ⟨u,u0,u1,Uz⟩:=(FiniteMinimum3.rigidity z hz).mp zmin
      rw [Uz,profile2 G J.1 J.2]
      have H:=LOW u u0 u1
      rw [E] at H
      linarith only [H]
    · obtain ⟨z,hz,zmin,Ez⟩:=FiniteMinimum3.all_laws_realized s s0 s1
      refine ⟨z,hz,zmin,?_⟩
      rw [Ez,EX,E,profile2 G J.1 J.2]
      ring

  · let t:ℝ:=(G-(1/6:ℝ))/(1/10:ℝ)
    have t0:0≤ t:=div_nonneg (sub_nonneg.mpr J.1) (by norm_num)
    have t1:t≤ 1:=(div_le_one (by norm_num:0<(1/10:ℝ))).mpr (by linarith only [J.2])
    have E:(1-t)*(1/2:ℝ)+t*(3/5:ℝ)=G+1/3:=by dsimp [t];ring
    obtain ⟨q,hq,Q,LOW,s,s0,s1,EX⟩:=S3.exact_segment t t0 t1
    have R:=raw_gap q hq
    rw [Q,E] at R
    refine ⟨q,hq,by linarith only [R],?_,?_⟩
    · intro z hz zmin
      obtain ⟨u,u0,u1,Uz⟩:=(FiniteMinimum3.rigidity z hz).mp zmin
      rw [Uz,profile3 G J.1 J.2]
      have H:=LOW u u0 u1
      rw [E] at H
      linarith only [H]
    · obtain ⟨z,hz,zmin,Ez⟩:=FiniteMinimum3.all_laws_realized s s0 s1
      refine ⟨z,hz,zmin,?_⟩
      rw [Ez,EX,E,profile3 G J.1 J.2]
      ring

  · let t:ℝ:=(G-(4/15:ℝ))/(1/5:ℝ)
    have t0:0≤ t:=div_nonneg (sub_nonneg.mpr J.1) (by norm_num)
    have t1:t≤ 1:=(div_le_one (by norm_num:0<(1/5:ℝ))).mpr (by linarith only [J.2])
    have E:(1-t)*(3/5:ℝ)+t*(4/5:ℝ)=G+1/3:=by dsimp [t];ring
    obtain ⟨q,hq,Q,LOW,s,s0,s1,EX⟩:=S4.exact_segment t t0 t1
    have R:=raw_gap q hq
    rw [Q,E] at R
    refine ⟨q,hq,by linarith only [R],?_,?_⟩
    · intro z hz zmin
      obtain ⟨u,u0,u1,Uz⟩:=(FiniteMinimum3.rigidity z hz).mp zmin
      rw [Uz,profile4 G J.1 J.2]
      have H:=LOW u u0 u1
      rw [E] at H
      linarith only [H]
    · obtain ⟨z,hz,zmin,Ez⟩:=FiniteMinimum3.all_laws_realized s s0 s1
      refine ⟨z,hz,zmin,?_⟩
      rw [Ez,EX,E,profile4 G J.1 J.2]
      ring

  · let t:ℝ:=(G-(7/15:ℝ))/(199/295:ℝ)
    have t0:0≤ t:=div_nonneg (sub_nonneg.mpr J.1) (by norm_num)
    have t1:t≤ 1:=(div_le_one (by norm_num:0<(199/295:ℝ))).mpr (by linarith only [J.2])
    have E:(1-t)*(4/5:ℝ)+t*(87/59:ℝ)=G+1/3:=by dsimp [t];ring
    obtain ⟨q,hq,Q,LOW,s,s0,s1,EX⟩:=S5.exact_segment t t0 t1
    have R:=raw_gap q hq
    rw [Q,E] at R
    refine ⟨q,hq,by linarith only [R],?_,?_⟩
    · intro z hz zmin
      obtain ⟨u,u0,u1,Uz⟩:=(FiniteMinimum3.rigidity z hz).mp zmin
      rw [Uz,profile5 G J.1 J.2]
      have H:=LOW u u0 u1
      rw [E] at H
      linarith only [H]
    · obtain ⟨z,hz,zmin,Ez⟩:=FiniteMinimum3.all_laws_realized s s0 s1
      refine ⟨z,hz,zmin,?_⟩
      rw [Ez,EX,E,profile5 G J.1 J.2]
      ring

  · let t:ℝ:=(G-(202/177:ℝ))/(424/1593:ℝ)
    have t0:0≤ t:=div_nonneg (sub_nonneg.mpr J.1) (by norm_num)
    have t1:t≤ 1:=(div_le_one (by norm_num:0<(424/1593:ℝ))).mpr (by linarith only [J.2])
    have E:(1-t)*(87/59:ℝ)+t*(47/27:ℝ)=G+1/3:=by dsimp [t];ring
    obtain ⟨q,hq,Q,LOW,s,s0,s1,EX⟩:=S6.exact_segment t t0 t1
    have R:=raw_gap q hq
    rw [Q,E] at R
    refine ⟨q,hq,by linarith only [R],?_,?_⟩
    · intro z hz zmin
      obtain ⟨u,u0,u1,Uz⟩:=(FiniteMinimum3.rigidity z hz).mp zmin
      rw [Uz,profile6 G J.1 J.2]
      have H:=LOW u u0 u1
      rw [E] at H
      linarith only [H]
    · obtain ⟨z,hz,zmin,Ez⟩:=FiniteMinimum3.all_laws_realized s s0 s1
      refine ⟨z,hz,zmin,?_⟩
      rw [Ez,EX,E,profile6 G J.1 J.2]
      ring

  · let t:ℝ:=(G-(38/27:ℝ))/(11/702:ℝ)
    have t0:0≤ t:=div_nonneg (sub_nonneg.mpr J.1) (by norm_num)
    have t1:t≤ 1:=(div_le_one (by norm_num:0<(11/702:ℝ))).mpr (by linarith only [J.2])
    have E:(1-t)*(47/27:ℝ)+t*(137/78:ℝ)=G+1/3:=by dsimp [t];ring
    obtain ⟨q,hq,Q,LOW,s,s0,s1,EX⟩:=S7.exact_segment t t0 t1
    have R:=raw_gap q hq
    rw [Q,E] at R
    refine ⟨q,hq,by linarith only [R],?_,?_⟩
    · intro z hz zmin
      obtain ⟨u,u0,u1,Uz⟩:=(FiniteMinimum3.rigidity z hz).mp zmin
      rw [Uz,profile7 G J.1 J.2]
      have H:=LOW u u0 u1
      rw [E] at H
      linarith only [H]
    · obtain ⟨z,hz,zmin,Ez⟩:=FiniteMinimum3.all_laws_realized s s0 s1
      refine ⟨z,hz,zmin,?_⟩
      rw [Ez,EX,E,profile7 G J.1 J.2]
      ring

  · let t:ℝ:=(G-(37/26:ℝ))/(55/546:ℝ)
    have t0:0≤ t:=div_nonneg (sub_nonneg.mpr J.1) (by norm_num)
    have t1:t≤ 1:=(div_le_one (by norm_num:0<(55/546:ℝ))).mpr (by linarith only [J.2])
    have E:(1-t)*(137/78:ℝ)+t*(13/7:ℝ)=G+1/3:=by dsimp [t];ring
    obtain ⟨q,hq,Q,LOW,s,s0,s1,EX⟩:=S8.exact_segment t t0 t1
    have R:=raw_gap q hq
    rw [Q,E] at R
    refine ⟨q,hq,by linarith only [R],?_,?_⟩
    · intro z hz zmin
      obtain ⟨u,u0,u1,Uz⟩:=(FiniteMinimum3.rigidity z hz).mp zmin
      rw [Uz,profile8 G J.1 J.2]
      have H:=LOW u u0 u1
      rw [E] at H
      linarith only [H]
    · obtain ⟨z,hz,zmin,Ez⟩:=FiniteMinimum3.all_laws_realized s s0 s1
      refine ⟨z,hz,zmin,?_⟩
      rw [Ez,EX,E,profile8 G J.1 J.2]
      ring

theorem profile_not_concave : (profile (1/9)+profile (5/36))/2-profile (1/8)=1/36:=by
  rw [profile0 _ (by norm_num) (by norm_num),profile2 _ (by norm_num) (by norm_num),profile1 _ (by norm_num) (by norm_num)]
  norm_num

theorem profile_terminal : profile (7/15)=1∧profile (32/21)=2/3:=by
  rw [profile5 _ (by norm_num) (by norm_num),profile8 _ (by norm_num) (by norm_num)]
  norm_num
#print axioms gap_domain
#print axioms all_laws_upper
#print axioms all_gaps_realized
#print axioms profile_not_concave
#print axioms profile_terminal
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global
