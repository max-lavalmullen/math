import MathProofs.OrderValueEnvelopeBasics

namespace OrderValue
open scoped BigOperators
open Finset
noncomputable section

def envelopeLaw (ρ s k t v w : ℝ)
    (_hs : 0≤s) (hsρ : s≤ρ) (hρ : ρ≤1) (hk : 0≤k) (hks : k≤s)
    (ht : 0≤t) (hv : 0≤v) (hw : 0≤w) : Law 4 where
  p := ![1-ρ,ρ-s,s-k,k]
  x := ![0,t,v,w]
  pp := by intro i; fin_cases i <;> simp <;> linarith
  xp := by intro i; fin_cases i <;> simp [ht,hv,hw]
  mass := by simp [Fin.sum_univ_succ]

lemma envelope_caps_mean (ρ s k t u v w : ℝ)
    (hs : 0≤s) (hsρ : s≤ρ) (hρ : ρ≤1) (hk : 0≤k) (hks : k≤s)
    (ht : 0≤t) (htu : t≤u) (huv : u≤v) (huw : u≤w) :
    let X := envelopeLaw ρ s k t v w hs hsρ hρ hk hks ht
        (ht.trans (htu.trans huv)) (ht.trans (htu.trans huw))
    cap X t=ρ*t ∧ cap X u=ρ*t+s*(u-t) ∧
      mu X=ρ*t+s*(u-t)+(s-k)*(v-u)+k*(w-u) := by
  intro X
  have hu := ht.trans htu
  have htv := htu.trans huv
  have htw := htu.trans huw
  rw [cap_eq_min,cap_eq_min]
  simp [X,envelopeLaw,mu,Fin.sum_univ_succ,min_eq_left ht,min_eq_left hu,
    min_eq_left htu,min_eq_right htv,min_eq_right htw,min_eq_right huv,min_eq_right huw]
  exact ⟨by ring,by ring,by ring⟩

lemma envelope_stop_tent (ρ s k t v w l h : ℝ)
    (hs : 0≤s) (hsρ : s≤ρ) (hρ : ρ≤1) (hk : 0≤k) (hks : k≤s)
    (ht : 0≤t) (hv : 0≤v) (hw : 0≤w) (htl : t≤l) (hlh : l≤h) :
    let X := envelopeLaw ρ s k t v w hs hsρ hρ hk hks ht hv hw
    let m := (l+h)/2
    stop X m=(1-s)*m+(s-k)*max v m+k*max w m ∧
    tentMean X l h=(s-k)*tent v l h+k*tent w l h := by
  intro X m
  have hm : l≤m := by dsimp [m]; linarith
  have h0 := ht.trans (htl.trans hm)
  have htM := htl.trans hm
  rw [tentMean_eq]
  constructor
  · simp [X, stop, envelopeLaw,Fin.sum_univ_succ,max_eq_right h0,max_eq_right htM]
    ring
  · have t0 := tent_zero_left 0 l h (ht.trans htl) hlh
    have tt := tent_zero_left t l h htl hlh
    simp [X,envelopeLaw,Fin.sum_univ_succ,t0,tt]

lemma tent_at_mid (l h : ℝ) (hlh : l≤h) : tent ((l+h)/2) l h=h-l := by
  unfold tent
  rw [max_eq_left (by linarith : l≤(l+h)/2),max_eq_right (by linarith : (l+h)/2≤h),
    max_self]
  ring

lemma tent_above (l h w : ℝ) (hlh : l≤h) (hhw : h≤w) : tent w l h=0 := by
  unfold tent
  rw [max_eq_left (hlh.trans hhw),max_eq_left hhw,
    max_eq_left (by linarith only [hlh,hhw] : (l+h)/2≤w)]
  ring

/-- If the available upper-tail mean fits below the midpoint, the two-cutoff
    envelope's tent upper bound and stop lower bound are attained simultaneously. -/
theorem envelope_attained_low (ρ s t u l h E : ℝ)
    (hs : 0≤s) (hsρ : s≤ρ) (hρ : ρ≤1) (ht : 0≤t) (htu : t≤u)
    (hul : u≤l) (hlh : l≤h) (hE : 0≤E)
    (hm : 0<(l+h)/2-u) (hsmall : E≤s*((l+h)/2-u)) :
    ∃ X : Law 4, cap X t=ρ*t ∧ cap X u=ρ*t+s*(u-t) ∧
      mu X=ρ*t+s*(u-t)+E ∧
      stop X ((l+h)/2)=(l+h)/2 ∧
      tentMean X l h=(h-l)*(E/((l+h)/2-u)) := by
  let m := (l+h)/2
  let k := E/(m-u)
  have hmu : u≤m := sub_nonneg.mp hm.le
  have hk : 0≤k := div_nonneg hE hm.le
  have hks : k≤s := (div_le_iff₀ hm).mpr hsmall
  have hu := ht.trans htu
  let X := envelopeLaw ρ s k t u m hs hsρ hρ hk hks ht hu (hu.trans hmu)
  rcases envelope_caps_mean ρ s k t u u m hs hsρ hρ hk hks ht htu le_rfl hmu
    with ⟨A,B,C⟩
  rcases envelope_stop_tent ρ s k t u m l h hs hsρ hρ hk hks ht hu
    (hu.trans hmu) (htu.trans hul) hlh with ⟨D,F⟩
  have kE : k*(m-u)=E := div_mul_cancel₀ _ hm.ne'
  refine ⟨X,A,B,?_,?_,?_⟩
  · change mu X=_
    calc
      _ = ρ*t+s*(u-t)+(s-k)*(u-u)+k*(m-u) := C
      _ = _ := by rw [kE]; ring
  · change stop X m=m
    calc
      _ = (1-s)*m+(s-k)*max u m+k*max m m := D
      _ = _ := by rw [max_eq_right hmu,max_self]; ring
  · change tentMean X l h=(h-l)*k
    calc
      _ = (s-k)*tent u l h+k*tent m l h := F
      _ = _ := by rw [tent_zero_left u l h hul hlh,tent_at_mid l h hlh]; ring

/-- Above-midpoint excess is allocated to a final atom. Its mass can be
    arbitrarily small while preserving the two caps, the mean and midpoint stop. -/
theorem envelope_approached_high (ρ s t u l h E ε : ℝ)
    (hs : 0<s) (hsρ : s≤ρ) (hρ : ρ≤1) (ht : 0≤t) (htu : t≤u)
    (hul : u≤l) (hlh : l≤h) (hhigh : s*((l+h)/2-u)<E)
    (hε : 0<ε) :
    ∃ X : Law 4, cap X t=ρ*t ∧ cap X u=ρ*t+s*(u-t) ∧
      mu X=ρ*t+s*(u-t)+E ∧
      stop X ((l+h)/2)=(l+h)/2+(E-s*((l+h)/2-u)) ∧
      (h-l)*s-ε<tentMean X l h := by
  let m := (l+h)/2
  let slack := E-s*(m-u)
  have sv : 0<slack := sub_pos.mpr hhigh
  have mU : u≤m := by dsimp [m]; linarith
  have width : 0≤h-l := sub_nonneg.mpr hlh
  have gap : 0≤h-m := by dsimp [m]; linarith
  let k := min (s/2) (min (slack/(1+h-m)) (ε/(1+2*(h-l))))
  have k0 : 0<k := by
    apply lt_min (by linarith only [hs])
    exact lt_min (div_pos sv (by linarith only [gap])) (div_pos hε (by linarith only [width]))
  have ks : k≤s := (min_le_left _ _).trans (by linarith only [hs])
  have kg : k*(1+h-m)≤slack := by
    exact (le_div_iff₀ (by linarith only [gap])).mp ((min_le_right _ _).trans (min_le_left _ _))
  have ke : k*(1+2*(h-l))≤ε := by
    exact (le_div_iff₀ (by linarith only [width])).mp ((min_le_right _ _).trans (min_le_right _ _))
  let w := m+slack/k
  have hhw : h≤w := by
    dsimp [w]
    have X : h-m≤slack/k := by
      apply (le_div_iff₀ k0).mpr
      nlinarith only [kg,k0]
    linarith only [X]
  have hmw : m≤w := by dsimp [w]; exact le_add_of_nonneg_right (div_nonneg sv.le k0.le)
  have hu := ht.trans htu
  have hM := hu.trans mU
  let X := envelopeLaw ρ s k t m w hs.le hsρ hρ k0.le ks ht hM (hM.trans hmw)
  rcases envelope_caps_mean ρ s k t u m w hs.le hsρ hρ k0.le ks ht htu mU (mU.trans hmw)
    with ⟨A,B,C⟩
  rcases envelope_stop_tent ρ s k t m w l h hs.le hsρ hρ k0.le ks ht hM (hM.trans hmw)
    (htu.trans hul) hlh with ⟨D,F⟩
  have kW : k*(w-m)=slack := by
    dsimp [w]; rw [add_sub_cancel_left,mul_comm,div_mul_cancel₀ _ k0.ne']
  refine ⟨X,A,B,?_,?_,?_⟩
  · change mu X=_
    calc
      _ = ρ*t+s*(u-t)+(s-k)*(m-u)+k*(w-u) := C
      _ = _ := by dsimp [slack] at kW; nlinarith only [kW]
  · change stop X m=m+slack
    calc
      _ = (1-s)*m+(s-k)*max m m+k*max w m := D
      _ = _ := by rw [max_self,max_eq_left hmw]; nlinarith only [kW]
  · have D' : tentMean X l h=(s-k)*(h-l) := by
      calc
        _ = (s-k)*tent m l h+k*tent w l h := F
        _ = _ := by rw [tent_at_mid l h hlh,tent_above l h w hlh hhw,mul_zero,add_zero]
    rw [D']
    have Z := mul_nonneg k0.le width
    nlinarith only [ke,k0,Z]


/-- At zero excess all upper mass can be placed at the second cap. -/
theorem envelope_zero_excess (ρ s t u l h : ℝ)
    (hs : 0≤s) (hsρ : s≤ρ) (hρ : ρ≤1) (ht : 0≤t) (htu : t≤u)
    (hul : u≤l) (hlh : l≤h) :
    ∃ X : Law 4, cap X t=ρ*t ∧ cap X u=ρ*t+s*(u-t) ∧
      mu X=ρ*t+s*(u-t) ∧ stop X ((l+h)/2)=(l+h)/2 ∧ tentMean X l h=0 := by
  have hu := ht.trans htu
  have um : u≤(l+h)/2 := by linarith only [hul,hlh]
  let X := envelopeLaw ρ s 0 t u u hs hsρ hρ le_rfl hs ht hu hu
  rcases envelope_caps_mean ρ s 0 t u u u hs hsρ hρ le_rfl hs ht htu le_rfl le_rfl
    with ⟨A,B,C⟩
  rcases envelope_stop_tent ρ s 0 t u u l h hs hsρ hρ le_rfl hs ht hu hu
      (htu.trans hul) hlh with ⟨D,F⟩
  refine ⟨X,A,B,?_,?_,?_⟩
  · simpa using C
  · rw [D,max_eq_right um]; ring
  · rw [F,tent_zero_left u l h hul hlh]; ring

/-- With genuine capped differences, the stopping-value lower envelope and the
    tent upper envelope can be met simultaneously to arbitrary tent accuracy. -/
theorem envelope_simultaneous_supremum (ρ s t u l h E η : ℝ)
    (hs : 0≤s) (hsρ : s≤ρ) (hρ : ρ≤1) (ht : 0≤t) (htu : t≤u)
    (hul : u≤l) (hlh : l≤h) (hE : 0≤E) (hcompatible : s=0 → E=0) (hη : 0<η) :
    let m := (l+h)/2
    let δ := m-u
    let upper := (h-l)*(if δ=0 then s else min s (E/δ))
    ∃ X : Law 4, cap X t=ρ*t ∧ cap X u=ρ*t+s*(u-t) ∧
      mu X=ρ*t+s*(u-t)+E ∧
      stop X m=m+max 0 (E-s*δ) ∧ upper-η<tentMean X l h := by
  intro m δ upper
  have hm : 0≤δ := by dsimp [δ,m]; linarith only [hul,hlh]
  by_cases H : E≤s*δ
  · by_cases hδ : δ=0
    · have zE : E=0 := by simpa [hδ] using le_antisymm (by simpa [hδ] using H) hE
      have zw : h-l=0 := by
        dsimp [δ,m] at hδ
        linarith only [hδ,hul,hlh]
      rcases envelope_zero_excess ρ s t u l h hs hsρ hρ ht htu hul hlh with ⟨X,A,B,C,D,F⟩
      refine ⟨X,A,B,?_,?_,?_⟩
      · simpa [zE] using C
      · simpa [hδ,zE] using D
      · simpa [upper,zw,F] using hη
    · have hp : 0<δ := lt_of_le_of_ne hm (Ne.symm hδ)
      have HD : E/δ≤s := (div_le_iff₀ hp).mpr H
      rcases envelope_attained_low ρ s t u l h E hs hsρ hρ ht htu hul hlh hE hp H
        with ⟨X,A,B,C,D,F⟩
      refine ⟨X,A,B,C,?_,?_⟩
      · rw [max_eq_left (sub_nonpos.mpr H),add_zero]; exact D
      · change tentMean X l h=(h-l)*(E/δ) at F
        simp only [upper,if_neg hδ,min_eq_right HD,F]
        linarith only [hη]
  · have hhigh := lt_of_not_ge H
    have hs' : 0<s := lt_of_le_of_ne hs (by
      intro h
      have hE0 := hcompatible h.symm
      simp only [hE0, ← h, zero_mul, lt_irrefl] at hhigh)
    rcases envelope_approached_high ρ s t u l h E η hs' hsρ hρ ht htu hul hlh hhigh hη
      with ⟨X,A,B,C,D,F⟩
    refine ⟨X,A,B,C,?_,?_⟩
    · rw [max_eq_right (sub_nonneg.mpr hhigh.le)]; exact D
    · have eq : (if δ=0 then s else min s (E/δ))=s := by
        split_ifs with hh
        · rfl
        · rw [min_eq_left ((le_div_iff₀ (lt_of_le_of_ne hm (Ne.symm hh))).mpr hhigh.le)]
      simpa only [upper,eq] using F


lemma cutoff_zero_excess {n : ℕ} (X : Law n) (t u : ℝ)
    (ht : 0≤t) (htu : t≤u) (h0 : cutoffSlope X t u=0) :
    mu X-cap X u=0 := by
  have hu := ht.trans htu
  have A : mu X-cap X u=∑ i, X.p i*(X.x i-min (X.x i) u) := by
    rw [cap_eq_min,mu]
    simp only [mul_sub,Finset.sum_sub_distrib]
  have C : cap X u-cap X t=∑ i, X.p i*(min (X.x i) u-min (X.x i) t) := by
    rw [cap_eq_min,cap_eq_min]
    simp only [mul_sub,Finset.sum_sub_distrib]
  by_contra! H
  have hp : 0<mu X-cap X u :=
    lt_of_le_of_ne (sub_nonneg.mpr (cap_bounds X u hu).2.1) (Ne.symm H)
  rw [A] at hp
  rcases (Finset.sum_pos_iff_of_nonneg (fun i _ => mul_nonneg (X.pp i)
      (sub_nonneg.mpr (min_le_left _ _)))).mp hp with ⟨i,hi,pi⟩
  have Hpi : 0<X.p i := by
    by_contra! T
    exact (not_le_of_gt pi) (mul_nonpos_of_nonpos_of_nonneg T
      (sub_nonneg.mpr (min_le_left _ _)))
  have Hui : u<X.x i := by
    by_contra! T
    rw [min_eq_left T,sub_self,mul_zero] at pi
    exact (lt_irrefl _) pi
  by_cases K : t<u
  · have G : 0<cap X u-cap X t := by
      rw [C]
      apply (Finset.sum_pos_iff_of_nonneg
        (fun j _ => mul_nonneg (X.pp j) (sub_nonneg.mpr (min_le_min le_rfl htu)))).mpr
      refine ⟨i,hi,?_⟩
      rw [min_eq_right Hui.le,min_eq_right (htu.trans Hui.le)]
      exact mul_pos Hpi (sub_pos.mpr K)
    simp only [cutoffSlope,if_pos K] at h0
    exact (ne_of_gt (div_pos G (sub_pos.mpr K))) h0
  · have E : t=u := le_antisymm htu (le_of_not_gt K)
    subst t
    by_cases hU : u=0
    · simp [cutoffSlope,hU] at h0
    · have P : 0<u := lt_of_le_of_ne hu (Ne.symm hU)
      have M : 0<cap X u := by
        rw [cap_eq_min]
        apply (Finset.sum_pos_iff_of_nonneg (fun j _ => mul_nonneg (X.pp j)
          (le_min (X.xp j) hu))).mpr
        refine ⟨i,hi,?_⟩
        rw [min_eq_right Hui.le]
        exact mul_pos Hpi P
      simp only [cutoffSlope,lt_self_iff_false,if_false,if_neg hU] at h0
      exact (ne_of_gt (div_pos M P)) h0

theorem envelope_four_atom_reduction {n : ℕ} (X : Law n) (t u l h η : ℝ)
    (ht : 0≤t) (htu : t≤u) (hul : u≤l) (hlh : l≤h) (hη : 0<η) :
    let m := (l+h)/2
    let δ := m-u
    let s := cutoffSlope X t u
    let E := mu X-cap X u
    let upper := (h-l)*(if δ=0 then s else min s (E/δ))
    ∃ Y : Law 4, cap Y t=cap X t ∧ cap Y u=cap X u ∧ mu Y=mu X ∧
      stop Y m=m+max 0 (E-s*δ) ∧ upper-η<tentMean Y l h := by
  intro m δ s E upper
  let ρ := if t=0 then 1 else cap X t/t
  have hu := ht.trans htu
  have hEt : 0≤E := sub_nonneg.mpr (cap_bounds X u hu).2.1
  have htB := cap_bounds X t ht
  have p0 : 0≤ρ := by
    dsimp only [ρ]; split_ifs; · norm_num
    exact div_nonneg htB.1 ht
  have p1 : ρ≤1 := by
    dsimp only [ρ]; split_ifs with H; · exact le_rfl
    exact (div_le_one (lt_of_le_of_ne ht (Ne.symm H))).mpr htB.2.2
  have px : cap X t=t*ρ := by
    dsimp only [ρ]; split_ifs with H
    · simp [H,cap_at_zero]
    · rw [mul_comm,div_mul_cancel₀ _ H]
  have pz (H : t=0) : ρ=1 := if_pos H
  rcases cutoff_representation X t u ρ ht htu p0 p1 px pz
    with ⟨k,q,k0,k1,q0,q1,qr,qg,hS,_⟩
  have hs : 0≤s := by
    dsimp [s]; rw [hS]; exact mul_nonneg k0 q0
  have hsρ : s≤ρ := by
    dsimp [s]; rw [hS]
    exact (by simpa using mul_le_mul_of_nonneg_right k1 q0 : k*q≤q).trans qr
  have pU : cap X u=ρ*t+s*(u-t) := by
    by_cases H : t=u
    · subst u; rw [sub_self,mul_zero,add_zero,px,mul_comm]
    · have K := lt_of_le_of_ne htu H
      dsimp [s,cutoffSlope]; rw [if_pos K,div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm H))]
      rw [px]; ring
  have HE : s=0 → E=0 := cutoff_zero_excess X t u ht htu
  rcases envelope_simultaneous_supremum ρ s t u l h E η hs hsρ p1 ht htu hul hlh hEt HE hη
    with ⟨Y,A,B,C,D,F⟩
  exact ⟨Y,A.trans (by rw [px,mul_comm]),B.trans pU.symm,by
    rw [C,←pU]; dsimp [E]; ring,D,F⟩


theorem four_atom_dominates {n : ℕ} (X : Law n) (t u l h η : ℝ)
    (ht : 0≤t) (htu : t≤u) (hul : u≤l) (hlh : l≤h) (hη : 0<η) :
    ∃ Y : Law 4, cap Y t=cap X t ∧ cap Y u=cap X u ∧ mu Y=mu X ∧
      stop Y ((l+h)/2)≤stop X ((l+h)/2) ∧
      tentMean X l h-η<tentMean Y l h := by
  let m := (l+h)/2
  let δ := m-u
  let s := cutoffSlope X t u
  let E := mu X-cap X u
  have H := uniform_cutoff_envelope X t u l h htu (ht.trans htu) hul hlh
  change tentMean X l h≤(h-l)*s ∧ δ*tentMean X l h≤(h-l)*E ∧
    m+max 0 (E-δ*s)≤stop X m at H
  rcases envelope_four_atom_reduction X t u l h η ht htu hul hlh hη
    with ⟨Y,A,B,C,D,F⟩
  change stop Y m=m+max 0 (E-s*δ) at D
  change (h-l)*(if δ=0 then s else min s (E/δ))-η<tentMean Y l h at F
  have U : tentMean X l h≤(h-l)*(if δ=0 then s else min s (E/δ)) := by
    split_ifs with h0
    · exact H.1
    · have δ0 : 0<δ := lt_of_le_of_ne (by dsimp [δ,m]; linarith only [hul,hlh]) (Ne.symm h0)
      rw [mul_min_of_nonneg _ _ (sub_nonneg.mpr hlh)]
      refine le_min H.1 ?_
      rw [←mul_div_assoc]
      apply (le_div_iff₀ δ0).mpr
      rw [mul_comm]
      exact H.2.1
  refine ⟨Y,A,B,C,?_, (sub_le_sub_right U _).trans_lt F⟩
  · rw [D,mul_comm s δ]
    exact H.2.2

#print axioms four_atom_dominates
#print axioms cutoff_zero_excess
#print axioms envelope_four_atom_reduction
#print axioms envelope_simultaneous_supremum
#print axioms envelope_attained_low
#print axioms envelope_approached_high
end
end OrderValue
