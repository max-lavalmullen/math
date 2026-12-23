import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OddTVFive
noncomputable section

def poly23 (L : ℝ) : ℝ := (10937500000000:ℝ) * L^14 + (28593750000000:ℝ) * L^13 + (30383789062500:ℝ) * L^12 + (-33303515625000:ℝ) * L^11 + (-94115039062500:ℝ) * L^10 + (-46423546875000:ℝ) * L^9 + (66218906250000:ℝ) * L^8 + (-82950277500000:ℝ) * L^7 + (-540057636562500:ℝ) * L^6 + (-832910499675000:ℝ) * L^5 + (-607617681862500:ℝ) * L^4 + (-185309403777000:ℝ) * L^3 + (1790909094825:ℝ) * L^2 + (2736324558270:ℝ) * L^1 + (-19990625607:ℝ)
def poly23d (L : ℝ) : ℝ := (153125000000000:ℝ) * L^13 + (371718750000000:ℝ) * L^12 + (364605468750000:ℝ) * L^11 + (-366338671875000:ℝ) * L^10 + (-941150390625000:ℝ) * L^9 + (-417811921875000:ℝ) * L^8 + (529751250000000:ℝ) * L^7 + (-580651942500000:ℝ) * L^6 + (-3240345819375000:ℝ) * L^5 + (-4164552498375000:ℝ) * L^4 + (-2430470727450000:ℝ) * L^3 + (-555928211331000:ℝ) * L^2 + (3581818189650:ℝ) * L^1 + (2736324558270:ℝ)
def polyB (L : ℝ) : ℝ := (3593750:ℝ) * L^7 + (3562500:ℝ) * L^6 + (-1462500:ℝ) * L^5 + (-9393750:ℝ) * L^4 + (-5490000:ℝ) * L^3 + (-1193400:ℝ) * L^2 + (-185355:ℝ) * L^1 + (170667:ℝ)

theorem poly23_pos_left (l : ℝ) (hl : (1/50:ℝ)≤l) (hL : l≤(51/500:ℝ)) : 0<poly23 l := by
  let t := (l-(1/50:ℝ))/(41/500:ℝ)
  have h0 : 0≤t := by dsimp [t]; linarith
  have h1 : 0≤1-t := by dsimp [t]; linarith
  have E : poly23 l=1+((211686469713890059451577/6250000000000:ℝ) * (1-t)^14
      + (10696033772676850948887397/15625000000000:ℝ) * t^1 * (1-t)^13
      + (1794988645148515694107744231/312500000000000:ℝ) * t^2 * (1-t)^12
      + (21664627477987322877658076401/781250000000000:ℝ) * t^3 * (1-t)^11
      + (5486341575790787951234333075887/62500000000000000:ℝ) * t^4 * (1-t)^10
      + (30414134020105161316051517888951/156250000000000000:ℝ) * t^5 * (1-t)^9
      + (244761813865251760940718457047747/781250000000000000:ℝ) * t^6 * (1-t)^8
      + (1454534985175677285980901777127239/3906250000000000000:ℝ) * t^7 * (1-t)^7
      + (204959885412621408609578429618353191/625000000000000000000:ℝ) * t^8 * (1-t)^6
      + (331179397430151607869917933459517731/1562500000000000000000:ℝ) * t^9 * (1-t)^5
      + (3062036847198957875867011833345752051/31250000000000000000000:ℝ) * t^10 * (1-t)^4
      + (2405526073750104433519231231142091361/78125000000000000000000:ℝ) * t^11 * (1-t)^3
      + (37124084035334688001140942738164382737/6250000000000000000000000:ℝ) * t^12 * (1-t)^2
      + (8571094940889087901136714027817307777/15625000000000000000000000:ℝ) * t^13 * (1-t)^1
      + (861213502811538840186850852267786853/156250000000000000000000000:ℝ) * t^14) := by
    unfold poly23 t
    ring
  rw [E]
  positivity

theorem poly23_neg_right (l : ℝ) (hl : (13/125:ℝ)≤l) (hL : l≤(2/5:ℝ)) : poly23 l<0 := by
  let t := (l-(13/125:ℝ))/(37/125:ℝ)
  have h0 : 0≤t := by dsimp [t]; linarith
  have h1 : 0≤1-t := by dsimp [t]; linarith
  have E : -poly23 l=1+((238419154733958741238352431687/37252902984619140625:ℝ) * (1-t)^14
      + (4564610176046028432557418402/2384185791015625:ℝ) * t^1 * (1-t)^13
      + (2001272082320392707969021479716/59604644775390625:ℝ) * t^2 * (1-t)^12
      + (643552784987533091179534901592/2384185791015625:ℝ) * t^3 * (1-t)^11
      + (994121553393130049304295669/762939453125:ℝ) * t^4 * (1-t)^10
      + (16088583008753251839653715834/3814697265625:ℝ) * t^5 * (1-t)^9
      + (1477806783406757050276162518/152587890625:ℝ) * t^6 * (1-t)^8
      + (3970633602409421330249136/244140625:ℝ) * t^7 * (1-t)^7
      + (4944826912657375478009841/244140625:ℝ) * t^8 * (1-t)^6
      + (36582538188027405621798/1953125:ℝ) * t^9 * (1-t)^5
      + (4967710578293885049404/390625:ℝ) * t^10 * (1-t)^4
      + (96371536076357555184/15625:ℝ) * t^11 * (1-t)^3
      + (1265578036675951411/625:ℝ) * t^12 * (1-t)^2
      + (2018089844811534/5:ℝ) * t^13 * (1-t)^1
      + (36910022129974:ℝ) * t^14) := by
    unfold poly23 t
    ring
  rw [←neg_pos,E]
  positivity

theorem poly23d_neg_middle (l : ℝ) (hl : (51/500:ℝ)≤l) (hL : l≤(13/125:ℝ)) : poly23d l<0 := by
  let t := (l-(51/500:ℝ))/(1/500:ℝ)
  have h0 : 0≤t := by dsimp [t]; linarith
  have h1 : 0≤1-t := by dsimp [t]; linarith
  have E : -poly23d l=1+((449109514448271480175312367966000377/78125000000000000000000:ℝ) * (1-t)^13
      + (2935239478160695643248728165069569351/39062500000000000000000:ℝ) * t^1 * (1-t)^12
      + (35415703737725509888225932086401206849/78125000000000000000000:ℝ) * t^2 * (1-t)^11
      + (65283226964175402850750845177089991713/39062500000000000000000:ℝ) * t^3 * (1-t)^10
      + (8204822531904068909588935745736185047/1953125000000000000000:ℝ) * t^4 * (1-t)^9
      + (18561051973444787083289577812636687949/2441406250000000000000:ℝ) * t^5 * (1-t)^8
      + (194390748004392755267384051170370763/19073486328125000000:ℝ) * t^6 * (1-t)^7
      + (781759608203980538009714445439353279/76293945312500000000:ℝ) * t^7 * (1-t)^6
      + (294737636475973784041746766400841903/38146972656250000000:ℝ) * t^8 * (1-t)^5
      + (1028887077752485977045723126519737/238418579101562500:ℝ) * t^9 * (1-t)^4
      + (2068787395978489003349230125394423/1192092895507812500:ℝ) * t^10 * (1-t)^3
      + (141806516364214125273875239489077/298023223876953125:ℝ) * t^11 * (1-t)^2
      + (47520425697737483234974277320943/596046447753906250:ℝ) * t^12 * (1-t)^1
      + (1837409887417101216813223816811/298023223876953125:ℝ) * t^13) := by
    unfold poly23d t
    ring
  rw [←neg_pos,E]
  positivity

theorem polyB_pos_left (l : ℝ) (hl : (1/50:ℝ)≤l) (hL : l≤(13/125:ℝ)) : 0<polyB l := by
  let t := (l-(1/50:ℝ))/(21/250:ℝ)
  have h0 : 0≤t := by dsimp [t]; linarith
  have h1 : 0≤1-t := by dsimp [t]; linarith
  have E : polyB l=1+((832180562763/5000000:ℝ) * (1-t)^7
      + (14311180113363/12500000:ℝ) * t^1 * (1-t)^6
      + (105103230405327/31250000:ℝ) * t^2 * (1-t)^5
      + (42692673348381/7812500:ℝ) * t^3 * (1-t)^4
      + (206943961395591/39062500:ℝ) * t^4 * (1-t)^3
      + (1494186942701439/488281250:ℝ) * t^5 * (1-t)^2
      + (2376319498131243/2441406250:ℝ) * t^6 * (1-t)^1
      + (800744710806207/6103515625:ℝ) * t^7) := by
    unfold polyB t
    ring
  rw [E]
  positivity

def v31 (k : ℕ) (l d : ℝ) : ℝ :=
  let u := 1/5+(l-d)/(k:ℝ)
  let w := u+d
  let v := 1/5-l/(5-k:ℕ)
  w+(1-w)*(1-(1-u)^(k-1)*(1-v)^(5-k)+u^(k-1)*v^(5-k))

theorem three_high_no_better_early (l d : ℝ) (hl : 0≤l) (hL : l≤1/50)
    (hd : 0≤d) (hD : d≤l) : v31 1 l l≤v31 3 l d := by
  by_cases H : l=0
  · have E : d=0 := by linarith
    rw [H,E]; norm_num [v31]
  have hlp : 0<l := lt_of_le_of_ne hl (Ne.symm H)
  let z := 50*l
  let t := d/l
  have hz0 : 0≤z := by dsimp [z]; positivity
  have hz1 : 0≤1-z := by dsimp [z]; linarith
  have ht0 : 0≤t := div_nonneg hd hl
  have ht1 : 0≤1-t := sub_nonneg.mpr ((div_le_one hlp).mpr hD)
  have hdl : l*t=d := by unfold t; rw [mul_comm,div_mul_cancel₀ _ hlp.ne']
  have E : v31 3 l (l*t)-v31 1 l l =
    l*((2/375:ℝ) * (1-z)^3 * (1-t)^3
      + (4/375:ℝ) * (1-z)^3 * t^1 * (1-t)^2
      + (2/375:ℝ) * (1-z)^3 * t^2 * (1-t)^1
      + (299/22500:ℝ) * z^1 * (1-z)^2 * (1-t)^3
      + (109/4500:ℝ) * z^1 * (1-z)^2 * t^1 * (1-t)^2
      + (91/7500:ℝ) * z^1 * (1-z)^2 * t^2 * (1-t)^1
      + (3/2500:ℝ) * z^1 * (1-z)^2 * t^3
      + (9451/900000:ℝ) * z^2 * (1-z)^1 * (1-t)^3
      + (14597/900000:ℝ) * z^2 * (1-z)^1 * t^1 * (1-t)^2
      + (809/100000:ℝ) * z^2 * (1-z)^1 * t^2 * (1-t)^1
      + (239/100000:ℝ) * z^2 * (1-z)^1 * t^3
      + (5497/2160000:ℝ) * z^3 * (1-t)^3
      + (47897/18000000:ℝ) * z^3 * t^1 * (1-t)^2
      + (7723/6000000:ℝ) * z^3 * t^2 * (1-t)^1
      + (2379/2000000:ℝ) * z^3 * t^3) := by
    unfold v31 z
    norm_num
    ring
  rw [hdl] at E
  apply sub_nonneg.mp
  rw [E]
  positivity

theorem poly23_has_derivative (l : ℝ) : HasDerivAt poly23 (poly23d l) l := by
  have H := ((((((((((((((((hasDerivAt_id l).pow 14).const_mul (10937500000000:ℝ)).add (((hasDerivAt_id l).pow 13).const_mul (28593750000000:ℝ))).add (((hasDerivAt_id l).pow 12).const_mul (30383789062500:ℝ))).add (((hasDerivAt_id l).pow 11).const_mul (-33303515625000:ℝ))).add (((hasDerivAt_id l).pow 10).const_mul (-94115039062500:ℝ))).add (((hasDerivAt_id l).pow 9).const_mul (-46423546875000:ℝ))).add (((hasDerivAt_id l).pow 8).const_mul (66218906250000:ℝ))).add (((hasDerivAt_id l).pow 7).const_mul (-82950277500000:ℝ))).add (((hasDerivAt_id l).pow 6).const_mul (-540057636562500:ℝ))).add (((hasDerivAt_id l).pow 5).const_mul (-832910499675000:ℝ))).add (((hasDerivAt_id l).pow 4).const_mul (-607617681862500:ℝ))).add (((hasDerivAt_id l).pow 3).const_mul (-185309403777000:ℝ))).add (((hasDerivAt_id l).pow 2).const_mul (1790909094825:ℝ))).add (((hasDerivAt_id l).pow 1).const_mul (2736324558270:ℝ))).add_const (-19990625607:ℝ)
  convert H using 1 <;> simp [poly23,poly23d] <;> ring

theorem poly23_unique_switch :
    ∃ c∈Set.Ioo (51/500:ℝ) (13/125),
      poly23 c=0 ∧
      (∀ l : ℝ, 1/50≤l → l≤c → 0≤poly23 l) ∧
      (∀ l : ℝ, c≤l → l≤2/5 → poly23 l≤0) := by
  have hab : (51/500:ℝ)≤13/125 := by norm_num
  have hp : 0<poly23 (51/500) := poly23_pos_left _ (by norm_num) le_rfl
  have hn : poly23 (13/125) < 0 := poly23_neg_right _ le_rfl (by norm_num)
  have HC : Continuous poly23 := by unfold poly23; fun_prop
  have ha (x : ℝ) (hx : x∈Set.Icc (51/500:ℝ) (13/125)) :
      deriv poly23 x<0 := by
    rw [(poly23_has_derivative x).deriv]
    exact poly23d_neg_middle x hx.1 hx.2
  have HA : AntitoneOn poly23 (Set.Icc (51/500:ℝ) (13/125)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) HC.continuousOn
    · exact fun x _=>(poly23_has_derivative x).differentiableAt.differentiableWithinAt
    · exact fun x hx=>(ha x (interior_subset hx)).le
  obtain ⟨c,hc,h0⟩ := intermediate_value_Icc' hab HC.continuousOn
    (show 0∈Set.Icc (poly23 (13/125)) (poly23 (51/500)) from ⟨hn.le,hp.le⟩)
  have hc0 : (51/500:ℝ)<c := lt_of_le_of_ne hc.1 (by intro H; rw [←H] at h0; linarith)
  have hc1 : c<(13/125:ℝ) := lt_of_le_of_ne hc.2 (by intro H; rw [H] at h0; linarith)
  refine ⟨c,⟨hc0,hc1⟩,h0,?_,?_⟩
  · intro l hl h
    by_cases X : l≤51/500
    · exact (poly23_pos_left l hl X).le
    exact h0.ge.trans (HA (show l∈Set.Icc (51/500:ℝ) (13/125) from ⟨le_of_not_ge X,h.trans hc.2⟩) hc h)
  · intro l h hl
    by_cases X : 13/125≤l
    · exact (poly23_neg_right l X hl).le
    exact (HA hc (show l∈Set.Icc (51/500:ℝ) (13/125) from ⟨hc.1.trans h,le_of_not_ge X⟩) h).trans_eq h0

#print axioms poly23_unique_switch
#print axioms poly23_pos_left
#print axioms poly23_neg_right
#print axioms poly23d_neg_middle
#print axioms polyB_pos_left
#print axioms three_high_no_better_early
end
end OddTVFive
