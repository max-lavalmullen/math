import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Thickening

open Set

namespace MathProofs.WassersteinLocalDomainReplacement
set_option linter.unusedSectionVars false

variable {X : Type*} [TopologicalSpace X]

def strictEpi (g : X → ℝ) : Set (X × ℝ) := {z | g z.1 < z.2}

theorem strictEpi_open {g : X → ℝ} (hg : Continuous g) :
    IsOpen (strictEpi g) :=
  isOpen_lt (hg.comp continuous_fst) continuous_snd

theorem closure_strictEpi {g : X → ℝ} (hg : Continuous g) :
    closure (strictEpi g) = {z | g z.1 ≤ z.2} := by
  apply Subset.antisymm
  · exact closure_minimal (fun z hz => show g z.1 ≤ z.2 from le_of_lt (show g z.1 < z.2 from hz))
      (isClosed_le (hg.comp continuous_fst) continuous_snd)
  · rintro ⟨x,t⟩ ht
    change g x ≤ t at ht
    rw [mem_closure_iff_nhds]
    intro u hu
    have hv : ({s : ℝ | (x,s) ∈ u}) ∈ nhds t :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hu
    rcases Metric.mem_nhds_iff.mp hv with ⟨ε,hε,hsub⟩
    have he : t + ε/2 ∈ Metric.ball t ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      rw [show t + ε/2 - t = ε/2 by ring, abs_of_pos (by positivity)]
      linarith
    exact ⟨(x,t+ε/2), hsub he, lt_of_le_of_lt ht (by linarith)⟩

theorem frontier_strictEpi {g : X → ℝ} (hg : Continuous g) :
    frontier (strictEpi g) = {z | g z.1 = z.2} := by
  rw [frontier, (strictEpi_open hg).interior_eq, closure_strictEpi hg]
  ext z
  change (g z.1 ≤ z.2 ∧ ¬ g z.1 < z.2) ↔ _
  change _ ↔ g z.1 = z.2
  exact ⟨fun h => le_antisymm h.1 (le_of_not_gt h.2),
    fun h => ⟨h.le, not_lt_of_ge h.ge⟩⟩

def patch (Ω U V : Set (X × ℝ)) (g : X → ℝ) : Set (X × ℝ) :=
  (Ω ∩ V) ∪ (strictEpi g ∩ U)

theorem patch_open {Ω U V : Set (X × ℝ)} {g : X → ℝ}
    (hΩ : IsOpen Ω) (hU : IsOpen U) (hV : IsOpen V) (hg : Continuous g) :
    IsOpen (patch Ω U V g) :=
  (hΩ.inter hV).union ((strictEpi_open hg).inter hU)

theorem patch_matches_inside {Ω U V : Set (X × ℝ)} {g : X → ℝ}
    (h : ∀ z ∈ U ∩ V, z ∈ Ω ↔ z ∈ strictEpi g) :
    patch Ω U V g ∩ U = strictEpi g ∩ U := by
  ext z
  constructor
  · rintro ⟨hz,hU⟩
    rcases hz with ⟨hΩ,hV⟩ | ⟨hg,_⟩
    · exact ⟨(h z ⟨hU,hV⟩).1 hΩ,hU⟩
    · exact ⟨hg,hU⟩
  · exact fun h => ⟨Or.inr h,h.2⟩

theorem patch_matches_outside {Ω U V : Set (X × ℝ)} {g : X → ℝ}
    (h : ∀ z ∈ U ∩ V, z ∈ Ω ↔ z ∈ strictEpi g) :
    patch Ω U V g ∩ V = Ω ∩ V := by
  ext z
  constructor
  · rintro ⟨hz,hV⟩
    rcases hz with ⟨hΩ,_⟩ | ⟨hg,hU⟩
    · exact ⟨hΩ,hV⟩
    · exact ⟨(h z ⟨hU,hV⟩).2 hg,hV⟩
  · exact fun h => ⟨Or.inl h,h.2⟩

theorem frontier_matches_on_open {s t W : Set (X × ℝ)}
    (hW : IsOpen W) (h : s ∩ W = t ∩ W) :
    frontier s ∩ W = frontier t ∩ W := by
  rw [← frontier_inter_open_inter hW, h, frontier_inter_open_inter hW]

theorem patch_frontier {Ω U V : Set (X × ℝ)} {g : X → ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (hg : Continuous g) (h : ∀ z ∈ U ∩ V, z ∈ Ω ↔ z ∈ strictEpi g) :
    frontier (patch Ω U V g) =
      (frontier Ω ∩ V) ∪ ({z | g z.1 = z.2} ∩ U) := by
  have hi := frontier_matches_on_open hU (patch_matches_inside h)
  have ho := frontier_matches_on_open hV (patch_matches_outside h)
  rw [frontier_strictEpi hg] at hi
  ext z
  constructor
  · intro hz
    have hzUV : z ∈ U ∪ V := hcover ▸ mem_univ z
    rcases hzUV with hU | hV
    · exact Or.inr (hi ▸ ⟨hz,hU⟩)
    · exact Or.inl (ho ▸ ⟨hz,hV⟩)
  · rintro (hz | hz)
    · exact (show z ∈ frontier (patch Ω U V g) ∩ V from ho.symm ▸ hz).1
    · exact (show z ∈ frontier (patch Ω U V g) ∩ U from hi.symm ▸ hz).1

/-- Nested upper graphs give nested inner domains, without introducing a seam frontier. -/
theorem patch_nested {Ω U V : Set (X × ℝ)} {g c d : X → ℝ}
    (hΩ : Ω ∩ U = strictEpi g ∩ U) (hcd : ∀ x, c x ≤ d x) (hgc : ∀ x, g x ≤ c x) :
    patch Ω U V d ⊆ patch Ω U V c ∧ patch Ω U V c ⊆ Ω := by
  constructor
  · rintro z (h | ⟨hz,hU⟩)
    · exact Or.inl h
    · exact Or.inr ⟨lt_of_le_of_lt (hcd z.1) hz,hU⟩
  · rintro z (h | ⟨hz,hU⟩)
    · exact h.1
    · exact (show z ∈ Ω ∩ U from hΩ.symm ▸
        (show z ∈ strictEpi g ∩ U from ⟨lt_of_le_of_lt (hgc z.1) hz,hU⟩)).1


noncomputable def hat (r t : ℝ) : ℝ := max (1 - |t| / r) 0

theorem hat_zero_of_le_abs {r t : ℝ} (hr : 0 < r) (ht : r ≤ |t|) :
    hat r t = 0 := by
  have hh : 1 ≤ |t| / r := (le_div_iff₀ hr).2 (by simpa using ht)
  exact max_eq_right (by linarith)

theorem hat_zero_center {r : ℝ} : hat r 0 = 1 := by simp [hat]

theorem hat_le_one {r t : ℝ} (hr : 0 < r) : hat r t ≤ 1 := by
  exact max_le (by have := div_nonneg (abs_nonneg t) hr.le; linarith) (by norm_num)

theorem hat_diff_le {r s t : ℝ} (hr : 0 < r) :
    hat r s - hat r t ≤ |s - t| / r := by
  have hd : |t| - |s| ≤ |s - t| := by
    have h := abs_abs_sub_abs_le_abs_sub t s
    rw [abs_sub_comm t s] at h
    exact (le_abs_self _).trans h
  have hh : (|t| - |s|) / r ≤ |s - t| / r :=
    div_le_div_of_nonneg_right hd hr.le
  rw [sub_div] at hh
  unfold hat
  by_cases hs : 1 - |s| / r ≤ 0
  · rw [max_eq_right hs]
    have hh' := le_max_right (1 - |t| / r) (0 : ℝ)
    have hn := div_nonneg (abs_nonneg (s-t)) hr.le
    linarith
  · rw [max_eq_left (le_of_lt (lt_of_not_ge hs))]
    have hh' := le_max_left (1 - |t| / r) (0 : ℝ)
    linarith

noncomputable def vertical (r g δ t : ℝ) : ℝ := t + δ * hat r (t-g)

theorem vertical_strictMono {r g δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) (hδr : δ < r) :
    StrictMono (vertical r g δ) := by
  intro s t hst
  have h := hat_diff_le (s := s-g) (t := t-g) hr
  rw [show s-g-(t-g) = s-t by ring, abs_of_neg (sub_neg.mpr hst), neg_sub] at h
  have hm := mul_le_mul_of_nonneg_left h hδ
  have hr' : δ / r < 1 := (div_lt_iff₀ hr).2 (by simpa using hδr)
  have hstrict := mul_lt_mul_of_pos_right hr' (sub_pos.mpr hst)
  rw [one_mul, div_mul_eq_mul_div, mul_div_assoc] at hstrict
  simp only [vertical]
  nlinarith only [hm, hstrict]

theorem vertical_surjective {r g δ : ℝ} (hr : 0 < r) :
    Function.Surjective (vertical r g δ) := by
  intro a
  let l := min a (g-r)
  let h := max a (g+r)
  have hl : l ≤ a := min_le_left _ _
  have hh : a ≤ h := le_max_left _ _
  have hL : r ≤ |l-g| := by
    have hh' : l ≤ g-r := min_le_right _ _
    have := neg_le_abs (l-g)
    linarith
  have hH : r ≤ |h-g| := by
    have hh' : g+r ≤ h := le_max_right _ _
    have := le_abs_self (h-g)
    linarith
  have hlfix : vertical r g δ l = l := by simp [vertical, hat_zero_of_le_abs hr hL]
  have hhfix : vertical r g δ h = h := by simp [vertical, hat_zero_of_le_abs hr hH]
  have hc : Continuous (vertical r g δ) := by
    unfold vertical hat
    fun_prop
  have hv := intermediate_value_Icc (hl.trans hh) hc.continuousOn
  rw [hlfix,hhfix] at hv
  obtain ⟨b,_,hb⟩ := hv ⟨hl,hh⟩
  exact ⟨b,hb⟩

noncomputable def move (r : ℝ) (g δ : X → ℝ) (z : X × ℝ) : X × ℝ :=
  (z.1, vertical r (g z.1) (δ z.1) z.2)

theorem move_continuous {r : ℝ} {g δ : X → ℝ} (hg : Continuous g) (hδ : Continuous δ) :
    Continuous (move r g δ) := by
  unfold move vertical hat
  fun_prop

theorem move_bijective {r : ℝ} {g δ : X → ℝ} (hr : 0 < r)
    (hδ : ∀ x, 0 ≤ δ x) (hδr : ∀ x, δ x < r) :
    Function.Bijective (move r g δ) := by
  refine ⟨?_,?_⟩
  · rintro ⟨x,s⟩ ⟨y,t⟩ eq
    have hxy : x = y := congrArg Prod.fst eq
    subst y
    have hst := (vertical_strictMono hr (hδ x) (hδr x)).injective (congrArg Prod.snd eq)
    exact Prod.ext rfl hst
  · rintro ⟨x,t⟩
    obtain ⟨s,hs⟩ := vertical_surjective (g := g x) (δ := δ x) hr t
    exact ⟨(x,s),Prod.ext rfl hs⟩

theorem move_eq_self_outside {r : ℝ} {g δ : X → ℝ} (hr : 0 < r)
    {K : Set (X × ℝ)} (hK : ∀ z, δ z.1 ≠ 0 → |z.2-g z.1| ≤ r → z ∈ K)
    {z : X × ℝ} (hz : z ∉ K) : move r g δ z = z := by
  refine Prod.ext ?_ ?_
  · rfl
  · change vertical r (g z.1) (δ z.1) z.2 = z.2
    by_cases hd : δ z.1 = 0
    · simp [vertical,hd]
    · have ht : r ≤ |z.2-g z.1| := le_of_not_ge (fun ht => hz (hK z hd ht))
      simp [vertical,hat_zero_of_le_abs hr ht]

theorem epi_move_iff {r : ℝ} {g δ : X → ℝ} (hr : 0 < r)
    (hδ : ∀ x, 0 ≤ δ x) (hδr : ∀ x, δ x < r) (z : X × ℝ) :
    move r g δ z ∈ strictEpi (fun x => g x + δ x) ↔ z ∈ strictEpi g := by
  have hm := vertical_strictMono (g := g z.1) hr (hδ z.1) (hδr z.1)
  change g z.1+δ z.1 < vertical r (g z.1) (δ z.1) z.2 ↔ g z.1 < z.2
  have hg : vertical r (g z.1) (δ z.1) (g z.1) = g z.1 + δ z.1 := by
    simp [vertical,hat_zero_center]
  rw [← hg,hm.lt_iff_lt]

/-- A vertical displacement supported strictly in the given chart replaces the graph
    without changing connectedness: the entire patched domain is the continuous image
    of the old one. -/
theorem move_image_eq_patch {r : ℝ} {g δ : X → ℝ} (hr : 0 < r)
    (hδ : ∀ x, 0 ≤ δ x) (hδr : ∀ x, δ x < r)
    {Ω U K : Set (X × ℝ)} (hKU : K ⊆ U)
    (hK : ∀ z, δ z.1 ≠ 0 → |z.2-g z.1| ≤ r → z ∈ K)
    (hΩ : Ω ∩ U = strictEpi g ∩ U) :
    move r g δ '' Ω = patch Ω U Kᶜ (fun x => g x + δ x) := by
  have hj := move_bijective (g := g) hr hδ hδr
  have fixed {z : X × ℝ} (hz : z ∉ K) := move_eq_self_outside hr hK hz
  have mk {z : X × ℝ} : move r g δ z ∈ K ↔ z ∈ K := by
    constructor
    · intro hm
      by_contra hn
      exact hn (fixed hn ▸ hm)
    · intro hz
      by_contra hn
      have hf := fixed hn
      have hq : move r g δ z = z := hj.1 hf
      exact hn (hq.symm ▸ hz)
  have mu {z : X × ℝ} : move r g δ z ∈ U ↔ z ∈ U := by
    by_cases hz : z ∈ K
    · exact iff_of_true (hKU (mk.mpr hz)) (hKU hz)
    · rw [fixed hz]
  have eqΩ {z : X × ℝ} (hz : z ∈ U) : z ∈ Ω ↔ z ∈ strictEpi g := by
    constructor
    · intro h; exact (show z ∈ strictEpi g ∩ U from hΩ ▸ ⟨h,hz⟩).1
    · intro h; exact (show z ∈ Ω ∩ U from hΩ.symm ▸ ⟨h,hz⟩).1
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    by_cases hzk : z ∈ K
    · exact Or.inr ⟨(epi_move_iff hr hδ hδr z).2 ((eqΩ (hKU hzk)).1 hz),
        hKU (mk.mpr hzk)⟩
    · rw [fixed hzk]
      exact Or.inl ⟨hz,hzk⟩
  · rintro (⟨hw,hk⟩ | ⟨hw,hu⟩)
    · exact ⟨w,hw,fixed hk⟩
    · obtain ⟨z,rfl⟩ := hj.2 w
      exact ⟨z,(eqΩ (mu.mp hu)).2 ((epi_move_iff hr hδ hδr z).1 hw),rfl⟩

theorem patch_connected {r : ℝ} {g δ : X → ℝ} (hr : 0 < r)
    (hg : Continuous g) (hδc : Continuous δ)
    (hδ : ∀ x, 0 ≤ δ x) (hδr : ∀ x, δ x < r)
    {Ω U K : Set (X × ℝ)} (hKU : K ⊆ U)
    (hK : ∀ z, δ z.1 ≠ 0 → |z.2-g z.1| ≤ r → z ∈ K)
    (hΩ : Ω ∩ U = strictEpi g ∩ U) (hconn : IsConnected Ω) :
    IsConnected (patch Ω U Kᶜ (fun x => g x + δ x)) := by
  rw [← move_image_eq_patch hr hδ hδr hKU hK hΩ]
  exact hconn.image _ (move_continuous hg hδc).continuousOn


theorem seam_agree {Ω U K : Set (X × ℝ)} {g δ : X → ℝ} {r : ℝ}
    (hδ : ∀ x, 0 ≤ δ x) (hδr : ∀ x, δ x < r)
    (hK : ∀ z, δ z.1 ≠ 0 → |z.2-g z.1| ≤ r → z ∈ K)
    (hΩ : Ω ∩ U = strictEpi g ∩ U) :
    ∀ z ∈ U ∩ Kᶜ, z ∈ Ω ↔ z ∈ strictEpi (fun x => g x + δ x) := by
  rintro z ⟨hu,hk⟩
  constructor
  · intro hz
    have hg : g z.1 < z.2 :=
      (show z ∈ strictEpi g ∩ U from hΩ ▸ ⟨hz,hu⟩).1
    change g z.1 + δ z.1 < z.2
    by_contra! hn
    have hd : δ z.1 ≠ 0 := by intro he; linarith
    apply hk (hK z hd ?_)
    rw [abs_of_pos (sub_pos.mpr hg)]
    linarith [hδr z.1]
  · intro hz
    change g z.1 + δ z.1 < z.2 at hz
    exact (show z ∈ Ω ∩ U from hΩ.symm ▸
      (show z ∈ strictEpi g ∩ U from ⟨by change g z.1 < z.2; linarith [hδ z.1],hu⟩)).1

theorem patch_pointwise_exhaustion {Ω U K : Set (X × ℝ)} {g : X → ℝ}
    {δ : ℕ → X → ℝ} (hKU : K ⊆ U)
    (hΩ : Ω ∩ U = strictEpi g ∩ U)
    (hlim : ∀ x, Filter.Tendsto (fun n => δ n x) Filter.atTop (nhds 0))
    {z : X × ℝ} (hz : z ∈ Ω) :
    ∀ᶠ n in Filter.atTop, z ∈ patch Ω U Kᶜ (fun x => g x + δ n x) := by
  by_cases hk : z ∈ K
  · have hu := hKU hk
    have hzg : g z.1 < z.2 := (show z ∈ strictEpi g ∩ U from hΩ ▸ ⟨hz,hu⟩).1
    have he := (hlim z.1).eventually (gt_mem_nhds (sub_pos.mpr hzg))
    exact he.mono fun n hn => Or.inr ⟨by change g z.1 + δ n z.1 < z.2; linarith,hu⟩
  · exact Filter.Eventually.of_forall fun _ => Or.inl ⟨hz,hk⟩

end MathProofs.WassersteinLocalDomainReplacement

namespace MathProofs.WassersteinLocalDomainReplacement
open Metric
variable {X : Type*} [MetricSpace X]

theorem exists_closed_vertical_band_in_chart {U : Set (X × ℝ)} {S : Set X} {g : X → ℝ}
    (hU : IsOpen U) (hS : IsCompact S) (hg : Continuous g)
    (hgraph : ∀ x ∈ S, (x,g x) ∈ U) :
    ∃ r > (0 : ℝ), ∃ K : Set (X × ℝ), IsClosed K ∧ K ⊆ U ∧
      ∀ z : X × ℝ, z.1 ∈ S → |z.2-g z.1| ≤ r → z ∈ K := by
  have hc := hS.image (continuous_id.prodMk hg)
  obtain ⟨r,hr,hsub⟩ := hc.exists_cthickening_subset_open hU (by
    rintro _ ⟨x,hx,rfl⟩
    exact hgraph x hx)
  refine ⟨r,hr,cthickening r ((fun x => (x,g x)) '' S),isClosed_cthickening,hsub,?_⟩
  intro z hz he
  apply closedBall_subset_cthickening (show (z.1,g z.1) ∈ (fun x => (x,g x)) '' S from ⟨z.1,hz,rfl⟩)
  change dist z (z.1,g z.1) ≤ r
  rw [Prod.dist_eq,dist_self,Real.dist_eq]
  exact max_le hr.le he

/-- Every point on the new frontier is within the vertical error of an actual point on
    the old frontier, whether it lies in the changed graph or in the seam. -/
theorem patch_frontier_near_original {Ω U K : Set (X × ℝ)} {g δ : X → ℝ} {r e : ℝ}
    (hU : IsOpen U) (hC : IsClosed K) (hKU : K ⊆ U)
    (hg : Continuous g) (hδc : Continuous δ)
    (hδ : ∀ x, 0 ≤ δ x) (hδr : ∀ x, δ x < r) (hδe : ∀ x, δ x ≤ e)
    (hK : ∀ z, δ z.1 ≠ 0 → |z.2-g z.1| ≤ r → z ∈ K)
    (hΩ : Ω ∩ U = strictEpi g ∩ U)
    {z : X × ℝ} (hz : z ∈ frontier (patch Ω U Kᶜ (fun x => g x + δ x))) :
    ∃ y ∈ frontier Ω, dist z y ≤ e := by
  have huv : U ∪ Kᶜ = univ := by
    ext x
    simp only [mem_union,mem_compl_iff,mem_univ,iff_true]
    by_cases hx : x ∈ K
    · exact Or.inl (hKU hx)
    · exact Or.inr hx
  rw [patch_frontier hU hC.isOpen_compl huv (hg.add hδc) (seam_agree hδ hδr hK hΩ)] at hz
  rcases hz with ⟨ho,_⟩ | ⟨he,hu⟩
  · exact ⟨z,ho,by simpa using (hδ z.1).trans (hδe z.1)⟩
  · let y : X × ℝ := (z.1,g z.1)
    change g z.1 + δ z.1 = z.2 at he
    have hyU : y ∈ U := by
      by_cases hd : δ z.1 = 0
      · have hzy : y = z := Prod.ext rfl (by dsimp [y]; linarith)
        rwa [hzy]
      · exact hKU (hK y hd (by change |g z.1-g z.1| ≤ r; simpa using (hδ z.1).trans (hδr z.1).le))
    have hF := frontier_matches_on_open hU hΩ
    rw [frontier_strictEpi hg] at hF
    have hy : y ∈ frontier Ω ∩ U := hF.symm ▸
      (show y ∈ {w | g w.1 = w.2} ∩ U from ⟨rfl,hyU⟩)
    refine ⟨y,hy.1,?_⟩
    rw [Prod.dist_eq,Real.dist_eq]
    change max (dist z.1 z.1) |z.2-g z.1| ≤ e
    rw [dist_self,show z.2-g z.1 = δ z.1 by linarith,abs_of_nonneg (hδ z.1)]
    exact max_le ((hδ z.1).trans (hδe z.1)) (hδe z.1)

#print axioms patch_frontier
#print axioms patch_nested
#print axioms patch_connected
#print axioms patch_pointwise_exhaustion
#print axioms exists_closed_vertical_band_in_chart
#print axioms patch_frontier_near_original
end MathProofs.WassersteinLocalDomainReplacement
