import MathProofs.WassersteinLocalDomainReplacement
import MathProofs.WassersteinBoundedLipschitzExtension

/-! Single rigid-chart replacement with actual open, bounded, connected Lipschitz domains.
    The coordinate construction uses a strictly increasing vertical displacement, not an
    assumption that arbitrary truncations of a connected domain stay connected. -/

open Set Metric Filter
open scoped NNReal
namespace WassersteinHarmonicMapUniqueness
open MathProofs.WassersteinLocalDomainReplacement
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => (Fin d → ℝ)

def replacementChart (i : Fin (d+1)) (R : E ≃ₗᵢ[ℝ] E) (a : E) : (X × ℝ) ≃ₜ E :=
  (euclideanVerticalLinearEquiv i).toContinuousLinearEquiv.toHomeomorph.trans
    (sobRigidHomeomorph R a)

theorem replacementChart_toMeasurableEquiv (i : Fin (d+1)) (R : E ≃ₗᵢ[ℝ] E) (a : E) :
    (replacementChart i R a).toMeasurableEquiv = sobRigidChart i R a := rfl

def rigidPatchedDomain (i : Fin (d+1)) (R : E ≃ₗᵢ[ℝ] E) (a : E)
    (Ω U : Set E) (K : Set (X × ℝ)) (b : X → ℝ) : Set E :=
  (Ω ∩ ((replacementChart i R a).symm ⁻¹' Kᶜ)) ∪
    (sobRigidEpigraph i R a b ∩ U)

theorem rigidPatchedDomain_preimage (i : Fin (d+1)) (R : E ≃ₗᵢ[ℝ] E) (a : E)
    (Ω U : Set E) (K : Set (X × ℝ)) (b : X → ℝ) :
    replacementChart i R a ⁻¹' rigidPatchedDomain i R a Ω U K b =
      patch (replacementChart i R a ⁻¹' Ω) (replacementChart i R a ⁻¹' U) Kᶜ b := by
  ext z
  simp only [rigidPatchedDomain, patch, mem_preimage, mem_union, mem_inter_iff, mem_compl_iff]
  change ((_ ∧ (replacementChart i R a).symm ((replacementChart i R a) z) ∉ K) ∨
    (((replacementChart i R a).symm ((replacementChart i R a) z) ∈ strictEpi b) ∧ _)) ↔ _
  simp

theorem rigidPatchedDomain_complete
    (i : Fin (d+1)) (R : E ≃ₗᵢ[ℝ] E) (a : E)
    {Ω U : Set E} (oΩ : IsOpen Ω) (oU : IsOpen U)
    (bΩ : Bornology.IsBounded Ω) (conn : IsConnected Ω)
    (ch : HasRigidLipschitzBoundaryCharts Ω)
    {g δ : X → ℝ} {L₀ L : ℝ≥0} (gL : LipschitzWith L₀ g)
    (bL : LipschitzWith L (fun x => g x + δ x))
    (hΩ : Ω ∩ U = sobRigidEpigraph i R a g ∩ U)
    {r e : ℝ} (hr : 0 < r) (δ0 : ∀ x, 0 ≤ δ x) (δr : ∀ x, δ x < r)
    (δe : ∀ x, δ x ≤ e)
    {K : Set (X × ℝ)} (hC : IsClosed K)
    (hKU : K ⊆ replacementChart i R a ⁻¹' U)
    (hK : ∀ z, δ z.1 ≠ 0 → |z.2-g z.1| ≤ r → z ∈ K)
    {C : ℝ≥0} (hCφ : LipschitzWith C (replacementChart i R a)) :
    let D := rigidPatchedDomain i R a Ω U K (fun x => g x + δ x)
    let V := (replacementChart i R a).symm ⁻¹' Kᶜ
    IsOpen D ∧ D ⊆ Ω ∧ Bornology.IsBounded D ∧ IsConnected D ∧
      HasRigidLipschitzBoundaryCharts D ∧
      D ∩ U = sobRigidEpigraph i R a (fun x => g x + δ x) ∩ U ∧
      D ∩ V = Ω ∩ V ∧
      (∀ y ∈ frontier D, ∃ x ∈ frontier Ω, dist y x ≤ C * e) := by
  let φ := replacementChart i R a
  let D := rigidPatchedDomain i R a Ω U K (fun x => g x + δ x)
  let V := φ.symm ⁻¹' Kᶜ
  let O := φ ⁻¹' Ω
  let W := φ ⁻¹' U
  let b := fun x => g x + δ x
  change IsOpen D ∧ D ⊆ Ω ∧ Bornology.IsBounded D ∧ IsConnected D ∧
    HasRigidLipschitzBoundaryCharts D ∧ D ∩ U = sobRigidEpigraph i R a b ∩ U ∧
    D ∩ V = Ω ∩ V ∧ _
  have dpre : φ ⁻¹' D = patch O W Kᶜ b := rigidPatchedDomain_preimage i R a Ω U K b
  have hp : O ∩ W = strictEpi g ∩ W := by
    have h := congrArg (fun S : Set E => φ ⁻¹' S) hΩ
    change φ ⁻¹' (Ω ∩ U) = φ ⁻¹' (sobRigidEpigraph i R a g ∩ U) at h
    rw [preimage_inter, preimage_inter] at h
    convert h using 1
    ext z
    change (z ∈ strictEpi g ∧ z ∈ W) ↔
      (φ.symm (φ z) ∈ strictEpi g ∧ z ∈ W)
    rw [φ.symm_apply_apply]
  have hoW : IsOpen W := oU.preimage φ.continuous
  have hoV : IsOpen V := hC.isOpen_compl.preimage φ.symm.continuous
  have hoD : IsOpen D := (oΩ.inter hoV).union ((sobRigidEpigraph_open i R a bL.continuous).inter oU)
  have hs : D ⊆ Ω := by
    intro y hy
    have hq : φ.symm y ∈ φ ⁻¹' D := by simpa [φ] using hy
    rw [dpre] at hq
    have hp' := (patch_nested hp (fun x => le_rfl (a := b x))
      (fun x => le_add_of_nonneg_right (δ0 x))).2 hq
    simpa [O] using hp'
  have δcont : Continuous δ := by
    have eq : δ = fun x => b x - g x := by funext x; dsimp [b]; ring
    rw [eq]
    exact bL.continuous.sub gL.continuous
  have hconnO : IsConnected O := by
    have H : φ.symm '' Ω = O := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        change φ (φ.symm y) ∈ Ω
        rwa [φ.apply_symm_apply]
      · intro hx
        exact ⟨φ x,hx,φ.symm_apply_apply x⟩
    rw [← H]
    exact conn.image _ φ.symm.continuous.continuousOn
  have hconnD : IsConnected D := by
    have hc := patch_connected hr gL.continuous δcont δ0 δr hKU hK hp hconnO
    rw [← dpre] at hc
    have hc' := hc.image φ φ.continuous.continuousOn
    rwa [φ.surjective.image_preimage D] at hc'
  have ee := seam_agree δ0 δr hK hp
  have inEq : D ∩ U = sobRigidEpigraph i R a b ∩ U := by
    apply φ.surjective.preimage_injective
    rw [preimage_inter,preimage_inter,dpre,patch_matches_inside ee]
    ext z
    change (z ∈ strictEpi b ∧ z ∈ W) ↔ (φ.symm (φ z) ∈ strictEpi b ∧ z ∈ W)
    rw [φ.symm_apply_apply]
  have outEq : D ∩ V = Ω ∩ V := by
    apply φ.surjective.preimage_injective
    have vk : φ ⁻¹' V = Kᶜ := by ext z; change φ.symm (φ z) ∉ K ↔ z ∉ K; rw [φ.symm_apply_apply]
    rw [preimage_inter,preimage_inter,dpre,vk,patch_matches_outside ee]
  refine ⟨hoD,hs,bΩ.subset hs,hconnD,?_,inEq,outEq,?_⟩
  · intro x cx nx
    by_cases xu : x ∈ U
    · exact ⟨U,i,R,a,b,L,xu,oU,bL,inEq⟩
    · have xv : x ∈ V := fun xk => xu (by
      have hxU : φ (φ.symm x) ∈ U := hKU xk
      rwa [φ.apply_symm_apply] at hxU)
      have hF : frontier D ∩ V = frontier Ω ∩ V := by
        rw [← frontier_inter_open_inter hoV, outEq, frontier_inter_open_inter hoV]
      have xF : x ∈ frontier D ∩ V := ⟨by rw [frontier,hoD.interior_eq]; exact ⟨cx,nx⟩,xv⟩
      rw [hF] at xF
      have xf := xF.1
      rw [frontier,oΩ.interior_eq] at xf
      obtain ⟨Q,j,T,c,f,M,xq,oq,fL,heq⟩ := ch x xf.1 xf.2
      refine ⟨Q ∩ V,j,T,c,f,M,⟨xq,xv⟩,oq.inter hoV,fL,?_⟩
      calc
        D ∩ (Q ∩ V) = (D ∩ V) ∩ Q := by ext z; simp only [mem_inter_iff]; tauto
        _ = (Ω ∩ V) ∩ Q := by rw [outEq]
        _ = (Ω ∩ Q) ∩ V := by ext z; simp only [mem_inter_iff]; tauto
        _ = sobRigidEpigraph j T c f ∩ (Q ∩ V) := by rw [heq, inter_assoc]
  · intro y hy
    have hy' : φ.symm y ∈ frontier (patch O W Kᶜ b) := by
      rw [← dpre,← φ.preimage_frontier]
      simpa
    obtain ⟨x,hx,hd⟩ := patch_frontier_near_original hoW hC hKU gL.continuous δcont δ0 δr δe hK hp hy'
    refine ⟨φ x,?_,?_⟩
    · rwa [← φ.preimage_frontier] at hx
    · have hh : dist (φ (φ.symm y)) (φ x) ≤ C * e :=
        (hCφ.dist_le_mul (φ.symm y) x).trans (mul_le_mul_of_nonneg_left hd C.coe_nonneg)
      rwa [φ.apply_symm_apply] at hh

#print axioms rigidPatchedDomain_complete
end
end WassersteinHarmonicMapUniqueness
