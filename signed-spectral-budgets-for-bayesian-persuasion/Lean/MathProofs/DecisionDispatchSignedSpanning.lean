import MathProofs.DecisionDispatchSignedMixture
namespace DecisionDispatch
open Matrix Finset
noncomputable section
/-- The first two spectral blocks and one nonzero node from the third
block give 2s+2 distinct signed interpolation nodes. Remaining nodes
are allowed to coincide and retain their positive weights. -/
theorem signed_spec_spanning (s:ℕ) (hs:0<s) (v:ℝ) (hv:0<v):
    ∃ e:Fin (2*s+2)↪((Fin s⊕Fin (s+1))⊕Fin (s+2)),
      Function.Injective (signedSpecNode s v ∘ e):=by
  obtain ⟨j,nz,D,E⟩:=spectral_third_extra_node s hs
  let K:= (Fin s⊕Fin (s+1))⊕Unit
  let f:K→((Fin s⊕Fin (s+1))⊕Fin (s+2)):=Sum.elim Sum.inl (fun _=>Sum.inr j)
  have X:Function.Injective (signedSpecNode s v ∘ f):=by
    intro a b H
    have sv:Real.sqrt v≠0:=ne_of_gt (Real.sqrt_pos.mpr hv)
    rcases a with (a|a)|a <;> rcases b with (b|b)|b
    all_goals simp only [Function.comp_apply,f,Sum.elim_inl,Sum.elim_inr,signedSpecNode] at H
    · exact congrArg (fun i=>Sum.inl (Sum.inl i)) (hermite_spectrum_injective s hs (mul_left_cancel₀ sv H))
    · exact False.elim (hermite_spectral_squared_disjoint s hs a b (by rw [mul_left_cancel₀ sv H]))
    · exact False.elim (D a (mul_left_cancel₀ sv H))
    · exact False.elim (hermite_spectral_squared_disjoint s hs b a (by rw [mul_left_cancel₀ sv H]))
    · exact congrArg (fun i=>Sum.inl (Sum.inr i)) (hermite_spectrum_injective (s+1) (by omega) (mul_left_cancel₀ sv H))
    · exact False.elim (E a (mul_left_cancel₀ sv H))
    · exact False.elim (D b (mul_left_cancel₀ sv H).symm)
    · exact False.elim (E b (mul_left_cancel₀ sv H).symm)
    · exact congrArg Sum.inr (Subsingleton.elim a b)
  have Kc:Fintype.card K=2*s+2:=by simp [K];omega
  let eq:Fin (2*s+2)≃K:= (Fintype.equivFinOfCardEq Kc).symm
  have inj:Function.Injective f:=by intro a b H;apply X;exact congrArg (signedSpecNode s v) H
  refine ⟨⟨f ∘ eq,inj.comp eq.injective⟩,?_⟩
  exact X.comp eq.injective
#print axioms signed_spec_spanning
end
end DecisionDispatch
