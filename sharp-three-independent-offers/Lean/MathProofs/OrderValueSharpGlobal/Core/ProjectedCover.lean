import MathProofs.OrderValueSharpGlobal.Core.ExtendedEvidence
namespace SharpIntervals
open OrderValueDyadic
noncomputable section

/-- Inclusion of closed dyadic boxes, certified by integer endpoints. -/
def intervalIn (A B : SharpIntervals.B) : Bool :=
  decide (B.lo ≤ A.lo) && decide (A.hi ≤ B.hi)

theorem inside_intervalIn {A B : SharpIntervals.B} {x : ℝ} (h : Inside A x)
    (ok : intervalIn A B = true) : Inside B x := by
  simp only [intervalIn,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨(val_mon ok.1).trans h.1,h.2.trans (val_mon ok.2)⟩

def sixIn (A B : SixBox) : Bool :=
  intervalIn A.b B.b && intervalIn A.ka B.ka &&
  intervalIn A.kx B.kx && intervalIn A.ky B.ky &&
  intervalIn A.kz B.kz && intervalIn A.kp B.kp

def promoteSix (C : SixBox) (R : Region) : CapsRegion :=
  ⟨C.b,C.ka,C.kx,C.ky,C.kz,C.kp,(capsSharp R).ku,(capsSharp R).kv⟩

theorem promote_contains {C : SixBox} {R : Region} {r : Raw}
    (hr : In R (rawPoint r)) (ok : sixIn (sixOf (capsSharp R)) C = true) :
    Contains (promoteSix C R) r := by
  simp only [sixIn,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩ := ok
  have H := capsSharp_contains hr
  exact ⟨inside_intervalIn H.b h0,inside_intervalIn H.ka h1,
    inside_intervalIn H.kx h2,inside_intervalIn H.ky h3,
    inside_intervalIn H.kz h4,inside_intervalIn H.kp h5,H.ku,H.kv⟩

theorem projected_center_cover {C : SixBox} {R : Region}
    (ok : centerCheck C = true) (incl : sixIn (sixOf (capsSharp R)) C = true) :
    ExtendedCoverBox R := by
  intro r hr
  exact Or.inl (Or.inr ⟨promoteSix C R,promote_contains hr incl,ok⟩)

theorem projected_reparam_cover {C : SixBox} {R : Region}
    (ok : reparamCheck C = true) (incl : sixIn (sixOf (capsSharp R)) C = true) :
    ExtendedCoverBox R := by
  intro r hr
  exact Or.inr ⟨promoteSix C R,promote_contains hr incl,ok⟩

/-- An already checked old rectangle also covers any coordinatewise subbox. -/
def regionIn (A B : Region) : Bool :=
  (List.finRange 8).all fun i => intervalIn (A i) (B i)

theorem regionIn_sound {A B : Region} (ok : regionIn A B = true) :
    ∀ x : Fin 8 → ℝ, In A x → In B x := by
  intro x hx i
  have O := List.all_eq_true.mp ok i (List.mem_finRange i)
  simp only [intervalIn,Bool.and_eq_true,decide_eq_true_eq] at O
  have H := hx i
  change (↑(scaled (A i).lo) : ℝ) ≤ x i ∧ x i ≤ (↑(scaled (A i).hi) : ℝ) at H
  change (↑(scaled (B i).lo) : ℝ) ≤ x i ∧ x i ≤ (↑(scaled (B i).hi) : ℝ)
  have L : (↑(scaled (B i).lo) : ℝ) ≤ (↑(scaled (A i).lo) : ℝ) := by exact_mod_cast scaled_mono O.1
  have U : (↑(scaled (A i).hi) : ℝ) ≤ (↑(scaled (B i).hi) : ℝ) := by exact_mod_cast scaled_mono O.2
  exact ⟨L.trans H.1,H.2.trans U⟩

theorem stability_subbox {A B : Region} (h : StabilityCoverBox B)
    (incl : regionIn A B = true) : ExtendedCoverBox A := by
  intro r hr
  exact Or.inl (Or.inl (h r (regionIn_sound incl _ hr)))

#print axioms inside_intervalIn
#print axioms projected_center_cover
#print axioms projected_reparam_cover
#print axioms stability_subbox
end
end SharpIntervals
