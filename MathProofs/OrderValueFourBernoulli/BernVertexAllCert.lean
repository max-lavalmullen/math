import MathProofs.OrderValueFourBernoulli.BernVertexAllCover
namespace FourBernoulliIntervals
open OrderValue
noncomputable section

inductive BernAllVtxCert
 | sym | patch
 | vertex (m : Nat)
 | splitE (l r : BernAllVtxCert)
 | splitP (l r : BernAllVtxCert)
 | splitQ (l r : BernAllVtxCert)
 | splitZ (l r : BernAllVtxCert)

def BernAllVtxCert.check (C : Eq4AllBox) : BernAllVtxCert → Bool
 | .sym => decide (C.p.hi<C.q.lo ∨ C.q.hi<C.e.lo ∨ 281474976710656<C.p.lo+C.z.lo)
 | .patch => decide (C.e.hi≤8796093022208 ∧
      233096465088512≤C.p.lo ∧ C.p.hi≤241892558110720 ∧
      171523813933056≤C.q.lo ∧ C.q.hi≤184717953466368 ∧ C.z.hi≤8796093022208)
 | .vertex m => decide (0≤C.e.lo ∧ C.e.hi≤281474976710656 ∧
      0≤C.p.lo ∧ C.p.hi≤281474976710656 ∧
      0≤C.q.lo ∧ C.q.hi≤281474976710656 ∧ 0≤C.z.lo ∧ C.z.hi≤281474976710656) && bernVertexCheck (eq4AllVtxQBox C) m
 | .splitE l r => l.check (AllEL C) && r.check (AllER C)
 | .splitP l r => l.check (AllPL C) && r.check (AllPR C)
 | .splitQ l r => l.check (AllQL C) && r.check (AllQR C)
 | .splitZ l r => l.check (AllZL C) && r.check (AllZR C)

theorem BernAllVtxCert.sound (t : BernAllVtxCert) (C : Eq4AllBox) (h : t.check C=true) : eq4AllCover C := by
  induction t generalizing C with
  | sym => exact eq4_all_cover_sym (by simpa [BernAllVtxCert.check] using h)
  | patch =>
    simp only [BernAllVtxCert.check,decide_eq_true_eq] at h
    exact eq4_all_cover_patch h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  | vertex m =>
    simp only [BernAllVtxCert.check,Bool.and_eq_true,decide_eq_true_eq] at h
    exact eq4AllVtx_cover h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2.1
      h.1.2.2.2.2.1 h.1.2.2.2.2.2.1 h.1.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2 h.2
  | splitE l r hl hr =>
    simp only [BernAllVtxCert.check,Bool.and_eq_true] at h
    exact eq4_all_joinE (hl _ h.1) (hr _ h.2)
  | splitP l r hl hr =>
    simp only [BernAllVtxCert.check,Bool.and_eq_true] at h
    exact eq4_all_joinP (hl _ h.1) (hr _ h.2)
  | splitQ l r hl hr =>
    simp only [BernAllVtxCert.check,Bool.and_eq_true] at h
    exact eq4_all_joinQ (hl _ h.1) (hr _ h.2)

  | splitZ l r hl hr =>
    simp only [BernAllVtxCert.check,Bool.and_eq_true] at h
    exact eq4_all_joinZ (hl _ h.1) (hr _ h.2)

#print axioms BernAllVtxCert.sound
end
end FourBernoulliIntervals
