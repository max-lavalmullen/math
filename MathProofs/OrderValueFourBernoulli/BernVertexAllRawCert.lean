import MathProofs.OrderValueFourBernoulli.BernVertexAllCert
import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCover
namespace FourBernoulliIntervals
open OrderValue
noncomputable section

def BernAllVtxCert.rawCheck (C : Eq4AllBox) : BernAllVtxCert → Bool
 | .sym => decide (C.p.hi<C.q.lo ∨ C.q.hi<C.e.lo ∨ 281474976710656<C.p.lo+C.z.lo)
 | .patch => decide (C.e.hi≤8796093022208 ∧
      233096465088512≤C.p.lo ∧ C.p.hi≤241892558110720 ∧
      171523813933056≤C.q.lo ∧ C.q.hi≤184717953466368 ∧ C.z.hi≤8796093022208)
 | .vertex m => decide (0≤C.e.lo ∧ C.e.hi≤281474976710656 ∧
      0≤C.p.lo ∧ C.p.hi≤281474976710656 ∧
      0≤C.q.lo ∧ C.q.hi≤281474976710656 ∧ 0≤C.z.lo ∧ C.z.hi≤281474976710656) && bernRawVertexCheck (eq4AllVtxIBox C) m
 | .splitE l r => l.rawCheck (AllEL C) && r.rawCheck (AllER C)
 | .splitP l r => l.rawCheck (AllPL C) && r.rawCheck (AllPR C)
 | .splitQ l r => l.rawCheck (AllQL C) && r.rawCheck (AllQR C)
 | .splitZ l r => l.rawCheck (AllZL C) && r.rawCheck (AllZR C)

theorem BernAllVtxCert.rawSound (t : BernAllVtxCert) (C : Eq4AllBox) (h : t.rawCheck C=true) : eq4AllCover C := by
  induction t generalizing C with
  | sym => exact eq4_all_cover_sym (by simpa [BernAllVtxCert.rawCheck] using h)
  | patch =>
    simp only [BernAllVtxCert.rawCheck,decide_eq_true_eq] at h
    exact eq4_all_cover_patch h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  | vertex m =>
    simp only [BernAllVtxCert.rawCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    exact eq4AllRaw_cover h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2.1
      h.1.2.2.2.2.1 h.1.2.2.2.2.2.1 h.1.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2 h.2
  | splitE l r hl hr =>
    simp only [BernAllVtxCert.rawCheck,Bool.and_eq_true] at h
    exact eq4_all_joinE (hl _ h.1) (hr _ h.2)
  | splitP l r hl hr =>
    simp only [BernAllVtxCert.rawCheck,Bool.and_eq_true] at h
    exact eq4_all_joinP (hl _ h.1) (hr _ h.2)
  | splitQ l r hl hr =>
    simp only [BernAllVtxCert.rawCheck,Bool.and_eq_true] at h
    exact eq4_all_joinQ (hl _ h.1) (hr _ h.2)

  | splitZ l r hl hr =>
    simp only [BernAllVtxCert.rawCheck,Bool.and_eq_true] at h
    exact eq4_all_joinZ (hl _ h.1) (hr _ h.2)

#print axioms BernAllVtxCert.rawSound
end
end FourBernoulliIntervals
