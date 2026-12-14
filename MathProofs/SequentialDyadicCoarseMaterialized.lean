import MathProofs.SequentialDyadicCoarseReplay

/-! Materialize the independent tables as indexed arrays once. The proof
links lookup back to the finite equations, not to the array compiler. -/
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 900000

def cacheFin {T : Type} {n : ℕ} (f : Fin n → T) : Fin n → T :=
  let a := Array.ofFn f
  fun i ↦ a[i.val]'(by simpa [a] using i.isLt)

@[simp] theorem cacheFin_apply {T : Type} {n : ℕ} (f : Fin n → T) (i : Fin n) :
    cacheFin f i = f i := by simp [cacheFin]

def offsetEncode (p : PanelOffset) : Fin 20 :=
  ⟨p.1.val*2 + if p.2 then 1 else 0, by
    have h := p.1.isLt
    cases p.2 <;> simp <;> omega⟩

def offsetDecode (i : Fin 20) : PanelOffset :=
  (⟨i.val/2,by have h := i.isLt; omega⟩,i.val%2 == 1)

@[simp] theorem offsetDecode_encode (p : PanelOffset) : offsetDecode (offsetEncode p) = p := by
  rcases p with ⟨j,t⟩
  cases t <;> simp [offsetDecode,offsetEncode,Fin.ext_iff] <;> omega

def cacheOffset {T : Type} (f : PanelOffset → T) : PanelOffset → T :=
  let a := cacheFin (fun i : Fin 20 ↦ f (offsetDecode i))
  fun p ↦ a (offsetEncode p)

@[simp] theorem cacheOffset_apply {T : Type} (f : PanelOffset → T) (p : PanelOffset) :
    cacheOffset f p = f p := by simp [cacheOffset]

def fillCoarsePhase (C : DyadicBox) : GridExpLookupN 36 35 :=
  { coarse := cacheFin fun j ↦ cacheFin fun k ↦ (gridCoarseN C j k).getD (integer 0)
    timeToOffset := cacheFin fun j ↦ cacheOffset fun β ↦ (gridTimeToOffsetN 35 C j β).getD (integer 0)
    observationToOffset := cacheFin fun k ↦ cacheOffset fun α ↦ (gridObsToOffsetN 36 C k α).getD (integer 0)
    offsets := cacheOffset fun α ↦ cacheOffset fun β ↦ (gridOffsetPairN 36 35 C α β).getD (integer 0) }

def fillCoarseZero (B W : DyadicBox) : ZeroCoarseLookup :=
  let t := cacheFin (fun j ↦ cacheOffset fun α ↦ (coarseTimeQ B W (j,α)).getD (integer 0))
  let tw := cacheFin (fun j ↦ cacheOffset fun α ↦ coarseTimeWeight (j,α))
  let z := cacheFin (fun k ↦ cacheOffset fun β ↦ (coarseObsWeight (k,β)).getD (integer 0))
  { phase := fillCoarsePhase B.neg
    kInput := fun p ↦ t p.1 p.2
    timeWeight := fun p ↦ tw p.1 p.2
    obsWeight := fun q ↦ z q.1 q.2 }

structure CoarseFillGuards (B W : DyadicBox) : Prop where
  coarse : ∀ j : Fin 36, ∀ k : Fin 35, (gridCoarseN B.neg j k).isSome = true
  timeToOffset : ∀ j : Fin 36, ∀ β, (gridTimeToOffsetN 35 B.neg j β).isSome = true
  obsToOffset : ∀ k : Fin 35, ∀ α, (gridObsToOffsetN 36 B.neg k α).isSome = true
  pair : ∀ α β, (gridOffsetPairN 36 35 B.neg α β).isSome = true
  time : ∀ p, (coarseTimeQ B W p).isSome = true
  obs : ∀ q, (coarseObsWeight q).isSome = true

private theorem replay_isSome {T : Type} {o : Option T} (h : o.isSome = true) (d : T) :
    o = some (o.getD d) := by
  cases o <;> simp_all

theorem fillCoarseZero_valid {B W : DyadicBox} {b w : ℝ}
    (hb : B.Holds b) (hw : W.Holds w) (hg : CoarseFillGuards B W) :
    (fillCoarseZero B W).Valid b w := by
  apply ZeroCoarseLookup.valid_of_replay hb hw
  · apply GridExpLookupN.valid_of_replay (by decide : 0 < 36) (by decide : 0 < 35)
      (by decide) (by decide) (holds_neg hb)
    · intro j k
      simpa [fillCoarseZero,fillCoarsePhase] using replay_isSome (hg.coarse j k) (integer 0)
    · intro j β
      simpa [fillCoarseZero,fillCoarsePhase] using replay_isSome (hg.timeToOffset j β) (integer 0)
    · intro k α
      simpa [fillCoarseZero,fillCoarsePhase] using replay_isSome (hg.obsToOffset k α) (integer 0)
    · intro α β
      simpa [fillCoarseZero,fillCoarsePhase] using replay_isSome (hg.pair α β) (integer 0)
  · rintro ⟨j,p⟩
    simpa [fillCoarseZero] using replay_isSome (hg.time (j,p)) (integer 0)
  · rintro ⟨j,p⟩
    simp [fillCoarseZero]
  · rintro ⟨k,q⟩
    simpa [fillCoarseZero] using replay_isSome (hg.obs (k,q)) (integer 0)

#print axioms cacheFin_apply
#print axioms fillCoarseZero_valid
end MathProofs.SequentialRobustLearning
