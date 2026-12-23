import MathProofs.OrderValueSharpGlobal.Core.FastDivision2
import MathProofs.OrderValueSharpGlobal.Core.FastProduct
import MathProofs.OrderValueSharpGlobal.Core.FastHalf
import MathProofs.OrderValueSharpGlobal.Core.PackedDual
namespace SharpIntervals
open OrderValueDyadic

def capBoxesFast (C : CapsRegion) : CapBoxes :=
  let b := C.b
  let ka := C.ka
  let a := mulFast b ka
  let ba := mulFast b (sub uno ka)
  let cb := sub uno b
  let ca := sub uno a
  let x := mulFast a C.kx
  let y := mulFast a C.ky
  let z := mulFast a C.kz
  let dp := mulFast C.kp (inf (inf (mulFast a (sub uno C.kx)) cb) (mulFast (mulFast ka C.kx) cb))
  let du := mulFast C.ku (inf (inf (sup zer (sub b y)) ca) (mulFast C.ky ca))
  let dv := mulFast C.kv (inf (inf (sup zer (sub b z)) ba) (mulFast C.kz ba))
  let p := add x dp
  let u := add y du
  let v := add z dv
  let Y := mulFast a (sub uno C.ky)
  let Z := mulFast a (sub uno C.kz)
  let W := sub (mulFast x cb) (mulFast b dp)
  let D := sub (mulFast ba C.kz) dv
  ⟨a,b,x,y,z,p,u,v,Y,Z,W,D⟩

theorem capBoxesFast_eq (C : CapsRegion) : capBoxesFast C = capBoxes C := by
  simp only [capBoxesFast, capBoxes, mulFast_eq, halfFast_eq, divFast_eq]

#print axioms capBoxesFast_eq

def rInputsFast (C : CapsRegion) : RInputs :=
  let M := capBoxesFast C
  let a := M.a
  let b := M.b
  let cb := sub uno b
  let ca := sub uno a
  let ba := mulFast b (sub uno C.ka)
  let dp := mulFast C.kp (inf (inf (mulFast a (sub uno C.kx)) cb) (mulFast (mulFast C.ka C.kx) cb))
  let du := mulFast C.ku (inf (inf (sup zer (sub b M.y)) ca) (mulFast C.ky ca))
  let dv := mulFast C.kv (inf (inf (sup zer (sub b M.z)) ba) (mulFast C.kz ba))
  let E := cut (sub b M.u) (sub (add ba M.Y) du)
  let V := cut (sub b M.v) (sub (add ba M.Z) dv)
  let d2 := sub M.z M.p
  let d3 := cut (sub M.y M.x) (mulFast a (sub C.ky C.kx))
  let t2 := cut (halfFast (add (sub a M.p) M.Z)) (add (halfFast d2) M.Z)
  let t3 := cut (halfFast (sub (add a M.Y) M.x)) (add (halfFast d3) M.Y)
  let s := cut (divFast dp cb) (mulFast C.kp (inf (divFast (inf (mulFast a (sub uno C.kx)) cb) cb) (mulFast C.ka C.kx)))
  let S2 := cut (divFast du ca) (mulFast C.ku (inf (divFast (inf (sup zer (sub b M.y)) ca) ca) C.ky))
  let S3 := cut (divFast dv ba) (mulFast C.kv C.kz)
  let D := add ba M.Y
  let loss := add cb V
  ⟨a,b,M.p,E,V,s,S2,S3,t2,t3,d2,d3,D,ca,loss,ba,cb⟩

theorem rInputsFast_eq (C : CapsRegion) : rInputsFast C = rInputs C := by
  simp only [rInputsFast, rInputs, mulFast_eq, halfFast_eq, divFast_eq, capBoxesFast_eq]

#print axioms rInputsFast_eq

def hingeBandFast (B₀ t q d e k : B) : B :=
  sup zer (sup (neg (mulFast (add e k) B₀))
    (divFast (mulFast (sub d (mulFast e t)) B₀) (add q t)))

theorem hingeBandFast_eq (B₀ t q d e k : B) : hingeBandFast B₀ t q d e k = hingeBand B₀ t q d e k := by
  simp only [hingeBandFast, hingeBand, mulFast_eq, halfFast_eq, divFast_eq, capBoxesFast_eq, rInputsFast_eq]

#print axioms hingeBandFast_eq

def thirdBandFast (B₃ c t q d e k b : B) : B :=
  inf (sub (add (hingeBandFast B₃ t q d e zer) (mulFast e c)) k)
      (sub (add (hingeBandFast B₃ t q d e k) (mulFast e c)) (mulFast k (add b t)))

theorem thirdBandFast_eq (B₃ c t q d e k b : B) : thirdBandFast B₃ c t q d e k b = thirdBand B₃ c t q d e k b := by
  simp only [thirdBandFast, thirdBand, mulFast_eq, halfFast_eq, divFast_eq, capBoxesFast_eq, rInputsFast_eq, hingeBandFast_eq]

#print axioms thirdBandFast_eq

def dualBandFast (I : RInputs) (ZZ K : B) : B :=
  let α := halfFast (mulFast K (sub uno I.s))
  let e := sub α I.s
  let f := add α I.s
  let B₃ := add (add I.cb I.gap) ZZ
  let H := fun u => hingeBandFast I.dom I.t2 I.q I.d2 u K
  let T := fun u => thirdBandFast B₃ I.cb I.t3 I.gap I.d3 u K I.b
  sub (sup (add (H e) (T f)) (add (H f) (T e)))
    (mulFast K (add (sub (add (rat 2 1) I.A) I.p) I.t2))

theorem dualBandFast_eq (I : RInputs) (ZZ K : B) : dualBandFast I ZZ K = dualBand I ZZ K := by
  simp only [dualBandFast, dualBand, mulFast_eq, halfFast_eq, divFast_eq, capBoxesFast_eq, rInputsFast_eq, hingeBandFast_eq, thirdBandFast_eq]

#print axioms dualBandFast_eq

def dualLeafFast (C : CapsRegion) : Bool :=
  let I := rInputsFast C
  rGuards I && decide (0 < (add I.gap I.t3).lo) &&
    decide ((dualBandFast I (capBoxesFast C).Z rationalK).hi ≤ 0)

theorem dualLeafFast_eq (C : CapsRegion) : dualLeafFast C = dualLeaf C := by
  simp only [dualLeafFast, dualLeaf, mulFast_eq, halfFast_eq, divFast_eq, capBoxesFast_eq, rInputsFast_eq, hingeBandFast_eq, thirdBandFast_eq, dualBandFast_eq]

#print axioms dualLeafFast_eq

def looseIntervalFast (d E V Dom q t s a S2 : B) : B :=
  let e := sub a s
  let den := add q t
  let J2 := inf (mulFast d S2) (mulFast d (divFast E t))
  let base := sub J2 (mulFast e E)
  let D := sub d (mulFast e t)
  let L := if 0 ≤ e.lo ∧ 0 ≤ D.lo then inf base (divFast (mulFast D Dom) den) else base
  sub L (mulFast e V)

theorem looseIntervalFast_eq (d E V Dom q t s a S2 : B) : looseIntervalFast d E V Dom q t s a S2 = looseInterval d E V Dom q t s a S2 := by
  simp only [looseIntervalFast, looseInterval, mulFast_eq, halfFast_eq, divFast_eq, capBoxesFast_eq, rInputsFast_eq, hingeBandFast_eq, thirdBandFast_eq, dualBandFast_eq, dualLeafFast_eq]

#print axioms looseIntervalFast_eq

def jBandFast (I : RInputs) (YY K : B) : B :=
  let alpha := halfFast (mulFast K (sub uno I.s))
  let e := sub alpha I.s
  let ep := add alpha I.s
  let den := add I.q I.t2
  let peak := divFast (mulFast I.d2 I.dom) den
  let station := divFast (mulFast I.dom I.t2) den
  let opt := fun z => sup zer (sup (neg (mulFast z I.dom)) (sub peak (mulFast z station)))
  let j2 := inf (mulFast I.d2 I.S2) (mulFast I.d2 (divFast I.E I.t2))
  let direct := sub (add j2 (mulFast I.s (absBox (sub I.E I.V)))) (mulFast alpha (add I.E I.V))
  let best := sup (sub (opt e) (mulFast ep I.V)) (sub (opt ep) (mulFast e I.V))
  let loose := looseIntervalFast I.d2 I.E I.V I.dom I.q I.t2 I.s alpha I.S2
  let first := min direct.hi (min best.hi loose.hi)
  let two := rat 2 1
  let thirdB := cut (mulFast (sub two (divFast (mulFast two YY) I.t3)) I.loss) (mulFast (divFast I.d3 I.t3) I.loss)
  let third := inf (mulFast I.d3 I.S3) thirdB
  let h2 := add (add uno I.t2) (sup zer (sub I.E (mulFast I.S2 I.t2)))
  let h3 := sup uno (add (add I.b I.t3) (sup zer (sub (add (sub uno I.b) I.V) (mulFast I.S3 I.t3))))
  sub (add ⟨first,first⟩ third) (mulFast K (add (add (sub (add uno I.A) I.p) h2) h3))

theorem jBandFast_eq (I : RInputs) (YY K : B) : jBandFast I YY K = jBand I YY K := by
  simp only [jBandFast, jBand, mulFast_eq, halfFast_eq, divFast_eq, capBoxesFast_eq, rInputsFast_eq, hingeBandFast_eq, thirdBandFast_eq, dualBandFast_eq, dualLeafFast_eq, looseIntervalFast_eq]

#print axioms jBandFast_eq

def strongLeafFast (C : CapsRegion) : Bool :=
  let I := rInputsFast C
  rGuards I && decide ((jBandFast I (capBoxesFast C).Y rationalK).hi ≤ 0)

theorem strongLeafFast_eq (C : CapsRegion) : strongLeafFast C = strongLeaf C := by
  simp only [strongLeafFast, strongLeaf, mulFast_eq, halfFast_eq, divFast_eq, capBoxesFast_eq, rInputsFast_eq, hingeBandFast_eq, thirdBandFast_eq, dualBandFast_eq, dualLeafFast_eq, looseIntervalFast_eq, jBandFast_eq]

#print axioms strongLeafFast_eq

def fastChecks (R : Region) : DualCert → Bool
  | .old => decide (0 ≤ tightMargin 10000000000 1769950275 (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) (R 6) (R 7))
  | .stronger => strongLeafFast (capsSharp R)
  | .analytic => analyticLeaf (capsSharp R)
  | .dual => dualLeafFast (capsSharp R)
  | .split i l r => fastChecks (cutBox R i).1 l && fastChecks (cutBox R i).2 r

theorem fastChecks_eq (R : Region) (t : DualCert) : fastChecks R t = dualChecks R t := by
  induction t generalizing R <;> simp_all only [fastChecks, dualChecks, dualLeafFast_eq,strongLeafFast_eq]

def packedFast (R : Region) (s : String) : Bool :=
  match scan 65 s.toList with
  | some (t,[]) => fastChecks R t
  | _ => false

theorem packedFast_cover {R : Region} {s : String} (h : packedFast R s = true) : DualCoverBox R := by
  apply packedChecks_cover (s:=s)
  simpa only [packedFast,packedChecks,fastChecks_eq] using h

#print axioms packedFast_cover
end SharpIntervals
