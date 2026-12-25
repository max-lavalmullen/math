import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section

/-- The normalized scaled-loss deficit of the conservative constructive
bound, expressed only in variables with finite limits. -/
def normalized_witness_deficit (u v w A e er:ℝ):ℝ:=
  let D:ℝ:=(1+u^2)*(1+2*u^2)
  (3*u+2*u^3+D/(5*v)+er+(1-e)*(v-u)/2+
      (1-e)*(2*(1+u^2)+1-A)*w+A/v)/(D*(5/2+u/(2*v)))

theorem normalized_witness_deficit_identity (r z A e:ℝ)(rp:0<r)(zp:0<z)(Ap:0≤A):
    let m:=r^2
    let N:ℝ:=(m+1)*(m+2)
    let S:ℝ:=(1-e)*(m-(z-1)/2-2*(m+1)/(A+1)-(m-A)/(A+1))-A/z
    r*(2/5 - m*S/(N*(5/2+1/(2*z)))) =
      normalized_witness_deficit (1/r) (z/r) (r/(A+1)) (A/r^2) e (e*r):=by
  dsimp [normalized_witness_deficit]
  field_simp [rp.ne',zp.ne',show A+1≠0 by linarith]
  <;> ring

theorem normalized_witness_deficit_limit {ι:Type*}{l:Filter ι}
    {u v w A e er:ι→ℝ}{c:ℝ}(cp:0<c)
    (hu:Tendsto u l (𝓝 0))(hv:Tendsto v l (𝓝 c))(hw:Tendsto w l (𝓝 0))
    (hA:Tendsto A l (𝓝 0))(he:Tendsto e l (𝓝 0))(her:Tendsto er l (𝓝 0)):
    Tendsto (fun i=>normalized_witness_deficit (u i) (v i) (w i) (A i) (e i) (er i)) l
      (𝓝 (c/5+2/(25*c))) :=by
  let D (i:ι):ℝ:=(1+(u i)^2)*(1+2*(u i)^2)
  have du:Tendsto (fun i=>(u i)^2) l (𝓝 0):=by simpa using hu.pow 2
  have dD:Tendsto D l (𝓝 1):=by
    convert (tendsto_const_nhds.add du).mul (tendsto_const_nhds.add (tendsto_const_nhds.mul du)) using 1 <;> norm_num
  have p1:Tendsto (fun i=>3*u i+2*(u i)^3) l (𝓝 0):=by
    convert (tendsto_const_nhds.mul hu).add (tendsto_const_nhds.mul (hu.pow 3)) using 1 <;> norm_num
  have p2:Tendsto (fun i=>D i/(5*v i)) l (𝓝 (1/(5*c))):=dD.div (tendsto_const_nhds.mul hv) (by positivity)
  have p3:Tendsto (fun i=>(1-e i)*(v i-u i)/2) l (𝓝 (c/2)):=by
    convert ((tendsto_const_nhds.sub he).mul (hv.sub hu)).div_const (2:ℝ) using 1 <;> ring
  have p4:Tendsto (fun i=>(1-e i)*(2*(1+(u i)^2)+1-A i)*w i) l (𝓝 0):=by
    convert ((tendsto_const_nhds.sub he).mul ((tendsto_const_nhds.mul (tendsto_const_nhds.add du)).add tendsto_const_nhds |>.sub hA)).mul hw using 1 <;> norm_num
  have p5:Tendsto (fun i=>A i/v i) l (𝓝 0):=by simpa using hA.div hv cp.ne'
  have num:Tendsto (fun i=>3*u i+2*(u i)^3+D i/(5*v i)+er i+(1-e i)*(v i-u i)/2+(1-e i)*(2*(1+(u i)^2)+1-A i)*w i+A i/v i) l (𝓝 (1/(5*c)+c/2)):=by
    convert (((((p1.add p2).add her).add p3).add p4).add p5) using 1 <;> ring
  have den:Tendsto (fun i=>D i*(5/2+u i/(2*v i))) l (𝓝 (5/2:ℝ)):=by
    have two:Tendsto (fun i=>2*v i) l (𝓝 (2*c)):=tendsto_const_nhds.mul hv
    have I:Tendsto (fun i=>u i/(2*v i)) l (𝓝 0):=by simpa using hu.div two (by positivity : 2*c≠0)
    have J:Tendsto (fun i=>5/2+u i/(2*v i)) l (𝓝 (5/2:ℝ)):=by simpa using (tendsto_const_nhds (x:=(5/2:ℝ))).add I
    simpa using dD.mul J
  convert num.div den (by norm_num: (5/2:ℝ)≠0) using 1
  congr 1;field_simp;ring

#print axioms normalized_witness_deficit_identity
#print axioms normalized_witness_deficit_limit
end
end HeterogeneousSure
end OrderValue
