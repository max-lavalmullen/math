import MathProofs.OrderValueFourthDirectionStage00
import MathProofs.OrderValueFourthDirectionStage01
import MathProofs.OrderValueFourthDirectionStage02
import MathProofs.OrderValueFourthDirectionStage03
import MathProofs.OrderValueFourthDirectionStage04
import MathProofs.OrderValueFourthDirectionStage05
import MathProofs.OrderValueFourthDirectionStage06
import MathProofs.OrderValueFourthDirectionStage07
import MathProofs.OrderValueFourthDirectionStage08
import MathProofs.OrderValueFourthDirectionStage09
namespace OrderValue
noncomputable section
set_option maxHeartbeats 1500000
theorem fourth_direction_exact (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (u:ℝ→ℝ)(bu:∀ t,0≤t→0≤u t ∧ u t≤1/4):
    h4F (dirA s) (dirB s) dirC (dirD u)=((((289:ℝ)/77)+((-113:ℝ)/462)*s)+(((-1:ℝ)/22)+((1:ℝ)/132)*s)*(u (0:ℝ))+(((-1:ℝ)/22)+((1:ℝ)/132)*s)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s))+((1:ℝ)/24)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s))+(((7:ℝ)/88)+((1:ℝ)/132)*s)*(u (1:ℝ))+((1:ℝ)/12)*(u (((317:ℝ)/77)+((-47:ℝ)/154)*s))+((1:ℝ)/12)*(u (((19:ℝ)/7)+((-1:ℝ)/7)*s))+((1:ℝ)/4)*(u (((289:ℝ)/77)+((-113:ℝ)/462)*s))) ∧
    r4F (dirA s) (dirB s) dirC (dirD u)=((((391:ℝ)/77)+((-57:ℝ)/154)*s)+((1:ℝ)/24)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s))+(((3:ℝ)/88)+((1:ℝ)/66)*s)*(u (1:ℝ))+((1:ℝ)/12)*(u (((557:ℝ)/77)+((-47:ℝ)/77)*s))+((1:ℝ)/12)*(u (((19:ℝ)/7)+((-1:ℝ)/7)*s))+((1:ℝ)/8)*(u (((31:ℝ)/7)+((-2:ℝ)/7)*s))+((1:ℝ)/24)*(u (((821:ℝ)/77)+((-69:ℝ)/77)*s))):=by
  have e000:=fourth_stage_e000 s hr sl su u bu
  have R0:(dirA s) 0=((((24:ℝ)/7)+((-2:ℝ)/7)*s)):=by simpa using e000
  have e001:=fourth_stage_e001 s hr sl su u bu
  have R1:(dirB s) 0=((((-5:ℝ)/7)+((1:ℝ)/7)*s)):=by simpa using e001
  have e002:=fourth_stage_e002 s hr sl su u bu
  have R2:(dirC) 0=((1:ℝ)):=by simpa using e002
  have e003:=fourth_stage_e003 s hr sl su u bu
  have R3:(dirD u) 0=((0:ℝ)+(1:ℝ)*(u (0:ℝ))):=by simpa using e003
  have e004:=fourth_stage_e004 s hr sl su u bu
  have R01:pairF (dirA s) (dirB s)=((((19:ℝ)/7)+((-1:ℝ)/7)*s)):=by unfold pairF; rw [R1]; exact e004
  have e005:=fourth_stage_e005 s hr sl su u bu
  have R02:pairF (dirA s) (dirC)=((((31:ℝ)/7)+((-2:ℝ)/7)*s)):=by unfold pairF; rw [R2]; exact e005
  have e006:=fourth_stage_e006 s hr sl su u bu
  have R03:pairF (dirA s) (dirD u)=((((24:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (0:ℝ))):=by unfold pairF; rw [R3]; exact e006
  have e007:=fourth_stage_e007 s hr sl su u bu
  have R10:pairF (dirB s) (dirA s)=((((-5:ℝ)/7)+((1:ℝ)/7)*s)):=by unfold pairF; rw [R0]; exact e007
  have e008:=fourth_stage_e008 s hr sl su u bu
  have R12:pairF (dirB s) (dirC)=((((557:ℝ)/77)+((-47:ℝ)/77)*s)):=by unfold pairF; rw [R2]; exact e008
  have e009:=fourth_stage_e009 s hr sl su u bu
  have R13:pairF (dirB s) (dirD u)=((((-5:ℝ)/7)+((1:ℝ)/7)*s)):=by unfold pairF; rw [R3]; exact e009
  have e010:=fourth_stage_e010 s hr sl su u bu
  have R20:pairF (dirC) (dirA s)=((1:ℝ)):=by unfold pairF; rw [R0]; exact e010
  have e011:=fourth_stage_e011 s hr sl su u bu
  have R21:pairF (dirC) (dirB s)=((1:ℝ)):=by unfold pairF; rw [R1]; exact e011
  have e012:=fourth_stage_e012 s hr sl su u bu
  have R23:pairF (dirC) (dirD u)=((1:ℝ)):=by unfold pairF; rw [R3]; exact e012
  have e013:=fourth_stage_e013 s hr sl su u bu
  have R30:pairF (dirD u) (dirA s)=((((24:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s))):=by unfold pairF; rw [R0]; exact e013
  have e014:=fourth_stage_e014 s hr sl su u bu
  have R31:pairF (dirD u) (dirB s)=((((-5:ℝ)/7)+((1:ℝ)/7)*s)+(1:ℝ)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s))):=by unfold pairF; rw [R1]; exact e014
  have e015:=fourth_stage_e015 s hr sl su u bu
  have R32:pairF (dirD u) (dirC)=((1:ℝ)+(1:ℝ)*(u (1:ℝ))):=by unfold pairF; rw [R2]; exact e015
  have e016:=fourth_stage_e016 s hr sl su u bu
  have R012:(dirA s) (pairF (dirB s) (dirC))=((((821:ℝ)/77)+((-69:ℝ)/77)*s)):=by rw [R12]; exact e016
  have e017:=fourth_stage_e017 s hr sl su u bu
  have R013:(dirA s) (pairF (dirB s) (dirD u))=((((19:ℝ)/7)+((-1:ℝ)/7)*s)):=by rw [R13]; exact e017
  have e018:=fourth_stage_e018 s hr sl su u bu
  have R021:(dirA s) (pairF (dirC) (dirB s))=((((31:ℝ)/7)+((-2:ℝ)/7)*s)):=by rw [R21]; exact e018
  have e019:=fourth_stage_e019 s hr sl su u bu
  have R023:(dirA s) (pairF (dirC) (dirD u))=((((31:ℝ)/7)+((-2:ℝ)/7)*s)):=by rw [R23]; exact e019
  have e020:=fourth_stage_e020 s hr sl su u bu
  have R031:(dirA s) (pairF (dirD u) (dirB s))=((((19:ℝ)/7)+((-1:ℝ)/7)*s)+(1:ℝ)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s))):=by rw [R31]; exact e020
  have e021:=fourth_stage_e021 s hr sl su u bu
  have R032:(dirA s) (pairF (dirD u) (dirC))=((((31:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (1:ℝ))):=by rw [R32]; exact e021
  have e022:=fourth_stage_e022 s hr sl su u bu
  have R102:(dirB s) (pairF (dirA s) (dirC))=((((31:ℝ)/7)+((-2:ℝ)/7)*s)):=by rw [R02]; exact e022
  have e023:=fourth_stage_e023 s hr sl su u bu
  have R103:(dirB s) (pairF (dirA s) (dirD u))=((((-5:ℝ)/7)+((1:ℝ)/7)*s)+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*(u (0:ℝ))):=by rw [R03]; exact e023
  have e024:=fourth_stage_e024 s hr sl su u bu
  have R120:(dirB s) (pairF (dirC) (dirA s))=((((557:ℝ)/77)+((-47:ℝ)/77)*s)):=by rw [R20]; exact e024
  have e025:=fourth_stage_e025 s hr sl su u bu
  have R123:(dirB s) (pairF (dirC) (dirD u))=((((557:ℝ)/77)+((-47:ℝ)/77)*s)):=by rw [R23]; exact e025
  have e026:=fourth_stage_e026 s hr sl su u bu
  have R130:(dirB s) (pairF (dirD u) (dirA s))=((((-5:ℝ)/7)+((1:ℝ)/7)*s)+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s))):=by rw [R30]; exact e026
  have e027:=fourth_stage_e027 s hr sl su u bu
  have R132:(dirB s) (pairF (dirD u) (dirC))=((((557:ℝ)/77)+((-47:ℝ)/77)*s)+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*(u (1:ℝ))):=by rw [R32]; exact e027
  have e028:=fourth_stage_e028 s hr sl su u bu
  have R201:(dirC) (pairF (dirA s) (dirB s))=((((19:ℝ)/7)+((-1:ℝ)/7)*s)):=by rw [R01]; exact e028
  have e029:=fourth_stage_e029 s hr sl su u bu
  have R203:(dirC) (pairF (dirA s) (dirD u))=((1:ℝ)):=by rw [R03]; exact e029
  have e030:=fourth_stage_e030 s hr sl su u bu
  have R210:(dirC) (pairF (dirB s) (dirA s))=((1:ℝ)):=by rw [R10]; exact e030
  have e031:=fourth_stage_e031 s hr sl su u bu
  have R213:(dirC) (pairF (dirB s) (dirD u))=((1:ℝ)):=by rw [R13]; exact e031
  have e032:=fourth_stage_e032 s hr sl su u bu
  have R230:(dirC) (pairF (dirD u) (dirA s))=((1:ℝ)):=by rw [R30]; exact e032
  have e033:=fourth_stage_e033 s hr sl su u bu
  have R231:(dirC) (pairF (dirD u) (dirB s))=((1:ℝ)):=by rw [R31]; exact e033
  have e034:=fourth_stage_e034 s hr sl su u bu
  have R301:(dirD u) (pairF (dirA s) (dirB s))=((((19:ℝ)/7)+((-1:ℝ)/7)*s)+(1:ℝ)*(u (((19:ℝ)/7)+((-1:ℝ)/7)*s))):=by rw [R01]; exact e034
  have e035:=fourth_stage_e035 s hr sl su u bu
  have R302:(dirD u) (pairF (dirA s) (dirC))=((((31:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (((31:ℝ)/7)+((-2:ℝ)/7)*s))):=by rw [R02]; exact e035
  have e036:=fourth_stage_e036 s hr sl su u bu
  have R310:(dirD u) (pairF (dirB s) (dirA s))=((((-5:ℝ)/7)+((1:ℝ)/7)*s)+(1:ℝ)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s))):=by rw [R10]; exact e036
  have e037:=fourth_stage_e037 s hr sl su u bu
  have R312:(dirD u) (pairF (dirB s) (dirC))=((((557:ℝ)/77)+((-47:ℝ)/77)*s)+(1:ℝ)*(u (((557:ℝ)/77)+((-47:ℝ)/77)*s))):=by rw [R12]; exact e037
  have e038:=fourth_stage_e038 s hr sl su u bu
  have R320:(dirD u) (pairF (dirC) (dirA s))=((1:ℝ)+(1:ℝ)*(u (1:ℝ))):=by rw [R20]; exact e038
  have e039:=fourth_stage_e039 s hr sl su u bu
  have R321:(dirD u) (pairF (dirC) (dirB s))=((1:ℝ)+(1:ℝ)*(u (1:ℝ))):=by rw [R21]; exact e039
  have e040:=fourth_stage_e040 s hr sl su u bu
  have R0123:(dirA s) ((dirB s) (pairF (dirC) (dirD u)))=((((821:ℝ)/77)+((-69:ℝ)/77)*s)):=by rw [R123]; exact e040
  have e041:=fourth_stage_e041 s hr sl su u bu
  have R0132:(dirA s) ((dirB s) (pairF (dirD u) (dirC)))=((((821:ℝ)/77)+((-69:ℝ)/77)*s)+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*(u (1:ℝ))):=by rw [R132]; exact e041
  have e042:=fourth_stage_e042 s hr sl su u bu
  have R0213:(dirA s) ((dirC) (pairF (dirB s) (dirD u)))=((((31:ℝ)/7)+((-2:ℝ)/7)*s)):=by rw [R213]; exact e042
  have e043:=fourth_stage_e043 s hr sl su u bu
  have R0231:(dirA s) ((dirC) (pairF (dirD u) (dirB s)))=((((31:ℝ)/7)+((-2:ℝ)/7)*s)):=by rw [R231]; exact e043
  have e044:=fourth_stage_e044 s hr sl su u bu
  have R0312:(dirA s) ((dirD u) (pairF (dirB s) (dirC)))=((((821:ℝ)/77)+((-69:ℝ)/77)*s)+(1:ℝ)*(u (((557:ℝ)/77)+((-47:ℝ)/77)*s))):=by rw [R312]; exact e044
  have e045:=fourth_stage_e045 s hr sl su u bu
  have R0321:(dirA s) ((dirD u) (pairF (dirC) (dirB s)))=((((31:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (1:ℝ))):=by rw [R321]; exact e045
  have e046:=fourth_stage_e046 s hr sl su u bu
  have R1023:(dirB s) ((dirA s) (pairF (dirC) (dirD u)))=((((31:ℝ)/7)+((-2:ℝ)/7)*s)):=by rw [R023]; exact e046
  have e047:=fourth_stage_e047 s hr sl su u bu
  have R1032:(dirB s) ((dirA s) (pairF (dirD u) (dirC)))=((((31:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (1:ℝ))):=by rw [R032]; exact e047
  have e048:=fourth_stage_e048 s hr sl su u bu
  have R1203:(dirB s) ((dirC) (pairF (dirA s) (dirD u)))=((((557:ℝ)/77)+((-47:ℝ)/77)*s)):=by rw [R203]; exact e048
  have e049:=fourth_stage_e049 s hr sl su u bu
  have R1230:(dirB s) ((dirC) (pairF (dirD u) (dirA s)))=((((557:ℝ)/77)+((-47:ℝ)/77)*s)):=by rw [R230]; exact e049
  have e050:=fourth_stage_e050 s hr sl su u bu
  have R1302:(dirB s) ((dirD u) (pairF (dirA s) (dirC)))=((((31:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (((31:ℝ)/7)+((-2:ℝ)/7)*s))):=by rw [R302]; exact e050
  have e051:=fourth_stage_e051 s hr sl su u bu
  have R1320:(dirB s) ((dirD u) (pairF (dirC) (dirA s)))=((((557:ℝ)/77)+((-47:ℝ)/77)*s)+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*(u (1:ℝ))):=by rw [R320]; exact e051
  have e052:=fourth_stage_e052 s hr sl su u bu
  have R2013:(dirC) ((dirA s) (pairF (dirB s) (dirD u)))=((((19:ℝ)/7)+((-1:ℝ)/7)*s)):=by rw [R013]; exact e052
  have e053:=fourth_stage_e053 s hr sl su u bu
  have R2031:(dirC) ((dirA s) (pairF (dirD u) (dirB s)))=((((19:ℝ)/7)+((-1:ℝ)/7)*s)+(1:ℝ)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s))):=by rw [R031]; exact e053
  have e054:=fourth_stage_e054 s hr sl su u bu
  have R2103:(dirC) ((dirB s) (pairF (dirA s) (dirD u)))=((1:ℝ)):=by rw [R103]; exact e054
  have e055:=fourth_stage_e055 s hr sl su u bu
  have R2130:(dirC) ((dirB s) (pairF (dirD u) (dirA s)))=((1:ℝ)):=by rw [R130]; exact e055
  have e056:=fourth_stage_e056 s hr sl su u bu
  have R2301:(dirC) ((dirD u) (pairF (dirA s) (dirB s)))=((((19:ℝ)/7)+((-1:ℝ)/7)*s)+(1:ℝ)*(u (((19:ℝ)/7)+((-1:ℝ)/7)*s))):=by rw [R301]; exact e056
  have e057:=fourth_stage_e057 s hr sl su u bu
  have R2310:(dirC) ((dirD u) (pairF (dirB s) (dirA s)))=((1:ℝ)):=by rw [R310]; exact e057
  have e058:=fourth_stage_e058 s hr sl su u bu
  have R3012:(dirD u) ((dirA s) (pairF (dirB s) (dirC)))=((((821:ℝ)/77)+((-69:ℝ)/77)*s)+(1:ℝ)*(u (((821:ℝ)/77)+((-69:ℝ)/77)*s))):=by rw [R012]; exact e058
  have e059:=fourth_stage_e059 s hr sl su u bu
  have R3021:(dirD u) ((dirA s) (pairF (dirC) (dirB s)))=((((31:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (((31:ℝ)/7)+((-2:ℝ)/7)*s))):=by rw [R021]; exact e059
  have e060:=fourth_stage_e060 s hr sl su u bu
  have R3102:(dirD u) ((dirB s) (pairF (dirA s) (dirC)))=((((31:ℝ)/7)+((-2:ℝ)/7)*s)+(1:ℝ)*(u (((31:ℝ)/7)+((-2:ℝ)/7)*s))):=by rw [R102]; exact e060
  have e061:=fourth_stage_e061 s hr sl su u bu
  have R3120:(dirD u) ((dirB s) (pairF (dirC) (dirA s)))=((((557:ℝ)/77)+((-47:ℝ)/77)*s)+(1:ℝ)*(u (((557:ℝ)/77)+((-47:ℝ)/77)*s))):=by rw [R120]; exact e061
  have e062:=fourth_stage_e062 s hr sl su u bu
  have R3201:(dirD u) ((dirC) (pairF (dirA s) (dirB s)))=((((19:ℝ)/7)+((-1:ℝ)/7)*s)+(1:ℝ)*(u (((19:ℝ)/7)+((-1:ℝ)/7)*s))):=by rw [R201]; exact e062
  have e063:=fourth_stage_e063 s hr sl su u bu
  have R3210:(dirD u) ((dirC) (pairF (dirB s) (dirA s)))=((1:ℝ)+(1:ℝ)*(u (1:ℝ))):=by rw [R210]; exact e063
  have H01:avgF (dirA s) (dirB s)=((1:ℝ)):=by unfold avgF; rw [R01,R10]; ring
  have H10:avgF (dirB s) (dirA s)=((1:ℝ)):=by unfold avgF; rw [R10,R01]; ring
  have H02:avgF (dirA s) (dirC)=((((19:ℝ)/7)+((-1:ℝ)/7)*s)):=by unfold avgF; rw [R02,R20]; ring
  have H20:avgF (dirC) (dirA s)=((((19:ℝ)/7)+((-1:ℝ)/7)*s)):=by unfold avgF; rw [R20,R02]; ring
  have H03:avgF (dirA s) (dirD u)=((((24:ℝ)/7)+((-2:ℝ)/7)*s)+((1:ℝ)/2)*(u (0:ℝ))+((1:ℝ)/2)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s))):=by unfold avgF; rw [R03,R30]; ring
  have H30:avgF (dirD u) (dirA s)=((((24:ℝ)/7)+((-2:ℝ)/7)*s)+((1:ℝ)/2)*(u (0:ℝ))+((1:ℝ)/2)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s))):=by unfold avgF; rw [R30,R03]; ring
  have H12:avgF (dirB s) (dirC)=((((317:ℝ)/77)+((-47:ℝ)/154)*s)):=by unfold avgF; rw [R12,R21]; ring
  have H21:avgF (dirC) (dirB s)=((((317:ℝ)/77)+((-47:ℝ)/154)*s)):=by unfold avgF; rw [R21,R12]; ring
  have H13:avgF (dirB s) (dirD u)=((((-5:ℝ)/7)+((1:ℝ)/7)*s)+((1:ℝ)/2)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s))):=by unfold avgF; rw [R13,R31]; ring
  have H31:avgF (dirD u) (dirB s)=((((-5:ℝ)/7)+((1:ℝ)/7)*s)+((1:ℝ)/2)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s))):=by unfold avgF; rw [R31,R13]; ring
  have H23:avgF (dirC) (dirD u)=((1:ℝ)+((1:ℝ)/2)*(u (1:ℝ))):=by unfold avgF; rw [R23,R32]; ring
  have H32:avgF (dirD u) (dirC)=((1:ℝ)+((1:ℝ)/2)*(u (1:ℝ))):=by unfold avgF; rw [R32,R23]; ring
  have e064:=fourth_stage_e064 s hr sl su u bu
  have e065:=fourth_stage_e065 s hr sl su u bu
  have e066:=fourth_stage_e066 s hr sl su u bu
  have H012:hF (dirA s) (dirB s) (dirC)=((((289:ℝ)/77)+((-113:ℝ)/462)*s)):=by unfold hF; rw [H12,H20,H01,e064,e065,e066]; ring
  have e067:=fourth_stage_e067 s hr sl su u bu
  have e068:=fourth_stage_e068 s hr sl su u bu
  have e069:=fourth_stage_e069 s hr sl su u bu
  have H013:hF (dirA s) (dirB s) (dirD u)=((1:ℝ)+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*(u (0:ℝ))+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*(u (((24:ℝ)/7)+((-2:ℝ)/7)*s))+((1:ℝ)/6)*(u (((-5:ℝ)/7)+((1:ℝ)/7)*s))+((1:ℝ)/3)*(u (1:ℝ))):=by unfold hF; rw [H13,H30,H01,e067,e068,e069]; ring
  have e070:=fourth_stage_e070 s hr sl su u bu
  have e071:=fourth_stage_e071 s hr sl su u bu
  have e072:=fourth_stage_e072 s hr sl su u bu
  have H023:hF (dirA s) (dirC) (dirD u)=((((19:ℝ)/7)+((-1:ℝ)/7)*s)+((1:ℝ)/6)*(u (1:ℝ))+((1:ℝ)/3)*(u (((19:ℝ)/7)+((-1:ℝ)/7)*s))):=by unfold hF; rw [H23,H30,H02,e070,e071,e072]; ring
  have e073:=fourth_stage_e073 s hr sl su u bu
  have e074:=fourth_stage_e074 s hr sl su u bu
  have e075:=fourth_stage_e075 s hr sl su u bu
  have H123:hF (dirB s) (dirC) (dirD u)=((((317:ℝ)/77)+((-47:ℝ)/154)*s)+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*(u (1:ℝ))+((1:ℝ)/3)*(u (((317:ℝ)/77)+((-47:ℝ)/154)*s))):=by unfold hF; rw [H23,H31,H12,e073,e074,e075]; ring
  have e076:=fourth_stage_e076 s hr sl su u bu
  have e077:=fourth_stage_e077 s hr sl su u bu
  have e078:=fourth_stage_e078 s hr sl su u bu
  have e079:=fourth_stage_e079 s hr sl su u bu
  constructor
  · unfold h4F
    rw [H123,H023,H013,H012,e076,e077,e078,e079]
    ring
  · unfold r4F
    rw [R0123,R0132,R0213,R0231,R0312,R0321,R1023,R1032,R1203,R1230,R1302,R1320,R2013,R2031,R2103,R2130,R2301,R2310,R3012,R3021,R3102,R3120,R3201,R3210]
    ring
#print axioms fourth_direction_exact
end
end OrderValue
