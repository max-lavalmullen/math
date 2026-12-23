import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk050_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 50 0 12 = some ⟨4197331466103902526849681208908169172,13998074722177020501580753428065657210⟩ := by decide +kernel
theorem chunk050_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 50 12 12 = some ⟨25580922913607071533504559306082865992,57365396046240820853496810238489264221⟩ := by decide +kernel
theorem chunk050_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 50 24 12 = some ⟨47429023007348099329410642473106157715,88139066880614773892656006235195647073⟩ := by decide +kernel
theorem chunk050_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 50 36 12 = some ⟨55682066766568412803913804976653497157,94267586397787496565185384575295273260⟩ := by decide +kernel
theorem chunk050_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 50 48 12 = some ⟨48794143653475878829374186337201595291,78249116669312053511739298877459239309⟩ := by decide +kernel
theorem chunk050_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 50 60 12 = some ⟨33489856231002207996258348591326983150,51393821051793119862769764314272827758⟩ := by decide +kernel
theorem chunk050_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 50 72 12 = some ⟨18509503842372866736384916731014980298,27196630797015162724636168631723740848⟩ := by decide +kernel
theorem chunk050_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 50 84 12 = some ⟨8355262382874464567397753767483868708,11963784538069374874250934518329993478⟩ := by decide +kernel
theorem chunk050_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 50 96 12 = some ⟨2988721150205742533380955006482902265,4731888069711764960526984710726545087⟩ := by decide +kernel
theorem chunk050_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 50 108 12 = some ⟨911525998614775440523880932000038243,1625770512591512508629432308030357259⟩ := by decide +kernel
theorem chunk050_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 50 120 12 = some ⟨242391668311494068334298652872310713,487346967830044074819608798615894899⟩ := by decide +kernel
theorem chunk050_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 50 132 12 = some ⟨57024381746521743726033910529701932,128521569717214897145652459909993028⟩ := by decide +kernel

theorem row050 : row 50 = some (R 50) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk050_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 50 120 12 12 chunk050_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 50 108 12 24 chunk050_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 50 96 12 36 chunk050_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 50 84 12 48 chunk050_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 50 72 12 60 chunk050_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 50 60 12 72 chunk050_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 50 48 12 84 chunk050_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 50 36 12 96 chunk050_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 50 24 12 108 chunk050_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 50 12 12 120 chunk050_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 50 0 12 132 chunk050_00 h01
  exact h00
theorem chunk051_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 51 0 12 = some ⟨3959485863424522365708471192746423751,13283085403296498921152319981014907803⟩ := by decide +kernel
theorem chunk051_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 51 12 12 = some ⟨24065342657258290193415649973720065363,54606159382836100176709889768342572713⟩ := by decide +kernel
theorem chunk051_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 51 24 12 = some ⟨44854250341985623183820870712869236802,84573892310597775627225836570222088398⟩ := by decide +kernel
theorem chunk051_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 51 36 12 = some ⟨53095244710638602898181022535925716548,91376171604770555841596938952621637219⟩ := by decide +kernel
theorem chunk051_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 51 48 12 = some ⟨46835555762490875740587119941024056787,76364075624590040206764734275679582227⟩ := by decide +kernel
theorem chunk051_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 51 60 12 = some ⟨32252080451354455844525967745754783690,50292321392990267265341585343757477478⟩ := by decide +kernel
theorem chunk051_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 51 72 12 = some ⟨17797904600653019195477933274712247056,26589860448304456311958823919776569260⟩ := by decide +kernel
theorem chunk051_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 51 84 12 = some ⟨8056419940786259977262698006250837959,11595038521311095198210580441474912774⟩ := by decide +kernel
theorem chunk051_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 51 96 12 = some ⟨2891092622376391360701857622896566018,4527367472719394847588691621452942463⟩ := by decide +kernel
theorem chunk051_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 51 108 12 = some ⟨874890577377929531929850280092017019,1550182232801360622717439857945413038⟩ := by decide +kernel
theorem chunk051_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 51 120 12 = some ⟨231941799076270500665363421222938492,462443215822603056472229045608980922⟩ := by decide +kernel
theorem chunk051_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 51 132 12 = some ⟨54223953417457926427612825365323773,121159313960235666294343237710856128⟩ := by decide +kernel

theorem row051 : row 51 = some (R 51) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk051_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 51 120 12 12 chunk051_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 51 108 12 24 chunk051_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 51 96 12 36 chunk051_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 51 84 12 48 chunk051_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 51 72 12 60 chunk051_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 51 60 12 72 chunk051_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 51 48 12 84 chunk051_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 51 36 12 96 chunk051_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 51 24 12 108 chunk051_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 51 12 12 120 chunk051_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 51 0 12 132 chunk051_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
