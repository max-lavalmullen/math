import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r1110011011 : BernAllVtxCert := (.splitQ (.splitZ (.vertex 351534079) (.vertex 477887487)) (.splitZ (.vertex 510915583) (.vertex 427553791)))
theorem AllVertexPart_r1110011011 : eq4AllCover ⟨⟨175921860444160,211106232532992⟩,⟨246290604621824,281474976710656⟩,⟨211106232532992,281474976710656⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r1110011011 _ (by decide +kernel)
#print axioms AllVertexPart_r1110011011
private def cert_AllVertexPart_r111001110 : BernAllVtxCert := (.splitP (.splitQ (.splitZ (.splitE (.vertex 427553791) (.vertex 2575037439)) .sym) (.splitZ (.splitE (.splitP .sym .sym) (.vertex 2608591871)) .sym)) .sym)
theorem AllVertexPart_r111001110 : eq4AllCover ⟨⟨140737488355328,175921860444160⟩,⟨211106232532992,281474976710656⟩,⟨211106232532992,281474976710656⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r111001110 _ (by decide +kernel)
#print axioms AllVertexPart_r111001110
end FourBernoulliIntervals
