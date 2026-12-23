import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r111001010 : BernAllVtxCert := (.splitP (.splitQ (.splitZ (.vertex 1576795135) .sym) (.splitZ (.splitE (.vertex 503053311) (.splitP (.splitQ (.vertex 3724278783) (.vertex 2650536959)) .sym)) .sym)) .sym)
theorem AllVertexPart_r111001010 : eq4AllCover ⟨⟨140737488355328,175921860444160⟩,⟨211106232532992,281474976710656⟩,⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r111001010 _ (by decide +kernel)
#print axioms AllVertexPart_r111001010
private def cert_AllVertexPart_r111001011 : BernAllVtxCert := (.splitP (.splitQ (.splitZ (.splitE (.vertex 1576795135) .sym) .sym) (.splitZ (.vertex 3724278783) .sym)) .sym)
theorem AllVertexPart_r111001011 : eq4AllCover ⟨⟨175921860444160,211106232532992⟩,⟨211106232532992,281474976710656⟩,⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r111001011 _ (by decide +kernel)
#print axioms AllVertexPart_r111001011
end FourBernoulliIntervals
