import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r1110100100 : BernAllVtxCert := (.splitQ .sym (.splitZ (.splitE (.splitP .sym (.splitQ .sym .sym)) .sym) (.vertex 2948464127)))
theorem AllVertexPart_r1110100100 : eq4AllCover ⟨⟨211106232532992,246290604621824⟩,⟨140737488355328,175921860444160⟩,⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r1110100100 _ (by decide +kernel)
#print axioms AllVertexPart_r1110100100
private def cert_AllVertexPart_r1110100101 : BernAllVtxCert := (.splitQ .sym (.splitZ (.vertex 4022205951) (.splitE (.splitP (.vertex 2948464127) .sym) .sym)))
theorem AllVertexPart_r1110100101 : eq4AllCover ⟨⟨211106232532992,246290604621824⟩,⟨175921860444160,211106232532992⟩,⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r1110100101 _ (by decide +kernel)
#print axioms AllVertexPart_r1110100101
private def cert_AllVertexPart_r111010011 : BernAllVtxCert := .sym
theorem AllVertexPart_r111010011 : eq4AllCover ⟨⟨246290604621824,281474976710656⟩,⟨140737488355328,211106232532992⟩,⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r111010011 _ (by decide +kernel)
#print axioms AllVertexPart_r111010011
end FourBernoulliIntervals
