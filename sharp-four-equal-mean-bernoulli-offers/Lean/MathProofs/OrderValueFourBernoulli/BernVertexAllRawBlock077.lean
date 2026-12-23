import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r111001111 : BernAllVtxCert := (.splitP (.splitQ (.splitZ (.vertex 2575037439) .sym) (.splitZ (.vertex 2608592895) .sym)) .sym)
theorem AllVertexPart_r111001111 : eq4AllCover ⟨⟨175921860444160,211106232532992⟩,⟨211106232532992,281474976710656⟩,⟨211106232532992,281474976710656⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r111001111 _ (by decide +kernel)
#print axioms AllVertexPart_r111001111
private def cert_AllVertexPart_r1110100000 : BernAllVtxCert := (.splitQ .sym (.splitZ (.splitE (.splitP .sym (.vertex 1727528447)) .sym) (.splitE (.splitP .sym (.vertex 1727397375)) .sym)))
theorem AllVertexPart_r1110100000 : eq4AllCover ⟨⟨211106232532992,246290604621824⟩,⟨140737488355328,175921860444160⟩,⟨140737488355328,211106232532992⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r1110100000 _ (by decide +kernel)
#print axioms AllVertexPart_r1110100000
private def cert_AllVertexPart_r1110100001 : BernAllVtxCert := (.splitQ .sym (.vertex 1727528447))
theorem AllVertexPart_r1110100001 : eq4AllCover ⟨⟨211106232532992,246290604621824⟩,⟨175921860444160,211106232532992⟩,⟨140737488355328,211106232532992⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r1110100001 _ (by decide +kernel)
#print axioms AllVertexPart_r1110100001
private def cert_AllVertexPart_r111010001 : BernAllVtxCert := .sym
theorem AllVertexPart_r111010001 : eq4AllCover ⟨⟨246290604621824,281474976710656⟩,⟨140737488355328,211106232532992⟩,⟨140737488355328,211106232532992⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r111010001 _ (by decide +kernel)
#print axioms AllVertexPart_r111010001
end FourBernoulliIntervals
