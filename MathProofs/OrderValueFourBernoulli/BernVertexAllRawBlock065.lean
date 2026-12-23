import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r110100 : BernAllVtxCert := (.splitQ .sym (.splitZ (.splitE (.splitP (.splitQ .sym (.splitZ (.splitE (.vertex 3758096383) .sym) .sym)) .sym) .sym) .sym))
theorem AllVertexPart_r110100 : eq4AllCover ⟨⟨140737488355328,211106232532992⟩,⟨140737488355328,211106232532992⟩,⟨0,140737488355328⟩,⟨140737488355328,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r110100 _ (by decide +kernel)
#print axioms AllVertexPart_r110100
private def cert_AllVertexPart_r110101 : BernAllVtxCert := .sym
theorem AllVertexPart_r110101 : eq4AllCover ⟨⟨140737488355328,211106232532992⟩,⟨211106232532992,281474976710656⟩,⟨0,140737488355328⟩,⟨140737488355328,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r110101 _ (by decide +kernel)
#print axioms AllVertexPart_r110101
private def cert_AllVertexPart_r11011 : BernAllVtxCert := .sym
theorem AllVertexPart_r11011 : eq4AllCover ⟨⟨211106232532992,281474976710656⟩,⟨140737488355328,281474976710656⟩,⟨0,140737488355328⟩,⟨140737488355328,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r11011 _ (by decide +kernel)
#print axioms AllVertexPart_r11011
private def cert_AllVertexPart_r1110000000 : BernAllVtxCert := (.splitQ (.vertex 1995964415) (.vertex 922222591))
theorem AllVertexPart_r1110000000 : eq4AllCover ⟨⟨140737488355328,175921860444160⟩,⟨140737488355328,175921860444160⟩,⟨140737488355328,211106232532992⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r1110000000 _ (by decide +kernel)
#print axioms AllVertexPart_r1110000000
private def cert_AllVertexPart_r11100000010 : BernAllVtxCert := (.vertex 1459093503)
theorem AllVertexPart_r11100000010 : eq4AllCover ⟨⟨140737488355328,175921860444160⟩,⟨175921860444160,211106232532992⟩,⟨140737488355328,175921860444160⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r11100000010 _ (by decide +kernel)
#print axioms AllVertexPart_r11100000010
end FourBernoulliIntervals
