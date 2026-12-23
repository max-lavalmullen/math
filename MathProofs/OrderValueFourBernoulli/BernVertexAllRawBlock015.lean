import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r0101000 : BernAllVtxCert := (.splitZ (.splitE (.splitP (.vertex 3757833215) .sym) (.vertex 3724278783)) .sym)
theorem AllVertexPart_r0101000 : eq4AllCover ⟨⟨0,70368744177664⟩,⟨140737488355328,211106232532992⟩,⟨0,70368744177664⟩,⟨140737488355328,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0101000 _ (by decide +kernel)
#print axioms AllVertexPart_r0101000
private def cert_AllVertexPart_r0101001 : BernAllVtxCert := (.splitZ (.splitE (.splitP (.vertex 3757833215) .sym) (.splitP (.vertex 3758096383) .sym)) .sym)
theorem AllVertexPart_r0101001 : eq4AllCover ⟨⟨0,70368744177664⟩,⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩,⟨140737488355328,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0101001 _ (by decide +kernel)
#print axioms AllVertexPart_r0101001
private def cert_AllVertexPart_r010101 : BernAllVtxCert := .sym
theorem AllVertexPart_r010101 : eq4AllCover ⟨⟨0,70368744177664⟩,⟨211106232532992,281474976710656⟩,⟨0,140737488355328⟩,⟨140737488355328,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r010101 _ (by decide +kernel)
#print axioms AllVertexPart_r010101
private def cert_AllVertexPart_r01011 : BernAllVtxCert := (.splitP (.splitQ (.splitZ (.splitE (.vertex 3724278783) .sym) .sym) (.splitZ (.vertex 3758096383) .sym)) .sym)
theorem AllVertexPart_r01011 : eq4AllCover ⟨⟨70368744177664,140737488355328⟩,⟨140737488355328,281474976710656⟩,⟨0,140737488355328⟩,⟨140737488355328,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01011 _ (by decide +kernel)
#print axioms AllVertexPart_r01011
end FourBernoulliIntervals
