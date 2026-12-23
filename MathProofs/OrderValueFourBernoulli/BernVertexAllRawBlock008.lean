import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r0001110 : BernAllVtxCert := (.splitZ (.splitE (.splitP (.vertex 4294967295) (.splitQ .sym (.vertex 4294967295))) .sym) (.splitE (.splitP (.vertex 4294967295) .sym) .sym))
theorem AllVertexPart_r0001110 : eq4AllCover ⟨⟨70368744177664,140737488355328⟩,⟨70368744177664,140737488355328⟩,⟨0,70368744177664⟩,⟨140737488355328,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0001110 _ (by decide +kernel)
#print axioms AllVertexPart_r0001110
private def cert_AllVertexPart_r0001111 : BernAllVtxCert := (.splitZ (.vertex 4294967295) (.splitE (.splitP (.vertex 4294967295) .sym) (.splitP (.splitQ (.vertex 4026531839) (.splitZ (.vertex 4294967295) .sym)) .sym)))
theorem AllVertexPart_r0001111 : eq4AllCover ⟨⟨70368744177664,140737488355328⟩,⟨70368744177664,140737488355328⟩,⟨70368744177664,140737488355328⟩,⟨140737488355328,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0001111 _ (by decide +kernel)
#print axioms AllVertexPart_r0001111
private def cert_AllVertexPart_r001000 : BernAllVtxCert := .sym
theorem AllVertexPart_r001000 : eq4AllCover ⟨⟨0,70368744177664⟩,⟨0,70368744177664⟩,⟨140737488355328,281474976710656⟩,⟨0,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r001000 _ (by decide +kernel)
#print axioms AllVertexPart_r001000
end FourBernoulliIntervals
