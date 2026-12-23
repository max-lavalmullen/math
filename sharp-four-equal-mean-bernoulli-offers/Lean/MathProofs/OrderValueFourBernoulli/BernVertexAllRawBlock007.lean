import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r0001100 : BernAllVtxCert := (.splitZ (.splitE (.splitP (.splitQ .sym (.vertex 4294967295)) (.vertex 4294967295)) .sym) (.splitE (.vertex 4294967295) .sym))
theorem AllVertexPart_r0001100 : eq4AllCover ⟨⟨70368744177664,140737488355328⟩,⟨0,70368744177664⟩,⟨0,70368744177664⟩,⟨140737488355328,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0001100 _ (by decide +kernel)
#print axioms AllVertexPart_r0001100
private def cert_AllVertexPart_r00011010 : BernAllVtxCert := (.splitE (.splitP .sym (.vertex 4294967295)) (.splitP .sym (.vertex 4294967295)))
theorem AllVertexPart_r00011010 : eq4AllCover ⟨⟨70368744177664,140737488355328⟩,⟨0,70368744177664⟩,⟨70368744177664,140737488355328⟩,⟨140737488355328,211106232532992⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r00011010 _ (by decide +kernel)
#print axioms AllVertexPart_r00011010
private def cert_AllVertexPart_r00011011 : BernAllVtxCert := (.splitE (.splitP .sym (.vertex 4294967295)) (.splitP .sym (.splitQ (.vertex 4026531839) .sym)))
theorem AllVertexPart_r00011011 : eq4AllCover ⟨⟨70368744177664,140737488355328⟩,⟨0,70368744177664⟩,⟨70368744177664,140737488355328⟩,⟨211106232532992,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r00011011 _ (by decide +kernel)
#print axioms AllVertexPart_r00011011
end FourBernoulliIntervals
