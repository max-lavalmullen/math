import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r0010010 : BernAllVtxCert := (.splitZ (.vertex 922220543) (.splitE (.splitP .sym (.splitQ (.splitZ (.vertex 922222591) (.vertex 1073741823)) .sym)) (.splitP .sym (.splitQ (.vertex 1056440319) .sym))))
theorem AllVertexPart_r0010010 : eq4AllCover ⟨⟨0,70368744177664⟩,⟨70368744177664,140737488355328⟩,⟨140737488355328,211106232532992⟩,⟨0,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0010010 _ (by decide +kernel)
#print axioms AllVertexPart_r0010010
private def cert_AllVertexPart_r0010011 : BernAllVtxCert := .sym
theorem AllVertexPart_r0010011 : eq4AllCover ⟨⟨0,70368744177664⟩,⟨70368744177664,140737488355328⟩,⟨211106232532992,281474976710656⟩,⟨0,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0010011 _ (by decide +kernel)
#print axioms AllVertexPart_r0010011
private def cert_AllVertexPart_r001010 : BernAllVtxCert := .sym
theorem AllVertexPart_r001010 : eq4AllCover ⟨⟨70368744177664,140737488355328⟩,⟨0,70368744177664⟩,⟨140737488355328,281474976710656⟩,⟨0,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r001010 _ (by decide +kernel)
#print axioms AllVertexPart_r001010
private def cert_AllVertexPart_r00101100 : BernAllVtxCert := (.splitE (.splitP .sym (.splitQ (.vertex 922222591) .sym)) (.splitP .sym (.splitQ (.vertex 1995964415) .sym)))
theorem AllVertexPart_r00101100 : eq4AllCover ⟨⟨70368744177664,140737488355328⟩,⟨70368744177664,140737488355328⟩,⟨140737488355328,211106232532992⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r00101100 _ (by decide +kernel)
#print axioms AllVertexPart_r00101100
end FourBernoulliIntervals
