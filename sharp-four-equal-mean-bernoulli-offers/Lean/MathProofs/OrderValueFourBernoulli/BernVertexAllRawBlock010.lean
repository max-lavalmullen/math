import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r001011010 : BernAllVtxCert := (.splitP .sym (.splitQ (.splitZ (.vertex 922222591) (.vertex 1073741823)) .sym))
theorem AllVertexPart_r001011010 : eq4AllCover ⟨⟨70368744177664,105553116266496⟩,⟨70368744177664,140737488355328⟩,⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r001011010 _ (by decide +kernel)
#print axioms AllVertexPart_r001011010
private def cert_AllVertexPart_r001011011 : BernAllVtxCert := (.splitP .sym (.splitQ (.splitZ (.vertex 1995964415) (.splitE (.vertex 1073741823) (.splitP .sym (.vertex 4294967295)))) .sym))
theorem AllVertexPart_r001011011 : eq4AllCover ⟨⟨105553116266496,140737488355328⟩,⟨70368744177664,140737488355328⟩,⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r001011011 _ (by decide +kernel)
#print axioms AllVertexPart_r001011011
private def cert_AllVertexPart_r0010111 : BernAllVtxCert := .sym
theorem AllVertexPart_r0010111 : eq4AllCover ⟨⟨70368744177664,140737488355328⟩,⟨70368744177664,140737488355328⟩,⟨211106232532992,281474976710656⟩,⟨0,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0010111 _ (by decide +kernel)
#print axioms AllVertexPart_r0010111
private def cert_AllVertexPart_r001100 : BernAllVtxCert := .sym
theorem AllVertexPart_r001100 : eq4AllCover ⟨⟨0,70368744177664⟩,⟨0,70368744177664⟩,⟨140737488355328,281474976710656⟩,⟨140737488355328,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r001100 _ (by decide +kernel)
#print axioms AllVertexPart_r001100
end FourBernoulliIntervals
