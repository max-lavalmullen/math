import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r00010101 : BernAllVtxCert := (.splitE (.splitP (.vertex 4294967295) .sym) (.splitP (.vertex 4294967295) .sym))
theorem AllVertexPart_r00010101 : eq4AllCover ⟨⟨0,70368744177664⟩,⟨70368744177664,140737488355328⟩,⟨0,70368744177664⟩,⟨211106232532992,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r00010101 _ (by decide +kernel)
#print axioms AllVertexPart_r00010101
private def cert_AllVertexPart_r0001011000 : BernAllVtxCert := (.splitQ (.vertex 4294967295) (.splitZ (.splitE (.splitP .sym (.vertex 4294967295)) (.vertex 4294967295)) (.vertex 3221225471)))
theorem AllVertexPart_r0001011000 : eq4AllCover ⟨⟨0,35184372088832⟩,⟨70368744177664,105553116266496⟩,⟨70368744177664,140737488355328⟩,⟨140737488355328,211106232532992⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0001011000 _ (by decide +kernel)
#print axioms AllVertexPart_r0001011000
end FourBernoulliIntervals
