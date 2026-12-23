import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r011000110 : BernAllVtxCert := (.splitP .sym (.splitQ (.splitZ (.splitE (.vertex 443806719) (.splitP .sym (.vertex 443806719))) (.vertex 461108223)) .sym))
theorem AllVertexPart_r011000110 : eq4AllCover ⟨⟨0,35184372088832⟩,⟨140737488355328,211106232532992⟩,⟨211106232532992,281474976710656⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011000110 _ (by decide +kernel)
#print axioms AllVertexPart_r011000110
private def cert_AllVertexPart_r011000111 : BernAllVtxCert := (.splitP .sym (.splitQ (.splitZ (.vertex 460584959) (.splitE (.vertex 461108223) (.splitP .sym .sym))) .sym))
theorem AllVertexPart_r011000111 : eq4AllCover ⟨⟨35184372088832,70368744177664⟩,⟨140737488355328,211106232532992⟩,⟨211106232532992,281474976710656⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011000111 _ (by decide +kernel)
#print axioms AllVertexPart_r011000111
end FourBernoulliIntervals
